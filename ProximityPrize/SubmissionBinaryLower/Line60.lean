import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.UnitRate72
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.FlexMount60
import ProximityPrize.SubmissionBinaryLower.BlendRecover60
import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.Price60
local notation "OB" a:arg => (by clear * - a;omega)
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
theorem Osp [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (pm:∀i,p i<=M i) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  {f:L[X][X]} {D:ℕ} (fd:f.natDegree<=5)
  (KX:∀i,X^(a i+D)∣form f 5 (P i) (Q i))
  (O7:∀i,a i+D<=M i) (tt:ABt f 5 P Q p 4\/(D=1/\ABt g d P Q p 3))
  (η:ℝ) (le:(c:ℝ)<=6*η):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=1/\
   H+D*U<=4/\ 3*R+V*T+c*U<=e/\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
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
 obtain ⟨β,hβ⟩:=v.EGT m pos A6x.2 rp mr A6x.1
 obtain ⟨l,ln,lv,lu,lc⟩:=(AOX.AaP m).DD0 (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.DPE m pos h r rp mr) (fun _=>⟨β,hβ⟩)
 obtain ⟨t,tn,tv,tu,tc⟩:=(AOX.AaP m).HCn (v.tag m pos) hβ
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
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_,?_⟩
 .rcases tt with tf|⟨hd,tg⟩
  .let y:=v.tag m pos
   let w:I->ℝ:=fun i=>l i+D*t i
   have ww (i:I):0<=w i:=add_nonneg (ln i) (mul_nonneg (by positivity) (tn i))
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
 apply Js1 (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>AOX.sym _ _) lv tv _ _ le cov
 .apply le_trans _ (lc.trans _)
  .apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(AFp h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 .rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end AqX
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
noncomputable def HSV (t n m v b u z i a J τ hG:ℝ):ℝ:=
 31*u+68*i-(496/5)*z+15*hG-(6585/100)*b+
  (27/5)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
  28*v+(64)*m-(117/2)*J
noncomputable def HSU (t n m v b u z i a J τ tags hG:ℝ):ℝ:=
  (456/25)*u+(299/4)*i-(98/5)*z+(861/50)*hG-(2763/100)*b+
  (23/4)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+5*hG)-5*J)+
  36*v+(2753/100)*m-(2753/100)*J+tags+n+z-τ

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2

section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}

variable {H f:L[X][X]} [Fintype I] [Infinite L] [Nonempty I]
theorem ImD {d w b:ℕ} (dp:3≤d) (v:Cjw h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (AUK:ABt H 4 P Q p w) (cl:DnF P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (BiR:e=14):
  umF h B e P Q a p 0≤15*(d:ℝ):=by
 subst e
 have hp:0<d:=by omega
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i≤AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have zf:=(FGt (p:=p) (c:=3*d+1) v fac pr fixed unit hp (by omega)).IEu (D:=d) (extra:=1)
  pos pm AUK (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show BIo a d i+d≤a i by have:=eq i;omega)) (KX i))
  cl (ue3 14) (by unfold ue3;split_ifs<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,WW,RA⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (ueJ 14) n
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*ueJ 14*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases show d=3∨d=4∨5≤d by omega with rfl|rfl|Qm
 ·have h:=RA (ueJ 14/Fintype.card I) (92/25)
  rw[dz] at h
  norm_num[ueJ,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 ·have h:=RA (ueJ 14/Fintype.card I) (117/25)
  rw[dz] at h
  norm_num[ueJ,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 have h:=RA (ueJ 14/Fintype.card I) d
 rw[dz] at h
 have dn:(0:ℝ)≤d:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 have dm:(5:ℝ)≤d:=by exact_mod_cast Qm
 norm_num[ueJ,ue3] at h ⊢
 linarith only[h,ar,hr,dr,dt,dm,rn]

theorem Ftj (v:Cjw h B e P Q a)
  (fac:h=C (X^2)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (AUK:ABt H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
  umF h B e P Q a p 0≤30:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i≤AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a 2 i:ℝ)+2):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have dz:=div_mul_cancel₀ (ueJ 14) n
 have D1s:BkL H B 4 14 P Q (BIo a 2) (fun i=>BIo a 2 i+7):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,KX⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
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

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,vol,RA⟩:=
   (FGt (p:=p) (c:=7) v fac pr fixed unit (by decide) le_rfl).HCq
    (V:=7) (c:=0) pos pm AUK (fun _=>by simp) ⟨bn,D1s⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=RA (ueJ 14/Fintype.card I) (251/75)
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*2)=6*ueJ 14*2 by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 norm_num[ueJ,ue3] at zf hu vol ⊢
 linarith only[zf,ar,hz,ut,vol]

theorem Sdh (v:Cjw h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (AUK:ABt H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
  umF h B e P Q a p 0≤18:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i≤AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ 14) n
 have D1s:BkL H B 4 14 P Q (BIo a 1) (fun i=>BIo a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,KX⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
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

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,vol,RA⟩:=
   (FGt (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).HCq
    (V:=4) (c:=0) pos pm AUK (fun _=>by simp) ⟨bn,D1s⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=RA (ueJ 14/Fintype.card I) (176/75)
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ 14 by rw[mul_assoc,d]]
 norm_num[ueJ,ue3] at zf hu vol ⊢
 linarith only[zf,ar,hz,ut,vol]

theorem O5W (v:Cjw h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (AUK:ABt H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14)
  (fd:f.natDegree≤5) (KX:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (tt:ABt f 5 P Q p 4∨ABt H 4 P Q p 3):
  umF h B e P Q a p 0≤14:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<AW3 a p 0 1 i:=by unfold AW3;omega
 have pm (i:I):p i≤AW3 a p 0 1 i:=by unfold AW3 AzB;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ 14) n
 have D1s:BkL H B 4 14 P Q (BIo a 1) (fun i=>BIo a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,KX⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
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

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,sh,vol,RA⟩:=
   (FGt (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).Osp (D:=1)
    (V:=4) (c:=0) pos pm AUK (fun _=>by simp) ⟨bn,D1s⟩ fd
    (fun i=>dvd_trans (pow_dvd_pow _ (show BIo a 1 i+1≤a i by have:=eq i;omega)) (KX i))
    (fun i=>by have:=eq i;unfold AW3 AzB;omega) (tt.imp_right (fun k=>⟨rfl,k⟩))
    (ue3 14) (by norm_num[ue3])
 have zf:=RA (ueJ 14/Fintype.card I) (21/10)
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ 14 by rw[mul_assoc,d]]
 norm_num[ueJ,ue3] at zf hu vol sh ⊢
 linarith only[zf,ar,hz,ut,vol,sh]

end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem CC9.ImD [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e APg g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:CC9 h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^APg)*H) (pr:H.map (evalRingHom 0)≠0)
  (CXO:0<APg→Nonempty (D2a P Q p H x APg))
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (bn:APg=2→B.map (evalRingHom 0)≠0) (hd:2≤APg) (e14:e=14)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤15*(APg:ℝ):=by
 have lo:0<APg:=by omega
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,map_pow];exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
 have hs:=EsG (GBi src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toCjw.reduce fac
  have fixed:DoA h B e P Q a:=by
   intro α
   obtain ⟨A,_,deg,KX⟩:=Epl N α P Q a v.hd.le fd v.bd v.vK v.qn v.pq
    y ye slo Abh dv rk kh
   exact ⟨A,deg,by simpa only [mul_zero,add_zero] using KX⟩
  have unit:=fun i=>((CXO lo).some.pt i).2.1
  rcases eq_or_lt_of_le hd with h2|h3
  ·subst APg
   norm_num
   exact Ftj v.toCjw fac pr fixed unit v.vK he (CiN red.hd v.UZ hs) (bn rfl) e14
  obtain ⟨_,⟨cl⟩,_⟩:=((CXO lo).some.Eqx red).resolve_left (by intro h;omega)
  refine _root_.ProximityPrize.SubmissionBinaryLower.ucH.Push.ImD (f:=f) (by omega) v.toCjw fac pr fixed unit v.vK he (CiN red.hd v.UZ hs) cl fd fp ?_ e14
  intro i
  have qe:=unit i
  have yf:high 0 (y i):=Bx9 qe (by rw[ye i];exact high.basic _)
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have RA:=DPk (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=RA.mul (usU N yf).1
  exact pp
 obtain ⟨T,te,no⟩:=hs
 have tr:ABt h 4 P Q p (4+APg):=by
  apply CiN v.hd v.UZ
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+APg+1=APg+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 have pos:(2:ℝ)≤APg:=by exact_mod_cast hd
 refine GBj (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.vK he (by positivity) (.inr (.inr (by linarith only[pos])))
 intro _
 simp only[EWY,pow_zero,map_one,one_mul]
 exact Epl N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq y ye slo Abh dv rk kh

include N in
theorem CC9.peak71 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e APg g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:CC9 h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^APg)*H) (pr:H.map (evalRingHom 0)≠0)
  (CXO:0<APg→Nonempty (D2a P Q p H x APg))
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (bn:B.map (evalRingHom 0)≠0) (eq:APg=1) (e14:e=14)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤18:=by
 subst APg
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=EsG (GBi src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toCjw.reduce fac
  refine Sdh v.toCjw fac pr ?_ (fun i=>((CXO (by decide)).some.pt i).2.1)
   v.vK he (CiN red.hd v.UZ hs) bn e14
  intro α
  obtain ⟨A,_,deg,KX⟩:=Epl N α P Q a v.hd.le fd v.bd v.vK v.qn v.pq
   y ye slo Abh dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using KX⟩
 obtain ⟨T,te,no⟩:=hs
 have tr:ABt h 4 P Q p (4+1):=by
  apply CiN v.hd v.UZ
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine GBj (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.vK he (by norm_num) (.inr (.inr (by norm_num)))
 intro _
 simp only[EWY,pow_zero,map_one,one_mul]
 exact Epl N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq y ye slo Abh dv rk kh
include N in
theorem CC9.peak78 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e APg g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:CC9 h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^APg)*H) (pr:H.map (evalRingHom 0)≠0)
  (CXO:0<APg→Nonempty (D2a P Q p H x APg))
  {A₄ A8U AmG r:L[X]}
  (src:h=C A₄*X^4+C A8U*X^2+C AmG)
  (bn:B.map (evalRingHom 0)≠0) (eq:APg=1) (e14:e=14)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (Abh:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (test:¬ucD.AE8 (f.comp (C (C x)+X)) 5∨¬ucD.AE8 (h.comp (C (C x)+X)) 5):
  umF h B e P Q a p g≤14:=by
 subst APg
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=EsG (GBi src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toCjw.reduce fac
  refine O5W v.toCjw fac pr ?_ (fun i=>((CXO (by decide)).some.pt i).2.1)
   v.vK he (CiN red.hd v.UZ hs) bn e14 fd ?_ (M7b fd red.hd v.UZ fac test)
  ·intro α
   obtain ⟨A,_,deg,KX⟩:=Epl N α P Q a v.hd.le fd v.bd v.vK v.qn v.pq
     y ye slo Abh dv rk kh
   exact ⟨A,deg,by simpa only [mul_zero,add_zero] using KX⟩
  intro i
  have qe:=((CXO (by decide)).some.pt i).2.1
  have yf:high 0 (y i):=Bx9 qe (by rw[ye i];exact high.basic _)
  apply DnX (v.qn i) (ye i) fd
  rw[slo i]
  have RA:=DPk (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=RA.mul (usU N yf).1
  rw [Nat.add_zero] at pp
  exact pp
 obtain ⟨T,te,no⟩:=hs
 have tr:ABt h 4 P Q p (4+1):=by
  apply CiN v.hd v.UZ
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine GBj (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.vK he (by norm_num) (.inr (.inr (by norm_num)))
 intro _
 simp only[EWY,pow_zero,map_one,one_mul]
 exact Epl N x P Q a v.hd.le fd v.bd v.vK v.qn v.pq y ye slo Abh dv rk kh
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Yx (Ams)
variable {s:Ra D}
set_option maxHeartbeats 1700000
include NL in
private theorem Ls (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2≤D.k j) (eq:t.PI.e=14) (Qm:3≤D.k j)
  (bn:(Push.AHN W₀ t.PI.J A (some (jJ j))).map (evalRingHom 0)≠0):
  t.BMM (some (jJ j))≤18:=by
  apply (t.u7b _).trans
  let F:=Push.AHN W₀ t.PI.J A (some (jJ j))
  change F.map (evalRingHom 0)≠0 at bn
  rw[t.FXL j hj]
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:=t.HC3 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  have p:=t.JtQ NL clear j hj fac
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=Jta (D:=D) (ix:=ix) j hj

  have ed:d≤1:=by
   rw[←HDU t.ct j (by have:=t.Kw j;omega)]
   exact (le_rootMultiplicity_iff D.ucc).mpr (E13 j fac 2)
  rcases show d=0∨d=1 by omega with rfl|d1
  ·have z:=b.uBCa NL t.PI.high fac pr p (u5q j) b0 h0
    (natDegree_map_le.trans t.ct.fc) (by omega) rk y ye True (by simp) (by omega) sl Abh
   refine z.trans ?_
   norm_num[eq,Ba8]
   split<;>norm_num
  exact b.peak71 NL t.PI.high fac pr p (u5q j) bn d1 eq
    (natDegree_map_le.trans t.ct.fc) rk y ye sl Abh

include NL in
theorem Sdm (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2≤D.k j):
  t.BMM (some (jJ j))≤
   BF7 t.PI.e*(if j∈AYU D then (1:ℝ) else 0)+
   Ams t.PI.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤D.k j then 1 else 0))+
    (if t.PI.e=14 then 28 else 37)*(if 3≤D.k j then 1 else 0):=by

  have one:=t.JtW NL clear f j hj
  by_cases eq:t.PI.e=14
  case neg=>simp only[if_neg eq] at one ⊢;exact (t.u7b _).trans one
  by_cases Qm:3≤D.k j
  case neg=>simp only[if_neg Qm,mul_zero] at one ⊢;exact (t.u7b _).trans one
  simp only[if_pos eq,if_pos Qm,mul_one] at one ⊢
  let F:=Push.AHN W₀ t.PI.J A (some (jJ j))
  by_cases bn:F.map (evalRingHom 0)≠0
  case neg=>
   have n:F.coeff 14≠0:=by
    unfold F
    rw[DPP]
    exact BYy (t.Eaf eq) _ _
   have k:0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k
   have Mp:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.LKy eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[DPP,hr]
     exact ⟨AHX (jJ j) R,map_pow (AHX (jJ j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k ⊢
    rw[rootMultiplicity_mul n] at k ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast Mp
   rw[BMM,urT,if_pos eq]
   unfold F at m2
   linarith only[one,m2]
  have hq:11≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.CqJ j 11
    ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,Qm⟩)) _).trans (uhr.EGh f))
  have lo:(11:ℝ)≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
  have pos:=mul_nonneg (u80 t.PI.high) (show 0≤(if j∈AYU D then (1:ℝ) else 0) by split<;>norm_num)
  have nu:0≤Ams t.PI.e:=by unfold Ams;split_ifs<;>norm_num
  exact ((t.Ls NL clear f j hj eq Qm bn).trans (show (18:ℝ)≤28 by norm_num)).trans
    (le_add_of_nonneg_left (add_nonneg pos (mul_nonneg nu (sub_nonneg.mpr lo))))

private theorem JuA {f:Nd L} (x:L) (fd:f.natDegree≤5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬AE8 (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree≤5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem GSk (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2≤D.k j)
  (small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
  t.uk6 (some (jJ j))≤51/10:=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:=t.HC3 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.IEX j hj m ((dvd_pow_self _ nz).trans (E13 j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(IFG (D:=D) (ix:=ix) j).mpr m
  have q:=b.Foq NL t.PI.high pr (M8M (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl Abh
  rwa [t.FXL j hj]

include NL in
private theorem Nn (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0)
  {s:Ra D} (f:Yx s) (j:I) (hj:2≤D.k j) (eq:t.PI.e=14):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.BMM (some (jJ j))≤(27/5:ℝ)*((q:ℝ)-11*(if 3≤D.k j then 1 else 0))+
    28*(if 3≤D.k j then 1 else 0):=by
  intro q
  have ng:=t.u7b (some (jJ j))
  let F:=Push.AHN W₀ t.PI.J A (some (jJ j))
  have AD0 (bn:¬F.map (evalRingHom 0)≠0):
    t.BMM (some (jJ j))+87/10≤t.uk6 (some (jJ j)):=by
   have n:F.coeff 14≠0:=by
    unfold F
    rw[DPP]
    exact BYy (t.Eaf eq) _ _
   have k':0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k'
   have P9:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.LKy eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[DPP,hr]
     exact ⟨AHX (jJ j) R,map_pow (AHX (jJ j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k' ⊢
    rw[rootMultiplicity_mul n] at k' ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast P9
   rw[BMM,urT,if_pos eq]
   unfold F at m2
   linarith only[m2]
  have nn:0≤(q:ℝ):=Nat.cast_nonneg _
  by_cases small:utl D j∧q≤2
  ·have MO:=t.GSk NL clear f j hj small
   have pk:¬3≤D.k j:=by
    intro pk
    have m:11≤q:=f.CqJ j 11
     ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.EGh f))
    omega
   have mn:1≤q:=by
    refine f.CqJ j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    ·exact dvd_mul_of_dvd_left ((BYm _ _ os).trans (Yx.AUq.ATM.AeS.u1a.Eq6 f)) _
    have inc:j∈FW7 s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (BYm _ _ inc).trans f.uAZy
   have mr:(1:ℝ)≤q:=by exact_mod_cast mn
   rw[if_neg pk]
   linarith only[MO,mr,ng]
  letI:Nonempty (↥t.ABT):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (jJ j)
  have b:=t.HC3 NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=CQ8 b.hn
  have p:=t.JtQ NL clear j hj fac
  obtain ⟨rk,y,ye,sl,Abh⟩:=t.frame.E10 (jJ j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=Jta (D:=D) (ix:=ix) j hj
  have fp:0<d→((D.f0.map μ).map (AHX (jJ j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (AHX (jJ j))=C (X^d)*u:=fac
   have flat (p:Nd L):residue (VZ (jJ j) 0 p)=(p.map (AHX (jJ j))).map (evalRingHom 0):=by
    rw[VZ,Dzs,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (jJ j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have ATb:¬3≤D.k j→¬AE8 (N47.sf D j) 5∨¬AE8 (N47.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold N47.sf N47.sh at ATb
  rw[VZ,VZ,Dzs] at ATb
  have AYb:d=3→¬AE8 (((D.f0.map μ).map (AHX (jJ j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine JuA (f:=(D.f0.map μ).map (AHX (jJ j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2≤d)).trans (E13 j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,uc9,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,←coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have MO:=b.uBCa NL t.PI.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3≤D.k j) ATb AYb sl Abh
  simp only[IFG] at MO
  simp only[IEo,uxO] at MO
  have fe:t.uk6 (some (jJ j))≤(if 0<d then BF7 t.PI.e else 0)+
    (if utl D j then Ba8 t.PI.e d (3≤D.k j) (GBk D j d) else 0):=by
   rw[t.FXL j hj]
   exact MO
  clear MO
  by_cases pk:3≤D.k j
  ·rw[if_pos pk]
   have m:11≤q:=f.CqJ j 11
    ((pow_dvd_pow_of_dvd (BYm j (uhr.Bj6 D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.EGh f))
   have mr:(11:ℝ)≤q:=by exact_mod_cast m
   by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=t.Ls NL clear f j hj eq pk bn
    linarith only[mr,xp]
   have one:d≤1:=by
    rw[←HDU t.ct j (by have:=t.Kw j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (E13 j fac 2)
   rcases show d=0∨d=1 by omega with rfl|rfl<;>
    norm_num[eq,pk,Ba8,BF7] at fe ⊢<;>split_ifs at fe<;>linarith only[fe,mr,AD0 bn]
  rw[if_neg pk]
  norm_num only[mul_zero,sub_zero,add_zero]
  by_cases marks:utl D j
  case neg=>
   norm_num[eq,BF7,marks] at fe
   linarith only[fe,ng,nn]
  have three:3≤q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)≤q:=by exact_mod_cast three
  have qd:3*d≤q:=f.HXK j hj marks d (E13 j fac)
  have qdr:3*(d:ℝ)≤q:=by exact_mod_cast qd
  rcases show d=0∨d=1∨2≤d by omega with rfl|rfl|hd
  ·norm_num[eq,BF7,marks,Ba8] at fe
   linarith only[fe,ng,qr]
  ·by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=b.peak78 NL t.PI.high fac pr p (u5q j) bn rfl eq
     (natDegree_map_le.trans t.ct.fc) rk y ye sl Abh (ATb pk)
    rw[←t.FXL j hj] at xp
    linarith only[ng,qr,xp]
   norm_num[eq,BF7,marks,Ba8,pk] at fe
   linarith only[fe,qr,AD0 bn]
  by_cases bn:d=2→F.map (evalRingHom 0)≠0
  ·have xp:=b.ImD NL t.PI.high fac pr p (u5q j) bn hd eq
    (natDegree_map_le.trans t.ct.fc) (fp (by omega)) rk y ye sl Abh
   rw[←t.FXL j hj] at xp
   linarith only[ng,qdr,xp]
  push Not at bn
  obtain ⟨rfl,bn⟩:=bn
  norm_num[eq,BF7,marks,Ba8,pk] at fe
  have six:(6:ℝ)≤q:=by exact_mod_cast (by omega:6≤q)
  split_ifs at fe<;>linarith only[fe,six,AD0 (not_ne_iff.mpr bn)]

theorem M8H:
  (∑x∈(AB9 t.W).filter (fun x=>token D x=1),t.BMM x)=
  ∑i∈ugY D,t.BMM (some (jJ i)):=by
  rw[Finset.sum_filter,ugi.Eq7 t.inc _ (by simp[token])
   (fun x n=>by simp[token,EGn D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (jJ i))=1)=ugY D:=by
   ext i
   simp only[token,CxF,CqW,ugY,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem SPv (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0) (f:Yx s):
  (∑x∈(AB9 t.W).filter (fun x=>token D x=1),t.BMM x)≤
  BF7 t.PI.e*((AYU D).card:ℝ)+Yx.Ams t.PI.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.PI.e=14 then 28 else 37)*D.n3:=by
  rw[t.M8H]
  have b:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.Sdm NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,HTd,←Nat.cast_sum] at b
  have p:=LKC (ugY D) (AYU D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.PI.high)) le_rfl) le_rfl)
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section UnitFlexFarSite60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:CiQ D T r U ℓ t.P t.Q)
open ugW
/--Away from the anchor divisor the Buc factor does not Adi. -/
theorem u3y (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):AAz(x,U)=0:=by
  apply rootMultiplicity_eq_zero
  intro u
  have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
  rw[map_pow,eval_pow] at k
  exact pow_ne_zero _ rx k

/-The common Qw yields simultaneous AV0 for all surviving ABT.
Its extra Dmn valuation comes from a single divisor of T. -/
include NL sd in
private theorem Lw
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:AAz(x,U)=0):
  t.BMM (some x)≤((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))+(if t.PI.e=14 then (27/5:ℝ) else if t.PI.e=13 then 6 else Ams t.PI.e)*AAz(x,m.q):=by
  have z:token D (some x)=0:=by have:=FmE D (some x);omega
  have ml:A7O D T x=0:=by
   by_cases ongrid:∃j:I,jJ j=x
   case neg=>exact u7v D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[u0n,C6H,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,CxF,CqW,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,Axz,ml,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.IFF n rfl t.PI.low t.PI.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,formT⟩:=sd.M82
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤AAz(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.ABT):AhP W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*AAz(x,T)+rootMultiplicity x G:=by
   rw[AhP,up,dn,B87 _ t.frame.hc (t.frame.Auc.pd i),EGo (t.frame.fn i)]
   obtain ⟨XP,M,cp,cm,eq⟩:=formT i
   exact Jtb x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.ABT)
  let a':=AhP W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=BXL W₀ t.PI.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*AAz(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.ABT):(AAz(x,T):ℝ)≤k i j:=by
   apply H9Q t.P t.Q _ W₀ x _ sd.MDS
   intro l
   rw[AzB,va l]
   omega
  have ke:N*N*AAz(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.PI.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.M7a n he (some x) (AAz(x,T)) (rootMultiplicity x G)
     (t.raw NL (some x)) p px va ke
   have L7:=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at L7
   let ADK:=urT t.PI.e (AHN W₀ t.PI.J A (some x))
   have alt:2199/500*min (10*(AAz(x,T):ℝ)+3*rootMultiplicity x G+2*Ayc W₀ t.PI.G a (some x)) (14*AAz(x,T))≤ADK+115*((1/N)^2*(∑i,∑j,k i j)-AAz(x,T)):=by
    let K2:=AAz(x,T)
    let M:=AzB (AhP W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (Ayc W₀ t.PI.G a (some x))
    let L₀:=min (10*K2+3*rootMultiplicity x G+2*Ayc W₀ t.PI.G a (some x)) (14*K2)
    have Kw (i:↥t.ABT):K2+L₀≤M i:=by unfold M AzB L₀ K2<;>rw[va]<;>omega
    have dv (i:↥t.ABT):X^K2∣dn t.Q (some x) i:=by
     rw[dn,uni,uqU]
     exact (pow_rootMultiplicity_dvd (μ T) x).trans (sd.DoY i)
    have nu (i:↥t.ABT):(up W₀ t.P t.Q (some x) i).eval 0≠0:=by
     refine (t.frame.Auc.DPI (some x) i).resolve_right (not_not.mpr ?_)
     rw[dn,uni,taylor_eval,zero_add]
     exact eval_eq_zero_of_dvd_of_eval_eq_zero (sd.DoY i) tx
    have val (i:↥t.ABT):X^L₀∣Push.form (AHN W₀ t.PI.J A (some x)) 14
      (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
     have hw:=t.raw NL (some x) i
     rw[he,show A51 (μ T) (some x)=K2 from rfl] at hw
     apply (mul_dvd_mul_iff_left (pow_ne_zero (2*K2) X_ne_zero)).mp
     rw[←pow_add]
     refine dvd_trans (pow_dvd_pow _ ?_) hw
     rw[va]
     unfold L₀ K2
     omega
    have nz:(AHN W₀ t.PI.J A (some x)).coeff 14≠0:=by
     rw[Push.AHN,coeff_map]
     exact BYy (t.Eaf he) 0 (some x)
    have h:=uAQr.LJ7 _ _ _ M K2 14 L₀ (min_le_right _ _) n Kw nu dv val kl nz
    have w:(AAz(x,T):ℝ)≤(1/N)^2*(∑i,∑j,k i j):=by
     have pn:0<N:=by unfold N;exact_mod_cast n
     field_simp
     linarith only[ke]
    unfold ADK urT
    rw[if_pos he]
    change (L₀:ℝ)≤rootMultiplicity 0 ((AHN W₀ t.PI.J A (some x)).coeff 14)+
      26*((1/N)^2*(∑i,∑j,k i j)-AAz(x,T)) at h
    unfold L₀ K2 at h
    push_cast at h
    linarith only[h,w]
   have bound:=rate (AAz(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast L7) gd ADK (GBD _ _) alt
   unfold ADK at bound
   unfold BMM uk6
   simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[BXL,px] at bound
   have drop (a b:↥t.ABT→ℕ) (u:ℕ):AW3 a b u 0=AzB a b u:=by
    funext i
    simp [AW3]
   simp [he,Ams,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   have Lg:c'≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by
    apply (le_rootMultiplicity_iff cn).mpr
    have Ln:(X-C x)^c'∣μ T:=(le_rootMultiplicity_iff gn).mp
      (GZG t.ct tp x dv (by rw[BPA];exact tx))
    have Lo:(X-C x)^c'∣μ (D.gj 0):=FEg x dv 0
    rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left Ln _) (dvd_mul_of_dvd_left Lo _)
   have L6:(c':ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast Lg
   simp only[coe_mapRingHom] at hg' L6
   linarith! only [bound,hg',L6]
  refine (t.u7b _).trans ?_
  simp only[if_neg he,zero_mul,add_zero]
  have KX:=Fop t.PI.e t.PI.low t.PI.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke MO
  have e:(if t.PI.e=13 then 1/50 else 31/2)*(c:ℝ)+(if t.PI.e=13 then 801/100 else 19)*A51 (μ T) (some x)+
    (if t.PI.e=13 then 861/50 else if t.PI.e=14 then 14 else 12)*rootMultiplicity x G-
    (if t.PI.e=13 then 2763/100 else 44)*AAz(x,T)≤(if t.PI.e=13 then (-165/16) else 3)*(AAz(x,T):ℝ)+(if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0)))+(if t.PI.e=13 then (6:ℝ) else Ams t.PI.e)*AAz(x,m.q):=by
   rw[show A51 (μ T) (some x)=AAz(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*AAz(x,T)+AAz(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤AAz(x,T):=by exact_mod_cast gd
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg1:rootMultiplicity x G≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg2:(rootMultiplicity x G:ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg1
   unfold Ams
   split_ifs<;>linarith only[hc,hg,hg2,Nat.cast_nonneg (α:=ℝ) (AAz(x,T)),Nat.cast_nonneg (α:=ℝ) (AAz(x,m.q))]
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,BXL,px] at KX
  exact KX.trans e

include NL sd in
private theorem Nz
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:AAz(x,U)=0):
  t.BMM (some x)≤((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-98/5) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 861/50 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))+(if t.PI.e=14 then (27/5:ℝ) else if t.PI.e=13 then 23/4 else Ams t.PI.e)*AAz(x,m.q):=by
  have z:token D (some x)=0:=by have:=FmE D (some x);omega
  have ml:A7O D T x=0:=by
   by_cases ongrid:∃j:I,jJ j=x
   case neg=>exact u7v D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[u0n,C6H,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,CxF,CqW,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,Axz,ml,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.IFF n rfl t.PI.low t.PI.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,formT⟩:=sd.M82
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤AAz(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.ABT):AhP W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*AAz(x,T)+rootMultiplicity x G:=by
   rw[AhP,up,dn,B87 _ t.frame.hc (t.frame.Auc.pd i),EGo (t.frame.fn i)]
   obtain ⟨XP,M,cp,cm,eq⟩:=formT i
   exact Jtb x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.ABT)
  let a':=AhP W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=BXL W₀ t.PI.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*AAz(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.ABT):(AAz(x,T):ℝ)≤k i j:=by
   apply H9Q t.P t.Q _ W₀ x _ sd.MDS
   intro l
   rw[AzB,va l]
   omega
  have ke:N*N*AAz(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.PI.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.M7a n he (some x) (AAz(x,T)) (rootMultiplicity x G)
     (t.raw NL (some x)) p px va ke
   have L7:=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at L7
   let ADK:=urT t.PI.e (AHN W₀ t.PI.J A (some x))
   have alt:2199/500*min (10*(AAz(x,T):ℝ)+3*rootMultiplicity x G+2*Ayc W₀ t.PI.G a (some x)) (14*AAz(x,T))≤ADK+115*((1/N)^2*(∑i,∑j,k i j)-AAz(x,T)):=by
    let K2:=AAz(x,T)
    let M:=AzB (AhP W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (Ayc W₀ t.PI.G a (some x))
    let L₀:=min (10*K2+3*rootMultiplicity x G+2*Ayc W₀ t.PI.G a (some x)) (14*K2)
    have Kw (i:↥t.ABT):K2+L₀≤M i:=by unfold M AzB L₀ K2<;>rw[va]<;>omega
    have dv (i:↥t.ABT):X^K2∣dn t.Q (some x) i:=by
     rw[dn,uni,uqU]
     exact (pow_rootMultiplicity_dvd (μ T) x).trans (sd.DoY i)
    have nu (i:↥t.ABT):(up W₀ t.P t.Q (some x) i).eval 0≠0:=by
     refine (t.frame.Auc.DPI (some x) i).resolve_right (not_not.mpr ?_)
     rw[dn,uni,taylor_eval,zero_add]
     exact eval_eq_zero_of_dvd_of_eval_eq_zero (sd.DoY i) tx
    have val (i:↥t.ABT):X^L₀∣Push.form (AHN W₀ t.PI.J A (some x)) 14
      (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
     have hw:=t.raw NL (some x) i
     rw[he,show A51 (μ T) (some x)=K2 from rfl] at hw
     apply (mul_dvd_mul_iff_left (pow_ne_zero (2*K2) X_ne_zero)).mp
     rw[←pow_add]
     refine dvd_trans (pow_dvd_pow _ ?_) hw
     rw[va]
     unfold L₀ K2
     omega
    have nz:(AHN W₀ t.PI.J A (some x)).coeff 14≠0:=by
     rw[Push.AHN,coeff_map]
     exact BYy (t.Eaf he) 0 (some x)
    have h:=uAQr.LJ7 _ _ _ M K2 14 L₀ (min_le_right _ _) n Kw nu dv val kl nz
    have w:(AAz(x,T):ℝ)≤(1/N)^2*(∑i,∑j,k i j):=by
     have pn:0<N:=by unfold N;exact_mod_cast n
     field_simp
     linarith only[ke]
    unfold ADK urT
    rw[if_pos he]
    change (L₀:ℝ)≤rootMultiplicity 0 ((AHN W₀ t.PI.J A (some x)).coeff 14)+
      26*((1/N)^2*(∑i,∑j,k i j)-AAz(x,T)) at h
    unfold L₀ K2 at h
    push_cast at h
    linarith only[h,w]
   have bound:=rate (AAz(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast L7) gd ADK (GBD _ _) alt
   unfold ADK at bound
   unfold BMM uk6
   simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[BXL,px] at bound
   have drop (a b:↥t.ABT→ℕ) (u:ℕ):AW3 a b u 0=AzB a b u:=by
    funext i
    simp [AW3]
   simp [he,Ams,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   have Lg:c'≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by
    apply (le_rootMultiplicity_iff cn).mpr
    have Ln:(X-C x)^c'∣μ T:=(le_rootMultiplicity_iff gn).mp
      (GZG t.ct tp x dv (by rw[BPA];exact tx))
    have Lo:(X-C x)^c'∣μ (D.gj 0):=FEg x dv 0
    rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left Ln _) (dvd_mul_of_dvd_left Lo _)
   have L6:(c':ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast Lg
   simp only[coe_mapRingHom] at hg' L6
   linarith! only [bound,hg',L6]
  refine (t.u7b _).trans ?_
  simp only[if_neg he,zero_mul,add_zero]
  have KX:=Fop t.PI.e t.PI.low t.PI.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke MO
  have e:(if t.PI.e=13 then 1/50 else 31/2)*(c:ℝ)+(if t.PI.e=13 then 801/100 else 19)*A51 (μ T) (some x)+
    (if t.PI.e=13 then 861/50 else if t.PI.e=14 then 14 else 12)*rootMultiplicity x G-
    (if t.PI.e=13 then 2763/100 else 44)*AAz(x,T)≤(if t.PI.e=13 then (-98/5) else 3)*(AAz(x,T):ℝ)+(if t.PI.e=13 then 861/50 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0)))+(if t.PI.e=13 then (23/4:ℝ) else Ams t.PI.e)*AAz(x,m.q):=by
   rw[show A51 (μ T) (some x)=AAz(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*AAz(x,T)+AAz(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤AAz(x,T):=by exact_mod_cast gd
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg1:rootMultiplicity x G≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg2:(rootMultiplicity x G:ℝ)≤AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg1
   unfold Ams
   split_ifs<;>linarith only[hc,hg,hg2,Nat.cast_nonneg (α:=ℝ) (AAz(x,T)),Nat.cast_nonneg (α:=ℝ) (AAz(x,m.q))]
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,BXL,px] at KX
  exact KX.trans e



include NL sd in
theorem ImT
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:AAz(x,U)=0):
  t.BMM (some x)≤((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))+Ams t.PI.e*AAz(x,m.q):=by
  have MO:=t.Lw NL sd m tp aux x hx tx ux
  by_cases he:t.PI.e=14
  ·norm_num[he,Ams] at MO ⊢
   linarith only[MO]
  by_cases h:t.PI.e=13
  ·norm_num[h,Ams] at MO ⊢
   linarith only[MO]
  simpa only[if_neg he,if_neg h] using MO

include NL sd in
theorem RWL
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.BMM (some x)≤(if x∈lowSet D then uiI t.PI.e else 0)+
   ((if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*AAz(x,r)+Ams t.PI.e*AAz(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.IEj NL sd rn rt aux x h
   have nn:0≤(if x∈lowSet D then uiI t.PI.e else 0):=by
    unfold uiI;split_ifs<;>norm_num
   have nn':0≤Ams t.PI.e*AAz(x,m.q):=by unfold Ams;split_ifs<;>positivity
   have LP:0≤(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
   linarith only[z,nn,nn',LP]
  have h':AAz(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=u3y ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.ImT NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈lowSet D then uiI t.PI.e else 0):=by
    unfold uiI;split_ifs<;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact z.trans (le_add_of_nonneg_left nn)
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.MyC NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  have LP:0≤(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
  linarith only[p,LP]
theorem JtP:
 (∑x∈AB9 t.W,t.BTo x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.BTo (some x):=by
 rw[AB9,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→Option L) from fun _ _ h=>Option.some.inj h).injOn,
   show t.BTo none=0 by simp[BTo,Bhb],zero_add,Finset.sum_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 split
 ·rfl
 rename_i eq
 have z:token D (some x)=1:=not_not.mp eq
 have n:Bhb D (some x)≠1:=by
  by_cases h:∃i,jJ i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[token,CxF,CqW] at z
   rw[Bhb,u2K]
   split_ifs at z ⊢<;>omega
  rw[Bhb,u7T D h];omega
 simp[BTo,n]
def Buq (x:Option L):ℝ:=if t.PI.e=14 then t.BTo x else 0
theorem M8A:
 (∑x∈AB9 t.W,t.Buq x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.Buq (some x):=by
 by_cases e:t.PI.e=14
 ·simpa only [Buq,if_pos e] using t.JtP
 simp[Buq,e]
include NL sd in
theorem SDg
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.BMM (some x)+t.Buq (some x)≤(if x∈lowSet D then uiI t.PI.e else 0)+
   ((if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*AAz(x,r)+Ams t.PI.e*AAz(x,m.q)):=by
  have MO:=t.RWL NL sd m tp rn ur rt aux x hx
  by_cases he:t.PI.e=14
  case neg=>simpa only[Buq,if_neg he,add_zero] using MO
  by_cases h:T=1∧Bhb D (some x)=1
  case neg=>simpa only[Buq,BTo,if_pos he,if_neg h,add_zero] using MO
  by_cases gp:0<Ayc W₀ t.PI.G a (some x)
  case neg=>simpa only[Buq,BTo,if_pos he,if_pos h,if_neg gp,add_zero] using MO
  rw[Buq,if_pos he,BTo,if_pos h,if_pos gp]
  have on:∃i,jJ i=x:=by
    by_contra off
    have e:=h.2
    simp [Bhb,u7T D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.FH4 sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:A7O D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[Bhb,u2K] at e
    rw[u0n,C6H]
    split_ifs at e ⊢<;>omega
  have Q6:A51 (μ T) (some x)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.IFO NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
    (.inr he) Q6 gp x rfl h.2
  have bd:=m.finite t.ct tp aux x hx dv
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at bd
  have bound:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  rw[show A51 (μ T) (some x)=AAz(x,T) from rfl,tz] at p
  have nn:0≤(if x∈lowSet D then uiI t.PI.e else 0):=by unfold uiI;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),tz,u3y ur rx]
  have ng:=Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0))))
  rw[he] at nn
  norm_num[he,Ams,uc2] at p ⊢
  simp only[coe_mapRingHom] at ng bound
  linarith only[p,nn,bound,ng,Nat.cast_nonneg (α:=ℝ) d]

/--Every root of T is Cia.  This equality allows the coefficient
of its degree to be negative in the global Dmw. -/
theorem H9T (tp:uh7 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),AAz(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,jJ j=x
   case neg=>rw[token,EGn D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have AUr:¬2≤D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,CxF,CqW,if_neg AUr];omega
  have z:=GW3 _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
/--CDE where T vanishes have already been HWz by ImT. In counting
the low-site A1e we keep only the complement of this set of ON. -/
private theorem LC (D:Mt) (T:K[X]) (S:Finset L):
    (S.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)).card+YX D T≤D.n1:=by
  let U:=Finset.univ.filter (fun j:I=>D.k j=1)
  let V:=U.filter (fun j=>T.eval (BinaryIRSProfile.domain j)=0)
  have e:V.card=YX D T:=by simp only[V,U,Finset.filter_filter,YX]
  have h:S.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)⊆(U\V).image jJ:=by
    intro x hx
    obtain ⟨_,mem,ne⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro KG
    have y:=(Finset.mem_filter.mp KG).2
    apply ne
    change eval (ι (BinaryIRSProfile.domain i)) (T.map ι)=0
    rw[eval_map_apply,y,map_zero]
  have c:=(Finset.card_le_card h).trans Finset.card_image_le
  rw[← e]
  have hz:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
  unfold n1
  have ue:U.card=(Finset.univ.filter fun j:I=>D.k j=1).card:=rfl
  rw[←ue]
  omega
include NL sd in
theorem M7Q
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.BMM (some x)+t.Buq (some x)≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)+
   ((if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(AAz(x,U):ℝ)+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*AAz(x,r)+Ams t.PI.e*AAz(x,m.q)):=by
  by_cases tx:(μ T).eval x=0
  ·have K7:(μ r).eval x≠0:=by
     intro rx
     have co:=rt.map μ
     obtain ⟨a,b,h⟩:=co
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro e;rw[e,map_one,eval_one] at tx;exact one_ne_zero tx
   have uz:=u3y ur K7
   have p:=t.ImT NL sd m tp aux x hx tx uz
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,Buq,BTo,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from K7),
    uz,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add]
   exact p
  simpa only[tx,ne_eq,not_false_eq_true,and_true] using
    t.SDg NL sd m tp rn ur rt aux x hx
include NL sd in
private theorem N2
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (e:t.PI.e=14):
  t.BMM (some x)+t.Buq (some x)≤(if x∈lowSet D∧(μ T).eval x≠0 then (64:ℝ) else 0)+
   (31*(AAz(x,U):ℝ)-(496/5)*AAz(x,T)+15*AAz(x,(EuclideanDomain.gcd T (D.gj 0)))-
    (6585/100)*AAz(x,r)+(27/5)*AAz(x,m.q)):=by
  have ln:0≤(if x∈lowSet D∧(μ T).eval x≠0 then (64:ℝ) else 0):=by split<;>norm_num
  by_cases tx:(μ T).eval x=0
  ·have K7:(μ r).eval x≠0:=by
     intro rx
     obtain ⟨a,b,h⟩:=rt.map μ
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro z;rw[z,map_one,eval_one] at tx;exact one_ne_zero tx
   have p:=t.Lw NL sd m tp aux x hx tx (u3y ur K7)
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,Buq,BTo,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from K7),
    u3y ur K7,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,e,if_pos rfl] at p ⊢
   norm_num at p
   simp only[coe_mapRingHom]
   linarith only[p]
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases rx:(μ r).eval x=0
  ·have MO:=t.IEj NL sd rn rt aux x rx
   have off:=t.FH4 sd x rx
   have hz:t.Buq (some x)=0:=by simp[Buq,BTo,Bhb,u7T D off]
   simp only[e,if_pos rfl,if_false,if_true,tz,Nat.cast_zero,mul_zero,sub_zero] at MO
   norm_num at MO
   rw[hz,add_zero,tz,Nat.cast_zero,mul_zero,sub_zero]
   simp only[coe_mapRingHom] at ln ⊢
   linarith only[MO,ln]
  have rz:AAz(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:AAz(x,U)=0:=u3y ur rx
  have tt:A51 (μ T) (some x)=0:=tz
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,sub_zero,zero_add]
  have ng:=Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0))))
  by_cases li:x∈lowSet D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp li
   have jl:D.k j=1:=(Finset.mem_filter.mp hj).2
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
    rw[eval_map_apply] at tx
    exact ((_root_.map_ne_zero_iff ι ι.injective).mp tx)
   obtain ⟨d,div,MO⟩:=t.Jtx NL j jl cl 0 (.inl rfl)
   have fin:=m.finite t.ct tp aux (jJ j) hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤AAz(jJ j,m.q):=by exact_mod_cast (by omega:3*d≤AAz(jJ j,m.q))
   have hz:t.Buq (some (jJ j))=0:=by simp[Buq,BTo,Bhb,u2K,jl]
   have fn:jJ j∈lowSet D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   rw[hz,add_zero,if_pos ⟨fn,tx⟩]
   norm_num[e,uiI] at MO
   have KX:=t.u7b (some (jJ j))
   linarith only[MO,KX,qd,ng]
  have zero:∀y,some x=some y→A7O D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases on:∃j:I,jJ j=x
   case neg=>exact u7v D T on
   obtain ⟨j,rfl⟩:=on
   rw[u0n,C6H,if_neg]
   rintro (k|⟨ll,_⟩)
   ·apply hx
    rw[token,CxF,CqW,if_pos k]
   exact li (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ll⟩,rfl⟩)
  by_cases h:T=1∧Bhb D (some x)=1∧0<Ayc W₀ t.PI.G a (some x)
  ·obtain ⟨T1,one,gp⟩:=h
   obtain ⟨d,div,MO⟩:=t.IFO NL (some x) hx zero (.inr e) tt gp x rfl one
   have fin:=m.finite t.ct tp aux x hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
   rw[if_neg (fun hx=>li hx.1),zero_add]
   rw[Buq,if_pos e,BTo,if_pos ⟨T1,one⟩,if_pos gp]
   simp only[uc2,e,if_true]
   have t0:A51 (T.map ι) (some x)=0:=tt
   norm_num[e,t0,Fintype.card_coe] at MO ⊢
   simp only[coe_mapRingHom] at qd ng ⊢
   linarith only[MO,qd,ng]
  have hz:t.Buq (some x)=0:=by
   unfold Buq BTo
   rw[if_pos e]
   by_cases hj:T=1∧Bhb D (some x)=1
   ·rw[if_pos hj,if_neg (fun gp=>h ⟨hj.1,hj.2,gp⟩)]
   rw[if_neg hj]
  obtain ⟨d,div,MO⟩:=t.HDO NL (some x) hx zero
  have fin:=m.finite t.ct tp aux x hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  rw[hz,add_zero,if_neg (fun hx=>li hx.1),zero_add]
  have t0:A51 (T.map ι) (some x)=0:=tt
  norm_num[e,t0] at MO
  linarith only[MO,qd,ng,Nat.cast_nonneg (α:=ℝ) d]

include NL sd in
theorem SDf
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃BBy:ℕ,(∑x∈S,t.BMM (some x))+(∑x∈S,t.Buq (some x))≤uiI t.PI.e*D.n1-(if t.PI.e=14 then (117/2)*(YX D T:ℝ) else 0)+
   (if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*U.natDegree+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*r.natDegree+Ams t.PI.e*(BBy:ℝ)∧
   FGf D T r U+BBy+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro Ay0
  have no:∀x∈Ay0,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈Ay0,AAz(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=Ay0) (fun x hx=>t.M7Q NL sd m tp rn ur rt aux x (no x hx))
   have b:(∑x∈Ay0,if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)≤uiI t.PI.e*D.n1-(if t.PI.e=14 then (117/2)*(YX D T:ℝ) else 0):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=LC D T Ay0
    have ee:(((Ay0.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)).card:ℝ)+(YX D T:ℝ))≤D.n1:=by exact_mod_cast e
    by_cases he:t.PI.e=14
    ·rw[he,if_pos rfl,show uiI 14=64 by norm_num[uiI]]
     linarith only[ee,Nat.cast_nonneg (α:=ℝ) (YX D T)]
    simp only[if_neg he,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ee)
      (by unfold uiI;split_ifs<;>norm_num)
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈Ay0,AAz(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Br6.GTo Ay0 p
   have r':((∑x∈Ay0,AAz(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.AK1 sd
   have tm:((∑x∈Ay0,AAz(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.H9T tp
   split_ifs at a b ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.ASZ Ay0 no) _).trans m.deg.le
theorem SQC (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (MO:x≤uiI k*n-(if k=14 then (117/2)*(j:ℝ) else 0)+(if k=13 then 88/5 else if k=14 then 31 else 55/2)*u+((if k=14 then ((-496/5):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 6585/100 else 40)*b+Ams k*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (K3:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+Ams k*(l:ℝ)≤(if k=13 then 88/5 else if k=14 then 31 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*Ams k*i+((if k=14 then ((-496/5):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 6585/100 else 40)*b+
  Ams k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(if k=14 then (117/2)*(j:ℝ) else 0):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have Kj:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have K9:2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast Kj
  unfold Ams at MO ⊢
  split_ifs at MO K3 ⊢<;>(try omega)<;>linarith only[MO,K3,r',K9]
include NL sd in
theorem Sd9
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  ((∑x∈(AB9 t.W).filter (fun x=>¬token D x=1),t.BMM x)+(∑x∈AB9 t.W,t.Buq x))+
   Ams t.PI.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 15)*Ams t.PI.e*ix+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*r.natDegree+
   Ams t.PI.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+uiI t.PI.e*D.n1-(if t.PI.e=14 then (117/2)*(YX D T:ℝ) else 0):=by
  obtain ⟨m⟩:=GWI f fc tp oI t.ct nodes rn un ur rt cp d
  obtain ⟨q,MO,fin⟩:=t.SDf NL sd m tp rn ur rt aux
  obtain ⟨v,dv,K3⟩:=t.HDO NL none (by rw[token];omega) (by simp)
  rw[show A51 (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at K3
  have u:=IEm f H M t.ct dv
  rw[t.M8U,t.M8A,add_assoc (t.BMM none)]
  exact SQC U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (YX D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ t.PI.e MO fin K3 u
include NL sd in
theorem SAO
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈AB9 t.W,t.BMM x)+(∑x∈AB9 t.W,t.Buq x)
   ≤(if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 15)*Ams t.PI.e*ix+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*r.natDegree+
   Ams t.PI.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+
   BF7 t.PI.e*(AYU D).card+(if t.PI.e=14 then 28 else 37)*D.n3+uiI t.PI.e*D.n1-(if t.PI.e=14 then (117/2)*(YX D T:ℝ) else 0):=by
  have a:=t.Sd9 NL sd f fc tp oI nodes rn un ur rt cp d H M aux
  have b:=t.SPv NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=AB9 t.W)
    (fun x=>token D x=1) (t.BMM)
  linarith only[a,b,c]
include NL sd in
private theorem N6
  (e:t.PI.e=14)
  (f:Yx s) (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let Ay0:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃BBy:ℕ,(∑x∈Ay0,t.BMM (some x))+(∑x∈Ay0,t.Buq (some x))≤
   (64:ℝ)*D.n1-(117/2)*(YX D T:ℝ)+31*U.natDegree-(496/5)*T.natDegree+
   15*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(6585/100)*r.natDegree+
   (27/5)*(BBy:ℝ)+0∧
  FGf D T r U+BBy+(∑j∈ugY D,rootMultiplicity (BinaryIRSProfile.domain j) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro Ay0
  have no:∀x∈Ay0,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈Ay0,AAz(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=Ay0) (fun x hx=>t.N2 NL sd m tp rn ur rt aux x (no x hx) e)
   have b:(∑x∈Ay0,if x∈lowSet D∧(μ T).eval x≠0 then (64:ℝ) else 0)≤
    (64:ℝ)*D.n1-(117/2)*(YX D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have d:(((Ay0.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)).card:ℝ)+(YX D T:ℝ))≤D.n1:=by
     exact_mod_cast LC D T Ay0
    linarith only[d,Nat.cast_nonneg (α:=ℝ) (YX D T)]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈Ay0,AAz(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Br6.GTo Ay0 p
   have r':((∑x∈Ay0,AAz(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.AK1 sd
   have tm:((∑x∈Ay0,AAz(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.H9T tp
   linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.ASZ Ay0 no) _).trans m.deg.le

private theorem N9 (u b t i a h j f n e c g v q l:ℕ) (x y AB3:ℝ)
  (MO:x≤(64:ℝ)*n-(117/2)*(j:ℝ)+31*u-(496/5)*t+15*g-(6585/100)*b+(27/5)*q+AB3)
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (K3:y≤(68:ℝ)/5*v)
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+(27/5:ℝ)*l≤31*(u:ℝ)+68*i-(496/5)*t+15*g-(6585/100)*b+
   (27/5)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+
   (64)*n-(117/2)*(j:ℝ)+AB3:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have Kj:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have K9:2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast Kj
  linarith only[MO,K3,r',K9]

include NL sd in
private theorem N5 (e:t.PI.e=14)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈AB9 t.W,t.BMM x)+(∑x∈AB9 t.W,t.Buq x)≤
   31*(U.natDegree:ℝ)+68*ix-(496/5)*T.natDegree+15*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(6585/100)*r.natDegree+
   (27/5)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+
   28*D.n3+(64)*D.n1-(117/2)*(YX D T:ℝ):=by
  obtain ⟨m⟩:=GWI f fc tp oI t.ct nodes rn un ur rt cp d
  obtain ⟨q,MO,fin⟩:=t.N6 NL sd e f m tp rn ur rt aux
  obtain ⟨v,dv,K3⟩:=t.HDO NL none (by rw[token];omega) (by simp)
  rw[show A51 (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at K3
  have sk:t.BMM none≤(68:ℝ)/5*v:=by simpa [e] using K3
  let Ay0:=t.W.filter (fun x=>¬token D (some x)=1)
  have no:∀x∈Ay0,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  have u:=IEm f H M t.ct dv
  have KX:=N9 U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (YX D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ _ MO fin sk u
  have high:=Finset.sum_le_sum (s:=ugY D) fun j hj=>t.Nn NL clear f j (Finset.mem_filter.mp hj).2 e
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,HTd,←Nat.cast_sum] at high
  have total:=Finset.sum_filter_add_sum_filter_not (s:=AB9 t.W) (fun x=>token D x=1) t.BMM
  rw[t.M8H,t.M8U] at total
  rw[t.M8A]
  linarith only[KX,high,total]


end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open ubi ucD uco.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace Bx0
theorem Rjg {v:ℕ} (pos:0<Fintype.card I)
  (lo:13≤e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v)∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  6*(ueJ e/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(ueJ e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:Bjt g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have Kw (i:I):3*a i+2*v+0*0≤M i:=by simp[M,AzB]
  have data:AqX g B 4 e P Q a (BQo a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs Kw
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧BkL g B 4 e P Q a (BQo a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+BQo a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold BQo;omega]
   exact raw j
  have sh:ByJ P Q (fun _=>0) 3:=
   ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
  have q:=data.S19 (fun _=>by simp) sh re.AUK (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (ueJ e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=LdW (n:=n) (AFp:=0) (z:=ueJ e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  have wp:0≤(if e=13∧(if e=13 then (24:ℝ) else 28)=19 then 8 else if e=14∧(if e=13 then (24:ℝ) else 28)=68/5∧True then 8 else 0)*(v:ℝ):=by split_ifs<;>positivity
  linarith only[w,wp]
end Bx0
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem O88 (pos:0<Fintype.card I) (lo:13≤e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
   form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((AHN w H h x).coeff 4).eval 0=0) (top:((AHN w J B x).coeff e).eval 0=0)
  (prim:(AHN w H h x).map (evalRingHom 0)≠0)
  (p:Option L→I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(ueJ e/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
   CW7 w H J e h B x-3*(ueJ e/n)^2*(∑i,∑j,BXL w G H g h P Q p x i j)≤ -1:=by
  have n:=CWb f.Dnw.gn w H x
  have bd:(AHN w J B x).natDegree≤e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  unfold BXL
  rw[pe]
  exact Bx0.Rjg pos lo hi hd bd rn prim (f.EXl x)
    (fun i=>BYy (f.Auc.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial ubi
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem S2s {h f B g:Nd L} (j:A6Z h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.D1B
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*BbA h+f*ABp h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with Cfp|eq
   ·rw[coeff_eq_zero_of_natDegree_lt Cfp];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.ucH
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
open ugW
theorem IB8 {A a:Nd K} {V:Finset RatK}
  (t:AmD D T ix b dL (a.map μ) (A.map μ)) (f:Yx s)
  (Abh:BmL d D.f1 D.f0 A a 1300 V) (he:t.PI.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.PI.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.PI.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=S2s Abh.oI D.uhq fd bd ad (LXQ f)
  rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem M7d (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,jJ i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(AHN W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.uk6 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,EGn D off]
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,Axz,u7v D T off,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  have qu (i:↥t.ABT):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,WU⟩:=t.clean i
   have rn:R.eval x≠0:=by
    refine (EqD WU x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((AHN W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.AHN,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((AHN W₀ t.PI.J A (some x)).coeff t.PI.e).eval 0=0:=by
    rw[Push.AHN,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have KX:=t.frame.O88 n t.PI.low t.PI.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show A51 (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[BXL,px] at KX
  exact KX
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSite60

section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Bx0
--surcharge70 applies only to the unmarked-site Dmw.
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
private theorem O0 [Fintype I] [Infinite L] {c:ℕ} {f:L[X][X]} {a:I→ℕ}
  (pos:0<Fintype.card I) (w:Cjw (C (X^c)*h) B 13 P Q a)
  (pr:h.map (evalRingHom 0)≠0) (cp:0<c)
  (raw:∀i,X^(3*a i)∣form B 13 (P i) (Q i)) (qu:∀i,(Q i).eval 0≠0)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  6*(ueJ 13/n)*(∑i,(a i:ℝ))-rootMultiplicity 0 (resultant (C (X^c)*h) B 4 13)-
   3*(ueJ 13/n)^2*(∑i,∑j,kernel P Q (AzB a (fun _=>0) 0) i j)≤(65/4)*(c:ℝ):=by
  intro n
  let M:=AzB a (fun _=>0) 0
  obtain ⟨red,eq,rc⟩:=w.reduce (H:=h) (d:=c) rfl
  have pm (i:I):0<M i:=by unfold M AzB;have:=eq i;omega
  have inp:AqX h B 4 13 P Q (BIo a c) (fun i=>BIo a c i+3*c) M:=by
   refine ⟨red.hd.le,red.hn,red.bd,red.rn,Or.inl pr,red.qn,red.pq,red.fn,red.eq,?_,?_⟩
   ·intro i
    unfold M AzB
    have:=eq i
    omega
   intro i
   refine ⟨B,red.bd,by simp,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*BIo a c j+(BIo a c j+3*c)=3*a j by have:=eq j;omega]
   exact raw j
  let y:I→L:=fun i=>(P i).eval 0/(Q i).eval 0
  let s:=Finset.univ.image y
  obtain ⟨x,hx⟩:=Infinite.exists_notMem_finset s
  have yi (i:I):y i∈s:=Finset.mem_image_of_mem y (Finset.mem_univ _)
  have cl:DnF P Q (fun _=>0) s.card:=by
   refine ⟨y,insert x s,x,by simp,Finset.card_insert_le _ _,fun i=>Finset.mem_insert_of_mem (yi i),?_,?_⟩
   ·intro i
    rw[if_neg (show y i ≠ x from fun he=>hx (he ▸ yi i))]
   intro i j
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero]
   unfold y
   rw[div_eq_div_iff (qu i) (qu j),mul_comm ((P j).eval 0)]
  have tr:ABt h 4 P Q (fun _=>0) 0:=.inl fun _=>rfl
  obtain ⟨R,T,H,U,_,_,_,_,_,vol,_,_,RA⟩:=inp.IEu (D:=c) (extra:=0) pm
   (fun _=>Nat.zero_le _) tr (fun i=>by simp) fd fp (fun i=>by rw[←eq];exact KX i) cl 0 (by norm_num)
  have nn:n≠0:=by unfold n;exact_mod_cast pos.ne'
  have ss:(∑i,(a i:ℝ))=(∑i,(BIo a c i:ℝ))+n*c:=by
   have ee:(∑i,(a i:ℝ))=∑i,((BIo a c i:ℝ)+(c:ℝ)):=by
    apply Finset.sum_congr rfl
    intro i _
    exact_mod_cast eq i
   rw[ee]
   simp[Finset.sum_add_distrib,n]
  have zf:=RA (ueJ 13/n) c
  rw[show ueJ 13/n*(Fintype.card I:ℝ)=ueJ 13 from div_mul_cancel₀ _ nn] at zf
  rw[rc,ss,mul_add,show 6*(ueJ 13/n)*(n*c)=6*ueJ 13*c by field_simp]
  unfold M at zf
  norm_num [ueJ] at zf ⊢
  linarith only[zf,mul_le_mul_of_nonneg_left vol (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) c]



theorem HXr [Fintype I] [Infinite L] (pos:0<Fintype.card I)
  (he:e=13) (tt:t=0) (z:ℝ) (ze:z=ueJ e) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0<v→B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v)∣
   X^(2*t)*form B e (P i) (Q i))
  (rate:ℝ) (EqZ:431/25≤rate∨(65/4≤rate∧
   ((C (X^c)*h).map (evalRingHom 0)=0→(∀i,(Q i).eval 0≠0)∧
   ∃f:L[X][X],f.natDegree≤5∧f.map (evalRingHom 0)≠0∧
   ∀i,X^(rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i)))∣form f 5 (P i) (Q i)))):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=AzB a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
 ≤rate*(c:ℝ):=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=CQ8 bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Bjt h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,EIy G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[EIy]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.Ci2 m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have Nt:6*(z/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*(z/n)*(∑i,(a i:ℝ))-6*z*c+2*z*V:=by rw[te];field_simp;ring
  rw[Nt] at q
  subst e t z
  norm_num [ueJ,uhc] at q cost sum ⊢
  have up:65/4≤rate:=by rcases EqZ with h|h;linarith only[h];exact h.1
  rcases sp with sp|sp
  ·have av:(v:ℝ)=0:=by exact_mod_cast sp
   rcases EqZ with bound|⟨bound,cover⟩
   ·linarith only[av,q,cost,sum,Nat.cast_nonneg (α:=ℝ) V,
     mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) c)]
   by_cases small:c=0
   ·have ce:(c:ℝ)=0:=by simp[small]
    rw[ce,mul_zero]
    linarith only[av,q,cost,sum,Nat.cast_nonneg (α:=ℝ) V,ce]
   obtain ⟨qu,f,fd,fp,KX⟩:=cover (by simp[small])
   have wall:Cjw (C (X^c)*h) B 13 P Q a:=⟨hd,bd,rn,qn,pq,fn,fun i=>rfl⟩
   have act (i:I):X^(3*a i)∣form B 13 (P i) (Q i):=by simpa only[sp,mul_zero,add_zero,pow_zero,one_mul] using raw i
   have O7:=O0 pos wall hn (Nat.pos_of_ne_zero small) act qu fd fp KX
   subst v
   unfold M n
   norm_num [ueJ,uhc] at O7 ⊢
   exact O7.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) c)) le_rfl) le_rfl)
  have ar:(r:ℝ)=0:=by exact_mod_cast sp
  linarith only[ar,q,cost,sum,mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,Nat.cast_nonneg (α:=ℝ) k]
end
end Bx0
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem HXr [Fintype I] [Infinite L] {z:ℝ}
  (pos:0<Fintype.card I) (ze:z=ueJ e)
  (he:e=13) (x:Option L) (T:L[X]) (tt:A51 T x=0)
  (raw:∀i,X^(3*AhP w H 4 h P Q x i+2*Ayc w G g x)∣
   X^(2*A51 T x)*form (AHN w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→I→ℕ) (pe:p x=fun _=>0)
  (rate:ℝ) (EqZ:431/25≤rate∨(65/4≤rate∧
   ((AHN w H h x).map (evalRingHom 0)=0→(∀i,(dn Q x i).eval 0≠0)∧
   ∃F:L[X][X],F.natDegree≤5∧F.map (evalRingHom 0)≠0∧
   ∀i,X^(AhP w H 4 h P Q x i)∣form F 5 (up w P Q x i) (dn Q x i)))):
  ∃c:ℕ,(C (X^c):L[X][X])∣AHN w H h x∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(AhP w H 4 h P Q x i:ℝ))+uhc e*Ayc w G g x-
   CW7 w H J e h B x-3*(z/n)^2*(∑i,∑j,BXL w G H g h P Q p x i j)
    ≤rate*(c:ℝ):=by
  have n:=CWb f.Dnw.gn w H x
  obtain ⟨c,u,v,pr⟩:=CQ8 n.1
  have bd:(AHN w J B x).natDegree≤e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.Auc.bd
    exact natDegree_map_le.trans f.Auc.bd
   exact (CWb bn w J x).2.trans_le f.Auc.bd
  have hd:=n.2.trans f.hd
  have rn:=f.EqJ x
  have fn (i:I):form (AHN w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,B87 4 f.hc (f.Auc.pd i)]
   exact BYy (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold AhP at raw EqZ
  rw[v] at fn raw EqZ
  unfold BXL AhP CW7
  rw[pe,v]
  exact Bx0.HXr (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=AHN w J B x) (v:=Ayc w G g x) (t:=A51 T x) pos he tt z ze hd bd rn pr (f.EXl x)
   (fun i=>BYy (f.Auc.qn i) _ _) (f.Auc.DPI x) fn raw rate EqZ
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section
set_option maxHeartbeats 220000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "φ" => algebraMap L[X] (FractionRing L[X])
local notation "V("y")" => eval₂RingHom φ y
variable {d:AEP (FractionRing L[X])} (N:Native (F:=L) d)
variable {I:Type} {w G H J e:ℕ} {g h B f:L[X][X]} {P Q:I→ L[X]}
namespace Frame
include N in
theorem IjB {P Q:L[X]} {f h:Nd L} {y:FractionRing L[X]}
  (k:ℕ) (kn:X^k∣form h 4 P Q) (fd:f.natDegree≤5) (hd:h.natDegree≤4) (qu:Q.eval 0≠0) (qn:Q≠0)
  (ye:φ Q*y=φ P) (sl:V(y) f=V(y) h*d.d1 y):
  X^k∣form f 5 P Q:=by
  have yf:high 0 y:=Bx9 (y:=y) (i:=0) qu (by rw[ye];exact high.basic P)
  refine DnX (B:=f) (k:=k) (e:=5) qn ye fd ?_
  rw[sl]
  have RA:=DPk (h:=h) (k:=k) qu qn ye hd kn
  have tot:high (k+0) (V(y) h*d.d1 y):=RA.mul (usU N yf).1
  rwa [Nat.add_zero] at tot
include N in
theorem O05 (v:Frame w G H J e g h B P Q) (z:L)
  (eq:∀i,let y:=φ (P i)/φ (Q i)
     V(y) f=V(y) h*d.d1 y∧
     V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y)
  (fd:f.natDegree≤5) (qu:∀i,(dn Q (some z) i).eval 0≠0)
  (i:I):X^(AhP w H 4 h P Q (some z) i)∣form (f.map (AHX z)) 5 (up w P Q (some z) i) (dn Q (some z) i):=by
  obtain ⟨_,y,ye,sl,_⟩:=v.E10 z (f:=f) N eq
  have qn:dn Q (some z) i≠0:=BYy (v.Auc.qn i) (Q i).natDegree (some z)
  have hd:(AHN w H h (some z)).natDegree≤4:=by rw[AHN];exact natDegree_map_le.trans v.hd.le
  exact IjB N (f:=f.map (AHX z)) (h:=AHN w H h (some z)) (AhP w H 4 h P Q (some z) i)
   (by unfold AhP;simpa using pow_rootMultiplicity_dvd (form (AHN w H h (some z)) 4 (up w P Q (some z) i) (dn Q (some z) i)) (0:L))
   (natDegree_map_le.trans fd) hd (qu i) qn (ye i) (sl i)
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end

section UnitFlexFarSum60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
def u8V (D:Mt) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,jJ i=x)∨(∃i,jJ i=x∧D.k i=1))∧(μ r).eval x≠0∧(μ T).eval x≠0
theorem M8a (un:U≠0) (tn:T≠0) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (Px (D.gj 2)).natDegree≤(u8V D r T).card+
    ((AYU D).card+D.n0)+U.natDegree+T.natDegree:=by
  let O:=(μ (D.gj 2)).roots.toFinset
  let L₀:=Finset.univ.filter fun i:I=>D.k i=0
  let G:=((AYU D) ∪ L₀).image jJ
  have upper:G.card≤(AYU D).card+D.n0:=by
   unfold G n0
   exact Finset.card_image_le.trans (Finset.card_union_le (AYU D) L₀)
  have mass:(Px (D.gj 2)).natDegree≤O.card:=by
   rw[unq ι (D.gj 2) D.ucc O (Finset.Subset.refl _)]
   exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2≤1 by omega)).trans (by simp)
  have sub:O⊆u8V D r T∪G∪(μ U).roots.toFinset∪(μ T).roots.toFinset:=by
   intro x hx
   by_cases tx:(μ T).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
   apply Finset.mem_union_left
   by_cases rx:(μ r).eval x=0
   ·obtain ⟨V,eq,cp⟩:=aux
    have vg:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have nv:(μ V).eval x≠0:=by
     intro hv
     obtain ⟨m,n,e⟩:=cp.map μ
     have g:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,hv,mul_zero,add_zero,eval_one] at g
     exact zero_ne_one g
    rw[eq,map_mul,eval_mul] at vg
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr un)).mpr ((mul_eq_zero.mp vg).resolve_right nv)))
   apply Finset.mem_union_left
   by_cases st:∃i,jJ i=x
   case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
   obtain ⟨i,rfl⟩:=st
   by_cases low:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
   apply Finset.mem_union_right
   refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
   have q:((D.gj 2).map ι).eval (jJ i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   rw[jJ,eval_map_apply] at q
   have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
   simp only[L₀,AYU,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
   omega
  have roots (p:K[X]):(μ p).roots.toFinset.card≤p.natDegree:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
  refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots U))
theorem M8b (r:K[X]):
  u8V D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
  intro x hx
  obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨t.SN0 m,?_⟩
  rcases off with off|⟨i,rfl,lo⟩
  ·rw[token,EGn D off];omega
  rw[token,CxF,CqW,if_neg (by omega:¬2≤D.k i)]
  omega
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:CiQ D T r U ℓ t.P t.Q)
include NL in
theorem Idt (he:t.PI.e=13) (x:Option L) (hx:¬token D x=1) (tt:A51 (μ T) x=0)
  (zero:∀y,x=some y→A7O D T y=0):
  ∃c:ℕ,(C (X^c):Nd L)∣AHN W₀ H₀ h₀ x∧t.uk6 x≤(431/25)*(c:ℝ):=by
  have tx:token D x=0:=by have:=FmE D x;omega
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,Axz,zero y rfl,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.HXr n rfl he x (μ T) tt (t.raw NL x) p px (431/25) (.inl le_rfl)
  refine ⟨c,div,?_⟩
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[BXL,px] at MO
  exact MO
include NL in
private theorem PL (z:L) (nt:(μ T).eval z≠0) (vx:(μ (D.gj 2)).eval z=0):
 ((AHN W₀ H₀ h₀ (some z)).map (evalRingHom 0)=0→(∀i,(dn t.Q (some z) i).eval 0≠0)∧
   ∃F:L[X][X],F.natDegree≤5∧F.map (evalRingHom 0)≠0∧
   ∀i,X^(AhP W₀ H₀ 4 h₀ t.P t.Q (some z) i)∣form F 5 (up W₀ t.P t.Q (some z) i) (dn t.Q (some z) i)):=by
   intro hp
   rw[Push.AHN] at hp
   have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
   have qu (i:↥t.ABT):(dn t.Q (some z) i).eval 0≠0:=by
    obtain ⟨R,dv,_,_,WU⟩:=t.clean i
    have rn:R.eval z≠0:=by
     refine (EqD WU z).resolve_right ?_
     rw[hh,eval_mul,vx,zero_mul];simp
    rw[dn,uni,taylor_eval,zero_add]
    intro e
    have u:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
    rw[eval_mul] at u
    exact mul_ne_zero rn nt u
   let F:Nd L:=(D.f0.map μ).map (AHX z)
   have deg:F.natDegree≤5:=natDegree_map_le.trans t.ct.fc
   have fp:F.map (evalRingHom 0)≠0:=by
    have flat (p:Nd L):residue (VZ z 0 p)=(p.map (AHX z)).map (evalRingHom 0):=by
     rw[VZ,Dzs,C_0,C_0,zero_add,comp_X]
    have pr:=t.ct.prim z
    rw[flat,flat] at pr
    rw[hp] at pr
    exact pr.resolve_right (not_not.mpr rfl)
   exact ⟨qu,F,deg,fp,t.frame.O05 NL z (f:=D.f0.map μ) t.eq t.ct.fc qu⟩
include NL in
private theorem Mr (he:t.PI.e=13) (z:L) (hx:¬token D (some z)=1) (tt:A51 (μ T) (some z)=0)
  (zero:A7O D T z=0)
  (nt:(μ T).eval z≠0) (vx:(μ (D.gj 2)).eval z=0):

 
  ∃c:ℕ,(C (X^c):Nd L)∣AHN W₀ H₀ h₀ (some z)∧t.uk6 (some z)≤(65/4)*(c:ℝ):=by

  have tx:token D (some z)=0:=by have:=FmE D (some z);omega
  let p:=Axz t.P t.Q (target D) (A7O D T)
  have px:p (some z)=fun _=>0:=by
   funext i
   simp only[p,Axz,zero,ite_self]
  have n:0<Fintype.card (↥t.ABT):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,MO⟩:=t.frame.HXr n rfl he (some z) (μ T) tt (t.raw NL (some z)) p px (65/4) (.inr ⟨le_rfl,t.PL NL z nt vx⟩)
  refine ⟨c,div,?_⟩
  unfold uk6
  simp only[←show p=Axz t.P t.Q (target D) (A7O D T) from rfl,B9F,AW3,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[BXL,px] at MO
  exact MO
include NL in
theorem Rfi
  (he:t.PI.e=13) (ur:U∣r^98000) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:A7O D T x=0):
  t.uk6 (some x)+(AAz(x,m.q):ℝ)/3≤
   Ams t.PI.e*AAz(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.Idt NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  have b:=m.finite t.ct tp aux x hx dv
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  norm_num[he,Ams] at bd p ⊢
  linarith only[bd,p,Nat.cast_nonneg (α:=ℝ) d]

include NL in
theorem OSD
  (he:t.PI.e=13) (ur:U∣r^98000) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:A7O D T x=0) (gp:0<Ayc W₀ t.PI.G a (some x)) (one:DE4 D x=1):
  t.uk6 (some x)+(144/5)/(Fintype.card (↥t.ABT):ℝ)*(∑i,(Axz t.P t.Q (target D) (DE4 D) (some x) i:ℝ))+(AAz(x,m.q):ℝ)/3≤
   Ams t.PI.e*AAz(x,m.q):=by
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.IFO NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  rw[t.FKo he,show A51 (μ T) (some x)=AAz(x,T) from rfl,tz] at p
  norm_num[he,Ams] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem MT
  (he:t.PI.e=13) (ur:U∣r^98000) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:A7O D T x=0) (vx:(μ (D.gj 2)).eval x=0):
  t.uk6 (some x)+(AAz(x,m.q):ℝ)/3≤
   (23/4:ℝ)*AAz(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.Mr NL he x hx (rootMultiplicity_eq_zero tx) zero tx vx
  have b:=m.finite t.ct tp aux x hx dv
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  norm_num[he,Ams] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem MM
  (he:t.PI.e=13) (ur:U∣r^98000) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:A7O D T x=0) (gp:0<Ayc W₀ t.PI.G a (some x)) (one:DE4 D x=1):
  t.uk6 (some x)+(144/5)/(Fintype.card (↥t.ABT):ℝ)*(∑i,(Axz t.P t.Q (target D) (DE4 D) (some x) i:ℝ))≤
   (23/4:ℝ)*AAz(x,m.q):=by
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.IFO NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3*d≤AAz(x,m.q))
  rw[t.FKo he,show A51 (μ T) (some x)=AAz(x,T) from rfl,tz] at p
  norm_num[he,Ams] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem Lq
  (he:t.PI.e=13) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (j:I) (kj:D.k j=1) (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (rx:(μ r).eval (jJ j)≠0) (hx:¬token D (some (jJ j))=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval (jJ j)=0∧μ (D.gj 2)∣A.coeff 13)
  (ur:U∣r^98000):
  t.uk6 (some (jJ j))+c≤uiI t.PI.e+(23/4:ℝ)*AAz(jJ j,m.q):=by
  obtain ⟨k,dv,MO⟩:=t.Jtx NL j kj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,he,h.2.2⟩)
  have fin:=m.finite t.ct tp aux (jJ j) hx dv
  have tx:(μ T).eval (jJ j)≠0:=by
   rw[jJ,coe_mapRingHom,eval_map_apply]
   exact fun h=>cl ((_root_.map_eq_zero_iff ι ι.injective).mp h)
  simp only[u3y ur rx,rootMultiplicity_eq_zero tx,mul_zero,zero_add] at fin
  have L8:3*(k:ℝ)≤AAz(jJ j,m.q):=by exact_mod_cast fin
  norm_num[he] at MO
  simp only[he,coe_mapRingHom] at L8 ⊢
  linarith only[MO,L8]

include NL sd in
private theorem MP
  (he:t.PI.e=13) {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)+
    ((431/25)*(AAz(x,U):ℝ)+((-98/5:ℝ)*AAz(x,T)+(861/50)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-
     (2763/100)*AAz(x,r)+(23/4)*AAz(x,m.q)):=by
  have L9:=Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0))))
  have M9:=Nat.cast_nonneg (α:=ℝ) (AAz(x,m.q))
  have M8:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0):=by
   unfold uiI
   split_ifs<;>norm_num
  by_cases rx:(μ r).eval x=0
  ·have MO:=t.O5G NL sd rn rt aux x rx
   have tz:AAz(x,T)=0:=by
     apply rootMultiplicity_eq_zero
     intro tx
     have g:=IsCoprime.map rt μ
     obtain ⟨i,j,h⟩:=g
     have f:=congrArg (eval x) h
     simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
     rw [show (μ T).eval x=0 from tx,mul_zero] at f
     exact zero_ne_one f
   rw[t.FKo he] at MO
   norm_num [he,tz] at MO
   rw[tz] 
   simp only[coe_mapRingHom] at L9 M9 M8 ⊢
   linarith only[MO,L9,M9,M8]
  have rz:AAz(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:=u3y ur rx
  by_cases tx:(μ T).eval x=0
  ·have MO:=t.Nz NL sd m tp aux x hx tx uz
   rw[t.FKo he] at MO
   simp only[he,show ¬(13:ℕ)=14 by decide,if_pos,if_neg,rz,uz,tx,ne_eq,not_true_eq_false,and_false,
    if_false,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at MO ⊢
   simpa only[coe_mapRingHom] using MO
  have tz:AAz(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases lx:x∈lowSet D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp lx
   have kj:D.k j=1:=(Finset.mem_filter.mp hj).2
   have jj:jJ j∈lowSet D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    rw[jJ,coe_mapRingHom,eval_map_apply] at tx
    exact fun h=>tx (by rw[h,map_zero])
   have MO:=t.Lq NL he m tp aux j kj cl rx hx 0 (.inl rfl) ur
   rw[if_pos ⟨jj,tx⟩]
   simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
   linarith only[MO,L9]
  have zero:∀y,some x=some y→A7O D T y=0:=by
   rintro y ⟨rfl⟩
   by_cases h:∃j,jJ j=x
   case neg=>exact u7v D T h
   obtain ⟨j,rfl⟩:=h
   rw[u0n,C6H,if_neg]
   rintro (hj|⟨hj,_⟩)
   ·apply hx
    rw[token,CxF,CqW,if_pos hj]
   ·apply lx
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  obtain ⟨c,dv,MO⟩:=t.Idt NL he (some x) hx tz zero
  have fin:=m.finite t.ct tp aux x hx dv
  simp only[tz,uz,mul_zero,zero_add] at fin
  have L8:3*(c:ℝ)≤AAz(x,m.q):=by exact_mod_cast fin
  rw[if_neg (fun h=>lx h.1)]
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
  linarith only[MO,L8,L9,Nat.cast_nonneg (α:=ℝ) c]

include NL sd in
private theorem Mc
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.BTo (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)+
   ((if t.PI.e=13 then 431/25 else 55/2)*(AAz(x,U):ℝ)+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-98/5) else 3)*AAz(x,T)+(861/50)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.PI.e=13 then 2763/100 else if t.PI.e=14 then 121851/2000 else 40)*AAz(x,r)+(23/4:ℝ)*AAz(x,m.q)):=by
  have MO:=t.MP NL sd he m tp rn ur rt aux x hx
  simp only [if_pos he,if_neg (show t.PI.e≠14 by omega),zero_mul,add_zero] at MO ⊢
  split
  case isFalse=>
   rw[add_zero,BTo]
   split
   case isFalse=>simpa using MO
   rename_i h
   have on:∃i,jJ i=x:=by
    by_contra off
    have e:=h.2
    simp [Bhb,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.FH4 sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:A7O D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[Bhb,u2K] at e
    rw[u0n,C6H]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<Ayc W₀ t.PI.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using MO
   have p:=t.MM NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0):=by unfold uiI;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,if_neg (show t.PI.e≠14 by omega),show uc2 t.PI.e=144/5 by simp[uc2,he]]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (AAz(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.BTo (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[BTo,Bhb,u7T D o]
    simp[BTo,Bhb,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.Lq NL he m tp aux j kj cl rx hx 1 (.inr ⟨rfl,vx,div⟩) ur
    have ll:jJ j∈lowSet D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ⟨ll,tx⟩]
    simp only [rootMultiplicity_eq_zero (show ¬(μ r).IsRoot (jJ j) from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot (jJ j) from tx),u3y ur rx,
     Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (AAz(jJ j,(EuclideanDomain.gcd T (D.gj 0))))]

   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.AHN W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.M7d NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    rw[he];unfold uiI;norm_num;split_ifs<;>positivity
   have cv:(C (X^1):Nd L)∣Push.AHN W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3≤AAz(x,m.q))
   have KX:=t.MT NL he ur m tp aux x hx rx tx (u7v D T off) vx
   have nn:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0):=by unfold uiI;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,KX,q,Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (Ayc W₀ t.PI.G a (some x))]
include NL sd in
theorem SDe
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.BTo (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)+
   ((if t.PI.e=13 then 88/5 else 55/2)*(AAz(x,U):ℝ)+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-165/16) else 3)*AAz(x,T)+(33/2)*AAz(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 121851/2000 else 40)*AAz(x,r)+Ams t.PI.e*AAz(x,m.q)):=by
  have MO:=t.M7Q NL sd m tp rn ur rt aux x hx
  rw[t.FKo he,Buq,if_neg (show t.PI.e≠14 by omega),add_zero] at MO
  simp only [if_pos he,if_neg (show t.PI.e≠14 by omega),zero_mul,add_zero] at MO ⊢
  split
  case isFalse=>
   rw[add_zero,BTo]
   split
   case isFalse=>simpa using MO
   rename_i h
   have on:∃i,jJ i=x:=by
    by_contra off
    have e:=h.2
    simp [Bhb,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.FH4 sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:A7O D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[Bhb,u2K] at e
    rw[u0n,C6H]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<Ayc W₀ t.PI.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using MO
   have p:=t.OSD NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0):=by unfold uiI;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,if_neg (show t.PI.e≠14 by omega),show uc2 t.PI.e=144/5 by simp[uc2,he]]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (AAz(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.BTo (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[BTo,Bhb,u7T D o]
    simp[BTo,Bhb,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.MyC NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    rw[t.FKo he] at p
    have ze:AAz(jJ j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:AAz(jJ j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=u3y ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    have ll:jJ j∈lowSet D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ll] at p;rw[if_pos ⟨ll,tx⟩]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (AAz(jJ j,(EuclideanDomain.gcd T (D.gj 0))))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.AHN W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.M7d NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    rw[he];unfold Ams uiI;norm_num;split_ifs<;>positivity
   have cv:(C (X^1):Nd L)∣Push.AHN W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤AAz(x,m.q):=by exact_mod_cast (by omega:3≤AAz(x,m.q))
   have KX:=t.Rfi NL he ur m tp aux x hx rx tx (u7v D T off)
   have nn:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0):=by unfold uiI;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,KX,q,Nat.cast_nonneg (α:=ℝ) (AAz(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (Ayc W₀ t.PI.G a (some x))]
include NL sd in
theorem SDd
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃BBy:ℕ,(∑x∈S,(t.uk6 (some x)+t.BTo (some x)))+(u8V D r T).card≤uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   (if t.PI.e=13 then 88/5 else 55/2)*U.natDegree+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+Ams t.PI.e*(BBy:ℝ)∧
   FGf D T r U+BBy+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro Ay0
  have no:∀x∈Ay0,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈Ay0,AAz(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=Ay0) (fun x hx=>t.SDe NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.M8b r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈Ay0,if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)≤uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=LC D T Ay0
    have ee:(((Ay0.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)).card:ℝ)+(YX D T:ℝ))≤D.n1:=by exact_mod_cast e
    rw[he,show uiI 13=2753/100 by norm_num[uiI]]
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈Ay0,AAz(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Br6.GTo Ay0 p
   have r':((∑x∈Ay0,AAz(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.AK1 sd
   have tm:((∑x∈Ay0,AAz(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.H9T tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.ASZ Ay0 no) _).trans m.deg.le

include NL sd in
private theorem MZ
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Yx s} (m:Br6 f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃BBy:ℕ,(∑x∈S,(t.uk6 (some x)+t.BTo (some x)))+(u8V D r T).card≤uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   (if t.PI.e=13 then 431/25 else 55/2)*U.natDegree+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-98/5) else 3)*T.natDegree+(861/50)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 2763/100 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+(23/4:ℝ)*(BBy:ℝ)∧
   FGf D T r U+BBy+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro Ay0
  have no:∀x∈Ay0,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈Ay0,AAz(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=Ay0) (fun x hx=>t.Mc NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.M8b r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈Ay0,if x∈lowSet D∧(μ T).eval x≠0 then uiI t.PI.e else 0)≤uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=LC D T Ay0
    have ee:(((Ay0.filter (fun x=>x∈lowSet D∧(μ T).eval x≠0)).card:ℝ)+(YX D T:ℝ))≤D.n1:=by exact_mod_cast e
    rw[he,show uiI 13=2753/100 by norm_num[uiI]]
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈Ay0,AAz(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Br6.GTo Ay0 p
   have r':((∑x∈Ay0,AAz(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.AK1 sd
   have tm:((∑x∈Ay0,AAz(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.H9T tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.ASZ Ay0 no) _).trans m.deg.le
end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSum60

section UnitFlexSolve60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix b:ℕ} {a A:Nd L} (t:AmD D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
set_option maxHeartbeats 2000000
variable {ℓ:ℕ} (sd:CiQ D T r U ℓ t.P t.Q)
theorem SQD (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (K8:ℕ) (k:ℕ)
  (MO:x+K8≤uiI k*n-(2753/100)*(j:ℝ)+(if k=13 then 88/5 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+Ams k*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (K3:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+K8+Ams k*(l:ℝ)≤(if k=13 then 88/5 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*Ams k*i+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+
  Ams k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(2753/100)*(j:ℝ):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have Kj:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have K9:2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast Kj
  unfold Ams at MO ⊢
  split_ifs at MO K3 ⊢<;>(try omega)<;>linarith only[MO,K3,r',K9]

private theorem Md (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (K8:ℕ) (k:ℕ) (hk:k=13)
  (MO:x+K8≤uiI k*n-(2753/100)*(j:ℝ)+(if k=13 then 431/25 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-98/5) else 3)*t+(861/50)*g)-(if k=13 then 2763/100 else if k=14 then 121851/2000 else 40)*b+(23/4:ℝ)*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (K3:y≤(if k=13 then 431/25 else if k=14 then 68/5 else 27)*(v:ℝ))
  (hi:h≤ i) (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-(4*i+h):ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+K8+(23/4:ℝ)*(l:ℝ)≤(if k=13 then 431/25 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 13)*(23/4:ℝ)*i+((if k=14 then (-15:ℝ) else if k=13 then (-98/5) else 3)*t+(861/50)*g)-(if k=13 then 2763/100 else if k=14 then 121851/2000 else 40)*b+
  (23/4:ℝ)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+5*g)-5*j)+uiI k*n-(2753/100)*(j:ℝ):=by
  have r:3*(v:ℤ)+q+l≤13*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤13*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+5*g)-5*j):=by
    exact_mod_cast r
  subst k
  norm_num at MO K3 ⊢
  linarith only[MO,K3,r',Nat.cast_nonneg (α:=ℝ) v]
include NL sd in
theorem Sd7
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (∑x∈(AB9 t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)+
   Ams t.PI.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.PI.e=13 then 88/5 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 15)*Ams t.PI.e*ix+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+
   Ams t.PI.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   ((AYU D).card+
       D.n0+U.natDegree+T.natDegree-(Px (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=GWI f fc tp oI t.ct nodes rn un ur rt cp d
  obtain ⟨q,MO,fin⟩:=t.SDd NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,K3⟩:=t.HDO NL none (by rw[token];omega) (by simp)
  rw[t.FKo he,show A51 (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at K3
  have u:=IEm f H M t.ct dv
  rw[t.M8T,t.JtP]
  have z:=SQD U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (YX D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.PI.e MO fin K3 u
  have rem:((Px (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((AYU D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast M8a un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem]

include NL sd in
private theorem Mo
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (∑x∈(AB9 t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)+
   (23/4:ℝ)*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.PI.e=13 then 431/25 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 13)*(23/4:ℝ)*ix+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-98/5) else 3)*T.natDegree+(861/50)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 2763/100 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+
   (23/4:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   ((AYU D).card+
       D.n0+U.natDegree+T.natDegree-(Px (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=GWI f fc tp oI t.ct nodes rn un ur rt cp d
  obtain ⟨q,MO,fin⟩:=t.MZ NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,K3⟩:=t.Idt NL he none (by rw[token];omega) rfl (by simp)
  have u:=O5H f H M t.ct dv
  rw[t.M8T,t.JtP]
  have z:=Md U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (YX D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.PI.e he MO fin (by simpa only[he,if_pos] using K3) (min_le_left _ _) u
  have rem:((Px (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((AYU D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast M8a un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem]
include NL sd in
theorem SAN
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈AB9 t.W,t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)
   ≤(if t.PI.e=13 then 88/5 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 15)*Ams t.PI.e*ix+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+
   Ams t.PI.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+
   BF7 t.PI.e*(AYU D).card+(if t.PI.e=14 then 182/5 else 37)*D.n3+uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   ((AYU D).card+
       D.n0+U.natDegree+T.natDegree-(Px (D.gj 2)).natDegree):=by
  have a:=t.Sd7 NL sd he div f fc tp oI nodes rn un ur rt cp d H M aux
  have b:=t.SPu NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=AB9 t.W)
    (fun x=>token D x=1) (t.uk6)
  linarith only[a,b,c]

include NL sd in
private theorem N4
  (he:t.PI.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤D.k j→T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈AB9 t.W,t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)
   ≤(if t.PI.e=13 then 431/25 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 13)*(23/4:ℝ)*ix+((if t.PI.e=14 then (-15:ℝ) else if t.PI.e=13 then (-98/5) else 3)*T.natDegree+(861/50)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 2763/100 else if t.PI.e=14 then 121851/2000 else 40)*r.natDegree+
   (23/4:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+
   BF7 t.PI.e*(AYU D).card+(if t.PI.e=14 then 182/5 else 36)*D.n3+uiI t.PI.e*D.n1-(2753/100)*(YX D T:ℝ)+
   ((AYU D).card+
       D.n0+U.natDegree+T.natDegree-(Px (D.gj 2)).natDegree):=by
  have a:=t.Mo NL sd he div f fc tp oI nodes rn un ur rt cp d H M aux
  have b:(∑x∈(AB9 t.W).filter (fun x=>token D x=1),t.uk6 x)≤
   (23/4:ℝ)*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)-11*D.n3)+36*D.n3:=by
   rw[t.M8G]
   have hb:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.OUX NL clear f i (Finset.mem_filter.mp hi).2 he
   simpa only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,HTd,←Nat.cast_sum] using hb
  simp only [he,if_pos,if_neg (by decide:¬(13:ℕ)=14),BF7,Nat.cast_ofNat,sub_self,max_self,zero_mul,zero_add] at a ⊢
  have c:=Finset.sum_filter_add_sum_filter_not (s:=AB9 t.W)
    (fun x=>token D x=1) (t.uk6)
  linarith only[a,b,c]
include NL sd in
theorem MsW (Ahe:ℝ) (valid:t.D1c ℓ Ahe)
  (top:t.PI.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10664) (hht:H₀≤4587696) (hs:ℓ+YX D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ t.PI.e
  let η:ℝ:=ue3 t.PI.e
  let K4:ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.PI.e=13 then 88/5 else if t.PI.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.PI.e=14 then 1360/129 else 15)*Ams t.PI.e*ix+((if t.PI.e=14 then ((-496/5):ℝ) else if t.PI.e=13 then (-165/16) else 3)*T.natDegree+(if t.PI.e=14 then (15:ℝ) else if t.PI.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.PI.e=13 then 429/16 else if t.PI.e=14 then 6585/100 else 40)*r.natDegree+
   Ams t.PI.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*YX D T)+
   BF7 t.PI.e*(AYU D).card+(if t.PI.e=14 then 28 else 37)*D.n3+uiI t.PI.e*D.n1-(if t.PI.e=14 then (117/2)*(YX D T:ℝ) else if t.PI.e=13 then (2753/100)*(YX D T:ℝ) else 0)+
   (if t.PI.e=13 then (((AYU D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(Px (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*K4+η*(1476660-(ℓ:ℝ)-YX D T))-3*z^2*(w+2*K4)≤
   budget+(if t.PI.e=14 then ((t.PI.J:ℝ)-14*(W₀:ℕ))/(500/2199) else 0)-(if t.PI.e=13∨t.PI.e=14 then uc2 t.PI.e/8*Ahe else 0)+
   (if t.PI.e=14∧Ahe≠0 then (4:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.PI.e*t.PI.G+
   ((t.PI.e:ℝ)*ht+4*t.PI.J-4*t.PI.e*w)+70+(t.PI.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+YX D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  by_cases he:t.PI.e=13
  ·rw[if_pos (Or.inl he:t.PI.e=13∨t.PI.e=14),if_neg (show t.PI.e≠14 by omega),add_zero]
   apply t.HaL sd (Or.inl he) Ahe budget valid (by unfold CMJ;linarith only[hn]) (by unfold CMJ;linarith) width hht
   unfold budget
   simpa only [if_pos he,if_neg (show t.PI.e≠14 by omega),zero_mul,add_zero,sub_zero] using t.SAN NL sd he (top he) f fc tp oI nodes rn un ur rt cp d H M aux tp.clear
  have KX:(∑x∈AB9 t.W,t.BMM x)+(∑x∈AB9 t.W,t.Buq x)≤budget:=by
   unfold budget
   simpa only [if_neg he,add_zero] using t.SAO NL sd f fc tp oI nodes rn un ur rt cp d H M aux tp.clear
  by_cases q:t.PI.e=14
  ·rw[if_pos (Or.inr q:t.PI.e=13∨t.PI.e=14)]
   apply t.HaL sd (Or.inr q) Ahe _ valid (by unfold CMJ;linarith only[hn]) (by unfold CMJ;linarith) width hht
   simp only [Buq,if_pos q] at KX
   have p:=t.JtS (budget-∑x∈AB9 t.W,t.BTo x) (le_sub_iff_add_le.mpr KX)
   linarith only[p]
  rw[if_neg (show ¬(t.PI.e=13∨t.PI.e=14) by omega),sub_zero,
    if_neg (show ¬(t.PI.e=14∧Ahe≠0) from fun z=>q z.1),add_zero]
  apply t.LXe (CMJ D T ℓ) (budget+(if t.PI.e=14 then ((t.PI.J:ℝ)-14*(W₀:ℕ))/(500/2199) else 0)) (by unfold CMJ;linarith only[hn])
    (by unfold CMJ;linarith) (t.JrD sd) width hht
  apply t.JtS budget
  simpa [Buq,q] using KX
include NL sd in
private theorem N1 (eq:t.PI.e=14) (Ahe:ℝ) (valid:t.D1c ℓ Ahe)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10664) (hht:H₀≤4587696) (hs:ℓ+YX D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ t.PI.e
  let η:ℝ:=ue3 t.PI.e
  let K4:ℝ:=(b:ℝ)+T.natDegree
  let budget:=HSV (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (YX D T) (Px (D.gj 2)).natDegree
   (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*K4+η*(1476660-(ℓ:ℝ)-YX D T))-3*z^2*(w+2*K4)≤
   budget+((t.PI.J:ℝ)-14*(W₀:ℕ))/(500/2199)-uc2 t.PI.e/8*Ahe+
   (if t.PI.e=14∧Ahe≠0 then (4:ℝ)/25*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.PI.e*t.PI.G+
   ((t.PI.e:ℝ)*ht+4*t.PI.J-4*t.PI.e*w)+70+(t.PI.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+YX D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  have KX:(∑x∈AB9 t.W,t.BMM x)+(∑x∈AB9 t.W,t.BTo x)≤budget:=by
   unfold budget HSV
   simpa only[Buq,if_pos eq] using t.N5 NL sd eq f fc tp oI nodes rn un ur rt cp d H M aux tp.clear
  apply t.HaL sd (Or.inr eq) Ahe _ valid (by unfold CMJ;linarith only[hn]) (by unfold CMJ;linarith) width hht
  have p:=t.JtS (budget-∑x∈AB9 t.W,t.BTo x) (le_sub_iff_add_le.mpr KX)
  rw[if_pos eq] at p
  linarith only[p]


include NL sd in
private theorem N0 (eq:t.PI.e=13) (top:μ (D.gj 2)∣A.coeff 13) (Ahe:ℝ) (valid:t.D1c ℓ Ahe)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10664) (hht:H₀≤4587696) (hs:ℓ+YX D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ 13
  let η:ℝ:=ue3 13
  let K4:ℝ:=(b:ℝ)+T.natDegree
  let budget:=HSU (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (YX D T) (Px (D.gj 2)).natDegree
   (AYU D).card (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*K4+η*(1476660-(ℓ:ℝ)-YX D T))-3*z^2*(w+2*K4)≤
   budget-uc2 13/8*Ahe-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc 13*t.PI.G+
   (13*ht+4*t.PI.J-4*13*w)+70+(t.PI.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+YX D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  have v:=t.N4 NL sd eq top f fc tp oI nodes rn un ur rt cp d H M aux tp.clear
  have KX:(∑x∈AB9 t.W,t.uk6 x)+(∑x∈AB9 t.W,t.BTo x)≤budget:=by
   unfold budget HSU
   simp only[eq,if_pos,show ¬(13:ℕ)=14 by decide,if_neg,if_false,Nat.cast_ofNat,
    show BF7 13=0 by norm_num[BF7],show uiI 13=2753/100 by norm_num[uiI],zero_mul,zero_add,add_zero] at v
   linarith only[v]
  have AAO:=t.HaL sd (Or.inl eq) Ahe budget valid (by unfold CMJ;linarith only[hn])
    (by unfold CMJ;linarith) width hht KX
  simpa only[eq,show (13:ℕ)≠14 by decide,Nat.cast_ofNat,false_and,if_false,add_zero,CMJ] using AAO

end AmD
end ugi
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ucH.Push
theorem SER (t n m v b u z i a J τ tags ℓ hG limit G j Ahe:ℝ) (e:ℕ)
  (blo:b≤10664) (zm:z≤5071) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:173000≤t) (pn:0≤n) (pm:0≤m) (il:0≤ i) (iu:i≤5000) (al:0≤a) (pJ:0≤J) (pl:0≤ℓ) (gl:0≤G)
  (lo:13≤e) (hi:e≤15) (ge:13<e→(e:ℝ)*(1048575+i)≤j)
  (K5:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (PE:e=13→3251200*t+787676*n+3971276*m+3071652*b+611652*z+1526976*i+2881936*J+120000*tags+9985536*ℓ<
    3920000*v+3088000*u+120000*τ+1820000*hG+15409152*limit+996713869312+21600*Ahe)
  (OY:e=14→723240*t+758268*m+2297025*b+675900*z+399870*i+1575585*J+3617460*ℓ+(if Ahe=0 then 0 else 3600*n)<
    681732*n+966375*v+318375*u+388125*hG+5520150*limit+227505235041+6300*Ahe)
  (NI:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
  (KX:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ e
  let η:ℝ:=ue3 e
  let K4:ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 88/5 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Yx.Ams e*i+((if e=14 then ((-496/5):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 6585/100 else 40)*b+
   Yx.Ams e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   BF7 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then (117/2)*J else if e=13 then (2753/100)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*K4+η*(1476660-(ℓ:ℝ)-J))-3*q^2*(w+2*K4)≤
   budget+(if e=14 then (j-14*w)/(500/2199) else 0)-(if e=13∨e=14 then uc2 e/8*(Ahe/20) else 0)+
   (if e=14∧Ahe≠0 then (4:ℝ)/25*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·specialize PE rfl
   norm_num[uc2,ueJ,ue3,Yx.Ams,BF7,uiI,uhc,max_def] at KX
   linarith only[al,PE,gl,K5,KX]
  ·specialize OY rfl
   have k:=ge (by decide)
   norm_num[uc2,ueJ,ue3,Yx.Ams,BF7,uiI,uhc,max_def] at KX k
   by_cases zg:Ahe=0<;>simp [zg] at KX OY<;>
    linarith only[al,OY,gl,K5,KX]
  ·have k:=ge (by decide)
   norm_num[uc2,ueJ,ue3,Yx.Ams,BF7,uiI,uhc,max_def] at KX k
   linarith only[al,NI,k,K5,KX]
theorem SES (t n m v b u z i a J τ tags ℓ hG limit G j Ahe:ℝ) (e:ℕ) (ne:e=15)
  (blo:b≤10664) (zm:z≤5071) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:173000≤t) (pn:0≤n) (pm:0≤m) (il:0≤ i) (iu:i≤5000) (al:0≤a) (pJ:0≤J) (pl:0≤ℓ) (gl:0≤G)
  (lo:13≤e) (hi:e≤15) (ge:13<e→(e:ℝ)*(1048575+i)≤j)
  (K5:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (NI:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
  (KX:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ e
  let η:ℝ:=ue3 e
  let K4:ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 88/5 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Yx.Ams e*i+((if e=14 then ((-496/5):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 6585/100 else 40)*b+
   Yx.Ams e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   BF7 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then (117/2)*J else if e=13 then (2753/100)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*K4+η*(1476660-(ℓ:ℝ)-J))-3*q^2*(w+2*K4)≤
   budget+(if e=14 then (j-14*w)/(500/2199) else 0)-(if e=13∨e=14 then uc2 e/8*(Ahe/20) else 0)+
   (if e=14∧Ahe≠0 then (4:ℝ)/25*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  subst e
  have k:=ge (by decide)
  norm_num[uc2,ueJ,ue3,Yx.Ams,BF7,uiI,uhc,max_def] at KX k
  linarith only[al,NI,k,K5,KX]
private theorem N8 (t n m v b u z i a J τ ℓ hG limit G j Ahe:ℝ)
  (gl:0≤G) (ge:14*(1048575+i)≤j)
  (K5:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (OY:1115730*t+1138536*m+5161050*b+2202300*z+1650240*i+3387420*J+7234920*ℓ+(if Ahe=0 then 0 else 7200*n)<
    1741464*n+1413000*v+306000*u+540000*hG+11040300*limit+486000*a+355919376582+12600*Ahe)
  (KX:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=ueJ 14
   let η:ℝ:=ue3 14
   let K4:ℝ:=b-limit+z
   6*q*(ht+4*K4+η*(1476660-ℓ-J))-3*q^2*(w+2*K4)≤
    HSV t n m v b u z i a J τ hG+(j-14*w)/(500/2199)-uc2 14/8*(Ahe/20)+
    (if Ahe=0 then 0 else (4:ℝ)/25*n)-(29-3*(η+3)^2)*(2097152-n-m)-
    uhc 14*G+(14*ht+4*j-4*14*w)+70+G/100000):False:=by
  by_cases h:Ahe=0<;>
   norm_num[h,HSV,ueJ,ue3,uhc,uc2] at KX OY<;>
   linarith only[gl,K5,KX,OY]

private theorem N7 (t n m v b u z i a J τ tags ℓ hG limit G j Ahe:ℝ)
  (gl:0≤G)
  (K5:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (PE:230100*t+18973*n+284273*m+317796*b+63096*z+29748*i+269328*J+10000*tags+832128*ℓ<272500*v+220100*u+10000*τ+115300*hG+1284096*limit+70826020776+1800*Ahe)
  (KX:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=ueJ 13
   let η:ℝ:=ue3 13
   let K4:ℝ:=b-limit+z
   6*q*(ht+4*K4+η*(1476660-ℓ-J))-3*q^2*(w+2*K4)≤
    HSU t n m v b u z i a J τ tags hG-uc2 13/8*(Ahe/20)-
    (29-3*(η+3)^2)*(2097152-n-m)-uhc 13*G+(13*ht+4*j-4*13*w)+70+G/100000):False:=by
  norm_num[HSU,ueJ,ue3,uhc,uc2] at KX
  linarith only[gl,K5,KX,PE]

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
def G1L (t n m v b u z i J τ tags ℓ hG limit:ℕ) (Ahe:ℕ:=0):Prop:=
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def Ijs (t n m v b u z i J τ tags ℓ hG limit:ℕ) (Ahe:ℕ:=0):Prop:=
  (230100*t+18973*n+284273*m+317796*b+63096*z+29748*i+269328*J+10000*tags+832128*ℓ<
    272500*v+220100*u+10000*τ+115300*hG+1284096*limit+70826020776+1800*Ahe)∧
  (723240*t+758268*m+2297025*b+675900*z+399870*i+1575585*J+3617460*ℓ+(if Ahe=0 then 0 else 3600*n)<
    681732*n+966375*v+318375*u+388125*hG+5520150*limit+227505235041+6300*Ahe)∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def FDJ (t n m v b u z i a J τ ℓ hG limit:ℕ) (Ahe:ℕ:=0):Prop:=
  1115730*t+1138536*m+5161050*b+2202300*z+1650240*i+3387420*J+7234920*ℓ+(if Ahe=0 then 0 else 7200*n)<
   1741464*n+1413000*v+306000*u+540000*hG+11040300*limit+486000*a+355919376582+12600*Ahe

def DzJ (t n m v b u z i a J τ tags ℓ hG limit:ℕ) (Ahe:ℕ:=0):Prop:=
  230100*t+18973*n+284273*m+317796*b+63096*z+29748*i+269328*J+10000*tags+832128*ℓ<272500*v+220100*u+10000*τ+115300*hG+1284096*limit+70826020776+1800*Ahe

def Owu (e t n m v b u z i J τ tags ℓ hG limit:ℕ) (Ahe:ℕ:=0):Prop:=
  (e=13→(3251200*t+787676*n+3971276*m+3071652*b+611652*z+1526976*i+2881936*J+120000*tags+9985536*ℓ<
    3920000*v+3088000*u+120000*τ+1820000*hG+15409152*limit+996713869312+21600*Ahe))∧
  (e=14→(723240*t+758268*m+2297025*b+675900*z+399870*i+1575585*J+3617460*ℓ+(if Ahe=0 then 0 else 3600*n)<
    681732*n+966375*v+318375*u+388125*hG+5520150*limit+227505235041+6300*Ahe))∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def Epv (t n m v b u z i a J τ tags ℓ hG limit k:ℕ):Prop:=
  ((3251200*t+787676*n+3971276*m+3071652*b+611652*z+1526976*i+2881936*J+120000*tags+9985536*ℓ<
    3920000*v+3088000*u+120000*τ+1820000*hG+15409152*limit+996713869312)∨DzJ t n m v b u z i a J τ tags ℓ hG limit)∧
  ((723240*t+758268*m+2297025*b+675900*z+399870*i+1575585*J+3617460*ℓ<
    681732*n+878625*v+318375*u+388125*hG+5520150*k+227505235041)∨FDJ t n m v b u z i a J τ ℓ hG k)∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ<
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)

end
section
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace AmD
variable {ix limit ℓ:ℕ} {a A:Nd L}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr vP.AAA.Reduced.uez
variable {s:Ra D} {r U:K[X]}
local notation "AAz("x","P")" => rootMultiplicity x (μ P)
open Yx (Ams)
set_option maxHeartbeats 2000000
variable (t:AmD D T ix (r.natDegree-limit) dL a A)
include NL in
theorem Sxo {Ahe:ℕ} (eq:t.PI.e=15) (RA:t.D1c ℓ ((Ahe:ℝ)/20)) (sd:CiQ D T r U ℓ t.P t.Q)
  (top:t.PI.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:G1L (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (YX D T)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit Ahe):False:=by
  have w:r.natDegree-limit+T.natDegree≤10664:=by have:=NB.mix;omega
  have h:H₀≤4587696:=by have:=NB.thi;have:=NB.ilo;omega
  have KX:=t.MsW NL sd _ RA top f fc tp oI nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at KX
  push_cast at KX
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at KX
  have NI:=gate
  apply SES (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (YX D T) (Px (D.gj 2)).natDegree (AYU D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.PI.G t.PI.J Ahe t.PI.e eq
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.PI.low t.PI.high _ _ _ KX
  ·have bd:=NB.blo
   exact_mod_cast (show r.natDegree≤10664 by omega)
  ·have zd:=NB.zlo
   exact_mod_cast (show T.natDegree≤5071 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.IFS rn
  ·exact_mod_cast NB.tlo
  ·exact_mod_cast NB.ilo.trans (by decide:4949≤5000)
  ·intro he;exact_mod_cast t.PI.lower he
  ·exact_mod_cast t.PI.le
  exact_mod_cast NI
include NL in
theorem LHz {Ahe:ℕ} (RA:t.D1c ℓ ((Ahe:ℝ)/20)) (sd:CiQ D T r U ℓ t.P t.Q)
  (top:t.PI.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Owu t.PI.e (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (YX D T)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit Ahe):False:=by
  have w:r.natDegree-limit+T.natDegree≤10664:=by have:=NB.mix;omega
  have h:H₀≤4587696:=by have:=NB.thi;have:=NB.ilo;omega
  have KX:=t.MsW NL sd _ RA top f fc tp oI nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at KX
  push_cast at KX
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at KX
  obtain ⟨PE,OY,NI⟩:=gate
  apply SER (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (YX D T) (Px (D.gj 2)).natDegree (AYU D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.PI.G t.PI.J Ahe t.PI.e
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.PI.low t.PI.high _ _ _ _ _ KX
  ·have bd:=NB.blo
   exact_mod_cast (show r.natDegree≤10664 by omega)
  ·have zd:=NB.zlo
   exact_mod_cast (show T.natDegree≤5071 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.IFS rn
  ·exact_mod_cast NB.tlo
  ·exact_mod_cast NB.ilo.trans (by decide:4949≤5000)
  ·intro he;exact_mod_cast t.PI.lower he
  ·exact_mod_cast t.PI.le
  ·intro hh;exact_mod_cast PE hh
  ·intro hh;specialize OY hh
   by_cases zg:Ahe=0<;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at OY ⊢<;>exact_mod_cast OY
  exact_mod_cast NI
include NL in
theorem OgH {Ahe:ℕ} (e:t.PI.e=14) (RA:t.D1c ℓ ((Ahe:ℝ)/20)) (sd:CiQ D T r U ℓ t.P t.Q)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:FDJ (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (YX D T)
    (Px (D.gj 2)).natDegree ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit Ahe):False:=by
  have w:r.natDegree-limit+T.natDegree≤10664:=by have:=NB.mix;omega
  have h:H₀≤4587696:=by have:=NB.thi;have:=NB.ilo;omega
  have KX:=t.N1 NL sd e _ RA f fc tp oI nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at KX
  push_cast at KX
  simp only[e,true_and,ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at KX
  apply N8 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (YX D T) (Px (D.gj 2)).natDegree ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.PI.G t.PI.J Ahe
    (Nat.cast_nonneg _) _ _ _ _
  ·have lo:=t.PI.lower (by omega)
   rw[e] at lo
   exact_mod_cast lo
  ·exact_mod_cast t.PI.le
  ·unfold FDJ at gate
   by_cases zg:Ahe=0<;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at gate ⊢<;>exact_mod_cast gate
  have cond:((if (Ahe:ℝ)≠0 then (4:ℝ)/25*D.n0 else 0))=
      (if (Ahe:ℝ)=0 then 0 else (4:ℝ)/25*D.n0):=by
   by_cases h:(Ahe:ℝ)=0
   ·rw[if_neg (not_not_intro h),if_pos h]
   ·rw[if_pos h,if_neg h]
  rw[cond] at KX
  exact KX

include NL in
theorem LH0 {Ahe:ℕ} (e:t.PI.e=13) (top:μ (D.gj 2)∣A.coeff 13) (RA:t.D1c ℓ ((Ahe:ℝ)/20)) (sd:CiQ D T r U ℓ t.P t.Q)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:DzJ (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (YX D T)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit Ahe):False:=by
  have w:r.natDegree-limit+T.natDegree≤10664:=by have:=NB.mix;omega
  have h:H₀≤4587696:=by have:=NB.thi;have:=NB.ilo;omega
  have KX:=t.N0 NL sd e top _ RA f fc tp oI nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at KX
  push_cast at KX
  apply N7 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (YX D T) (Px (D.gj 2)).natDegree (AYU D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.PI.G t.PI.J Ahe (Nat.cast_nonneg _) _ _ KX
  ·exact_mod_cast t.PI.le
  unfold DzJ at gate
  exact_mod_cast gate

include NL in
theorem RWC {Ahe:ℕ} (RA:t.D1c ℓ ((Ahe:ℝ)/20)) (sd:CiQ D T r U ℓ t.P t.Q)
  (top:t.PI.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Ijs (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (YX D T)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit Ahe):False:=by
  apply t.LHz NL RA sd top f fc tp oI nodes rn un ur rt cp d H M aux NB j db
  refine ⟨?_,fun _=>gate.2.1,gate.2.2⟩
  intro he
  exfalso
  apply t.LH0 NL he (top he) RA sd f fc tp oI nodes rn un ur rt cp d H M aux NB j db
  have Mx:=gate.1
  unfold DzJ
  clear * - Mx
  omega
private theorem MN (u v n:ℕ) (h:u<v):
  u+(if (0:ℕ)=0 then 0 else 3600*n)<v+6300*0:=by
 simpa only [if_true,Nat.mul_zero,Nat.add_zero] using h

include NL in
theorem LLE (sd:CiQ D T r U ℓ t.P t.Q)
  (top:t.PI.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Yx s) (fc:f.C0.derivative=0) (tp:uh7 D T) (oI:Brs D T)
  (nodes:∀i:I,D.k i=1→T.eval (BinaryIRSProfile.domain i)=0→Nonempty (Brj D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (NB:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+YX D T≤1476660)
  (k:ℕ) (lk:limit≤k) (kr:k≤r.natDegree)
  (short:t.PI.e=14→∀i,(t.Q i).natDegree≤r.natDegree-k+T.natDegree)
  (gate:Epv (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (YX D T)
    (Px (D.gj 2)).natDegree (AYU D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit k):False:=by
  obtain ⟨g13,g14,g15⟩:=gate
  let AE9:=if t.PI.e=14 then k else limit
  have RA:t.D1c ℓ (((0:ℕ):ℝ)/20):=.inl (by norm_num)
  have rk:AE9≤r.natDegree:=by unfold AE9;split<;>omega
  have qd(i:↥t.ABT):(t.Q i).natDegree≤r.natDegree-AE9+T.natDegree:=by
   unfold AE9
   split_ifs with he
   ·exact short he i
   exact t.qd i
  let t':AmD D T ix (r.natDegree-AE9) dL a A:={t with qd:=qd}
  have LU:t.PI.e=13→(3251200*(cost D)+787676*D.n0+3971276*D.n1+3071652*r.natDegree+611652*T.natDegree+1526976*ix+2881936*(YX D T)+120000*(AYU D).card+9985536*ℓ<
    3920000*D.n3+3088000*U.natDegree+120000*(Px (D.gj 2)).natDegree+1820000*(EuclideanDomain.gcd T (D.gj 0)).natDegree+15409152*limit+996713869312):=by
   intro he
   rcases g13 with v|v
   ·exact v
   exact (t.LH0 (Ahe:=0) NL he (top he) RA sd f fc tp oI nodes rn un ur rt cp d H M aux NB j (lk.trans kr) v).elim
  have Kp:t.PI.e=14→(723240*(cost D)+758268*D.n1+2297025*r.natDegree+675900*T.natDegree+399870*ix+1575585*(YX D T)+3617460*ℓ<
    681732*D.n0+966375*D.n3+318375*U.natDegree+388125*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5520150*k+227505235041):=by
   intro he
   rcases g14 with v|v
   ·clear * - v;omega
   have eq:AE9=k:=by simp[AE9,he]
   rw[←eq] at v
   exact (t'.OgH (Ahe:=0) NL he RA sd f fc tp oI nodes rn un ur rt cp d H M aux NB j rk v).elim
  apply t'.LHz (Ahe:=0) NL RA sd top f fc tp oI nodes rn un ur rt cp d H M aux NB j rk
  refine ⟨?_,?_,?_⟩
  ·change t.PI.e=13→_
   intro he
   simpa only[show AE9=limit by unfold AE9;split<;>omega,mul_zero,add_zero] using LU he
  ·change t.PI.e=14→_
   intro he
   have eq:AE9=k:=if_pos he
   rw[eq]
   exact MN _ _ _ (Kp he)
  have hl:limit≤AE9:=by unfold AE9;split<;>omega
  clear * - hl g15
  omega
end AmD
end ugi
end
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSolve60

section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
theorem Sjs {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem IEH (D:Mt):uj3 D 0∧uro D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.Mg-2*1048575:=by
  rw[h]
  exact D.ulA 1
 have q:(Mi D 2).natDegree≤D.Mg-4*1048575:=by
  rw[h]
  exact D.ulA 2
 obtain ⟨a,b,c,d,e,f⟩:=Sjs (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.ARc (Aiy D).1 (Aiy D).2.1 rfl p q
 have sl:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem JsU (D:Mt):uh7 D 1∧Brs D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem u9D (D:Mt):YX D 1=0:=by
 have:=ulf D (t:=1) one_ne_zero
 simpa using this
variable {P:K→K[X]} {U:Finset K}
include N in
theorem JrH {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:Nd K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.ApW,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem RjD (D:Mt) (p:K[X]) (pd:p.natDegree≤1048575):
 (ATn D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=Aiy D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[ATn,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainBase60

section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {AhU DcX AQ5 J₁:Type}
include N NL in
theorem LXz (D:Mt) (tag:K→RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (h' f':Nd L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (F:CRJ L AhU AQ5) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (AOG T:ℕ) (st:4*T≤AOG)
  (CdF:G1N (cost D) (1:K[X]).natDegree
   (1:K[X]).natDegree 0 δ AOG T (F.cost+R.cost) 0)
  (ok:
     ∀y∈U,G2H F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree AOG T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card∧
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,AlY,rk⟩:=CdF
  let m:K[X]:=1
  have md:m.natDegree≤(1:K[X]).natDegree:=le_rfl
  have tt (y:K) (hy:y∈U):Nonempty (B4x d D.f1 D.f0 1 m 1 (tag y)
    ((1:K[X]).natDegree+(1:K[X]).natDegree)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
   have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
   simp only[natDegree_one,add_zero,mul_zero]
   exact FIJ N (u2T D) (A y) 1 1 m (ATn D (A y) 1) _ (dy y hy).1 eq
    (by simpa only [map_one,one_pow,one_mul] using (Et2 D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
    (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
    (by simp[m]) (RjD D _ (ad _ hy))
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+0) (4*1048575+cost D)
     (1:K[X]).natDegree (1:K[X]).natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero:(1:K[X])≠0)
  obtain ⟨W,wd,valid⟩:=(M4L NL span view F R (1:K[X]) m).add (AkP.Lp8 Q tn mm ce mc (pc.trans (by decide)))
  have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.EXm W
  have le:finrank L W≤finrank K V:=Q.M2Z W
  rw[AkP.dim] at wd
  have rank:11*k<finrank K V:=by omega
  refine SNz N D tag Q m V U dy many kp ?_ rank ce mc pc
  intro _ y hy
  obtain ⟨tr⟩:=tt y hy
  have H9N:B4x d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (tag y) dL:=by
   unfold u7E
   rw[←urU,←urU,←(F9N N NL _).1,←map_mul]
   exact congrArg (BU8 K L) ((dy y hy).1)
  have AHA:=ok y hy
  rw[←dd] at AHA
  exact PdH N NL span view F R kp (one_ne_zero:(1:K[X])≠0) rfl H9N (by simp) (by simp) (md.trans bw) (one_ne_zero:(1:K[X])≠0) (one_ne_zero:(1:K[X])≠0) rfl dy st
   (MG:=0) (by rw[dd];simp) p₀ AlY AHA W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem Sdx (D:Mt) (tag:K→RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (de:δ≤4*0+2) (h' f':Nd L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (lN:CRJ L AhU AQ5) (P₁:CRJ L DcX J₁) (AIv R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.BXW L) (AS6 AOG T D3i:ℕ)
  (AUJ:uol (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
  (e:AS6+3*1476660=4*1048575+cost D+62680)
  (s:64471600+8*AS6≤AOG+D3i) (sd:D3i≤133500)
  (tr:7257940+2*AS6+D3i≤T+255000) (RTY:T≤12000000)
  (AD1:13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ≤2*T)
  (tax:uol.GAc (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ AOG T AS6 0 (lN.cost+AIv.cost) (P₁.cost+R₁.cost))
  (ImO:
     ∀y∈U,G2H lN AIv D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree AOG T)
  (ImP:
     ∀y∈U,G2H P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (AOG+T-(7257940+2*AS6)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card∧
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases AUJ.LXq de e s sd tr AD1 tax with a|b
  ·exact LXz N NL D tag U dy many A ad ae δ h' f' view bw lN AIv _ _ (by omega) a ImO
  ·exact LXz N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b ImP
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→K[X]} {ℓ:ℕ} {s:Ra D}
local notation "τ" => (fun y:K=>φ (P y))
theorem M6D (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem M1q (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (AGy:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401)):
 udI D U P (fun _=>1) 1 1 1 1 0 (DE7 D ℓ 1):=by
 rw[DE7,u9D,add_zero,add_comm 2401]
 exact udI.scalar inj deg graph AGy
include N NL in
theorem G3w
 (ct:AYY D) (Kw:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (AGy:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (many:59000000000≤U.card)
 (ok:DPb s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤V.card∧
   ∃A g:Nd K,BmL d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=JrH N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=M1q inj deg graph AGy
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,AF5,f⟩:=MyB NL N a ct s Kw (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=LqR NL N a (.inl rfl) ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,ABn,width,sw,nw,tr,FXt,hw,LN,KX⟩:=Se8 a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((M6D inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨AeD,AdM,dl,_⟩:=u6j a ok hw
 have tax:=LqU a ok (ABn:=ABn) (by simpa only[natDegree_one,mul_zero,add_zero] using tr) hw (by simpa only[natDegree_one,mul_zero,add_zero] using LN) de AF5 c₁
 have time:7257940+2*BmP D+(Dax D ℓ 1 1 1+width)≤ABn+255000:=by
  have tm:=And.intro ok.FGb ok.time
  clear * - tm tr AeD hw LN
  unfold Dax
  unfold CC2 at tr LN
  omega
 have APg:=fun (y:K) (hy:y∈W)=>RrB a ok f top de (sw hy) (by omega) hw (KX y hy)
 obtain ⟨V,sv,nv,result⟩:=Sdx N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (BmP D) (uxd D ℓ 1 1 1 0 width) ABn (Dax D ℓ 1 1 1+width)
   ok.AUJ AeD ((Nat.le_add_right _ (6*0)).trans_eq AdM.symm) dl time FXt (by
    have tm:=And.intro ok.FGb ok.time
    clear * - tm tr AeD de
    unfold CC2 at tr
    rw[natDegree_one] at tr tm ⊢
    omega) tax
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using APg y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using APg y hy true)
 have sz:73000000≤V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainRecover60

section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→K[X]} {ℓ:ℕ} {s:Ra D}
local notation "τ" => (fun y:K=>φ (P y))
theorem JsT (D:Mt):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {ℓ:ℕ} {s:Ra D}
theorem JpI (D:Mt):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Brj D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem utq (ct:AYY D) (input:ui1 s) (le:ℓ≤D.n0)
 (Bv8:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {XC:ℕ} (small:XC≤u0P D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(XC:ℤ)≤(D.n0:ℤ)+δ)
 (LI:4*(ℓ:ℤ)+δ≤D.n0+300)
 (LL:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707∧(D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 DPb s 1 1 1 0 0 ℓ∧(uu9 (cost D) (318675+D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 XC 0 0)∧
 Ijs (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (Px (D.gj 2)).natDegree (AYU D).card XC 0 0 (160*XC-(160*ℓ+8*D.n0)):=by
 have uju:1000000*(cost D:ℤ)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-
   74742*((Px (D.gj 2)).natDegree:ℤ)+31034*(((AYU D).card:ℤ)-D.n3)<295767000000:=by
  have tags:(AYU D).card≤ucu.sK D+D.n3:=by
   unfold ucu.sK n3
   rw[←urY]
   have sub:AYU D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
    intro i hi
    obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h:3≤D.k i
    ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
   exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3≤D.k i)))
  have h:=D.ARc
  have nc:(cost D:ℤ)=(D.Mg:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at h ⊢;omega
  rw[nc]
  obtain ⟨_,_,neg,_⟩:=input
  by_contra! RA
  apply neg
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear * - RA tags
  omega
 have C2Y:=input.C2Y
 have high:=input.high49
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=IEH D
 obtain ⟨tp,oI⟩:=JsU D
 have width:=Mrh (r:=1) (U:=1) f fc tp oI ct (JpI D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have Yw:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have Kw:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.ARc
 have nc:(cost D:ℤ)=(D.Mg:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((Px (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=vP.AAA.u7o (D:=D) (tP:=1) (by simp)
  have:=(Aiy D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have KG:4300000000000+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - LL
  split_ifs at LL<;>omega
 have base:4300000000000≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - KG pos
  omega
 have O7:=S7s (cost D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (AYU D).card ℓ (off s).card (OB C2Y)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) Kw Yw (by exact_mod_cast Bv8) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (OB tail) dg base
 have Bme:=SkT (cost D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (AYU D).card XC (off s).card
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (Jmo D))) Kw Yw (Int.natCast_nonneg _) (Int.natCast_nonneg _) (OB tail) dg (by clear * - tail dg;omega) (OB sh) δ pos gl KG
 have Nr:XC=0∨4*XC+cost D≤318675+2*D.n3:=by
  have h:=SGy D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=SkU (cost D) D.n0 D.n1 D.n3 (Px (D.gj 2)).natDegree (AYU D).card XC δ
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (Jmo D))) Kw (OB tail) dg (OB tail) uju (OB sh) (by exact_mod_cast Nr) pos gl ((160*XC-(160*ℓ+8*D.n0):ℕ):ℤ) (by omega) (OB quarter) (OB LI) LL
 obtain ⟨tlo,thi,res,lim,time⟩:=O7
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_,.inl rfl⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨OB tlo,by exact_mod_cast thi,by decide,by decide,by decide,by decide,OB tlo⟩
 ·rw[JsT,natDegree_one,u9D]
  clear * - res
  omega
 ·rw[natDegree_one,u9D];exact_mod_cast lim
 ·rw[natDegree_one,u9D];exact_mod_cast time
 ·obtain ⟨j,X7⟩:=u8O (cost D) (318675+(D.n3:ℤ)) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 XC 0 0 (by simpa only [mul_zero,add_zero,zero_add,sub_zero] using Bme)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using X7⟩
 unfold Ijs
 simp only[mul_zero,add_zero]
 obtain ⟨g13,g14,g15⟩:=gate
 refine ⟨by exact_mod_cast g13,?_,by exact_mod_cast g15⟩
 by_cases zg:160*XC-(160*ℓ+8*D.n0)=0<;>
  simp only[zg,Int.natCast_eq_zero,if_pos,if_neg] at g14 ⊢<;>exact_mod_cast g14
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainPrice60

section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→K[X]} {ℓ:ℕ} {s:Ra D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem SCi {XC:ℕ} (K6:XC≤D.n0) (quarter:4*ℓ≤D.n0+300)
 (ct:AYY D) (Kw:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (AGy:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (AA0:∀y∈U,1476660≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+XC+YX D 1)
 (many:59000000000≤U.card)
 (ok:DPb s 1 1 1 0 0 ℓ)
 (t:Yx s) (fc:t.C0.derivative=0)
 (pr:uu9 (cost D) (318675+D.n3) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 XC 0 0):
 ∃ (V:Finset RatK) (A a:Nd K) (_:BmL d D.f1 D.f0 A a 1300 V)
    (k:AmD D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    CiQ D 1 1 1 XC k.P k.Q∧k.D1c XC ((((160*XC-(160*ℓ+8*D.n0)):ℕ):ℝ)/20):=by
 obtain ⟨V,sv,num,A,a,Abh,ad,bd⟩:=G3w N NL ct Kw inj deg graph AGy many ok
 obtain ⟨T,ts,n,tracked⟩:=Abh.clean
 have M5:=M6D inj
 obtain ⟨Ws,ys,cy,ys'⟩:=ABT M5 (ts.trans sv)
 have ZU:72000000≤Ws.card:=by omega
 let R:=fun i:↥Ws=>μ (P i)
 let S:=fun _:↥Ws=>μ (1*1:K[X])
 let y:=fun i:↥Ws=>ψ (R i)/ψ (S i)
 have sn (i:↥Ws):S i=1:=by simp[S]
 have up (i:↥Ws):
    y i=BU8 K L (φ (P i))∧
    V(y i) (a.map μ)≠0∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i)∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   Iix (p:=P i) (q:=1*1) N NL (by simp) (by simp) (JrH N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>Abh.oI.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.AUJ.thi
 obtain ⟨c⟩:=LSc gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤373602 from Nat.add_le_add_right tu 2)
 have qn (i:↥Ws):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Ws):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Ws):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (M5 (ys i.property) (ys j.property) ((BU8 K L).injective e))
 have sh:=c.assemble Abh.oI.gn Abh.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=IEH D
 obtain ⟨tp,oI⟩:=JsU D
 have costs:=IDX (r:=1) (U:=1) ct Kw t fc tp oI (JpI D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=M1q inj deg graph AGy
 obtain ⟨h,_⟩:=M1J (limit:=0) (AFp:=cost D) (MO:=318675+D.n3) (ℓ:=XC) NL gr ct s Kw (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys ZU (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,O1,inc⟩:=(mass j (ys hj)).2
      have RA:=M1A D A sz Kw O1
      have part:(∑i∈A,uma D i)≤∑i∈uff D (P j) 1 1,uma D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,uma D i)=∑i∈A,uma D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi AOM
        have k:D.k i=0:=by by_contra h;exact AOM (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[uma,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - RA part
      omega) costs
    (by rw[natDegree_one,u9D,JsT];exact pr) ok.AUJ c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=LS7 gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤373602 from tu.trans (by decide))
 have Q4:=v.assemble Abh.oI.gn Abh.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=LXS t ct Abh e
 have hc:=(JjQ ct 0).2.2.1
 have fn (i:↥Ws):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply HW5 (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←urU]
   exact (_root_.map_ne_zero _).mpr (JrH N (graph i (ys i.property))).2
 have GZI (i:↥Ws):FHZ (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have AwU (i:↥Ws):FnI D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((AA0 i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left K6 _) _))
 have j:CiQ D 1 1 1 XC R S:=by
   have Qw:∃G:L[X],G∣μ 1∧G∣μ (EuclideanDomain.gcd 1 (D.gj 0))∧∀i,∃XP M:L[X],IsCoprime (μ 1) XP∧IsCoprime (μ 1) M∧
      XP^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,Qw,fun i=>by rw[map_one];exact one_dvd _⟩
   ·intro i
    have sig:=M5G (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (AA0 i (ys i.property))
    simp only[Axz,target_eq,u0n]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 have Pe:v.e=14→∃Q:L[X],(A.map μ).coeff 14=Q^2:=by
  intro Zl
  apply ucH.uco.ufD.EsE
  have fd:=(natDegree_map_eq_of_injective mi _).symm.trans_le ct.fc
  have ad:=(natDegree_map_eq_of_injective mi _).symm.trans v.gd
  rw[coeff_map,coe_mapRingHom,derivative_map,ucH.LJX Abh.oI D.uhq fd (e.trans Zl.le) ad,Polynomial.map_zero]
 let k:AmD D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ):=⟨Ws,by omega,R,S,v,⟨Q4,ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,AwU,GZI,
    one_ne_zero,ct,Kw,Pe⟩
 refine ⟨V,A,a,Abh,k,j,?_⟩
 by_cases l:160*XC≤160*ℓ+8*D.n0
 ·exact Or.inl (by rw[Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div])
 right
 refine ⟨⟨rfl,?_⟩,ℓ,?_,?_⟩
 ·intro n nk i h
  change Axz R S (ugi.target D) (DE4 D) (some (jJ n)) i=1 at h
  have UZ:(μ (P i)).eval (jJ n)=ι (D.y n):=by
   by_contra KG;rw[Axz,sn i,ugi.target_eq,eval_one,mul_one] at h;change (if (μ (P i)).eval (jJ n)=ι (D.y n) then DE4 D (jJ n) else 0)=1 at h;rw[if_neg KG] at h;exact Nat.zero_ne_one h
  change AhP 1048575 (4*1048575+cost D) 4 (D.f1.map μ) R S (some (jJ n)) i=0
  have yes:=SD0 ct (P i) (graph i (ys i.property)).1 n nk UZ
  simpa only [AhP,Push.up,Push.dn,sn,R] using yes
 ·rw [Nat.cast_sub (by omega)]
  push_cast
  have q:(4:ℝ)*ℓ≤D.n0+300:=by exact_mod_cast quarter
  linarith only[]
 intro i
 have s0:=SQS (D:=D) (P i) ℓ (AGy i (ys i.property))
 change (1476660:ℝ)-ℓ≤∑j:I,((Axz R S (ugi.target D) (A7O D 1) (some (jJ j)) i:ℝ)+
   (Axz R S (ugi.target D) (DE4 D) (some (jJ j)) i:ℝ))
 simpa only [Axz,sn,R] using s0
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Yx.AUq.ATM.AeS
namespace Wz
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:AEP RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi vP.AAA.Reduced.Equiv
open ube uhr vP.AAA.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→K[X]} {ℓ:ℕ} {s:Ra D}
local notation "τ" => (fun y:K=>φ (P y))
theorem Rjk {XC:ℕ} (K6:XC≤u0P D) (δ:ℤ) (pos:0≤δ) (gl:2*(XC:ℤ)≤(D.n0:ℤ)+δ)
 (ct:AYY D) (Kw:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (AGy:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (AA0:∀y∈U,1476660≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+XC+YX D 1)
 (many:59000000000≤U.card)
 (input:ui1 s) (le:ℓ≤D.n0) (Bv8:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (LI:4*(ℓ:ℤ)+δ≤D.n0+300)
 (KG:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707∧(D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=utq ct input le Bv8 quarter K6 δ pos gl LI KG
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.us7 K
 obtain ⟨dL,NL⟩:=FifthJet.us7 L
 obtain ⟨V,A,a,Abh,k,sd,Ahe⟩:=SCi N NL (K6.trans (Jmo D)) quarter ct Kw inj deg graph AGy mass AA0 many ok t fc pr
 obtain ⟨H,M⟩:=IEH D
 obtain ⟨tp,oI⟩:=JsU D
 exact k.RWC (limit:=0) NL Ahe sd (fun he=>AmD.IB8 k t Abh he)
  t fc tp oI (JpI D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.AUJ
  (by rw[u9D];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,u9D,JsT];exact gate)
theorem R9f (ct:AYY D) (Kw:∀i,D.k i≤3)
 (input:ui1 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (XP:Finset I) (low:∀i∈XP,D.k i=0) (le:ℓ≤XP.card) (On:2*ℓ≤XP.card) (sm:XP.card≤D.n0) (Bv8:2*ℓ≤D.n0+2) (quarter:4*ℓ≤XP.card+300)
 (AGy:∀y∈U,1479061≤((uff D (P y) 1 1)\XP).card+(ℓ+2401))
 (EH9:∀y∈U,uzw D (uff D (P y) 1 1))
 (many:59000000000≤U.card):
 349856128000000-1100000000*((D.Mg:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707∧(D.n0:ℤ)-((D.n0:ℤ)-XP.card)≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-XP.card):=by
 have n:=D.ARc
 have nc:(cost D:ℤ)=(D.Mg:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 --Keep the count of omitted zero-order ON in the scalar CRW.
 let ABn:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:ABn.card=D.n0:=by unfold n0;rfl
 have inside:XP⊆ABn:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(ABn \ XP).card=D.n0-XP.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let XC:=min (u0P D) (ℓ+(D.n0-XP.card))
 have K6:XC≤u0P D:=min_le_left _ _
 have gl:2*(XC:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-XP.card):=by
  have k:XC≤ℓ+(D.n0-XP.card):=min_le_right _ _
  clear * - k On sm
  omega
 have AZG (y:K) (hy:y∈U):
   1476660≤(uff D (P y) 1 1 \ ABn).card+XC:=by
  let A:=uff D (P y) 1 1
  have cover:A \ XP⊆(A \ ABn)∪(ABn \ XP):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈ABn
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1479061≤(A \ XP).card+(ℓ+2401):=AGy y hy
  have k:1476660≤(A \ ABn).card+u0P D:=(EH9 y hy).1
  change 1476660≤(A \ ABn).card+XC
  unfold XC
  clear * - bound h k
  omega
 exact lt_of_not_ge (Rjk (ℓ:=ℓ) K6 ((D.n0:ℤ)-XP.card) (by omega) gl ct Kw inj deg graph
   (fun i hi=>(AGy _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   EH9 (fun y hy=>by rw[one_mul];exact (AZG y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) Bv8 (by clear * - sm quarter;omega) (OB quarter))
end urt
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainClose60

section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem O2 (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤(W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem Ay6 (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=O2 W T w (d+1) h
  nlinarith only[a,b]
theorem CxO (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact Ay6 _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem Oo2 (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem OfW (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659389*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def Frp (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,362279250,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 DP2:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 Bjw:j≤n1
 Lpz:2074000≤reg+n3
 BNZ:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1476660+303512000
theorem B43 {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.BNZ
 omega
private theorem LR (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r∧
 10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r<
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
/--The level already controls the number of active ON. -/
theorem MyE {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.BNZ
 have many:=h.many
 have lo:=(LR F n j r reg n3 many).2
 omega
theorem OVb {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*n3≤
    3*(362279250+1)*100050*F+
    2500000*((3*(362279250+1)*11150*11151-11149*11150*11151)*n+
             (3*(362279250+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (BQh 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575)<
 Fintype.card (Col (Frp F n j r reg n3)):=by
 have c:=CxO (Frp F n j r reg n3)
 simp only[Frp] at c ⊢
 have AUJ:=MyE h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,Lpz,h9⟩
 obtain ⟨_,hhi⟩:=LR F n j r reg n3 h56
 have Abb:1048575*2790≤level F n j r reg n3+362279250*r+20000*k+1:=by linarith only[a,hhi]
 have mw:=u2u 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575 Abb
 linarith only[c,mw,a,hhi,h4,AUJ,Lpz,h1,show r≤10933 by omega,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ udR
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
variable {D:Mt}
set_option maxHeartbeats 2000000
open Wz
def G1O (D:Mt):Prop:=
 349856128000000-1100000000*((D.Mg:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      (4300000000000+(if D.n0≤2000 then 0 else 290000000000))+20000000*(B9K D 1 1 1:ℤ)+1000*udI.AOj.BNY D 1 1 1 0 D.n0 8
def LVb (D:Mt):Prop:=G1O D∨Jik D
def u9v:Prop:=
 ∀{D:Mt} {s:Ra D},unx s→LVb D
def H9d (D:Mt) (c:ℕ):Prop:=
 349856128000000-1100000000*((D.Mg:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707∧c≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(B9K D 1 1 1:ℤ)
theorem CR6.uC80 (ar:CR6 D) (l c:ℕ) (ps:G1O D∨H9d D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (AOE:u1b a B) (L5:uxU a l c):
  ∃s:ℤ,udI.AOj.IDL D (2*(l+2401)) s (B-8201)∧
   udI.AOj.rate D 1 1 1 0 (l+2401) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=L5
 have ht:=ar.ok.2
 have hx:uhK D 0=0:=by unfold uhK;omega
 have ZJ:=ar.ZJ
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  AOE.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold udI.AOj.IDL udI.AOj.KG udI.AOj.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=ByU D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 obtain ⟨ub,dec⟩:=Ibc D c sm
 rcases ps with ps|ps
 · unfold G1O at ps
   clear * - ps ka sm ia dec ub
   split_ifs at ps ka<;>omega
 unfold H9d at ps
 clear * - ps ka sm ia dec ub cc
 split_ifs at ps ka<;>omega
theorem IB7 (FHo:u9v) {D:Mt} (ct:AYY D) (Kw:∀i,D.k i≤3) (rt:G1R D)
  (U:Finset K) (P:K→K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (AGy:∀y∈U,1479061≤((uff D (P y) 1 1)\C).card+(l+2401))
  (EH9:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:uvC l C.card B):
  U.card≤B:=by
 obtain ⟨⟨AVr,leB,a,tk,L5⟩,ofr⟩:=ok
 by_cases A3R:Jik D
 ·obtain ⟨s,q,ok⟩:=S7t l C.card A3R sm (ofr (by have:=A3R.2.1;omega))
  have PR:=tk.1
  exact (SNF ct Kw U P inj deg graph _ (by omega) C loC AGy _ _ q ok sm).trans (by omega)
 have PR:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:CR6 D∧(G1O D∨H9d D C.card):=by
  rcases side with t|t
  ·exact ⟨CR6.g47 t.1 t.2,Or.inl ((FHo t).resolve_right A3R)⟩
  refine ⟨CR6.ab47 t,Or.inr ?_⟩
  have qq:=L5.1
  have h:=L5.2.1
  have p:=urt.R9f (ℓ:=l) ct Kw t inj deg graph C loC (by omega) h sm (by omega) (by omega) AGy EH9 many
  unfold H9d
  clear * - p
  split_ifs at* <;>omega
 obtain ⟨s',q,b⟩:=pair.1.uC80 l C.card pair.2 sm tk L5
 refine le_trans (SNE ct Kw U P inj deg graph _ C loC AGy _ _ q b sm (by omega)) ?_
 omega
theorem SkR (FHo:u9v):Ms8:=by
 intro u g U P Az low oY many FJ7 AMp
 have Kw:g.WF≤5671550:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=AMp j hj
  have ar:CR6 d.D:=by
   rcases t with t|t
   ·exact CR6.g47 t.1 t.2
   exact CR6.ab47 t
  have ht:=ar.Kw
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.Jjm g low Kw
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=AMp z hz
 have ct:=N47.Jjj d (c z cz)
 have AwS (y:K) (hy:y∈U):
   (P y).natDegree≤1048575∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0)∧
   1479061≤((uff d.D (P y) 1 1)\(∅:Finset I)).card+2401:=by
  obtain ⟨e,_,_⟩:=AMp y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.AV0.trans ((oY z y).trans e.AV0.symm)
  refine ⟨e.D.Azg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold Mt.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold Mt.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.G1a e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.BSG i hi,e.Atw,d.Atw,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476660≤e.D.Az.card:=e.D.A5a
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have Gee:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=AMp y (sub hy)
  refine Jmp d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.ARs];exact e.D.A5a
  ·rw[d.weight,d.orders];exact FJ7 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.ARs] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.BSG i hi,e.Atw,d.Atw,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=IB7 FHo ct ds ⟨s,side⟩ V P inj (fun y h=>(AwS y (sub h)).1)
  (fun y h=>(AwS y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(AwS y (sub h)).2.2)
  Gee (by simp) _ (JsS (by simp) (by simp) (by simp))
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
open ube ubQ ubQ.ub2 ubQ.ub2.Wz
attribute [local irreducible] LY
open ubQ.ub2.ugW (A19 ALf BPA)
variable {U:Finset K} {P S:K→K[X]} {r t u g:K[X]} {ix XC:ℕ}
section
open ucl
noncomputable def ukt (D:Mt) (r t u:K[X]):ℕ:=
 B9K D r t u+(u.natDegree+9*t.natDegree)
def upa (D:Mt) (r t u:K[X]) (i:ℕ):Prop:=
 Price72 ((D.Mg:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ukG t)∧
 ((D.n0:ℚ)+D.n1+D.n3≤24100∧(D.n0:ℚ)+D.n1≤20272∧
 ((D.Mg:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)≤348500∧
 3*((D.Mg:ℚ)-5242874)+5*((D.n0:ℚ)+D.n1)+4*i≤1048577)
def IEQ (t n m v db dt du ix back j l g:ℤ):Prop:=
   1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0∧
   -1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0
def Jie (t n m v db dt du ix back j l g:ℤ):Prop:=
   1297420809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0∧
   -1796451190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0
def Jid (t n m v db dt du ix back j l g:ℤ):Prop:=
   1400165366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0∧
   -1711386633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem upa.AoU (ac:upa D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.1.span,by exact_mod_cast ac.1.few⟩
theorem Idl (D:Mt):
 ((udI.AOj.BNY D 1 1 1 0 D.n0 8:ℤ):ℚ)=
 Atz ((D.Mg:ℚ)-5242874) D.n0 D.n1 D.n3 (B9K D 1 1 1):=by
 have hz:YX D 1=0:=by simp[YX]
 unfold udI.AOj.BNY
 simp only[if_true,if_false,if_neg (show ¬((8:ℤ)=11∧42000<udI.AOj.KG D) by omega),if_pos (show (8:ℤ)=8 from rfl),hz,natDegree_one,Atz]
 rw[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 ring
theorem upa.RA (ac:upa D 1 1 1 0):LVb D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 by_cases BKK:uwb D≤0
 ·left
  unfold G1O
  unfold uwb at BKK
  split<;>omega
 right
 refine ⟨lt_of_not_ge BKK,?_⟩
 simp only[ukt,natDegree_one,mul_zero,add_zero,Nat.sub_zero] at p
 rcases p with h|⟨size,lo,hi⟩
 ·exfalso
  apply BKK
  unfold uwb
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[Idl]
  linarith only[h]
 unfold uwb
 refine ⟨by exact_mod_cast size,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[Idl]
  linarith only[lo]
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast;rw[Idl]
 linarith only[hi]
structure Fkv (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  IEQ ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fkv.AoU (ac:Fkv D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
structure Fkx (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jie ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fkx.AoU (ac:Fkx D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
structure Fkw (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jid ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fkw.AoU (ac:Fkw D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU

def Jif (t n m v db dt du ix back j l g:ℤ):Prop:=
   1212568589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0∧
   -1969287410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j≤0
structure Fky (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jif ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fky.AoU (ac:Fky D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
def Jig (t n m v db dt du ix back j l g:ℤ):Prop:=
   1121378446107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0∧
   -2058766193892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0
structure Fkz (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jig ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fkz.AoU (ac:Fkz D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem Py (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2058766193892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0:=by
 linarith

def Jii (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1138420028699520-3561182000*t-98640400*(back+Ov)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0∧
   -1897992771300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0
structure Fk1 (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jii ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem Fk1.AoU (ac:Fk1 D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem Q1 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (jm:j≤m) (Lx:du+9*dt≤back)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1897992771300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0:=by
 linarith

def Jij (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1158660752809984-3629052800*t-97132160*(back+Ov)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0∧
   -1877922927190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0
structure Fk2 (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jij ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem Fk2.AoU (ac:Fk2 D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem Q3 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1877922927190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0:=by
 linarith

def IjG (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1212561666844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*Ov<0∧
   -1969294333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0
structure FkI (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  IjG ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem FkI.AoU (ac:FkI D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem P5 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1969294333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0:=by
 linarith

def IjH (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1297404606696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*Ov<0∧
   -1796467393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0
structure FkJ (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  IjH ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem FkJ.AoU (ac:FkJ D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem P6 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1796467393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0:=by
 linarith

def IjI (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1212554556110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*Ov<0∧
   -1969301443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0
structure FkK (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  IjI ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem FkK.AoU (ac:FkK D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem P7 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1969301443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0:=by
 linarith

def IjJ (t n m v db dt du ix back j l g Ov:ℤ):Prop:=
   1247151687820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*Ov<0∧
   -1846400312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0
structure FkL (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  IjJ ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g (ukG t)
theorem FkL.AoU (ac:FkL D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem P8 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1846400312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0:=by
 linarith

def Jih (t n m v db dt du ix back j l g:ℤ):Prop:=
   1328643009190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0∧
   -1853415870809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0
structure Fk0 (D:Mt) (r t u:K[X]) (i:ℕ):Prop where
 base:upa D r t u i
 work:t≠0→∀ l g:ℕ,l≤D.n0→g≤r.natDegree→
  ¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515→
  Jih ((D.Mg:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (YX D t) l g
theorem Fk0.AoU (ac:Fk0 D r t u i):
  150*r.natDegree+220*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.AoU
private theorem Q0 (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1853415870809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0:=by
 linarith

private theorem Pq (t n m v db dt du ix back j l g:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0)
 (Lx:du+9*dt≤back) (KG:0< -1969287410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j) (ln:0≤l) (gm:g≤db):
 1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0:=by
 linarith only[span,Ay6,low,rg,n0,u0,jt,h,Lx,KG,ln,gm]

private theorem Po (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1796451190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0:=by
 linarith

private theorem Pn (t n m v db dt du ix back j:ℚ)
 (span:150*db+220*dt+90*n+183*ix≤1640000)
 (Ay6:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348500) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1698485929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1711386633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0:=by
 linarith

theorem Dme (ac:upa D r t u i):
 ((udI.AOj.BNY D r t u i D.n0 11:ℤ):ℚ)=Afr ((D.Mg:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (YX D t):=by
 have sm:D.n0+D.n1+D.n3≤24100:=by exact_mod_cast ac.2.1
 have ba:udI.AOj.KG D≤42000:=by unfold udI.AOj.KG;omega
 unfold udI.AOj.BNY
 rw[if_neg (show ¬((11:ℤ)=11∧42000<udI.AOj.KG D) from fun h=>not_lt_of_ge ba h.2),if_neg (by decide:(11:ℤ)≠8)]
 unfold Afr ukt
 rw[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 congr 1<;>ring
set_option maxHeartbeats 14000000 in
theorem upa.uDdK (ac:upa D r t u i) (tn:t≠0) (b72:ukG t≤50*udI.AOj.Cx3 D t):
 Fkv D r t u i∨Fkx D r t u i∨Fkw D r t u i∨Fky D r t u i∨Fkz D r t u i∨Fk0 D r t u i∨Fk1 D r t u i∨Fk2 D r t u i∨FkI D r t u i∨FkJ D r t u i∨FkK D r t u i∨FkL D r t u i:=by
 have hx0 (l g:ℕ) (no:¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515): -344706128000+1100000*((D.Mg:ℤ)-5242874)+20000*((ukt D r t u:ℤ)+ukG t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*YX D t+udI.AOj.BNY D r t u i D.n0 11-8100000*l+12000000*g≤0:=by
  unfold udI.AOj.uij B9K at no
  clear * - no b72
  unfold ukt B9K
  generalize ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)=q1,u.natDegree=q2,t.natDegree=q3,r.natDegree=q4,YX D t=q5,udI.AOj.BNY D r t u i D.n0 11=q6,udI.AOj.Cx3 D t=q7,ukG t=q8 at no b72 ⊢
  omega
 rcases ac.1.uCDv (YX D t) (by positivity)
   (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t) with gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold IEQ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jie
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Po _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jid
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Pn _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 · have work (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
     (no:¬udI.AOj.uij D r t u i (2401+l+YX D t) g 515):
     1212568589236608-3807119600*((D.Mg:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)-2173094689*(D.n0:ℚ)-3814346440*(D.n1:ℚ)+4687838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-2808313920*(t.natDegree:ℚ)+3900294720*(u.natDegree:ℚ)-7454009600*(i:ℚ)-17745870769*(YX D t:ℚ)-12200000000*(l:ℚ)+20840000000*(g:ℚ)<0∧
     -1698485929350144+3601720800*((D.Mg:ℚ)-5242874)-80038240*(ukt D r t u:ℚ)+8753350682*(D.n0:ℚ)+34526071400*(D.n1:ℚ)+12915231162*(D.n3:ℚ)-7225152160*(r.natDegree:ℚ)-6883288640*(t.natDegree:ℚ)-3521682560*(u.natDegree:ℚ)+8003824000*(i:ℚ)-10525441118*(YX D t:ℚ)≤0:=by
    have p:=Price72.work ac.1 (YX D t) l g (by positivity)
      (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
      (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
    have x:=hx0 l g no
    have h:=Int.cast_le (R:=ℚ) |>.mpr x
    push_cast at h
    rw[Dme ac] at h
    exact ⟨gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h,(p h).2⟩
   by_cases AGy:(-1969287410763392+4192880400*((D.Mg:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)+9626905311*(D.n0:ℚ)+38273924120*(D.n1:ℚ)+12287838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-8013060320*(t.natDegree:ℚ)-4099705280*(u.natDegree:ℚ)+9317512000*(i:ℚ)-4234141329*(YX D t:ℚ)≤0)
   · right;right;right;left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     unfold Jif
     exact ⟨(Int.cast_lt (R:=ℚ)).mp (by push_cast;exact (work l g lm gm no).1),
            (Int.cast_le (R:=ℚ)).mp (by push_cast;exact AGy)⟩
   · left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     have p2:=(work l g lm gm no).2
     unfold IEQ
     refine ⟨?_,?_⟩
     · apply (Int.cast_lt (R:=ℚ)).mp
       push_cast
       exact Pq _ _ _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
         (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
         (by positivity) (by exact_mod_cast ulf D tn) p2
         (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega))
         (lt_of_not_ge AGy) (by positivity) (by exact_mod_cast gm)
     · apply (Int.cast_le (R:=ℚ)).mp
       push_cast
       exact p2
 ·right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jig
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Py _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jih
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Q0 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jii
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Q1 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega)) p2
 ·right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold Jij
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact Q3 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold IjG
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact P5 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold IjH
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact P6 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;right;right;right;right;right;left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold IjI
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact P7 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right;right;right;right;right;right;right;right;right;right;right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (YX D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[Dme ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold IjJ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact P8 _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
end
section
open ug2
section
theorem Rtq {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:IEQ ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+220*dt+90*n+183*ix≤1640000) (few:n≤15000) (ZU:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (A9H:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (BXI:10000*(w-1048574+4*(a+dt+ix))+40500*1476660+9500*v≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=OB shape
 obtain ⟨hlo,_⟩:=LR F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have BSh:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=OB wf
  have h1:=Int.ofNat_le.mpr A9H
  push_cast at h1
  linarith only[h1,h0]
 have BiW:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have BiY:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,OB sm,OB sm,h56,jm,ZU,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=OB jm
  have hq0:(0:ℤ)≤q:=by positivity
  have Tj:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1476660+303512000:=by
   linarith only[p2,BSh,hbk,BiW,BiY,hmZ,hq0,Tj]
  exact_mod_cast this
 ·have CMg:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476660+9500*v≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=OB wf
   have h1:=Int.ofNat_le.mpr BXI
   push_cast at h1
   linarith only[h1,h0]
  have B6j:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have COi:(q:ℤ)≤dt:=by exact_mod_cast gg
  have CMf:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,BSh,hbk,BiW,BiY,CMg,B6j,COi,CMf]
  exact_mod_cast this
end
noncomputable section
namespace uc7
variable (a:uc7)
def CBD (k:List L):=a.d.keys.filter fun j=>j.length<k.length∧
 ∀P:L[X],Arq k P→Arq j P
def AK1 (k:List L):=scale (a.d.wt k)
def Bus (y:K):=a.d.keys.filter (a.Agw y)
def ugd (y:K):=∑j∈a.Bus y,a.AK1 j
theorem Otb {y:K} {k:List L} (h:a.Agw y k):
 (a.Bus y).filter (fun j=>j.length<k.length)=a.CBD k:=by
 ext i
 simp only[Bus,CBD,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem LKV {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.Agw i k) (g:a.Agw j k):
 (a.CBD k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[CBD])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem uoA (x:L):a.CBD [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem DnD (y:K):a.AFp y≤5*a.ugd y:=by
 rw[points,ugd,Bus,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>Oo2 _
theorem DZY {y:K} (h:a.cnt y y≤0):a.ugd y=0:=by
 have g:a.Bus y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.LKV m s s
  omega
 simp only[ugd,g,Finset.sum_empty]
def uf3 (t:ℕ):=∑j∈a.d.keys,Fintype.card (AN2 (a.AK1 j) t)
theorem DEB (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (AN2 (a.AK1 j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (AN2 (a.AK1 j) t)≤3*(t+1)*(a.AK1 j*(a.AK1 j+1)):=by
  have:=EOe (a.AK1 j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (AN2 (a.AK1 j) t))
     ≤2500000*(3*(t+1)*(a.AK1 j*(a.AK1 j+1))):=Nat.mul_le_mul_left _ h1
   _=3*(t+1)*(2500000*(a.AK1 j*(a.AK1 j+1))):=by ring
   _≤3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (OfW _ (a.d.unit j hj))
   _=3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem LKx (t:ℕ):2500000*(6*a.uf3 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.DEB t hj
theorem SmZ {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.DEB 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.AK1 k=14100:=by unfold AK1 scale;rw[hw]
 have A5C:=uk8 14100 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
theorem SmL {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 AL1.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.DEB 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.AK1 k=20000:=by unfold AK1 scale;rw[hw]
 have A5C:=uk8 20000 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,A5C]
def ulr (v:Option L) (f g:List L→ L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.CBD k).card,∑j∈a.CBD k,a.AK1 j,a.AK1 k⟩
theorem Dah {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.ulr v f g k).atZ z)
    (a.CBD k).card (∑j∈a.CBD k,a.AK1 j) (a.AK1 k))
 (UZ:∀k∈a.d.keys,a.Agw i k→(X:L[X])^((a.CBD k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.ugd i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.Bus i).card)
 apply ug2.path a.AK1 List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.Bus i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.Otb s]
 exact ⟨ok _ m,UZ _ m s⟩
end uc7
namespace udI.AOj
variable {M:Finset L} {ABn:Finset I} (b:AOj U D P S r t u g ix ABn)
variable (w:CMA M U D P S r t u g)
section
def vA (D:Mt) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=>D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
def uko (D:Mt):Finset I:=
 Finset.univ.filter fun i=>D.k i=3
def ugf (D:Mt) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=>D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem uv0 (D:Mt) (t:K[X]):(ugf D t).card+YX D t=D.n1:=by
 unfold ugf YX Mt.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev Dnm (M:Finset L):Type:=
 (Σ v:AB9 M,(b.d v.val).d.keys) ⊕ (ABn ⊕ vA D t)
variable (f h:Option L→List L→ L[X]) (Kc Kl:I→K)
def usy (M:Finset L):b.Dnm M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 11150)
   (fun i=>Apu (x i.val) (ι (Kc i.val)) (ι (Kl i.val)) 20000))
theorem RjV (M:Finset L):
 ug2.BF4 362279250 (b.usy f h Kc Kl M)=
   (∑v∈AB9 M,(b.d v).uf3 362279250)+
   ABn.card*Fintype.card (AN2 11150 362279250)+
   YX D t*Fintype.card (AN2 20000 362279250):=by
 rw[ug2.BF4,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:AB9 M) (y:(b.d x.val).d.keys),(b.usy f h Kc Kl M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).AK1 y.val:=fun _ _=>rfl
 have h2:∀(a:ABn),(b.usy f h Kc Kl M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:vA D t),(b.usy f h Kc Kl M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(vA D t).card=YX D t:=rfl
 rw[hJ]
 have hL:(∑x_1:AB9 M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (AN2 ((b.d x_1.val).AK1 x_2.val) 362279250))=
   ∑v∈AB9 M,(b.d v).uf3 362279250:=by
  rw[←Finset.sum_coe_sort (AB9 M) (fun v=>(b.d v).uf3 362279250)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (AN2 ((b.d i.val).AK1 k) 362279250))
 rw[hL]
include w
theorem O4D (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i≤3):
 2500000*(6*(∑v∈AB9 M,(b.d v).uf3 362279250))+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*D.n3≤
  3*(362279250+1)*100050*b.AUJ M:=by
 let BMP:=3*(362279250+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(362279250+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have CPO:R⊆AB9 M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have CMq:R3⊆AB9 M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have AYr:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=AaR (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>AaR (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko Mt.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=US i;omega
 have COe:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>AaR (Option.some.inj g))).trans h3c
 have CPS:BMP*(regular D).card=∑v∈AB9 M,if v∈R then BMP else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr CPO,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have CMw:C3*D.n3=∑v∈AB9 M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr CMq,Finset.sum_const,COe,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈AB9 M,(b.d v).uf3 362279250))+BMP*(regular D).card+C3*D.n3≤_
 rw[AUJ,CPS,CMw,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp AYr hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.Ya i hi
  exact (b.d _).SmZ mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.A00 i (cl i (by omega))).1 hk3
   exact (b.d _).SmL mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).LKx 362279250
theorem utq (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (US:∀i,D.k i≤3) (zn:ABn.card=D.n0)
 (a:Range (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=Frp (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
 ug2.BF4 B.T (b.usy f h Kc Kl M)+
  Fintype.card (BQh 2790 (B.W+362279250*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply OVb a
 dsimp only[Frp]
 rw[b.RjV,zn]
 have sv:=b.O4D w cl US
 have htn:=uk8 11150 362279250 (by decide)
 have htj:=uk8 20000 362279250 (by decide)
 have hn:6*(D.n0*Fintype.card (AN2 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(362279250+1)):=by
  calc 6*(D.n0*Fintype.card (AN2 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))
      =D.n0*(6*Fintype.card (AN2 11150 362279250)+(11150-1)*11150*(11150+1)):=by ring
    _=_:=by rw[htn]
 have hj:6*(YX D t*Fintype.card (AN2 20000 362279250))+YX D t*((20000-1)*20000*(20000+1))=YX D t*(3*20000*(20000+1)*(362279250+1)):=by
  calc 6*(YX D t*Fintype.card (AN2 20000 362279250))+YX D t*((20000-1)*20000*(20000+1))
      =YX D t*(6*Fintype.card (AN2 20000 362279250)+(20000-1)*20000*(20000+1)):=by ring
    _=_:=by rw[htj]
 linarith only[sv,hn,hj]
theorem SMV
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (Kc i))∧h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈regular D):∃j,b.usy f h Kc Kl M j=
 Apu (x i) (ι (Kc i)) (ι (Kl i)) 14100:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.Ya i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.AK1,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem SMN
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (Kc i))∧h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usy f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.A00 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.AK1,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem SMF
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (Kc i))∧h (some (x i)) [y D i]=C (ι (Kl i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050≤k∧∃j,b.usy f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) k:=by
 have mi:some (x i)∈AB9 M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.oD (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.A00 i ht).2 h1
 refine ⟨(b.d (some (x i))).AK1 [y D i],by unfold uc7.AK1 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem SL7 (i:I) (hi:i∈ABn):
 ∃j,b.usy f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem SLi (i:I) (hi:i∈vA D t):
 ∃j,b.usy f h Kc Kl M j=Apu (x i) (ι (Kc i)) (ι (Kl i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def ukJ (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def u5d (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 11150 v+ukJ (vA D t) 20000 v
def uks (M:Finset L):=(M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem O17 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5d T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5d,uc7.ugd,uc7.Bus,d,ukJ,no] at h
theorem Rg4 (M:Finset L)
 (h:Range (b.AUJ M) D.n0 (YX D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.AUJ M:=by
  unfold AUJ
  rw[B06]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=MyE h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ AaR,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem u47 {T:Finset I} (cost:ℕ) (oD:Finset.univ.image x⊆M):
 (∑v∈M,ukJ T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans oD
 unfold ukJ
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ AaR,smul_eq_mul,mul_comm]
include w in
theorem Rr2 (T:Finset I) (i:K):
 b.APv M i+5*(11150*T.card+20000*YX D t)≤
  5*(b.u5d T i none+∑v∈M,b.u5d T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=AB9 M) fun v _=>(b.d v).DnD i)
 rw[←Finset.mul_sum,B06 M (fun v=>(b.d v).ugd i)] at z
 change b.APv M i≤_ at z
 simp only[u5d,Finset.sum_add_distrib,u47 _ w.oD]
 change _≤5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+11150*T.card+20000*YX D t))
 omega
def umM (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem usx {B:Box} {c:Col B→L} {Kc Kl:I→K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (UZ:A.eval (x i)=ι (Kc i)+z*ι (Kl i))
 (a:Rows (fiber c (some (x i)) z) ((Apu (x i) (ι (Kc i)) (ι (Kl i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,UZ]
 simp[Center.atZ,Apu]
end
section
def uhC {F:Type} [Field F] (z:K→F) (P:K→F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem S7p (z:K→K) (P:K→K[X]) (a b c:K) (v:Option L):
 umM ((uhC z P a b c).map ι) v=
 uhC (fun i=>ι (z i)) (fun i=>umM ((P i).map ι) v) a b c:=by
 cases v<;>simp only[uhC,umM,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem S7o (z:K→L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣uhC z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=uhC z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold uhC
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem Pew (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣umM (P.map ι) none:=by
 by_cases e:P=0
 ·simp[umM,e]
 have ht:=a e
 rw[umM,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem SDc (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣umM (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[umM,e]
 exact (uqU _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (Kc Kl:I→K)
abbrev Dbg (M:Finset L):=Frp (b.AUJ M) D.n0 (YX D t) r.natDegree (regular D).card D.n3
def Jss (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈AB9 M,∀k∈(b.d v).d.keys,(b.d v).Agw i k→
 (X:L[X])^(((b.d v).CBD k).card+1)∣umM A v-(f v k+C z*h v k)
structure CCu (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.Jss f h M i z A
 sub:T⊆ABn
 AhT:∀j∈T,D.k j=0∧(b.d (some (x j))).ugd i=0
 both:∀j∈T∪vA D t,A.eval (x j)=ι (Kc j)+z*ι (Kl j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→L}
theorem M1x
 (p:b.CCu f h Kc Kl M i z A T)
 (check:BG6 (b.usy f h Kc Kl M) c)
 (v:Option L) (hv:v∈AB9 M):
 (X:L[X])^(b.u5d T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).Dah v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5d,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=AaR he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.AhT _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.AhT _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact uc7.blank.DZY (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.AMp i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem S1e (N:B49 L (b.Dbg M)) (m:N.m=2790)
 (p:b.CCu f h Kc Kl M i z A T)
 {c:Col (b.Dbg M)→L}
 (check:BG6 (b.usy f h Kc Kl M) c) (ok:Acf c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (MG:G∣N.MG z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (O1:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.Dbg M).W<b.APv M i+5*(11150*T.card+20000*YX D t+2790*G.natDegree)):
 BfJ c z A=0:=by
 refine Adi N c ok z A G pd MG cu cv O1 M (b.u5d T i)
  (fun x hx e=>ex x (b.O17 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.M1x f h Kc Kl p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.M1x f h Kc Kl p check none (Finset.mem_insert_self _ _)
 have:=b.Rr2 w T i
 rw[m]
 omega
end
section
def HZR (M:Finset L):Prop:=
 Range (b.AUJ M) D.n0 (YX D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem IEj (a:udI D U P S r t u g ix XC) (ct:AYY D)
 (KX:Fkv D r t u ix) (eq:ABn.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476660≤good D P S t i ABn+l+YX D t)
 (no:¬uij D r t u ix (2401+l+YX D t) k 515):
 b.HZR M∧5*(b.Dbg M).W<b.APv M i+5*(11150*l+20000*YX D t+2790*k):=by
 have ps:=KX.work a.tn _ _ lk kg no
 have A9H:=b.DE6 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at A9H
 have wf:5242874≤D.Mg:=by
  have h:=D.ARc
  norm_num[wY] at h
  omega
 have ZU:2074000≤(regular D).card+D.n3:=by
  have a0:D.n0+D.n1≤20272:=by exact_mod_cast KX.base.2.2.1
  have sz:=ByU D
  omega
 refine Rtq (a:=(S i).natDegree) ps wf (ByU D) KX.AoU.1 KX.AoU.2 ZU
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact A9H) ?_ deg
 rw[B47,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open udo (AQc)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (Tg)
def O8a (q:ℕ):AQc:=
 ⟨true,1102,9424658545,146,118,427967,11917276494,(if q=1 then 21339837887 else 36722127111),0,0⟩
theorem Rs2 {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (AYr:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1476660+303512000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476660)≤303512000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp AYr h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have ACa:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at ACa
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem Cqk {Kc Kl:I→K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→K[X]} {Az:K→Finset I}
 (ok:b.HZR M) (z0:Finset I) (z0c:z0.card=D.n0) (AYr:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*362279250)
 (wt:Vi Q wY≤(b.Dbg M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k1:∀i∈ugf D t,4050≤YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→14100≤YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)):
 AFe Kc Kl q E P Az (4580000000000000000*q):=by
 have sz:Vi Q wY≤21500000000:=wt.trans (B43 ok)
 have Ag7:=ok.BNZ
 have h1c:=uv0 D t
 have hd:Vi Q wY+2950*z0.card+10050*(ugf D t).card≤14100*1476660+303512000:=by
  rw[z0c]
  change Vi Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt Ag7 h1c
  omega
 have AOE:AaN Kc Kl q E P Az (4579999999900000000*q):=
  AaN.lineOrder Q 7050 20000 (q*362279250) 21500000000 303512000
   (O8a q) (by rcases hq with rfl|rfl<;>decide+kernel) qn qd ht sz van
   (fun z _=>Rs2 (fun i=>YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i))
    AYr hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>AOE,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.AOj
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitLine60
