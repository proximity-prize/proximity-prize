import ProximityPrize.SubmissionBinaryLower.AuxTransfer63
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] [Infinite L]
variable {I:Type} {P Q:I->L[X]} {p:I->ℕ} {x:L} {f h H:L[X][X]}
theorem JrI (KG:¬AE8 (f.comp (C (C x)+X)) 5):
 ∃T:L[X],T.eval 0=x/\¬X^5∣f.eval T:=by
 let B:=f.comp (C (C x)+X)
 have nz:B≠0:=by
  intro h
  apply KG
  change AE8 B 5
  rw[h]
  intro i j _
  simp
 obtain ⟨m,ord,strict⟩:=Jp8 B nz
 have small:m<5:=by
  by_contra! ZU
  exact KG (G3V B ZU ord)
 obtain ⟨V,eq⟩:=upL B m ord
 have vn:=uxE B V m ord strict eq
 obtain ⟨u,hu⟩:=Infinite.exists_notMem_finset (residue V).roots.toFinset
 have vu:(residue V).eval u≠0:=fun h=>hu (Multiset.mem_toFinset.mpr ((mem_roots vn).mpr h))
 refine ⟨C x+X*C u,by simp,?_⟩
 have ev:(Afb B).eval (C u)=f.eval (C x+X*C u):=by
  simp only [Afb,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,B,eval_add]
 intro h
 rw[<-ev,eq,eval_mul,eval_pow,eval_C] at h
 have v:X^(m+1)∣X^m*V.eval (C u):=(pow_dvd_pow _ small).trans h
 rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,
    coeff_zero_eq_eval_zero,ute,eval_C] at v
 exact vu v
theorem M7b (fd:f.natDegree<=5) (hd:H.natDegree=4)
 (UZ:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (fac:h=C (X^1)*H)
 (q:¬AE8 (f.comp (C (C x)+X)) 5\/¬AE8 (h.comp (C (C x)+X)) 5):
 ABt f 5 P Q p 4\/ABt H 4 P Q p 3:=by
 rcases q with q|q
 .obtain ⟨T,te,no⟩:=JrI q
  have nn:f.eval T≠0:=by intro z;exact no (z ▸ dvd_zero _)
  have td:(f.eval T).rootMultiplicity 0<=4:=by
   by_contra! high
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5<=(f.eval T).rootMultiplicity 0 by omega)
  exact .inl (.inr ⟨T,by rwa [Dm3 _ _ _ fd],by rwa [Dm3 _ _ _ fd],fun i=>by rw[te,UZ]⟩)
 obtain ⟨T,te,no⟩:=JrI q
 right
 apply CiN hd UZ
 refine ⟨T,te,?_⟩
 intro dv
 apply no
 rw[fac,eval_mul,eval_C,show (5:ℕ)=1+(3+1) by decide,pow_add]
 exact mul_dvd_mul dvd_rfl dv
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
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
section
theorem SLH {D:I->I->ℝ} {a p r t:I->ℝ} {V c η e res ρ W:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,A6T D r i=a i) (vt:∀i,A6T D t i=1)
 (AAO:∑i,(3*a i+V+c*p i)*r i<=res)
 (ect:∑i,(3*a i+W+c*p i)*t i<=e)
 (le:c<=6*η)
 (cov:∀u:I->ℝ,0<=η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+W*∑i,t i+c*∑i,t i*p i<=e/\
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j<=
  3*η^2*ρ+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have dual:(∑i,a i*t i)=∑i,r i:=by
  simp only[<-vr,A6T,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=A6T D t j*r j:=by
    simp only[A6T,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[sym i j];ring
   _=_:=by rw[vt,one_mul]
 constructor
 .apply le_trans _ ect
  rw[<-dual]
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have ve (i:I):A6T D v i=a i+l:=by
  calc
   _=A6T D r i+l*A6T D t i:=by
    simp only[A6T,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[vr,vt,mul_one]
 have UZ:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have KX:(∑i,(3*(a i+l)+c*p i)*v i)<=
   res+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[dual];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left AAO _) _) _)
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v;ring))
 have h:=u1G v sym ve c _ _ η z ρ UZ.le KX le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
theorem SeC {I:Type} [Fintype I] {D:I->I->ℝ} {p:I->ℕ} {r:I->ℝ} {A ρ:ℝ}
 (dn:∀i j,0<=D i j) (pp:∀i,p i=0\/p i=1) (rn:∀i,0<=r i)
 (hb:∀i,p i=1->A6T D r i<=A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I->ℝ,0<=η^2*(ρ)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i<=ρ*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0<=w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i<=r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))<=(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  .simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i<=_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
def G2z (p:I->ℕ) (ρ:ℝ) (pair:I->I->ℝ):Prop:=
 ∀η:ℝ,∀u:I->ℝ,0<=η^2*ρ+2*η*(∑i,u i*p i)+∑i,u i*(∑j,pair i j*u j)
namespace AqX
variable {g B:L[X][X]} {d e:ℕ} {P Q:I->L[X]} {a p k M:I->ℕ} {w V c:ℕ}
theorem JpO [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s BCK AVr:ℕ} (ts:BCK=1\/BCK=3) (vb:AVr<=V) (fd:f.natDegree<=s) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(BCK*a i+AVr)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0<=6*η) (C8w:G2z p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\
   ((∃u:L[X][X],u.natDegree<=5/\ (∀i,X^(a i)∣form u 5 (P i) (Q i))/\ ABt u 5 P Q p 2)->H<=2)/\
   U<=T/\U<=ρ/\
   BCK*R+AVr*T<=s/\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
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
 have bf:(AOX.AaP m).D2n (v.tag m pos) (fun i=>(BCK:ℝ)*a i+AVr) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[<-F.FH6 fd fp]
  intro i _
  have Kw:(BCK:ℝ)*a i+AVr<=(M i:ℝ):=by
   have:=v.Kw i
   rw[ks] at this
   exact_mod_cast (by rcases ts with rfl|rfl<;>omega:BCK*a i+AVr<=M i)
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
 have pp (i:I):p i=0\/p i=1:=by
  rcases AUK with u|⟨_,_,_,u⟩
  .exact .inl (u _)
  rw[u];split<;>simp
 unfold G2z at C8w
 rw[eq] at C8w ⊢
 have th:∑i,t i*p i<=ρ:=by
  rw[<-mul_one ρ]
  exact SeC (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(AOX.AaP m).nn _ _) pp tn (fun i _=>(tv i).le) one_pos C8w
 let W:ℝ:=if BCK=1 then 3 else 1
 have AAO:(∑i,(3*(a i:ℝ)+(V:ℝ)+0*p i)*l i)<=((resultant g B d e).rootMultiplicity 0:ℝ):=by
  apply le_trans _ (lc.trans _)
  .apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(AFp h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+W*AVr+0*p i)*t i)<=W*s:=by
  rw[Fintype.card_fin] at tc
  have q:=mul_le_mul_of_nonneg_left tc (by unfold W;split<;>norm_num:0<=W)
  rw[Finset.mul_sum] at q
  apply le_trans _ q
  apply Finset.sum_le_sum
  intro i _
  rcases ts with rfl|rfl<;>norm_num[W]<;>exact le_of_eq (by ring)
 have a0:=SLH (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V) (c:=0)
  (fun _ _=>AOX.sym _ _) lv tv AAO ect le (C8w η)
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,?_,bd t tn,th,?_,?_⟩
 .rintro ⟨u,ud,up,trial2⟩
  have uc (i:I):a i<=M i:=by have:=v.Kw i;omega
  simpa using v.IEq m pos rp mr ud up trial2 uc ln lv
 .have vv:=a0.1
  rcases ts with rfl|rfl<;>norm_num[W] at vv ⊢<;>linarith only[vv]
 simpa only [sub_zero] using a0.2
theorem SO8 [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V)
  {f:L[X][X]} {s BCK AVr:ℕ} (ts:BCK=1\/BCK=3) (vb:AVr<=V) (fd:f.natDegree<=s) (fp:f.map (evalRingHom 0)≠0)
  (KX:∀i,X^(BCK*a i+AVr)∣form f s (P i) (Q i))
  (η ρ:ℝ) (le:0<=6*η) (C8w:G2z p ρ (kernel P Q M)):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=ρ/\
   BCK*R+AVr*T<=s/\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2*ρ+6*η*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨R,T,H,U,rn,tn,hn,un,hr,hw,_,ut,uo,vb',AAO⟩:=
  v.JpO pos AUK ks ts vb fd fp KX η ρ le C8w
 exact ⟨R,T,H,U,rn,tn,hn,un,hr,hw,ut,uo,vb',AAO⟩
end AqX
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
