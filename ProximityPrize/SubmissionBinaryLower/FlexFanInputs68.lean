import ProximityPrize.SubmissionBinaryLower.Dual67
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
theorem Js1 {D:I->I->ℝ} {a p r t:I->ℝ} {V c η e res:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,A6T D r i=a i) (vt:∀i,A6T D t i=1)
 (AAO:∑i,(3*a i+V+c*p i)*r i<=res)
 (ect:∑i,(3*a i+V+c*p i)*t i<=e)
 (le:c<=6*η)
 (cov:∀u:I->ℝ,0<=η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+V*∑i,t i+c*∑i,t i*p i<=e/\
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j<=
  3*η^2+(6*η-c)*∑i,r i*p i-V*∑i,r i+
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
 have h:=FG5 v sym ve c _ _ η z UZ.le KX le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
namespace AqX
variable {g B:L[X][X]} {d e:ℕ} {P Q:I->L[X]} {a p k M:I->ℕ} {w V c:ℕ}
theorem HCq [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (pm:∀i,p i<=M i) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  (η:ℝ) (le:(c:ℝ)<=6*η):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=1/\
   3*R+V*T+c*U<=e/\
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
  bd l ln,lh,bd t tn,th,?_⟩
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
def ueJ (e:ℕ):ℝ:=if e=13 then 176/25 else if e=14 then 87/10 else 222/25
def ue3 (e:ℕ):ℝ:=if e=13 then 197/100 else if e=14 then 77/25 else 161/50
def uhc (e:ℕ):ℝ:=if e=13 then 801/100 else if e=14 then 33593/2000 else 23/2
theorem SEQ {e g:ℕ} (lo:13<=e) (he:e<=15) (hg:0<g)
 {R T H U S:ℝ} (un:0<=U)
 (hr:H<=R) {F:ℝ} (K2:0<=F) (hw:H<=3\/2<=g\/14<=F) (ut:U<=T) (uo:U<=1)
 (vol:3*R+2*(g:ℝ)*T+U<=e)
 (bound:∀l:ℝ,S<=2-18*ue3 e+uhc e*g+(6*ue3 e-1)*H-2*g*R+
   6*l*(R-ueJ e+ue3 e*U)+3*l^2*T):S<=F:=by
 by_cases small:g<=3
 .have smallcase (g1:g=1):S<=F:=by
   subst g
   interval_cases e
   .norm_num[ueJ,ue3,uhc] at vol bound hw
    rcases hw with hw|hw
    .linarith only[bound (1),vol,un,hr,hw,ut,uo,K2]
    .linarith only[bound (1),vol,un,hr,hw,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound hw
    rcases hw with hw|hw
    .linarith only[bound (169/125),vol,un,hr,hw,ut,uo,K2]
    .linarith only[bound (2),vol,un,hr,hw,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound hw
    rcases hw with hw|hw
    .linarith only[bound (1),vol,un,hr,hw,ut,uo,K2]
    .linarith only[bound (5/3),vol,un,hr,hw,ut,uo,K2]
  rcases show g=1\/g=2\/g=3 by omega with h|rfl|rfl
  .exact smallcase h
  .interval_cases e
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (2),vol,un,hr,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (131/50),vol,un,hr,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (7/3),vol,un,hr,ut,uo,K2]
  .interval_cases e
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (2),vol,un,hr,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (133/40),vol,un,hr,ut,uo,K2]
   .norm_num[ueJ,ue3,uhc] at vol bound
    linarith only[bound (3),vol,un,hr,ut,uo,K2]
 have gg:(4:ℝ)<=g:=by exact_mod_cast (by omega:4<=g)
 have gn:0<=(g:ℝ):=by positivity
 have h:=bound (2*g/3)
 have k:=mul_le_mul_of_nonneg_left ut gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 interval_cases e
 all_goals norm_num[ueJ,ue3,uhc] at h vol gv;linarith only[h,hr,vol,k,un,gg,K2,gv]
def umF (h B:L[X][X]) (e:ℕ) (P Q:I->L[X]) (a p:I->ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=ueJ e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)+29-3*(ue3 e+3)^2+
 uhc e*g-((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (AW3 a p g 1) i j)
theorem GBj [Nonempty I] [Infinite L] {h B:L[X][X]} {e g w:ℕ}
  {P Q:I->L[X]} {a p:I->ℕ} (r:Bjt h B e P Q a p w (2*g) (0+1) 0)
  (hg:0<g) (lo:13<=e) (he:e<=15) {F:ℝ} (K2:0<=F) (hw:w<=3\/2<=g\/14<=F):umF h B e P Q a p g<=F:=by
 have Kw (i:I):3*a i+2*g+(0+1)*p i<=AW3 a p g 1 i:=by unfold AW3 AzB;omega
 have pm (i:I):p i<=AW3 a p g 1 i:=by unfold AW3 AzB;omega
 have hv:0<2*g:=by omega
 obtain ⟨_,bn⟩:=r.extra hv
 have v:=r.inputs Kw
 have hs:BkL h (C (X^0)*B) 4 e P Q a (BQo a p (2*g) (0+1)):=by
  intro i
  obtain ⟨A,ad,dv,se,AwU⟩:=r.GWw i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.AOH.ge) lt),AwU⟩
 have en:((0+1:ℕ):ℝ)<=6*ue3 e:=by unfold ue3;split_ifs<;>norm_num
 obtain ⟨R,T,H,U,_,_,_,un,hr,hwt,ut,uo,vol,bd⟩:=v.HCq (fun i=>by have:=Kw i;omega) pm r.AUK
  (c:=0+1) (V:=2*g) (fun _=>rfl) ⟨by simpa using bn,hs⟩ (ue3 e) en
 norm_num at vol
 refine SEQ lo he hg un hr K2 (hw.imp_left (fun x=>hwt.trans (by exact_mod_cast x))) ut uo vol ?_
 intro l
 have b:=bd (ueJ e/Fintype.card I) l
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at b
 rw[pow_zero,map_one,one_mul] at b
 norm_num at b
 unfold umF
 linarith only[b]
theorem Sij [Nonempty I] [Infinite L] {h B:L[X][X]} {e g u:ℕ}
  {P Q:I->L[X]} {a p:I->ℕ} (r:Bjt h B e P Q a p 3 (2*g) (u+1) u)
  (hu:u<=1) (lo:13<=e) (he:e<=15):umF h B e P Q a p g<=0:=by
 have Kw (i:I):3*a i+2*g+(u+1)*p i<=AW3 a p g 1 i:=by
  unfold AW3 AzB
  have:=Nat.mul_le_mul_right (p i) (show u+1<=2 by omega)
  omega
 have pm (i:I):p i<=AW3 a p g 1 i:=by unfold AW3 AzB;omega
 rcases Nat.eq_zero_or_pos g with rfl|hg
 .have rate:=r.Ci2 Kw pm (ue3 e) (ueJ e/Fintype.card I)
    (by push_cast;unfold ue3;split_ifs<;>linarith only[show (u:ℝ)<=1 by exact_mod_cast hu])
  unfold umF
  interval_cases e<;>norm_num[ue3] at rate ⊢<;>linarith only[rate,show (u:ℝ)<=1 by exact_mod_cast hu]
 have eq:u=0:=(r.extra (by omega)).1
 subst u
 exact GBj r hg lo he le_rfl (.inl le_rfl)
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 2000000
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
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I->L[X]}
  {a p k M:I->ℕ} {w c u b:ℕ}
theorem SK2 [Infinite L] [Nonempty I] (v:Cjw h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:DoA h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0<d) (hi:c<=3*d+1)
  (AUK:ABt H 4 P Q p w) (u:DnF P Q p b)
  (η ζ z:ℝ) (qz:z=ueJ e) (hz:η=ue3 e)
  (le:(c:ℝ)<=6*η+6*ζ)
  (Ik7:(6*ζ<=(c:ℝ))\/∀i,p i=0->BIo a d i=0):
  umF h B e P Q a p 0<=6*z*(d-ζ)-(d:ℝ)*e+
   29-3*(η+3)^2+3*((η+ζ)^2+(b:ℝ)*ζ^2)-((c:ℝ)-6*η-6*ζ)*w:=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pm (i:I):0<AW3 a p 0 1 i:=by unfold AW3 AzB;have:=eq i;omega
 have zf:=(FGt (p:=p) v fac pr fixed unit lo hi).O9b (c:=c)
  pm AUK u (fun _=>rfl) η ζ (z/Fintype.card I) le Ik7
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((BIo a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 subst η
 subst z
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
 have x:=div_mul_cancel₀ (ueJ e) n
 linarith only[zf,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I->L[X]}
  {a p k M:I->ℕ} {w c u b g:ℕ} {z:ℝ}
def BF7 (e:ℕ):ℝ:=max ((13:ℝ)-(e:ℝ)) 0
theorem u80 (top:e<=15):0<=BF7 e:=by
 exact le_max_right _ _
def Ba8 (e d:ℕ) (AY9 deep:Prop):ℝ:=
 if d=0 then (if e=13 then 16 else if e=14 then 81/5 else 18) else if d=1 then (if AY9 then (if e=14 then 182/5 else if e=13 then 36 else 37) else (if e=13 then 69/4 else if e=14 then 468/25 else 27)) else if deep then (if e=13 then 69/4 else if e=14 then 387/20 else 27)*d
 else if d=2 then (if e=13 then 69/4 else if e=14 then 207/10 else 27) else
 (if e=13 then 69/4 else if e=14 then 387/20 else 27)*d-(if e=13 then 69/4 else if e=14 then 16 else 27)/3*4
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
