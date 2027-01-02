import ProximityPrize.SubmissionBinaryLower.Dual67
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
lemma hKp{D:I->I->ℝ}{a p r t:I->ℝ}{V c η e d:ℝ}
 (g:∀i j,D i j=D j i)
 (q:∀i,anL D r i=a i)(s:∀i,anL D t i=1)
 (f:∑i,(3*a i+V+c*p i)*r i<=d)
 (m:∑i,(3*a i+V+c*p i)*t i<=e)
 (le:c<=6*η)
 (k:∀u:I->ℝ,0<=η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+V*∑i,t i+c*∑i,t i*p i<=e /\
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-d-3*z^2*∑i,∑j,D i j<=
  3*η^2+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have b:(∑i,a i*t i)=∑i,r i:=by
  simp only[<-q,anL,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=anL D t j*r j:=by
    simp only[anL,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[g i j];ring
   _=_:=by rw[s,one_mul]
 constructor
 ·apply le_trans _ m
  rw[<-b]
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have w (i:I):anL D v i=a i+l:=by
  calc
   _=anL D r i+l*anL D t i:=by
    simp only[anL,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[q,s,mul_one]
 have n:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have o:(∑i,(3*(a i+l)+c*p i)*v i) <=
   d+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[b];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left f _) _) _)
  simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v;ring))
 have h:=cdT v g w c _ _ η z n.le o le k
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
namespace aiO
variable {g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}{a p k M:I->ℕ}{w V c:ℕ}
lemma drU[Infinite L](v:aiO g B d e P Q a k M)(n:∀i,0< M i)
  (pm:∀i,p i<=M i)(o:KO g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (C:B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (η:ℝ)(le:(c:ℝ)<=6*η):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=1 /\
   (∀f:L[X][X],f.natDegree<=5->(∀i,X^(a i+1)∣form f 5 (P i) (Q i))->
     (KO f 5 P Q p 4\/KO g d P Q p 3)->(∀i,a i+1<=M i)->H+U<=4) /\
   3*R+V*T+c*U<=e /\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have A:0< R:=by unfold R;positivity
 have O (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have J:kernel P Q M =
   fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j):=by
  ext i j;exact(v.depth m n i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(aaY.aeH m).d (v.tag m n i) (h.points R A j):=v.exacts m n h A O i
 obtain⟨β,hβ⟩:=v.bOi m n C.2 A O C.1
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m n) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R A) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.bhI m n h r A O) (fun _=>⟨β,hβ⟩)
 obtain⟨t,tn,tv,tu,tc⟩:=(aaY.aeH m).edv (v.tag m n) hβ
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases o with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split<;>norm_num
 have bd (s:I->ℝ)(sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using o.upper v m n h A (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i<=(1:ℝ):=by
  rcases o with q|⟨T,_,_,J⟩
  ·simp[q]
  let s:aaY m:=⟨⟨ι T,ι 1,af2.Bk m _,af2.Bk m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,J]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (aaY.aeH m).nn s (v.tag m n i)
  rename_i e
  have W:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast n i
  rw[Nat.cast_one]
  apply(aaY.spec _ _ _).mpr
  refine⟨le_rfl,W,?_⟩
  change af2 m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[<-map_mul,<-map_mul,<-map_sub]
  have S:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using bzW m S
 have N:=o.covered v.pq pm η
 rw[J] at N ⊢
 refine⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_,?_⟩
 ·intro f fd wa tt K
  rcases tt with tf|tg
  ·let y:=v.tag m n
   let b:I->ℝ:=fun i=>l i+t i
   have ww (i:I):0<=b i:=add_nonneg (ln i) (tn i)
   have wv (i:I):(aaY.aeH m).run y b (y i)=((a i+1:ℕ):ℝ):=by
    rw[Nat.cast_add,Nat.cast_one,<-lv i,<-tv i]
    simp only[aXj.run,b,y,mul_add,add_mul,Finset.sum_add_distrib]
   have G:=v.ei4 m n A O fd wa tf K ww wv
   simpa only[b,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat] using G
  have b3:∑i,l i*p i<=(3:ℝ):=by
   simpa using tg.upper v m n h A (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  linarith only[th,b3]
 apply hKp (D:=fun i j=>(aaY.aeH m).d (v.tag m n i) (v.tag m n j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>aaY.sym _ _) lv tv _ _ le N
 ·apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have J:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at J ⊢
  linarith only[J]
 ·rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end aiO
def UT(e:ℕ):ℝ:=if e=13 then 313/50 else if e=14 then 89/10 else 222/25
def ue3(e:ℕ):ℝ:=if e=13 then 71/50 else if e=14 then 161/50 else 161/50
def uhc(e:ℕ):ℝ:=if e=13 then 801/100 else if e=14 then 17271/1000 else 23/2
lemma lPS{e g:ℕ}(u:13<=e)(s:e<=15)(t:0<g)
 {R T H U S:ℝ}(j:0<=U)
 (f:H<=R){F:ℝ}(b:-(if e=13 then (51:ℝ)/2000 else 0)<=F)(c:H<=3\/2<=g\/13<=F)(m:U<=T)(n:U<=1)
 (a:3*R+2*(g:ℝ)*T+U<=e)
 (bound:∀l:ℝ,S<=2-18*ue3 e+uhc e*g+(6*ue3 e-1)*H-2*g*R+
   6*l*(R-UT e+ue3 e*U)+3*l^2*T):S<=F:=by
 by_cases o:g<=3
 ·have d (g1:g=1):S<=F:=by
   subst g
   interval_cases e
   ·norm_num[UT,ue3,uhc] at a bound c b
    rcases c with c|c
    ·linarith only[bound (1),a,j,f,c,m,n,b]
    ·linarith only[bound (1),a,j,f,c,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound c b
    rcases c with c|c
    ·linarith only[bound (169/125),a,j,f,c,m,n,b]
    ·linarith only[bound (2),a,j,f,c,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound c b
    rcases c with c|c
    ·linarith only[bound (1),a,j,f,c,m,n,b]
    ·linarith only[bound (5/3),a,j,f,c,m,n,b]
  rcases show g=1\/g=2\/g=3 by omega with h|rfl|rfl
  ·exact d h
  ·interval_cases e
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (2),a,j,f,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (67/25),a,j,f,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (7/3),a,j,f,m,n,b]
  ·interval_cases e
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (2),a,j,f,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (133/40),a,j,f,m,n,b]
   ·norm_num[UT,ue3,uhc] at a bound b
    linarith only[bound (3),a,j,f,m,n,b]
 have r:(4:ℝ)<=g:=by exact_mod_cast (by omega:4<=g)
 have p:0<=(g:ℝ):=by positivity
 have h:=bound (2*g/3)
 have k:=mul_le_mul_of_nonneg_left m p
 have q:=mul_le_mul_of_nonneg_left a p
 interval_cases e
 all_goals norm_num[UT,ue3,uhc] at h a q b;linarith only[h,f,a,k,j,r,b,q]
def umF(h B:L[X][X])(e:ℕ)(P Q:I->L[X])(a p:I->ℕ)(g:ℕ):ℝ:=
 let z:ℝ:=UT e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*ue3 e*∑i,(p i:ℝ)+29-3*(ue3 e+3)^2+
 uhc e*g-((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (ad6 a p g 1) i j)
lemma cN1[Nonempty I] [Infinite L]{h B:L[X][X]}{e g w:ℕ}
  {P Q:I->L[X]}{a p:I->ℕ}(r:aCt h B e P Q a p w (2*g) (0+1) 0)
  (o:0<g)(t:13<=e)(m:e<=15){F:ℝ}(f:-(if e=13 then (51:ℝ)/2000 else 0)<=F)(s:w<=3\/2<=g\/13<=F):umF h B e P Q a p g<=F:=by
 have d (i:I):3*a i+2*g+(0+1)*p i<=ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have y (i:I):p i<=ad6 a p g 1 i:=by unfold ad6 aoi;omega
 have j:0<2*g:=by omega
 obtain⟨_,bn⟩:=r.extra j
 have v:=r.inputs d
 have q:aEi h (C (X^0)*B) 4 e P Q a (azl a p (2*g) (0+1)):=by
  intro i
  obtain⟨A,ad,dv,se,aJH⟩:=r.cTS i
  exact⟨A,ad,dv,se j,fun u=>False.elim ((not_lt.mpr r.hdeg.ge) u),aJH⟩
 have k:((0+1:ℕ):ℝ)<=6*ue3 e:=by unfold ue3;split_ifs<;>norm_num
 obtain⟨R,T,H,U,_,_,_,un,hr,hwt,ut,uo,_,vol,bd⟩:=v.drU (fun i=>by have:=d i;omega) y r.aln
  (c:=0+1) (V:=2*g) (fun _=>rfl) ⟨by simpa using bn,q⟩ (ue3 e) k
 norm_num at vol
 refine lPS t m o un hr f (s.imp_left (fun x=>hwt.trans (by exact_mod_cast x))) ut uo vol ?_
 intro l
 have b:=bd (UT e/Fintype.card I) l
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at b
 rw[pow_zero,map_one,one_mul] at b
 norm_num at b
 unfold umF
 linarith only[b]
lemma mjn[Nonempty I] [Infinite L]{h B:L[X][X]}{e g u:ℕ}
  {P Q:I->L[X]}{a p:I->ℕ}(r:aCt h B e P Q a p 3 (2*g) (u+1) u)
  (d:u<=1)(k:13<=e)(f:e<=15):umF h B e P Q a p g<=0:=by
 have c (i:I):3*a i+2*g+(u+1)*p i<=ad6 a p g 1 i:=by
  unfold ad6 aoi
  have:=Nat.mul_le_mul_right (p i) (show u+1<=2 by omega)
  omega
 have l (i:I):p i<=ad6 a p g 1 i:=by unfold ad6 aoi;omega
 rcases Nat.eq_zero_or_pos g with rfl|j
 ·have b:=r.aY0 c l (ue3 e) (UT e/Fintype.card I)
    (by push_cast;unfold ue3;split_ifs<;>linarith only[show (u:ℝ)<=1 by exact_mod_cast d])
  unfold umF
  interval_cases e<;>norm_num[ue3] at b ⊢<;>linarith only[b,show (u:ℝ)<=1 by exact_mod_cast d]
 have m:u=0:=(r.extra (by omega)).1
 subst u
 exact cN1 r j k f (by split<;>norm_num) (.inl le_rfl)
end ProximityPrize.SubmissionBinaryLower.Gy.Push
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial
open Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I]{h H B:L[X][X]}{e d:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w c u b:ℕ}
lemma lWJ[Infinite L] [Nonempty I](v:Wall h B e P Q a)
  (k:h=C (X^d)*H)(y:H.map (evalRingHom 0)≠0)
  (g:bAL h B e P Q a)
  (l:∀i,(Q i).eval 0≠0)(r:0< d)(o:c<=3*d+1)
  (j:KO H 4 P Q p w)(u:bzr P Q p b)
  (η ζ z:ℝ)(G:z=UT e)(D:η=ue3 e)
  (q:(c:ℝ)<=6*η+6*ζ)
  (f:(6*ζ<=(c:ℝ))\/∀i,p i=0->avW a d i=0):
  umF h B e P Q a p 0<=6*z*(d-ζ)-(d:ℝ)*e +
   29-3*(η+3)^2+3*((η+ζ)^2+(b:ℝ)*ζ^2)-((c:ℝ)-6*η-6*ζ)*w:=by
 obtain⟨_,eq,rc⟩:=v.reduce k
 have s (i:I):0< ad6 a p 0 1 i:=by unfold ad6 aoi;have:=eq i;omega
 have A:=(cvB (p:=p) v k y g l r o).jmG (c:=c)
  s j u (fun _=>rfl) η ζ (z/Fintype.card I) q f
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have m:(∑i,(a i:ℝ))=∑i,((avW a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
 subst η
 subst z
 unfold umF
 simp only[m,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
 have x:=div_mul_cancel₀ (UT e) n
 linarith only[A,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
 {h H B:L[X][X]}{e d:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w c u b g:ℕ}{z:ℝ}
def bY1(e:ℕ):ℝ:=if e=13 then 51/2000 else 0
lemma nQ1(e:ℕ):0<=bY1 e:=by unfold bY1;split <;> norm_num
def aq5(e:ℕ):ℝ:=max ((13:ℝ)-(e:ℝ)) 0
lemma u80(top:e<=15):0<=aq5 e:=by
 exact le_max_right _ _
def ax5(e d:ℕ)(b a:Prop):ℝ:=
 if d=0 then (if e=13 then 269/20 else if e=14 then 33/2 else 18) else if d=1 then (if b then (if e=14 then 182/5 else if e=13 then 24 else 37) else (if e=13 then 269/20 else if e=14 then 468/25 else 27)) else if a then (if e=13 then 269/20 else if e=14 then 387/20 else 27)*d
 else if d=2 then (if e=13 then 269/20 else if e=14 then 207/10 else 27) else
 (if e=13 then 269/20 else if e=14 then 387/20 else 27)*d-(if e=13 then 51/4 else if e=14 then 16 else 27)/3*4
