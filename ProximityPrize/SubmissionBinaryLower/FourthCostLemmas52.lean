import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section UnitGroupOfCrossCompanionPayer6432
section
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open ubw uck
open BE hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open ubw uck
open BE hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def aLt(q T J h d:ℕ):ℕ:=T+1-q*d-h*jS J d
private lemma fRB(q T J h d v:ℕ)(a:v=d-jS J d)
  (b:jS J d*(q+h)<=T):
  T-jS J d*(q+h)+1-q*v=aLt q T J h d:=by
 have c:jS J d*(q+h)+q*v=q*d+h*jS J d:=by
  have e:jS J d+v=d:=by unfold jS at *;omega
  calc
   _=q*(jS J d+v)+h*jS J d:=by ring
   _=_:=by rw[e]
 unfold aLt
 omega
noncomputable def lWx (w W s q T J t h:ℕ):
  SU w W s q T J t h ≃
   (e:bYY w W s J t)×Fin (aLt q T J h e.1.val) where
 toFun:=by
  rintro⟨d,⟨⟨e,k⟩,ge⟩⟩
  change uck.grade e.val=d.val.val-jS J d.val.val at ge
  let z:bYY w W s J t:=⟨d.val,⟨e,⟨by
   unfold uck.grade BE.grade at *
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val< T-jS J d.val.val*(q+h)+1-q*uck.grade e.val at hk
  rwa [fRB q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain⟨ge,ws,sl⟩:=he
  have ek:uck.grade e.val=d.val-jS J d.val:=by
   unfold uck.grade BE.grade at *
   omega
  have time:jS J d.val*(q+h)<=T:=by
   have eq:jS J d.val*(q+h)+q*uck.grade e.val=q*d.val+h*jS J d.val:=by
    have de:jS J d.val+uck.grade e.val=d.val:=by
     unfold jS at *
     omega
    calc
     _=q*(jS J d.val+uck.grade e.val)+h*jS J d.val:=by ring
     _=_:=by rw[de]
   have hk:=k.isLt
   change k.val< aLt q T J h d.val at hk
   unfold aLt at hk
   omega
  let dd:bie w W s q T J t h:=⟨d,ws,sl,time⟩
  refine⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val< T-jS J d.val*(q+h)+1-q*uck.grade e.val
  rw[fRB q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
lemma lWw(w W s q T J t h:ℕ):
  Fintype.card (SU w W s q T J t h)=
   ∑ e:bYY w W s J t,aLt q T J h e.1.val:=by
 rw[Fintype.card_congr (lWx w W s q T J t h),Fintype.card_sigma]
 simp only[Fintype.card_fin]
def a1X(w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  aSV w W s J t k r b*aLt q T J h (k+(2*b+r))
lemma uf2(w W s q T J t h:ℕ)(d:1< w):
  Fintype.card (SU w W s q T J t h)=a1X w W s q T J t h:=by
 rw[lWw]
 let E:=(lOF w W s J t d).trans (lOG w W s J t d)
 have e (u:dwV w W s J t):
   ((E.symm u:bYY w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have f:=Fintype.sum_equiv E.symm
  (fun u:dwV w W s J t=>aLt q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:bYY w W s J t=>aLt q T J h z.1.val) (fun u=>by rw[e])
 rw[<-f]
 simp only[dwV,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold a1X
 have c (k r:ℕ):
   (∑ b:Fin (J/2+1),aSV w W s J t k r b.val*aLt q T J h (k+(2*b.val+r)))=
   ∑ b∈Finset.range (J/2+1),aSV w W s J t k r b*aLt q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=>aSV w W s J t k r b*aLt q T J h (k+(2*b+r))) _
 have a (k:ℕ):
   (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
    aSV w W s J t k r.val b*aLt q T J h (k+(2*b+r.val)))=
   ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    aSV w W s J t k r b*aLt q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=> ∑ b∈Finset.range (J/2+1),
    aSV w W s J t k r b*aLt q T J h (k+(2*b+r))) _
 simp_rw[c,a]
 exact Fin.sum_univ_eq_sum_range
  (fun k:ℕ=> ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   aSV w W s J t k r b*aLt q T J h (k+(2*b+r))) (s+1)
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open BE
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open BE
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open KW (qJ u0H ftW)
open BE (jS)
open scoped BigOperators
def sL(s J d:ℕ):=qJ s d+1-jS J d
private abbrev eoY(s J:ℕ):=
 {a:Fin (s+1)×Fin 2×Fin (J/2+1) //
  a.1.val+a.2.1.val<=s/\2*a.2.2.val+a.2.1.val<=J}
private abbrev fKs(s J:ℕ):=Σ d:Fin (J+s+1),Fin (sL s J d.val)
private def mlQ(s J:ℕ)(hs:0< s):eoY s J ≃ fKs s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  have ok:=a.property
  change k+r<=s/\2*i+r<=J at ok
  have hr:r<2:=a.val.2.1.isLt
  have eq:(d-k)%2=r:=by dsimp[d];omega
  have kd:k<=d:=by dsimp[d];omega
  have top:=(u0H hs).mpr ⟨kd,eq.symm ▸ ok.1⟩
  have lo:jS J d<=k:=by unfold jS;dsimp[d];omega
  refine⟨⟨d,?_⟩,⟨k-jS J d,?_⟩⟩
  ·dsimp[d]
   omega
  ·change k-jS J d< qJ s d+1-jS J d
   omega
 invFun a:=by
  let d:=a.1.val
  let k:=jS J d+a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=a.2.isLt
  change a.2.val< qJ s d+1-jS J d at hh
  have kt:k<=qJ s d:=by dsimp[k];omega
  obtain⟨kd,kr⟩:=(u0H hs).mp kt
  change k+r<=s at kr
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r<=J:=by
   have h:d-J<=k:=by change jS J d<=k;dsimp[k];omega
   omega
  exact⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  let d:=k.val+r.val+2*i.val
  have hlo:jS J d<=k.val:=by
   have h:=p.2
   change 2*i.val+r.val<=J at h
   unfold jS
   dsimp[d]
   omega
  have he:jS J d+(k.val-jS J d)=k.val:=by omega
  have rr:=r.isLt
  apply Prod.ext
  ·exact Fin.ext he
  ·apply Prod.ext
   ·apply Fin.ext
    change (d-(jS J d+(k.val-jS J d)))%2=r.val
    rw[he]
    dsimp[d]
    omega
   ·apply Fin.ext
    change (d-(jS J d+(k.val-jS J d)))/2=i.val
    rw[he]
    dsimp[d]
    omega
 right_inv a:=by
  obtain⟨d,k⟩:=a
  let x:=jS J d.val+k.val
  have h:=k.isLt
  change k.val< qJ s d.val+1-jS J d.val at h
  have ht:x<=qJ s d.val:=by dsimp[x];omega
  have kh:=(u0H hs).mp ht
  have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·apply(Fin.heq_ext_iff (congrArg (sL s J) e)).mpr
   change x-jS J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
   rw[e]
   dsimp[x]
   omega
private lemma lr9{M:Type} [AddCommMonoid M](s J:ℕ)(f:ℕ->ℕ->ℕ->M):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have a (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have b (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[a,b]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
lemma mmF{M:Type} [AddCommMonoid M](s J:ℕ)(c:0< s)(f:ℕ->ℕ->M):
  (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
   if k+r<=s/\2*i+r<=J then f (k+r+2*i) k else 0)=
  ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (sL s J d),f d (jS J d+k):=by
 classical
 rw[<-lr9]
 have e:=Fintype.sum_equiv (mlQ s J c)
  (fun t:eoY s J=>f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:fKs s J=>f t.1.val (jS J t.1.val+t.2.val))
  (fun t=>by
   have g:=t.property.2
   have h:jS J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)<=t.val.1.val:=by unfold jS;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
   change f d t.val.1.val=f d (jS J d+(t.val.1.val-jS J d))
   rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have b:(∑ t:eoY s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
   ∑ t:Fin (s+1)×Fin 2×Fin (J/2+1),
    if t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only[Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1)×Fin 2×Fin (J/2+1)=>t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J)
   (fun t=>f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[b] at e
 simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=> ∑ k:Fin (sL s J d),f d (jS J d+k)) (J+s+1)] at e
 have a (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=>f d (jS J d+k)) (sL s J d)
 simp_rw[a] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open BE
open scoped BigOperators
set_option maxHeartbeats 1800000
def a4Z(w tau J d k:ℕ):ℤ:=(w:ℤ)*d-k+tau*jS J d
def bha(q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*jS J d
def ag4(w W s q T J tau h:ℕ)(a:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+a-a4Z w tau J (k+r+2*i) k)*bha q T J h (k+r+2*i)
  else 0
private lemma loe(w tau J k r i:ℕ)(a:1< w):
  (aER w tau J (k,r,i,0):ℤ)=a4Z w tau J (k+r+2*i) k:=by
 have b:1<=w:=a.le
 unfold aER a4Z grade
 push_cast [Nat.cast_sub b]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
lemma ufl(w W s q T J tau h:ℕ)(A:1< w)
  (e:w*(J+s)+tau*s<=W)(l:q*(J+s)+h*s<=T+1):
  ag4 w W s q T J tau h 1<=2*(a1X w W s q T J tau h:ℤ) /\
  2*(a1X w W s q T J tau h:ℤ)<=ag4 w W s q T J tau h 2:=by
 classical
 unfold ag4 a1X
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have m (k r i:ℕ):
   (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+1-a4Z w tau J (k+r+2*i) k)*bha q T J h (k+r+2*i)
    else 0) <=
    2*((aSV w W s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r))) /\
   2*((aSV w W s J tau k r i:ℤ)*aLt q T J h (k+(2*i+r))) <=
    (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+2-a4Z w tau J (k+r+2*i) k)*bha q T J h (k+r+2*i)
    else 0):=by
  by_cases c:k+r<=s/\2*i+r<=J
  ·let d:=k+r+2*i
   have f:k+(2*i+r)=d:=by dsimp[d];omega
   have v:d<=J+s:=by dsimp[d];omega
   have x:jS J d<=s:=by unfold jS;omega
   have p:k*(w-1)+r*w+2*i*w<=w*d:=by
    have z:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right z _) _
   have o:aER w tau J (k,r,i,0)<=W:=by
    unfold aER grade
    rw[f]
    simp only[mul_zero,add_zero]
    exact(Nat.add_le_add p le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w v) (Nat.mul_le_mul_left tau x)).trans e)
   have E:q*d+h*jS J d<=T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q v) (Nat.mul_le_mul_left h x)).trans l
   have C:q*d<=T+1:=by omega
   have D:h*jS J d<=T+1-q*d:=by omega
   have j:(aLt q T J h d:ℤ)=bha q T J h d:=by
    unfold aLt bha
    push_cast [Nat.cast_sub C,Nat.cast_sub D]<;>rfl
   have g:0<=bha q T J h d:=by rw[<-j];exact Int.ofNat_zero_le _
   have t:k+r<=s/\2*i+r<=J/\aER w tau J (k,r,i,0)<=W:=
    ⟨c.1,c.2,o⟩
   simp only[ite_eq_left c,aSV,ite_eq_left t,f,j,<-mul_assoc]
   have n:=loe w tau J k r i A
   have B:((W-aER w tau J (k,r,i,0):ℕ):ℤ)=W-a4Z w tau J d k:=by
    rw[Nat.cast_sub o,n]
   have a:((W:ℤ)+1-a4Z w tau J d k)<=2*((W-aER w tau J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-aER w tau J (k,r,i,0))/2+1:ℕ)<=((W:ℤ)+2-a4Z w tau J d k):=by
    omega
   exact⟨mul_le_mul_of_nonneg_right a g,mul_le_mul_of_nonneg_right b g⟩
  ·have u: ¬(k+r<=s/\2*i+r<=J/\aER w tau J (k,r,i,0)<=W):=
    fun y=>c ⟨y.1,y.2.1⟩
   simp[c,aSV,u]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact(m k r i).1
 ·exact(m k r i).2
end ProximityPrize.SubmissionBinaryLower.LG
end
section
namespace ProximityPrize.SubmissionBinaryLower.LG
open BE
open KW (qJ u0H)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def usn(s J d:ℕ):ℕ:=
 jS J d*sL s J d+sL s J d*(sL s J d-1)/2
def uqr(w s J d:ℕ):ℕ:=
 w*d*sL s J d-usn s J d
def ukP(w s J d:ℕ):Fin 8->ℕ:=
 let n:=sL s J d
 let e:=jS J d
 let c:=uqr w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def oN(w s J a:ℕ):Fin 8->ℕ:=
 ∑ d∈Finset.range a,ukP w s J d
private lemma hTj(s J d:ℕ):
  (∑ k∈Finset.range (sL s J d),(jS J d+k))=usn s J d:=by
 unfold usn
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (sL s J d) (jS J d)]
private lemma lXG(w s J d:ℕ)(e:1<=w)(c:0< s):
  usn s J d<=w*d*sL s J d:=by
 rw[<-hTj]
 calc
  _<=∑ _k∈Finset.range (sL s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k b
   have a:=Finset.mem_range.mp b
   unfold sL at a
   have f:jS J d+k<=qJ s d:=by omega
   exact((u0H c).mp f).1.trans (Nat.le_mul_of_pos_left _ e)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
lemma mjP(w W s q T J tau h:ℕ)(a:ℤ)(e:1<=w)(c:0< s):
  ag4 w W s q T J tau h a =
  ∑ d∈Finset.range (J+s+1),
   (((W:ℤ)+a)*sL s J d-uqr w s J d-(tau:ℤ)*jS J d*sL s J d)*
    bha q T J h d:=by
 unfold ag4
 rw[mmF s J c
  (fun d k=>((W:ℤ)+a-a4Z w tau J d k)*bha q T J h d)]
 apply Finset.sum_congr rfl
 intro d _
 rw[<-Finset.sum_mul]
 congr 1
 have b:=congrArg (fun z:ℕ=>(z:ℤ)) (hTj s J d)
 push_cast at b
 have f:=lXG w s J d e c
 have C:(uqr w s J d:ℤ)=
   (w:ℤ)*d*sL s J d-usn s J d:=by
  unfold uqr
  push_cast [Nat.cast_sub f]<;>rfl
 rw[C,<-b]
 unfold a4Z
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
lemma ufm(w W s q T J tau h:ℕ)(a:ℤ)(c:1<=w)(b:0< s):
  let M:=oN w s J (J+s+1)
  ag4 w W s q T J tau h a =
   ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
    ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
    tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by
 rw[mjP w W s q T J tau h a c b]
 dsimp only[oN]
 simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 simp[ukP,bha]
 ring
end ProximityPrize.SubmissionBinaryLower.LG
end
namespace ProximityPrize.SubmissionBinaryLower.LG
open scoped BigOperators
open KW (qJ)
open BE (jS)
def cba(w n:ℤ):Fin 8->ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private lemma ihn(w s J d:ℕ)(m:1<=w)(j:d<=s)(l:d<=J)
  (i:Fin 8):
  24*((ukP w s J d i:ℕ):ℤ) =
   cba w ((d:ℤ)+1) i-cba w d i:=by
 have e:jS J d=0:=Nat.sub_eq_zero_of_le l
 have a:sL s J d=d+1:=by
  simp[sL,qJ,min_eq_right j,not_lt.mpr j,e]
 have f:usn s J d=d*(d+1)/2:=by
  simp[usn,e,a,Nat.mul_comm]
 have c:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have g:d*(d+1)/2<=w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) m])
 have b:2*(uqr w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold uqr
  rw[a,f,Nat.cast_sub g]
  push_cast
  have h:=congrArg (fun k:ℕ=>(k:ℤ)) c
  push_cast at h
  linear_combination -h
 fin_cases i<;>simp[ukP,cba,a,e]<;>
  first | (ring<;>done) | (linear_combination 12*b<;>done) | linear_combination 12*(d:ℤ)*b
lemma lcr(w s J n:ℕ)(d:1<=w)(f:n<=s+1)(e:n<=J+1)
  (i:Fin 8):
  24*((oN w s J n i:ℕ):ℤ)=cba w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[oN,cba]
 | succ n ih=>
  have c:=ihn w s J n d (by omega) (by omega) i
  have b:=ih (by omega) (by omega)
  have a:oN w s J (n+1)=oN w s J n+ukP w s J n:=by
   simp[oN,Finset.sum_range_succ]
  rw[a,Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[c,b]
lemma Uz(w s J n:ℕ)(e:1<=w)(c:n<=s+1)(b:n<=J+1)
  (v:Fin 8->ℕ)(d: ∀ i,cba w n i=24*(v i:ℤ)):
  oN w s J n=v:=by
 funext i
 have a:=lcr w s J n e c b i
 rw[d i] at a
 exact_mod_cast (by linarith only[a]:(oN w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.LG
namespace ProximityPrize.SubmissionBinaryLower.LG
open scoped BigOperators
open KW (qJ)
open BE (jS)
def dyD(w d e n:ℤ):Fin 8->ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
lemma ioh(w s J d:ℕ)(o:1<=w)(i:Fin 8):
  2*((ukP w s J d i:ℕ):ℤ) =
   dyD w d (jS J d) (sL s J d) i:=by
 let n:=sL s J d
 let e:=jS J d
 have q:qJ s d<=d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have g:e<=d:=Nat.sub_le _ _
 have l:n+e<=d+1:=by unfold n sL e;omega
 have j:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=>decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have b:usn s J d<=w*d*n:=by
  change e*n+n*(n-1)/2<=w*d*n
  by_cases zero:n=0
  ·simp[zero]
  have h:e+(n-1)<=d:=by omega
  have c:=Nat.mul_le_mul_right n h
  have f:=Nat.mul_le_mul_right (d*n) o
  calc
   e*n+n*(n-1)/2<=e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _<=d*n:=by simpa only[Nat.add_mul,Nat.mul_comm n (n-1)] using c
   _<=w*d*n:=by simpa only[Nat.one_mul,Nat.mul_assoc] using f
 have a:2*(uqr w s J d:ℤ) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-usn s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub b]
  simp only[usn,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases p:n=0
  ·simp[p]
  have m:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=>(k:ℤ)) j
   simpa only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1<=n),Nat.cast_one] using H
  linear_combination -m
 dsimp only[e,n] at a
 fin_cases i<;>simp[ukP,dyD]<;>
  first | (ring<;>done) | (linear_combination a<;>done) |
   (linear_combination (d:ℤ)*a<;>done) | linear_combination (jS J d:ℤ)*a
def bsg(f:ℤ->ℤ)(k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0) +
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def a9c(w d e n ds a b x:ℤ):Fin 8->ℤ:=
 dyD w (d+ds*x) (e+a*x) (n+b*x)
private lemma hRJ(w d e n ds a b k:ℤ)(i:Fin 8):
  bsg (fun x=>a9c w d e n ds a b x i) (k+1) =
  bsg (fun x=>a9c w d e n ds a b x i) k+24*a9c w d e n ds a b k i:=by
 fin_cases i<;>simp[bsg,a9c,dyD]<;>ring
lemma hFE(w s J d j:ℕ)(b e n a c:ℤ)(i:Fin 8)(k:1<=w)
  (f:(d:ℤ)=b+2*j)(g:(jS J d:ℤ)=e+a*j)
  (h:(sL s J d:ℤ)=n+c*j):
  2*((ukP w s J d i:ℕ):ℤ)=a9c w b e n 2 a c j i:=by
 rw[ioh w s J d k i]
 unfold a9c
 rw[<-f,<-g,<-h]
lemma Xp(w s J a:ℕ):
  oN w s J (a+1)=oN w s J a+ukP w s J a:=by
 simp[oN,Finset.sum_range_succ]
lemma iqa(w s J a k:ℕ)(m n0 n n1 f g:ℤ)(i:Fin 8)
  (h0: ∀ j< k,2*((ukP w s J (a+2*j) i:ℕ):ℤ) =
   a9c w a m n0 2 f g j i)
  (h1: ∀ j< k,2*((ukP w s J (a+2*j+1) i:ℕ):ℤ) =
   a9c w ((a:ℤ)+1) n n1 2 f g j i):
  48*((oN w s J (a+2*k) i:ℕ):ℤ) =
  48*((oN w s J a i:ℕ):ℤ) +
   bsg (fun j=>a9c w a m n0 2 f g j i) k +
   bsg (fun j=>a9c w ((a:ℤ)+1) n n1 2 f g j i) k:=by
 induction k with
 | zero=>simp[bsg]
 | succ k ih=>
  have l:=ih (fun j h=>h0 j (by omega)) (fun j h=>h1 j (by omega))
  have d:=h0 k (by omega)
  have e:=h1 k (by omega)
  have b:=hRJ w a m n0 2 f g k i
  have c:=hRJ w ((a:ℤ)+1) n n1 2 f g k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,Xp,Pi.add_apply,Nat.cast_add,
   Xp w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[l,d,e,b,c]
end ProximityPrize.SubmissionBinaryLower.LG
namespace ProximityPrize.SubmissionBinaryLower.LG
lemma Iq(w s J a k:ℕ)(f n0 g n1 c e:ℤ)
  (m:1<=w)(n l:Fin 8->ℕ)(b:oN w s J a=n)
  (h0: ∀ j< k,(BE.jS J (a+2*j):ℤ)=f+c*j /\
   (sL s J (a+2*j):ℤ)=n0+e*j)
  (h1: ∀ j< k,(BE.jS J (a+2*j+1):ℤ)=g+c*j /\
   (sL s J (a+2*j+1):ℤ)=n1+e*j)
  (o: ∀ i,48*(n i:ℤ)+bsg (fun j=>a9c w a f n0 2 c e j i) k +
   bsg (fun j=>a9c w ((a:ℤ)+1) g n1 2 c e j i) k=48*(l i:ℤ)):
  oN w s J (a+2*k)=l:=by
 funext i
 have h:=iqa w s J a k f n0 g n1 c e i
  (fun j d=>hFE _ _ _ _ j _ _ _ _ _ i m (by omega) (h0 j d).1 (h0 j d).2)
  (fun j d=>hFE _ _ _ _ j _ _ _ _ _ i m (by omega) (h1 j d).1 (h1 j d).2)
 rw[b,o i] at h
 exact_mod_cast (by linarith only[h]:(oN w s J (a+2*k) i:ℤ)=(l i:ℤ))
end ProximityPrize.SubmissionBinaryLower.LG
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
section
open LA ukL Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
lemma urR{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(f:R->I)(ex:E->I)
  (c:Finset I)(d:ℕ)
  (k m b:I->ℕ)(br:R->ℕ)(be er:E->ℕ)
  (we: ∀ i∈c,∃ r,f r=i/\br r=d)
  (wm: ∀ i,b i≠0 ->
   (∃ r:R,f r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wf:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (wk:Irreducible F)(t:F.natDegree=1)(wj:contactDeriv F=0)
  (N:wdeg w F<=WF)(wo:w-1<=WF)
  (O:(F.coeff 1).natDegree=4)
  (wn: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (wa: ∀ r,k (f r)=2)
  (wc: ∀ r,GU (F.coeff 1) (x (f r))≠0)
  (u:afD K w W s q T)(v:Aux K m k s 1 q T H)
  (g:resultant F (source q T u) 1 s≠0)
  (B:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (o: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (m i))
  (n: ∀ r,∀ l< br r,∀ j,2*m (f r)+3*s<=2*l+j->j<=J+4*s ->
   ((DG.phi F (x (f r)) (y (f r)) u).coeff j).coeff (2*l)=0)
  (L:E->Nu K)
  (S: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (M: ∀ r,ato (localized (x (ex r)) (y (ex r)) fc)
   ((X:Nu K)^(er r)) (L r) (be r) (ug8.alc (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*d*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*d else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(A:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈A↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈A then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have wi:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI wi u
 have wh:F.coeff 1≠0:=by rw[<-t,coeff_natDegree];exact leadingCoeff_ne_zero.mpr wk.ne_zero
 have wb (i:I):ahY Q (x i) (y i) (UL (m i) (k i) s):=by
  change ahY (resultant F G 1 s) (x i) (y i) _
  rw[wf]
  have p:=u2Y wi hs (x i) (y i) fc (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (wf ▸ wh) (wn i) (o i)
  simpa only[G,source,UL] using p
 have U (r:R):ahY Q (x (f r)) (y (f r)) (2*m (f r)+3*s):=by
  simpa only[UL,wa r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using wb (f r)
 have wp (i:I)(hi:i∈c):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*d)∣Q:=by
  obtain⟨r,hr,hb⟩:=we i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (f r)) (y (f r)) (m (f r)) (br r) s J
   t.le Gs wj Gi _ B (U r) (n r)
  rintro⟨a,h⟩
  exact wc r (by simp[GU,h])
 obtain⟨afx,Di,zcap,_,captures⟩:=lku hw hs x y f ex k m b br be er
  wm fc F wf height wk t wj O wn wa wc u v g B o n L S M
 obtain⟨Q',qn,eq⟩:=a2h x c d Q g wp
 have ln:=bnv x c d
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at B
  rw[eq,natDegree_mul ln qn] at B
  omega
 have V:tG Q' w+2*d*c.card<=W+s*(WF-(w-1)):=by
  have h:tG Q w<=W+s*(WF-(w-1)):=by
   simpa only[one_mul] using
    uu4 F G w WF W 1 s N Gw (by simpa using wo)
  rw[eq,uwM _ _ _ ln qn,b9V,add_comm] at h
  exact h
 refine⟨Q',afx,qn,qp,Di,u8K Q _ Q' g eq _ zcap,V,?_,?_⟩
 ·intro i
  have hr:=cpG x c d i (y i) Q Q' qn eq
  have ho:UL (m i) (k i) s<=Da Q (x i) (y i):=
   (aOZ g _ _ _).mp (wb i)
  omega
 ·intro z hz P A pd wq D wl
  have wg:W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine wl.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈A
   ·simp only[ite_eq_left h,ite_eq_left ((D i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=>h ((D i).mpr e)),le_refl]
  have wd:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd wq wg
  rw[eq,uiw.u89] at wd
  exact(mul_eq_zero.mp wd).resolve_left (b0l x c d z P)
end
section
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma nqy(n:ℕ)(h:n<=5):
  Pl ((X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
lemma upP{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wg:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(g:R->I)(O:E->I)
  (c:Finset I)(f:ℕ)
  (k m b:I->ℕ)(M:R->ℕ)(G N:E->ℕ)
  (B: ∀ i∈c,∃ r,g r=i/\M r=f)
  (wc: ∀ i,b i≠0 ->
   (∃ r:R,g r=i/\M r=b i)\/(∃ r:E,O r=i/\G r=b i))
  (D:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (U:F=∑ e,cC (D e)*ucS e.1)(height:mixed q F<=H)
  (wa:Irreducible F)(h:F.natDegree=1)(V:contactDeriv F=0)
  (n:wdeg w F<=WF)(wh:w-1<=WF)
  (o:(F.coeff 1).natDegree=4)
  (wd: ∀ i,twOrdGE (localized (x i) (y i) D) (k i))
  (Q: ∀ j,(F.coeff j).natDegree<=5)
  (C:Irreducible (adY F))
  (l: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) D) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wb: ∀ r,k (g r)=2)
  (we: ∀ r,GU (F.coeff 1) (x (g r))≠0)
  (L:E->Nu K)(db:E->ℕ)
  (hd: ∀ i,db i<=JB)(S: ∀ i,L i≠0)
  (wf: ∀ i,N i<=5)(hL: ∀ i,Pl (L i) 0 (db i) H)
  (t: ∀ r,(localized (x (O r)) (y (O r)) D).coeff 0=
   (X:Nu K)^(N r)*L r)
  (p:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.acV (m (g r)) s (M r) J (T+s*H)))+
    Fintype.card (akd E s JB T H G)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (alu E s JB T H G db)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*f*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*f else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=nTU hw hs hH wg x y hy k m g O M G
  D F U height wa h V C d dn dp cap Q wd l (fun i=>(X:Nu K)^N i) L db hd S
  (fun i=>nqy (N i) (wf i)) hL p
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have A:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J h gs cap.le capG
 exact urR hw hs x y g O c f k m b M G N B wc
  D F U height wa h V n wh o wd wb we u v proper A primary rtests L t etests
end
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.KW
open Polynomial ubi ubw uck ucz
open ucK Sf DG ukq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
lemma TB(m s q T:ℕ)(a:q*(s+2*m)<=T+1):
  Fintype.card (FC m s q T)+q*tH m s=rankKerD m s*(T+1):=by
 have card:Fintype.card (FC m s q T)=
   ∑ e:IL m s,(T+1-q*akE e.val):=by
  simp only[FC,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Fintype.card_fin _
 rw[<-ego,card]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _ = ∑ _e:IL m s,(T+1):=by
   apply Finset.sum_congr rfl
   intro e _
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (unw.egn m s e)).trans a)
  _=_:=by simp[nsmul_eq_mul,u3v,hFC,Nat.cast_id]
def MY(m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.KW
namespace ProximityPrize.SubmissionBinaryLower.sN
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure qZ where
 b:ℕ
 s:ℕ
 r:ℕ
 t:ℕ
 e:ℕ
 J:ℕ
 pDeg:ℕ
 pWt:ℕ
 pGap:ℕ
 aux1:ℕ
 pSeed1:ℕ
 pBud1:ℕ
 isTight:Bool
 ttB:ℕ
 excStep:ℕ
 q1:aax
 q2:aax
 mS0:ℕ
 mS1:ℕ
 mS2:ℕ
 mS3:ℕ
 mS4:ℕ
 mS5:ℕ
 mS6:ℕ
 mS7:ℕ
 mC0:ℕ
 mC1:ℕ
 mC2:ℕ
 mC3:ℕ
 mC4:ℕ
 mC5:ℕ
 mC6:ℕ
 mC7:ℕ
 rkB0s:ℕ
 lmB0s:ℕ
 rkB0c:ℕ
 lmB0c:ℕ
 rkB1c:ℕ
 lmB1c:ℕ
 rkE0s:ℕ
 lmE0s:ℕ
 rkE2c:ℕ
 lmE2c:ℕ
 rkR0s:ℕ
 lmR0s:ℕ
 rkR2c:ℕ
 lmR2c:ℕ
 rkT0s:ℕ
 lmT0s:ℕ
 rkT3c:ℕ
 lmT3c:ℕ
def qZ.pw(c:qZ)(q:ℕ):aax:=if q=1 then c.q1 else c.q2
def qZ.aPe(c:qZ):ℕ:=MY (c.b+c.r) c.s c.r c.J
def qZ.aec(c:qZ):ℤ:=
 (2*((c.s:ℤ)+1)*c.e+(c.excStep:ℤ)*c.e*((c.e:ℤ)-1))/2
def qZ.aiZ(c:qZ):ℤ:=
  let s:ℤ:=c.s;let a:ℤ:=c.J+c.s;let e:ℤ:=c.e;let b:ℤ:=c.excStep
  (6*(s+1)*(a+1)*e +
   3*(b*(a+1)+7*(s+1))*(e*(e-1)) +
   7*b*(e*(e-1)*(2*e-1)))/6
noncomputable def OL {a b:I->K}{q:ℕ}(f:Model a b q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
noncomputable def qZ.weight (c:qZ){a d:I->K}{q:ℕ}(f:Model a d q):ℕ:=
 2*(c.b*A+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card)-1
noncomputable def qZ.Ie (c:qZ){a d:I->K}{q:ℕ}(f:Model a d q)(i:I):ℕ:=
 c.b+(if i∈regular f then c.r else 0)+(if i∈three f then c.t else 0)+(if i∈OL f then c.e else 0)
noncomputable def qZ.abZ (c:qZ){a b:I->K}{q:ℕ}(f:Model a b q)(i:I):ℕ:=
 (if i∈regular f then c.r else 0)+(if i∈OL f then c.e else 0)
def qZ.OO(c:qZ)(n₀ n₁ n₃ E:ℤ):ℤ:=
 ((2*(c.b*1476421+c.r*2097152)-1:ℕ):ℤ) -
  2*(c.r:ℤ)*(n₀+n₁)+(2*(c.t:ℤ)-2*c.r)*n₃+(2*(c.e:ℤ)-2*c.r)*E
def qZ.LU(c:qZ)(q T H m k:ℕ):ℤ:=
 (rankKerD m c.s:ℤ)*(T+1)-q*(tH m c.s) -
  ((rankKerD (m-k) (c.s-1):ℤ)*((T:ℤ)-H+1)-q*(tH (m-k) (c.s-1)))
def qZ.UC(d b c a:ℕ)(q T H:ℤ):ℤ:=
 (d:ℤ)*(T+1)-q*b-((c:ℤ)*(T-H+1)-q*a)
def qZ.afL(c:qZ)(q h:ℕ)(W tau:ℤ):ℤ:=
 let T:ℤ:=c.aux1*q
 (W+1)*((T+1)*c.mS0-q*c.mS1-h*c.mS2) -
  (T+1)*c.mS3+q*c.mS4+h*c.mS5 -
  tau*((T+1)*c.mS2-q*c.mS6-h*c.mS7)
def qZ.afK(c:qZ)(q H h:ℕ)(W WF tau:ℤ):ℤ:=
 let T:ℤ:=c.aux1*q
 (W-WF+2)*((T-H+1)*c.mC0-q*c.mC1-h*c.mC2) -
  (T-H+1)*c.mC3+q*c.mC4+h*c.mC5 -
  tau*((T-H+1)*c.mC2-q*c.mC6-h*c.mC7)
def qZ.bca(c:qZ)(q H:ℕ)(n₀ n₁ n₃ a b:ℤ):ℤ:=
 let T:ℤ:=c.aux1*q
 let d:=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let e:=qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H
 let g:=qZ.UC c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H
 let h:=qZ.UC c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H
 let f:=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 n₀*d+n₁*e+b*g+a*h+n₃*f +
  a*((c.aPe:ℤ)*(T+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
  b*(2*c.aec*(T+1)+c.aiZ*H)
def qZ.KX(c:qZ)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=c.OO n₀ n₁ n₃ E
 c.afL q h W tau-c.afK q H h W (t+5242874) tau -
  2*c.bca q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def qZ.MC(c:qZ)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.OO n₀ n₁ n₃ E /\
 1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.OO n₀ n₁ n₃ E-(t+5242874) /\
 0 < c.KX q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.KX q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau
def qZ.cBY(c:qZ)(a:ℤ)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.OO n₀ n₁ n₃ E /\
 1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.OO n₀ n₁ n₃ E-(t+5242874) /\
 0 < c.KX q (5*q) 0 t n₀ n₁ n₃ E tau+a /\
 0 < c.KX q (42*q) 0 t n₀ n₁ n₃ E tau+a /\
 0 < c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau+a
def qZ.bzm(c:qZ)(q H h:ℕ):ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ:=
 let T:ℤ:=c.aux1*q
 let y:ℤ:=(T+1)*c.mS0-q*c.mS1-h*c.mS2
 let E:ℤ:= -((T+1)*c.mS3)+q*c.mS4+h*c.mS5
 let k:ℤ:= -((T+1)*c.mS2-q*c.mS6-h*c.mS7)
 let l:ℤ:=(T-H+1)*c.mC0-q*c.mC1-h*c.mC2
 let A:ℤ:= -((T-H+1)*c.mC3)+q*c.mC4+h*c.mC5
 let d:ℤ:= -((T-H+1)*c.mC2-q*c.mC6-h*c.mC7)
 let G:ℤ:=((2*(c.b*1476421+c.r*2097152)-1:ℕ):ℤ)
 let z:ℤ:= -(2*(c.r:ℤ))
 let J:ℤ:=2*(c.t:ℤ)-2*c.r
 let L:ℤ:=2*(c.e:ℤ)-2*c.r
 let f:ℤ:=y-l
 let p:=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let u:=qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H
 let w:=qZ.UC c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H
 let x:=qZ.UC c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H
 let v:=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 let a:ℤ:=x+((c.aPe:ℤ)*(T+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0))
 let g:ℤ:=w+(2*c.aec*(T+1)+c.aiZ*H)
 let B:=y+E-l*(2-5242874)-A+f*G-2*(2097152*a)
 let D:=l
 let m:=f*z-2*(p-a)
 let n:=f*z-2*(u-a)
 let o:=f*J-2*(v-a)
 let C:=f*L-2*(g-a)
 let j:=k-d
 (B,D,m,n,o,C,j)
lemma cOb(c:qZ)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ):
  let v:=c.bzm q H h
  c.KX q H h t n₀ n₁ n₃ E tau =
   v.1+v.2.1*t+v.2.2.1*n₀+v.2.2.2.1*n₁+v.2.2.2.2.1*n₃ +
   v.2.2.2.2.2.1*E+v.2.2.2.2.2.2*tau:=by
 dsimp only[qZ.KX,qZ.afL,qZ.afK,qZ.bca,qZ.OO,qZ.bzm]
 ring
def qZ.DN(c:qZ)(q H h:ℕ)(f j b d e g a:ℤ):Bool:=
 let v:=c.bzm q H h
 v.1 == f && v.2.1 == j && v.2.2.1 == b && v.2.2.2.1 == d &&
 v.2.2.2.2.1 == e && v.2.2.2.2.2.1 == g && v.2.2.2.2.2.2 == a
lemma CI{c:qZ}{q H h:ℕ}{j l e f g k b:ℤ}
  (a:c.DN q H h j l e f g k b=true)
  (t n₀ n₁ n₃ E tau:ℤ):
  c.KX q H h t n₀ n₁ n₃ E tau =
   j+l*t+e*n₀+f*n₁+g*n₃+k*E+b*tau:=by
 unfold qZ.DN at a
 simp only[Bool.and_eq_true,beq_iff_eq] at a
 obtain⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := a
 have d:=cOb c q H h t n₀ n₁ n₃ E tau
 dsimp only at d
 rw[h1,h2,h3,h4,h5,h6,h7] at d
 exact d
def qZ.asL(c:qZ):ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ:=
  let a:ℤ:=((2*(c.b*1476421+c.r*2097152)-1:ℕ):ℤ)
  (1048575*((c.J:ℤ)+c.s),c.s,1048575*((c.J:ℤ)+c.s-5),(c.s:ℤ)-1,
   a,-(2*(c.r:ℤ)),2*(c.t:ℤ)-2*c.r,2*(c.e:ℤ)-2*c.r)
def qZ.agN(c:qZ)(a d b e f j g h:ℤ):Bool:=
 let v:=c.asL
 v.1 == a && v.2.1 == d && v.2.2.1 == b && v.2.2.2.1 == e &&
 v.2.2.2.2.1 == f && v.2.2.2.2.2.1 == j && v.2.2.2.2.2.2.1 == g && v.2.2.2.2.2.2.2 == h
lemma agl{c:qZ}{d e l m f k g j:ℤ}
    (a:c.agN d e l m f k g j=true)(n₀ n₁ n₃ E tau:ℤ)
    (h:d+e*tau<=f+k*(n₀+n₁)+g*n₃+j*E):
    1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.OO n₀ n₁ n₃ E:=by
  unfold qZ.agN at a
  simp only[Bool.and_eq_true,beq_iff_eq] at a
  obtain⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩ := a
  have b:1048575*((c.J:ℤ)+c.s)+c.s*tau-c.OO n₀ n₁ n₃ E =
      c.asL.1+c.asL.2.1*tau -
      (c.asL.2.2.2.2.1+c.asL.2.2.2.2.2.1*(n₀+n₁) +
       c.asL.2.2.2.2.2.2.1*n₃+c.asL.2.2.2.2.2.2.2*E):=by
    dsimp only[qZ.asL,qZ.OO];ring
  rw[h1,h2,h5,h6,h7,h8] at b;linarith
lemma agm{c:qZ}{l m d e f k g j:ℤ}
    (a:c.agN l m d e f k g j=true)(t n₀ n₁ n₃ E tau:ℤ)
    (h:d+e*tau<=f+k*(n₀+n₁)+g*n₃+j*E-(t+5242874)):
    1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.OO n₀ n₁ n₃ E-(t+5242874):=by
  unfold qZ.agN at a
  simp only[Bool.and_eq_true,beq_iff_eq] at a
  obtain⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := a
  have b:1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau-(c.OO n₀ n₁ n₃ E-(t+5242874)) =
      c.asL.2.2.1+c.asL.2.2.2.1*tau -
      (c.asL.2.2.2.2.1+c.asL.2.2.2.2.2.1*(n₀+n₁) +
       c.asL.2.2.2.2.2.2.1*n₃+c.asL.2.2.2.2.2.2.2*E-(t+5242874)):=by
    dsimp only[qZ.asL,qZ.OO];ring
  rw[h3,h4,h5,h6,h7,h8] at b;linarith
def qZ.fF8(c:qZ)(a:ℕ):Bool:=
  decide (
    1<=c.b/\2<=c.s/\5<=c.J/\5<=c.J+c.s /\
    2<=c.b+c.e/\2<=c.b+c.r/\3<=c.b+c.t /\
    42<=c.aux1 /\
    5677590<=2*(c.b*1476421)-1 /\
    c.J+43*c.s<=c.aux1 /\
    c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1 /\
    c.aux1+c.s*42<=c.pSeed1 /\
    2*(c.b+c.r)<=c.J+c.s/\c.r<=c.b+c.r /\
    (c.isTight=false\/c.J+4*c.s<=c.aux1) /\
    c.J+4*c.s<=c.pDeg /\
    2*(c.b*1476421+max (299639*c.e) (99879*c.t+2*c.e))-1+c.s*4629016<=c.pWt /\
    a<=c.pGap+1
  )
structure cbi (c:qZ)(bound77:ℕ) where
 hufc:oN 1048575 c.s c.J (c.J+c.s+1) = ![c.mS0,c.mS1,c.mS2,c.mS3,c.mS4,c.mS5,c.mS6,c.mS7]
 hufa:oN 1048575 (c.s-1) (c.J-4) ((c.J-4)+(c.s-1)+1) = ![c.mC0,c.mC1,c.mC2,c.mC3,c.mC4,c.mC5,c.mC6,c.mC7]
 hallow1:uhe.ail c.b c.pDeg c.pWt c.pGap 1 (c.pSeed1*1) (c.pBud1*1) c.q1=true
 hallow2:uhe.ail c.b c.pDeg c.pWt c.pGap 2 (c.pSeed1*2) (c.pBud1*2) c.q2=true
 husd:c.isTight=false\/DG.usd (c.b+c.r) c.s c.r c.J=6*c.ttB
 hok:c.fF8 bound77=true
 hrkB0s:rankKerD c.b c.s=c.rkB0s/\tH c.b c.s=c.lmB0s
 hrkB0c:rankKerD c.b (c.s-1)=c.rkB0c/\tH c.b (c.s-1)=c.lmB0c
 hrkB1c:rankKerD (c.b-1) (c.s-1)=c.rkB1c/\tH (c.b-1) (c.s-1)=c.lmB1c
 hrkE0s:rankKerD (c.b+c.e) c.s=c.rkE0s/\tH (c.b+c.e) c.s=c.lmE0s
 hrkE2c:rankKerD (c.b+c.e-2) (c.s-1)=c.rkE2c/\tH (c.b+c.e-2) (c.s-1)=c.lmE2c
 hrkR0s:rankKerD (c.b+c.r) c.s=c.rkR0s/\tH (c.b+c.r) c.s=c.lmR0s
 hrkR2c:rankKerD (c.b+c.r-2) (c.s-1)=c.rkR2c/\tH (c.b+c.r-2) (c.s-1)=c.lmR2c
 hrkT0s:rankKerD (c.b+c.t) c.s=c.rkT0s/\tH (c.b+c.t) c.s=c.lmT0s
 hrkT3c:rankKerD (c.b+c.t-3) (c.s-1)=c.rkT3c/\tH (c.b+c.t-3) (c.s-1)=c.lmT3c
abbrev qZ.dzx(c:qZ):=c.fF8 (2*c.e*299639+c.s*86000)
abbrev Cert(c:qZ):=cbi c (2*c.e*299639+c.s*86000)
private lemma aY5:A=1476421:=rfl
private lemma aRx:0 < 1476421:=by decide+kernel
private lemma bgT:(wY-1:ℕ)=1048574:=by decide+kernel
private lemma hwY1:1 < wY:=by decide+kernel
lemma ue9{a b:I->K}{q:ℕ}(f:Model a b q):
 (OL f).card=(uc1.exceptions f).card:=rfl
lemma ud4{a b:I->K}{q:ℕ}(f:Model a b q):
  (OL f).card=tM f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have c:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i => ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=OL f:=by unfold B OL;rw[Finset.filter_filter]
 rw[s,e] at c
 have d:tM f=B.card-(regular f).card:=rfl
 omega
lemma cau(c:qZ):
  (∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1))=c.aec:=by
 have h:2*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)) =
   2*((c.s:ℤ)+1)*c.e+(c.excStep:ℤ)*c.e*((c.e:ℤ)-1):=by
  induction c.e with
  | zero=>simp
  | succ n ih=>rw[Finset.sum_range_succ,mul_add,ih];push_cast;ring
 unfold qZ.aec
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(2:ℤ)≠0) (by rw[mul_comm,h];ring)).symm
lemma car(c:qZ):
  (∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=c.aiZ:=by
 have h:6*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)) =
   6*((c.s:ℤ)+1)*(((c.J:ℤ)+c.s)+1)*c.e +
   3*((c.excStep:ℤ)*(((c.J:ℤ)+c.s)+1)+7*((c.s:ℤ)+1))*(c.e*((c.e:ℤ)-1)) +
   7*(c.excStep:ℤ)*(c.e*((c.e:ℤ)-1)*(2*c.e-1)):=by
  induction c.e with
  | zero=>simp
  | succ n ih=>rw[Finset.sum_range_succ,mul_add,ih];push_cast;ring
 unfold qZ.aiZ;dsimp only
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ)≠0) (by rw[mul_comm,h];ring)).symm
lemma hXM(c:qZ)(d:c.excStep=3)(j:2<=c.J+c.s)(n T H:ℕ)(p:H<=T):
  (Fintype.card (akd (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) -
   Fintype.card (alu (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)) <=
   n*(2*c.aec*((T:ℤ)+1)+c.aiZ*H):=by
 have b:
    (∑ i:Fin c.e,(((bHm c.s (c.J+c.s) T H i.val).card:ℤ)-(bHG c.s (c.J+c.s) T H 2 i.val).card)) <=
    2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
  have h:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
     2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
    have a:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
      (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)) +
      (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
     rw[Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro i _;ring
    have f:=cau c;have g:=car c;rw[d] at f g
    push_cast at f g;rw[a,f,g];ring
  rw[<- h, <- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold bHm bHG;rw[ar8,ar8]
  have k:H<=T+i.val*H:=p.trans (Nat.le_add_right ..)
  have l:2<=c.J+c.s+5*i.val:=j.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub k,Nat.cast_sub l]
  have q:0<=((c.s:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[q]
 have o:(Fintype.card (akd (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((bHm c.s (c.J+c.s) T H i.val).card:ℤ)):=by
  simp only[akd,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have m:(Fintype.card (alu (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((bHG c.s (c.J+c.s) T H 2 i.val).card:ℤ)):=by
  simp only[alu,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[o,m, <- mul_sub, <- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)
private lemma aWv(wf:ℕ)(k:I->ℕ)(Az:Finset I):
    (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
  classical
  have a:(∑ i∈Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have b (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only[b,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw[a];ring
lemma ugr(c:qZ)(q H h:ℕ)(m:q=1\/q=2)
  (l:5*q<=H)(k:H<=42*q)(g:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ)(d:c.MC q t n₀ n₁ n₃ E tau):
  0 < c.KX q H h t n₀ n₁ n₃ E tau:=by
 obtain⟨_,_,p0,p1,p2⟩ := d
 have n:37*(q:ℤ)*c.KX q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*c.KX q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*c.KX q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold qZ.KX qZ.afL qZ.afK qZ.bca qZ.UC;push_cast;ring
 have o:0 < q:=by rcases m with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have j:0<=(h:ℤ):=by omega
 by_contra! f
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) f
 rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg j p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg j p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
lemma jWL(c:qZ)(d:ℤ)(q H h:ℕ)(n:q=1\/q=2)
  (m:5*q<=H)(l:H<=42*q)(j:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ)(f:c.cBY d q t n₀ n₁ n₃ E tau):
  0 < (c.KX q H h t n₀ n₁ n₃ E tau+d):=by
 obtain⟨_,_,p0,p1,p2⟩ := f
 have o:37*(q:ℤ)*(c.KX q H h t n₀ n₁ n₃ E tau+d) =
   (42*(q:ℤ)-H)*(c.KX q (5*q) 0 t n₀ n₁ n₃ E tau+d) +
   ((H:ℤ)-5*q-h)*(c.KX q (42*q) 0 t n₀ n₁ n₃ E tau+d) +
   (h:ℤ)*(c.KX q (42*q) (37*q) t n₀ n₁ n₃ E tau+d):=by
  unfold qZ.KX qZ.afL qZ.afK qZ.bca qZ.UC;push_cast;ring
 have p:0 < q:=by rcases n with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have k:0<=(h:ℤ):=by omega
 by_contra! g
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) g
 rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg k p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg k p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private lemma uf1(c:qZ)(j:1<=c.b)(d n₀ n₁ n₃ E:ℕ)(f:n₀+n₁+n₃+d+E=2097152):
    ((2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E)-1:ℕ):ℤ) =
     c.OO n₀ n₁ n₃ E:=by
  have a:1<=c.b*1476421:=Nat.mul_pos j aRx
  have g:1<=2*(c.b*1476421+c.r*d+c.t*n₃+c.e*E):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h:1<=2*(c.b*1476421+c.r*2097152):=
    Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold qZ.OO
  rw[Nat.cast_sub g,Nat.cast_sub h]
  have k:(d:ℤ)=2097152-n₀-n₁-n₃-E:=by omega
  push_cast;rw[k];ring
private lemma ugs(c:qZ)(E:1<=c.b){l m:I->K}{q:ℕ}(f:Model l m q)
    (Az:Finset I)(d:A<=Az.card)(a:three f⊆Az):
    c.weight f < ∑ i:I,if i∈Az then 2*c.Ie f i else 2*c.abZ f i:=by
  classical
  have split (i:I):
      (if i∈Az then 2*c.Ie f i else 2*c.abZ f i) =
       (if i∈Az then 2*c.b else 0) +
       (if i∈regular f then 2*c.r else 0) +
       (if i∈three f then 2*c.t else 0) +
       (if i∈OL f then 2*c.e else 0):=by
    by_cases o:i∈Az
    · by_cases s:i∈regular f<;>by_cases D:i∈three f<;>by_cases p:i∈OL f<;>
       simp only[o,s,D,p,ite_true,ite_false,qZ.Ie]<;>ring
    · have H:i ∉ three f:=fun G=>o (a G)
      by_cases s:i∈regular f<;>by_cases p:i∈OL f<;>
       simp only[o,s,H,p,ite_true,ite_false,qZ.abZ]<;>ring
  have j (S:Finset I)(k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[split,Finset.sum_add_distrib,j]
  unfold qZ.weight;rw[aY5] at d ⊢
  have u:c.b*1476421<=c.b*Az.card:=Nat.mul_le_mul_left c.b d
  have h:1<=c.b*1476421:=Nat.mul_pos E aRx
  have v:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have x:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have y:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have w:(OL f).card*(2*c.e)=2*(c.e*(OL f).card):=by ring
  rw[v,x,y,w]
  exact(fun n g B C z (h1:n<=g)(h2:1<=n) =>
    (by omega:2*(n+B+C+z)-1 < 2*g+2*B+2*C+2*z))
    _ _ _ _ _ u h
private lemma aHh(b s k r t e l:ℕ)(c:k<=3)
  (a:UL (b+r+t+e) k s<=l+2*r):
  (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[UL] at a ⊢<;>omega
private lemma ipR(e t b a:ℕ)(h:b+3*a<=299639):
    t*a+e*b<=max (299639*e) (99879*t+2*e):=by
  by_cases l:3*e<=t
  · have g:a<=99879:=by omega
    have f:b<=3*(99879-a)+2:=by omega
    have j:e*b<=e*(3*(99879-a)+2):=Nat.mul_le_mul_left e f
    have k:3*e*(99879-a)<=t*(99879-a):=Nat.mul_le_mul_right _ l
    have c:t*a+t*(99879-a)=99879*t:=by rw[<- Nat.mul_add,Nat.add_sub_of_le g,Nat.mul_comm]
    have n:e*(3*(99879-a)+2)=3*e*(99879-a)+2*e:=by ring
    exact le_trans (by omega:t*a+e*b<=99879*t+2*e) (le_max_right _ _)
  · have d:t<=3*e:=by omega
    have j:3*(t*a+e*b)=3*t*a+3*e*b:=by ring
    have k:t*a<=3*e*a:=Nat.mul_le_mul_right a d
    have m:e*(b+3*a)=e*b+3*e*a:=by ring
    have c:t*a+e*b<=e*(b+3*a):=by omega
    have n:e*(b+3*a)<=e*299639:=Nat.mul_le_mul_left e h
    have o:e*299639=299639*e:=Nat.mul_comm e 299639
    exact le_trans (by omega:t*a+e*b<=299639*e) (le_max_left _ _)
private lemma i1f(w a e h b M f g d:ℕ)
 (h1:w+2*e<=2*(a+e+h+b)-1+f)
 (h2:h+b<=M)(h3:f<=g)(h4:2*(a+M)-1+g<=d)(c:1<=a):
 w<=d:=by omega
private lemma ufw(c:qZ)(n:1<=c.b)
  (m:2*(c.b*1476421+max (299639*c.e) (99879*c.t+2*c.e))-1+c.s*4629016<=c.pWt)
  {g h:I->K}{q:ℕ}{f:Model g h q}{Q:BiPoly (Polynomial K)}
  (p:f.WF<=5677590)(a:(OL f).card+3*(three f).card<=299639)
  (j:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1))):
  tG Q wY<=c.pWt:=by
 rw[bgT] at j;unfold qZ.weight at j;rw[aY5] at j
 have k:=ipR c.e c.t (OL f).card (three f).card a
 have l:f.WF-1048574<=4629016:=by omega
 have o:c.s*(f.WF-1048574)<=c.s*4629016:=Nat.mul_le_mul_left c.s l
 have d:2*c.r*(regular f).card=2*(c.r*(regular f).card):=by ring
 rw[d] at j
 exact i1f _ _ _ _ _ _ _ _ _ j k o m (Nat.mul_pos n aRx)
lemma nXu{e g:I->K}{q:ℕ}(f:Model e g q)
  (Az:Finset I)(d:A<=Az.card)(c: ∀ i,f.k i<=3)(a:three f⊆Az):
  G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*(count f.k 0:ℤ) +
   2*(count f.k 1:ℤ)-234963-2*(count f.k 3:ℤ):=by
 classical
 have m:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (aWv f.WF f.k Az).symm
 have b (i:I):(if i∈Az then (3:ℤ) else 0) +
   (if f.k i=3 then (2:ℤ) else 0) <=
   (if i∈Az then ucU.charge (f.k i) else 0) +
   (if f.k i=0 then (4:ℤ) else 0)+(if f.k i=1 then (2:ℤ) else 0):=by
  have n:f.k i=3->i∈Az:=fun h=>a (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  unfold ucU.charge
  rw[min_eq_left (c i)]
  by_cases l:f.k i=3
  ·simp[l,n l]
  ·split_ifs<;>omega
 have j:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
  <- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at j
 rw[bgT] at m
 unfold count
 rw[aY5] at d
 omega
private lemma ufv(c:qZ){a:ℕ}(H:1<=c.b)
    (x:a<=c.pGap+1)
    {g j:I->K}{q:ℕ}{f:Model g j q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(o: ∀ i,f.k i<=3)(n:three f⊆Az)(E:(OL f).card<=299639)
    (L:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (B: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow g j q i)+(if i∈regular f then 2*c.r else 0))
    (l:2*(c.e:ℤ)*(tM f:ℤ)+(c.s:ℤ)*G_val f.WF f.k Az<=(a:ℤ)):
    (tG Q wY:ℤ) -
     (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow g j q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=c.pGap:=by
  classical
  have C (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈OL f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      Da Q (BinaryIRSProfile.domain i) (linePow g j q i):=by
    have h:=aHh c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈OL f then c.e else 0)
      (Da Q (BinaryIRSProfile.domain i) (linePow g j q i)) (o i)
      (by simpa only[qZ.Ie,mul_ite,mul_zero] using B i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have m:=Finset.sum_le_sum (s:=Az) (fun i _=>C i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr n,
    Finset.sum_const,Finset.sum_const,Finset.sum_const, <- Finset.mul_sum] at m
  simp only[nsmul_eq_mul] at m
  have D:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
    (aWv f.WF f.k Az).symm
  have w:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (o i)]
  rw[w,bgT] at D
  have J:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr L;have z:=f.lower;rw[bgT] at h z
    have y:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos H aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have G:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub y];push_cast;ring
    push_cast [Nat.cast_sub z] at h;linarith only[h,G]
  rw[<- ud4,D] at l
  have d:(0:ℤ)<=((Az∩OL f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have p:(a:ℤ)<=(c.pGap:ℤ)+1:=by exact_mod_cast x
  have u:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have v:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[aY5];push_cast at m l d ⊢
  linarith only[J,m,l,d,p,u,v]
private lemma ugm(c:qZ){y z:I->K}{q:ℕ}(f:Model y z q)(T H:ℕ)(w: ∀ i,f.k i<=3):
    (∑ i:I,c.LU q T H (c.Ie f i) (f.k i)) =
     (count f.k 0:ℤ)*c.LU q T H c.b 0 +
     (count f.k 1:ℤ)*c.LU q T H c.b 1 +
     (tM f:ℤ)*c.LU q T H (c.b+c.e) 2 +
     ((regular f).card:ℤ)*c.LU q T H (c.b+c.r) 2 +
     (count f.k 3:ℤ)*c.LU q T H (c.b+c.t) 3:=by
  classical
  let p:=Finset.univ.filter fun i:I=>f.k i=0
  let s:=Finset.univ.filter fun i:I=>f.k i=1
  let j:=OL f
  let l:=regular f
  let u:=Finset.univ.filter fun i:I=>f.k i=3
  have n: ∀ i:I,
      c.LU q T H (c.Ie f i) (f.k i) =
      (if i∈p then c.LU q T H c.b 0 else 0) +
      (if i∈s then c.LU q T H c.b 1 else 0) +
      (if i∈j then c.LU q T H (c.b+c.e) 2 else 0) +
      (if i∈l then c.LU q T H (c.b+c.r) 2 else 0) +
      (if i∈u then c.LU q T H (c.b+c.t) 3 else 0):=by
    intro i;have A:=w i
    have g (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have d (h:f.k i≠2):i ∉ OL f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have a (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    interval_cases hki:f.k i
    · have o:=g (by decide);have x:=d (by decide);have v:=a (by decide)
      simp[p,s,j,l,u,hki,o,x,v,qZ.Ie]
    · have o:=g (by decide);have x:=d (by decide);have v:=a (by decide)
      simp[p,s,j,l,u,hki,o,x,v,qZ.Ie]
    · have v:=a (by decide)
      by_cases m:exceptional f i
      · have o:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 m
        have he:i∈OL f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        simp[p,s,j,l,u,hki,o,he,v,qZ.Ie]
      · have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,m⟩
        have he:i ∉ OL f:=fun h=>m (Finset.mem_filter.mp h).2.2
        simp[p,s,j,l,u,hki,hr,he,v,qZ.Ie]
    · have o:=g (by decide);have x:=d (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp[p,s,j,l,u,hki,o,x,ht,qZ.Ie]
  simp only[n,Finset.sum_add_distrib, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only[p,s,j,l,u]
  rw[ud4];rfl
lemma ugg{α:Type*}(s:Finset α)(f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
lemma uex(S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S, ∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i a;exact⟨e.symm ⟨i,a⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,a⟩)⟩
lemma ueH(c:qZ){d e:I->K}{q:ℕ}(f:Model d e q)(i:I)(h:i∈regular f):
  f.k i=2/\GU (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 /\
   c.Ie f i=c.b+c.r/\c.abZ f i=c.r:=by
 have a:=(Finset.mem_filter.mp h).2
 have m:i ∉ three f:=fun l=>(by decide:(2:ℕ)≠3) (a.1.symm.trans (Finset.mem_filter.mp l).2)
 have g:i ∉ OL f:=fun j=>a.2 (Finset.mem_filter.mp j).2.2
 refine⟨a.1,a.2, ?_, ?_⟩
 ·simp[qZ.Ie,h,m,g]
 ·simp[qZ.abZ,h,g]
lemma ax4(c:qZ){b d:I->K}{q:ℕ}(f:Model b d q)(i:I)(h:i∈OL f):
  f.k i=2/\exceptional f i/\c.abZ f i=c.e:=by
 have a:=(Finset.mem_filter.mp h).2
 have j:i ∉ regular f:=fun g=>(Finset.mem_filter.mp g).2.2 a.2
 exact⟨a.1,a.2,by simp[qZ.abZ,j,h]⟩
lemma b0n(c:qZ){a d:I->K}{q H:ℕ}(f:Model a d q)
  (height:mixed q f.F<=H)(i:I)(g:i∈OL f):
  ∃ L:Nu K,L≠0/\Pl L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow a d q i) f.fc).coeff 0=(Polynomial.X:Nu K)^(2+1)*L:=by
 obtain⟨k,ex,_⟩ := ax4 c f i g
 obtain⟨L,n,b,e⟩ := ukE f height i ex
 rw[k] at b e;exact⟨L,n,b,e⟩
private lemma aZv(c:qZ){a d:I->K}{q:ℕ}(f:Model a d q)(i:I):
  c.Ie f i<=c.b+c.r+c.t+c.e:=by
 unfold qZ.Ie;split_ifs<;>omega
lemma ugn{c d:I->K}{q:ℕ}(f:Model c d q)(b: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+tM f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have a:=ucg.aUN (Finset.univ:Finset I) f.k b (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,ahk.ahW,mul_one] at a
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at a
 have g:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i e
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp e).2.1⟩
 have h:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine⟨?_,h⟩
 have j:tM f=count f.k 2-(regular f).card:=rfl
 omega
lemma a5u{a b:I->K}{q:ℕ}(f:Model a b q){i:I}(c:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp c).2
lemma ugk{a b:ℕ}(h:a=b)(w s q T J d c:ℕ):
 Fintype.card (SU w a s q T J d c) =
 Fintype.card (SU w b s q T J d c):=by cases h;rfl
lemma ugx{n b:ℕ}(a:Fin n->ℕ)(s v J T:ℕ)(c: ∀ j,a j=b):
  (∑ j,Fintype.card (DG.acV (a j) s v J T)) =
  n*Fintype.card (DG.acV b s v J T):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
lemma cR1{n b:ℕ}(a:Fin n->ℕ)(s v J q T:ℕ)(c: ∀ j,a j=b):
  (∑ j,Fintype.card (DG.aap (a j) s v J q T)) =
  n*Fintype.card (DG.aap b s v J q T):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
lemma iOS{c:qZ}(a:Cert c)(T H:ℕ):
  (Fintype.card (DG.acV (c.b+c.r) c.s c.r c.J (T+c.s*H)):ℤ) =
  (c.aPe:ℤ)*((T:ℤ)+c.s*H+1):=by
 have d:=of_decide_eq_true a.hok
 rw[DG.aUG (c.b+c.r) c.s c.r c.J _ d.2.2.2.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
 change ((c.aPe*(T+c.s*H+1):ℕ):ℤ)=(c.aPe:ℤ)*((T:ℤ)+c.s*H+1)
 push_cast;ring
lemma cRR{c:qZ}{d:ℕ}(e:cbi c d)(a:c.isTight=true)(q H:ℕ):
  (Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)):ℤ) =
  (c.aPe:ℤ)*((c.aux1*q:ℕ)+(c.s:ℤ)*H+1)-(c.ttB:ℤ)*q:=by
 have j:=of_decide_eq_true e.hok
 have g:c.J+4*c.s<=c.aux1:=by
  rcases j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
  ·rw[a] at h;cases h
  ·exact h
 have k:q*(c.J+4*c.s)<=c.aux1*q+c.s*H+1:=by
  have:q*(c.J+4*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q g
  rw[Nat.mul_comm q c.aux1] at this;omega
 have husd:DG.usd (c.b+c.r) c.s c.r c.J=6*c.ttB:=by
  rcases e.husd with h | h
  ·rw[a] at h;cases h
  ·exact h
 have f:=DG.uvV (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)
  j.2.2.2.2.2.2.2.2.2.2.2.2.1 j.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k
 rw[husd] at f
 change 6*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H))+q*(6*c.ttB) =
  6*(c.aPe*(c.aux1*q+c.s*H+1)) at f
 zify at f
 push_cast at f ⊢
 linarith only[f]
lemma fE2(z:ℤ){c:qZ}{u:ℕ}(g:cbi c u){wa wb:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model wa wb q)(A:Xo f)(B: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (d:K[X][X])(we:IsReduced ((f.F.coeff 1).coeff 4) d)
    (x:c.cBY z q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
    let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
    H<=T /\
    (2*(Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) +
      2*((∑ i,(Fintype.card (FC (c.Ie f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H)) <
     2*(Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h):ℤ)+z):=by
  classical
  have E:=of_decide_eq_true g.hok
  have hb:1<=c.b:=E.1
  have wl:2<=c.s:=E.2.1
  have wj:5<=c.J:=E.2.2.1
  have y:42<=c.aux1:=E.2.2.2.2.2.2.2.1
  have D:5677590<=2*(c.b*1476421)-1:=E.2.2.2.2.2.2.2.2.1
  have n:c.J+43*c.s<=c.aux1:=E.2.2.2.2.2.2.2.2.2.1
  have O:c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1:=E.2.2.2.2.2.2.2.2.2.2.1
  let H:=mixed q f.F
  let h:=TS d
  let T:=c.aux1*q
  have height:H<=42*q:=A.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q y
    omega
  have v:h+5*q<=H:=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d we).2.2
  have wc:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) v
  obtain⟨part,h3⟩ := ugn f B
  have l:(c.weight f:ℤ)=c.OO (count f.k 0) (count f.k 1) (count f.k 3) (tM f):=by
    unfold qZ.weight;rw[aY5,h3,ud4];exact uf1 c hb (regular f).card _ _ _ _ part
  have L:1048575*(c.J+c.s)+c.s*d.natDegree<=c.weight f:=by
    have:=x.1;rw[<- l] at this;exact_mod_cast this
  have m:f.WF<=c.weight f:=by
    unfold qZ.weight;rw[aY5]
    exact Nat.le_trans hi (Nat.le_trans D (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have G:1048575*((c.J-4)+(c.s-1))+(c.s-1)*d.natDegree<=c.weight f-f.WF:=by
    have:=x.2.1;rw[<- l] at this
    apply Int.ofNat_le.mp
    rw[Nat.cast_sub m,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega:4<=c.J),
      Nat.cast_sub (by omega:1<=c.s),Nat.cast_mul,Nat.cast_sub (by omega:1<=c.s)]
    push_cast at this ⊢;linarith only[this]
  have wk:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    have hh:h<=42*q:=by omega
    have M:h*c.s<=42*q*c.s:=Nat.mul_le_mul_right c.s hh
    have N:q*(c.J+43*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q n
    have wf:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    have h4:q*c.aux1=T:=Nat.mul_comm q c.aux1
    omega
  have cr:q*((c.J-4)+(c.s-1))+h*(c.s-1)<=T-H+1:=by
    have M:h*(c.s-1)<=h*c.s:=Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have N:q*((c.J-4)+(c.s-1))+5*q=q*(c.J+c.s):=by
      have:(c.J-4)+(c.s-1)+5=c.J+c.s:=by omega
      calc q*((c.J-4)+(c.s-1))+5*q=q*((c.J-4)+(c.s-1)+5):=by ring
        _=q*(c.J+c.s):=by rw[this]
    have P:h<=37*q:=by omega
    have hA:h*(c.s-1)<=37*q*(c.s-1):=Nat.mul_le_mul_right _ P
    have wg:37*q*(c.s-1)+37*q=37*q*c.s:=by
      rw[<- Nat.mul_add_one,Nat.sub_add_cancel (by omega:1<=c.s)]
    have wh:37*q*c.s+5*q*c.s=42*q*c.s:=by ring
    have wi:5*q<=5*q*c.s:=Nat.le_mul_of_pos_right (5*q) (by omega)
    have hB:37*q*(c.s-1)+42*q<=42*q*c.s+5*q:=by omega
    have hC:q*(c.J+43*c.s)<=T:=by
      rw[show T=q*c.aux1 from Nat.mul_comm c.aux1 q];exact Nat.mul_le_mul_left q n
    have hD:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    omega
  have W:ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 <=
      2*(Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h):ℤ):=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using L) sr).1
  have C:2*(Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) <=
      ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2:=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using G) cr).2
  have se:ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 =
      c.afL q h (c.weight f) d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufc]
    dsimp only[qZ.afL,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 =
      c.afK q H h (c.weight f) f.WF d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufa,
      Nat.cast_sub m,Nat.cast_sub hT]
    dsimp only[qZ.afK,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have p:=jWL c z q H h hq wc height v _ _ _ _ _ _ x
  have wd:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(tM f:ℤ):=by
    omega
  have o (i:I):c.LU q T H (c.Ie f i) (f.k i) =
      (Fintype.card (FC (c.Ie f i) c.s q T):ℤ) -
       Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H)):=by
    have hd:=aZv c f i
    have r1:q*(c.s+2*c.Ie f i)<=T+1:=by
      have M:c.s+2*c.Ie f i<=c.aux1:=by omega
      have N:q*(c.s+2*c.Ie f i)<=q*c.aux1:=Nat.mul_le_mul_left q M
      rw[Nat.mul_comm q c.aux1] at N;omega
    have r2:q*((c.s-1)+2*(c.Ie f i-f.k i))<=T-H+1:=by
      have M:(c.s-1)+2*(c.Ie f i-f.k i)+42<=c.aux1:=by omega
      have N:q*((c.s-1)+2*(c.Ie f i-f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s-1)+2*(c.Ie f i-f.k i))+42*q
            = q*((c.s-1)+2*(c.Ie f i-f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q M
      rw[Nat.mul_comm q c.aux1] at N;omega
    have a:=TB (c.Ie f i) c.s q T r1
    have b:=TB (c.Ie f i-f.k i) (c.s-1) q (T-H) r2
    unfold qZ.LU;zify [hT] at a b;linarith only[a,b]
  have Q:c.LU q T H c.b 0=qZ.UC c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[Nat.sub_zero,g.hrkB0s.1,g.hrkB0s.2,g.hrkB0c.1,g.hrkB0c.2,T];push_cast;ring
  have R:c.LU q T H c.b 1=qZ.UC c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkB0s.1,g.hrkB0s.2,g.hrkB1c.1,g.hrkB1c.2,T];push_cast;ring
  have U:c.LU q T H (c.b+c.e) 2=qZ.UC c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkE0s.1,g.hrkE0s.2,g.hrkE2c.1,g.hrkE2c.2,T];push_cast;ring
  have V:c.LU q T H (c.b+c.r) 2=qZ.UC c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkR0s.1,g.hrkR0s.2,g.hrkR2c.1,g.hrkR2c.2,T];push_cast;ring
  have S:c.LU q T H (c.b+c.t) 3=qZ.UC c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1*q) H:=by
    unfold qZ.LU qZ.UC;simp only[g.hrkT0s.1,g.hrkT0s.2,g.hrkT3c.1,g.hrkT3c.2,T];push_cast;ring
  have j:ag4 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 +
      2*((∑ i,c.LU q T H (c.Ie f i) (f.k i)) +
        ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
        (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H)) <
      ag4 1048575 (c.weight f) c.s q T c.J d.natDegree h 1+z:=by
    rw[se,ce,ugm c f T H B,Q,R,U,V,S]
    unfold qZ.KX qZ.bca at p
    rw[<- l, <- wd] at p
    have w:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
    rw[w] at p
    dsimp only[T] at p ⊢
    push_cast at p ⊢
    linarith only[p]
  simp only[o] at j
  rw[Finset.sum_sub_distrib] at j
  refine⟨hT, ?_⟩
  linarith only[W,C,j]
lemma dwQ{c:qZ}{a:ℕ}(e:cbi c a){l m:I->K}{q:ℕ}(p:q=1\/q=2)
    (f:Model l m q)(b:Xo f)(g: ∀ i,f.k i<=3)(o:f.WF<=5677590)
    (d:K[X][X])(n:IsReduced ((f.F.coeff 1).coeff 4) d)
    (j:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
    let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
    H<=T /\
    (2*(Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) +
      2*((∑ i,(Fintype.card (FC (c.Ie f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.aPe:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (tM f:ℤ)*(2*c.aec*((T:ℤ)+1)+c.aiZ*H)) <
     2*(Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h):ℤ)):=by
  have z:c.cBY 0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree:=by
    simpa only[qZ.cBY,add_zero,qZ.MC] using j
  simpa only[add_zero] using fE2 0 e p f b g o d n z
private lemma izm{h j:I->K}{q:ℕ}{f:Model h j q}
  {Az:Finset I}(a: ∀ i,f.k i<=3)(c:three f⊆Az)(d:A<=Az.card):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   (f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-234963:=by
 have e:=ucg.aUN Az f.k a (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e;have g:=ucg.aUN Az f.k a (fun x=>x)
 have b (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=by
  unfold count;apply Finset.card_le_card
  intro i l;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp l).2⟩
 have m:count f.k 3<=(Az.filter (fun i=>f.k i=3)).card:=by
  unfold count;apply Finset.card_le_card
  intro i l;exact Finset.mem_filter.mpr ⟨c l,(Finset.mem_filter.mp l).2⟩
 have n:=b 0;have o:=b 1;change 1476421<=Az.card at d;rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Nat.cast_sum,g,Finset.sum_const];simp only[nsmul_eq_mul,mul_one];omega
private lemma jWD(c:qZ)(E:1<=c.b)(D:ℕ)
    {u B:I->K}{q:ℕ}{f:Model u B q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(j: ∀ i,f.k i<=3)(o:three f⊆Az)(L:(OL f).card<=299639)(J:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))(y: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow u B q i)+(if i∈regular f then 2*c.r else 0))(g:2*(c.e:ℤ)*(tM f:ℤ)+c.s*G_val f.WF f.k Az<=(D:ℤ)+1)(M:A<=Az.card):
    (tG Q wY:ℤ) -
     (∑ i∈Az,(Da Q (BinaryIRSProfile.domain i) (linePow u B q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=D:=by
  classical
  have z (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈OL f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      Da Q (BinaryIRSProfile.domain i) (linePow u B q i):=by
    have h:=aHh c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈OL f then c.e else 0)
      (Da Q (BinaryIRSProfile.domain i) (linePow u B q i)) (j i)
      (by simpa only[qZ.Ie,mul_ite,mul_zero] using y i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>z i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have n:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
    (aWv f.WF f.k Az).symm
  have w:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (j i)]
  rw[w,bgT] at n
  have H:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr J;have m:=f.lower;rw[bgT] at h m
    have x:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos E aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have C:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub x];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,C]
  have l:=congrArg (fun G:ℤ=>(c.s:ℤ)*G) n
  rw[<- ud4 f] at g;have d:(0:ℤ)<=((Az∩OL f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have p:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have v:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[aY5];push_cast at a l d ⊢
  linarith only[H,a,l,d,g,p,v]
lemma idq{c:qZ}(wb:Cert c){d l:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model d l q)(p:Xo f)(w: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (o: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (wm: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D n:ℕ)(G:aax)
    (paid:uhe.ail c.b c.pDeg W D q (c.pSeed1*q) (n*q) G=true)
    (m:2*((c.b:ℤ)*1476421+c.t*(count f.k 3:ℤ)+c.e*(tM f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (O:(2*(c.e:ℤ)*(tM f:ℤ)+c.s*((f.WF:ℤ)-5242874 +
      4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-234963)<=(D:ℤ)+1) \/
      (2*(c.e:ℤ)*(tM f:ℤ)+c.s*86000<=(D:ℤ)+1))
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (L:Q≠0)(wi:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (wh: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow d l q i)+(if i∈regular f then 2*c.r else 0))
    (wa: ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow d l q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.Ie f i else 2*c.abZ f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0):
    PC d l q S P Az (n*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true wb.hok
  have hb:1<=c.b:=ok.1
  have H:c.aux1+c.s*42<=c.pSeed1:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have R:c.J+4*c.s<=c.pDeg:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wp:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wo:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=p.height
  have we:(OL f).card<=299639:=by
    have hc:=p.charge;unfold uc1.charge at hc;rw[ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f w
  have T:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
  rw[Fintype.card_fin] at ec
  have wk:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul T height)
  have V: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have wq:(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q H
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have wd:(OL f).card+3*(three f).card<=299639:=by
    rw[ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw[he];have ch:=p.charge;unfold uc1.charge at ch;omega
  have wI:(tG Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((OL f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have wg:=f.lower;rw[bgT] at h wg
    have wf:1<=2*(c.b*1476421+c.r*(regular f).card+c.t*(three f).card+c.e*(OL f).card):=
      Nat.le_trans (Nat.mul_pos hb aRx) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476421+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((OL f).card:ℤ))-1:=by
      unfold qZ.weight;rw[aY5,Nat.cast_sub wf];push_cast;ring
    push_cast [Nat.cast_sub wg] at h;linarith only[h,hW]
  rw[<- h3, <- ud4 f] at m
  have qw:tG Q wY<=W:=by
    apply Int.ofNat_le.mp;linarith only[wI,m]
  have forced (z:K)(N:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := o z N;intro i wn
    rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f wn
  have U: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z N;have v:=(Finset.mem_sdiff.mp N).1;obtain⟨dz⟩ := o z v
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have wj:evalContact (ubu f.F z) (P z)=0:=by
      rw[<- dz.message, <- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
    have wl (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow d l q i).eval z:=by
      rw[ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have x:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact wa z (Finset.mem_sdiff.mp N).2 (P z) (Az z) pd wj wl (ugs c hb f (Az z) x (forced z v))
  have C (z:K)(N:z∈S \ E):
      (tG Q wY:ℤ)-(∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow d l q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=D:=
    by
      have v:=(Finset.mem_sdiff.mp N).1
      obtain⟨dz⟩ := o z v
      have x:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
      refine jWD c hb D w (forced z v) we wt wh ?_ x
      rcases O with y | u
      · have g:=mul_le_mul_of_nonneg_left (izm w (forced z v) x) (Int.natCast_nonneg c.s)
        have cg:=(aWv f.WF f.k (Az z)).symm
        have wc:(∑ i∈Az z,ucU.charge (f.k i)) =
            ∑ i∈Az z,(2*(f.k i:ℤ)-1):=by
          apply Finset.sum_congr rfl
          intro i _
          unfold ucU.charge
          rw[min_eq_left (w i)]
        rw[wc,bgT] at cg
        norm_num only[Nat.cast_ofNat] at cg
        rw[cg]
        exact(add_le_add (le_refl (2*(c.e:ℤ)*(tM f:ℤ))) g).trans y
      · have g:G_val f.WF f.k (Az z)<=86000:=by have:=wm z v;omega
        have mg:=mul_le_mul_of_nonneg_left g (Int.natCast_nonneg c.s)
        exact(add_le_add (le_refl (2*(c.e:ℤ)*(tM f:ℤ))) mg).trans u
  let B:=n*q
  have M:adN d l q (S \ E) P Az B:=
    adN.lineOrder Q c.b c.pDeg (c.pSeed1*q) W D
      G paid L (wi.trans R) V qw U C
  refine⟨E,1,fun _=>S \ E,fun _=>B,fun _=>Finset.sdiff_subset, ?_,fun _=>M, ?_⟩
  . intro z N
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨N,zz⟩⟩)
  . rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wk B
lemma fGc{c:qZ}{l:ℕ}(n:cbi c l){d g:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model d g q)(h:Xo f)(B: ∀ i,f.k i<=3)(hi:f.WF<=5677590)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (m: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (we: ∀ z∈S,2*(c.e:ℤ)*(tM f:ℤ)+(c.s:ℤ)*G_val f.WF f.k (Az z)<=(l:ℤ))
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (x:Q≠0)(wa:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (W: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow d g q i)+(if i∈regular f then 2*c.r else 0))
    (N: ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow d g q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.Ie f i else 2*c.abZ f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0):
    PC d g q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  have V:=of_decide_eq_true n.hok
  have hb:1<=c.b:=V.1
  have v:c.aux1+c.s*42<=c.pSeed1:=V.2.2.2.2.2.2.2.2.2.2.2.1
  have C:c.J+4*c.s<=c.pDeg:=V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have R:=V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have G:=V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=h.height
  have O:(OL f).card<=299639:=by
    have hc:=h.charge;unfold uc1.charge at hc;rw[ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f B
  have H:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw[ahk.ahW] at this;exact this
  rw[Fintype.card_fin] at ec
  have wc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul H height)
  have M: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have wg:(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q v
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have t:(OL f).card+3*(three f).card<=299639:=by
    rw[ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw[he];have ch:=h.charge;unfold uc1.charge at ch;omega
  have qw:tG Q wY<=c.pWt:=ufw c hb R hi t wt
  have forced (z:K)(w:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := m z w;intro i wf
    rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact a5u f wf
  have L: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z w;have T:=(Finset.mem_sdiff.mp w).1;obtain⟨dz⟩ := m z T
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have wb:evalContact (ubu f.F z) (P z)=0:=by
      rw[<- dz.message, <- dz.aed];unfold lY.kA.F;exact dz.D.hFvan
    have wd (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow d g q i).eval z:=by
      rw[ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have U:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact N z (Finset.mem_sdiff.mp w).2 (P z) (Az z) pd wb wd (ugs c hb f (Az z) U (forced z T))
  have p (z:K)(w:z∈S \ E):
      (tG Q wY:ℤ)-(∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow d g q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=c.pGap:=
    ufv c hb G B (forced z (Finset.mem_sdiff.mp w).1) O wt W (we z (Finset.mem_sdiff.mp w).1)
  have u:uhe.ail c.b c.pDeg c.pWt c.pGap q (c.pSeed1*q) (c.pBud1*q) (c.pw q)=true:=by
    rcases hq with rfl | rfl
    ·exact n.hallow1
    ·exact n.hallow2
  let o:=c.pBud1*q
  have y:adN d g q (S \ E) P Az o:=
    adN.lineOrder Q c.b c.pDeg (c.pSeed1*q) c.pWt c.pGap
      (c.pw q) u x (wa.trans C) M qw L p
  refine⟨E,1,fun _=>S \ E,fun _=>o,fun _=>Finset.sdiff_subset, ?_,fun _=>y, ?_⟩
  · intro z w
    by_cases zz:z∈E
    ·exact Finset.mem_union_left _ zz
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨w,zz⟩⟩)
  ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left wc o
lemma fGd(c:qZ){b d:I->K}{q:ℕ}(f:Model b d q)
    (a:Xo f)(Az:Finset I)(g:G_val f.WF f.k Az < 86001):
    2*(c.e:ℤ)*(tM f:ℤ)+(c.s:ℤ)*G_val f.WF f.k Az <=
      ((2*c.e*299639+c.s*86000:ℕ):ℤ):=by
  have j:tM f<=299639:=by
    rw[<- ud4,ue9]
    have h:=a.charge
    unfold uc1.charge at h
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast j) (by positivity))
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))
lemma dxI{c:qZ}(m:Cert c){b d:I->K}{q:ℕ}(w:q=1\/q=2)
    (f:Model b d q)(e:Xo f)(n: ∀ i,f.k i<=3)(v:f.WF<=5677590)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (g: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
    (t: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (h:Q≠0)(p:Q.natDegree<=c.J+4*c.s)
    (u:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (y: ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (A:tG Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (o: ∀ i,UL (c.Ie f i) (f.k i) c.s <=
      Da Q (BinaryIRSProfile.domain i) (linePow b d q i)+(if i∈regular f then 2*c.r else 0))
    (l: ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow b d q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.Ie f i else 2*c.abZ f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0):
    PC b d q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  exact fGc m w f e n v S P Az g (fun z x=>fGd c f e (Az z) (t z x)) Q E h p u y A o l
lemma Tr{c:qZ}(g:Cert c)(t:c.isTight=false)(A:c.excStep=3)
  {l m:I->K}{q:ℕ}(U:q=1\/q=2)
  (f:Model l m q)(n:Xo f)
  (x: ∀ i,f.k i<=3)(R:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(v:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (u: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (D: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (C:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC l m q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true g.hok
 have N:1<=c.s:=by omega
 have w:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := dwQ g U f n x R d v C
 simp only[t,Bool.false_eq_true, ↓reduceIte,sub_zero] at hbud
 have rr:=iOS g T H
 have O:=(hXM c A w (OL f).card T H hT).trans_eq (by rw[ud4])
 have p:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.acV (c.b+c.r) c.s c.r c.J (T+c.s*H)) +
    Fintype.card (akd (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud O ⊢;push_cast at hbud O ⊢;linarith only[hbud,O]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (OL f)
 choose L Ln Lb Lf using fun i=>b0n c f le_rfl (e i) (emem i)
 have a (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have o:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.acV (c.Ie f (r j)) c.s c.r c.J (T+c.s*H))) +
    Fintype.card (akd (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=ugx (fun j=>c.Ie f (r j)) c.s c.r c.J (T+c.s*H) (fun j=>(a j).2.2.1)
  have W:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw[tc,W];exact p
 have y (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have B (i:I)(non:c.abZ f i≠0):
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
  by_cases M:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i M;exact Or.inl ⟨j,hj,(ueH c f i M).2.2.2.symm⟩
  by_cases G:i∈OL f
  ·obtain⟨j,hj⟩ := eonto i G;exact Or.inr ⟨j,hj,(ax4 c f i G).2.2.symm⟩
  ·simp[qZ.abZ,M,G] at non
 have V:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d v).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := upP
  (J:=c.J) (JB:=c.J+c.s) hwY1 N hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow l m q) r e (regular f) c.r f.k (c.Ie f) (c.abZ f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) y B f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF l m q)
  d v.1 v.2.1 V (fun j=>(a j).1) (fun j=>(a j).2.1)
  L (fun _=>2) (fun _=>w) Ln (fun _=>by decide) Lb Lf o
 exact dxI g U f n x R S P Az u D Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.sN
section ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
lemma lYz{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wq:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (n f:I->ℕ)(N:R->I)(G:B->I)(m k:R->ℕ)(c:B->ℕ)
  (S:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (wm:F=∑ e,cC (S e)*ucS e.1)(height:mixed q F<=H)
  (we:Irreducible F)(wa:F.natDegree=1)(wo:contactDeriv F=0)
  (wg:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wk:∀ j,(F.coeff j).natDegree<=5)
  (wr:∀ i,twOrdGE (localized (x i) (y i) S) (n i))
  (Q:∀ i,∃ a b,a+b=n i/\acO (localized (x i) (y i) S) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (hd:∀ i,db i<=JB)(wl:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (wb:(∑ i,Fintype.card (FC (f i) s q T))+
    (∑ r,Fintype.card (DG.aap (k r) s (m r) J q (T+s*H)))+
    Fintype.card (akd B s JB T H c)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (f i-n i) (s-1) q (T-H)))+
    Fintype.card (alu B s JB T H c db)):
  ∃ (u:afD K w W s q T)(v:Aux K f n s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) S*akf (decode (alw q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< m r,∀ j,2*k r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (N r)) (y (N r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (G r)) (y (G r)) S) (a r) (L r) (c r)
    (alc (x (G r)) (y (G r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K f n s 1 q T H
 let C:=alu B s JB T H c db->K
 let bx:=x∘G
 let P:=y∘G
 let bf (r:B):=localized (bx r) (P r) S
 let wi:(U×V)→ₗ[K](afD K w W s q T×V):=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let o:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let M:=(primary f n x y S).comp
  (wi.comp (LinearMap.fst K (U×V) C))
 let A:((U×V)×C)→ₗ[K]((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H)).comp o)
 let D (i:B):C→ₗ[K] bEZ K s JB T H (db i) (c i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let O (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (c i):=
  (ug8.aiJ (bf i) (a i) (L i) (alc (bx i) (P i))).comp
   (o.prod ((D i).comp (LinearMap.snd K (U×V) C)))
 let E:((U×V)×C)→ₗ[K](akd B s JB T H c->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (O r.1))
 let wf:=M.prod (A.prod E)
 have bz (uvz:(U×V)×C)(h:E uvz=0)(i:B):O i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let wp:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have wh:0< w:=by omega
 have wn:=wm ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  dtN (by omega) _ _ (hy (G r)) S F wm height wk j
 have wd:∀ u,wf u=0->wp u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f n x y S (aon d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp f n x y S wh hs hH hy wn wr Q
   (aon d w W s q T J u,v) p uu
  have ez:E ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (P i)
   have e:o ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.aiJ (bf i) (a i) (L i) g
    (o ((u,v),z),D i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.ej0 (bf i) (a i) (L i) g (0,D i z)
    hH (hd i) (wl i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K f s q T ×
    (((r:R)->DG.aap (k r) s (m r) J q (T+s*H)->K)×(akd B s JB T H c->K)))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using wb
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F we.ne_zero wa wo cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=caF wf wp _ co inj wd sz
 let U':=aon d w W s q T J u
 have hp:primary f n x y S (U',v)=0:=congrArg Prod.fst zero
 have wc:=bWT dn dp w W s q T J hw F we wg wa wo u notBad
 have wj:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ wc,r.symm ▸ wj,?_,?_,?_⟩
 ·exact uyy f n x y S wh hs hH hy wn (U',v) hp
 ·have er:A ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.bly F (x (N i)) (y (N i)) (k i) (m i) J (T+s*H) U'=0:=
   congrFun er i
  exact DG.cpS F (x (N i)) (y (N i)) (k i) (m i) J H wh
   (hy (N i)) height U' eo l j hl lo hi
 ·have eb:E ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (P i)
  change ug8.aiJ (bf i) (a i) (L i) g (U',D i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+3*j) JB T:=by
   rcases wq with h | h
   ·exact(ekS hw (bx i) (P i) (hy (G i)) U' j).mono le_rfl h le_rfl
   ·exact(iaJ dn dp hw (bx i) (P i) (hy (G i)) u j).mono le_rfl h le_rfl
  exact ug8.ej5 (bf i) (a i) (L i) g (U',D i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma lYC{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(Q:H<=T)(E:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (h c:I->ℕ)(m:R->I)(n:B->I)(g:R->ℕ)(f:B->ℕ)
  (z:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (G:F=∑ e,cC (z e)*ucS e.1)(height:mixed q F<=H)
  (D:Irreducible F)(t:F.natDegree=1)(M:contactDeriv F=0)
  (p:Irreducible (adY F))
  (d:K[X][X])(O:d≠0)(P:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (A:∀ j,(F.coeff j).natDegree<=5)
  (N:∀ i,twOrdGE (localized (x i) (y i) z) (h i))
  (k:∀ i,∃ a b,a+b=h i/\acO (localized (x i) (y i) z) a b≠0)
  (a L:B->Nu K)(db:B->ℕ)
  (V:∀ i,db i<=JB)(C:∀ i,L i≠0)
  (U:∀ i,Pl (a i) 0 5 0)(S:∀ i,Pl (L i) 0 (db i) H)
  (o:(∑ i,Fintype.card (FC (c i) s q T))+
    (∑ r,Fintype.card (DG.aap (c (m r)) s (g r) J q (T+s*H)))+
    Fintype.card (akd B s JB T H f)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (c i-h i) (s-1) q (T-H)))+
    Fintype.card (alu B s JB T H f db)):
  ∃ (u:afD K w W s q T)(v:Aux K c h s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) z*akf (decode (alw q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< g r,∀ j,2*c (m r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (m r)) (y (m r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (n r)) (y (n r)) z) (a r) (L r) (f r)
    (alc (x (n r)) (y (n r)) u)):=
 lYz hw hs Q E x y hy h c m n g
  (fun r=>c (m r)) f z F G height D t M p d O P
  cap A N k a L db V C U S o
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
open ucK uck ucz DG ujb
section
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma lS1(n:ℕ)(h:n<=5):
  Pl ((X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
lemma u7V{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(wg:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(g:R->I)(O:E->I)
  (c:Finset I)(f:ℕ)
  (k m b:I->ℕ)(M:R->ℕ)(G N:E->ℕ)
  (B: ∀ i∈c,∃ r,g r=i/\M r=f)
  (wc: ∀ i,b i≠0 ->
   (∃ r:R,g r=i/\M r=b i)\/(∃ r:E,O r=i/\G r=b i))
  (D:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (U:F=∑ e,cC (D e)*ucS e.1)(height:mixed q F<=H)
  (wa:Irreducible F)(h:F.natDegree=1)(V:contactDeriv F=0)
  (n:wdeg w F<=WF)(wh:w-1<=WF)
  (o:(F.coeff 1).natDegree=4)
  (wd: ∀ i,twOrdGE (localized (x i) (y i) D) (k i))
  (Q: ∀ j,(F.coeff j).natDegree<=5)
  (C:Irreducible (adY F))
  (l: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) D) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (wb: ∀ r,k (g r)=2)
  (we: ∀ r,GU (F.coeff 1) (x (g r))≠0)
  (L:E->Nu K)(db:E->ℕ)
  (hd: ∀ i,db i<=JB)(S: ∀ i,L i≠0)
  (wf: ∀ i,N i<=5)(hL: ∀ i,Pl (L i) 0 (db i) H)
  (t: ∀ r,(localized (x (O r)) (y (O r)) D).coeff 0=
   (X:Nu K)^(N r)*L r)
  (p:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.aap (m (g r)) s (M r) J q (T+s*H)))+
    Fintype.card (akd E s JB T H G)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (alu E s JB T H G db)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*f*c.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈c then 2*f else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=lYC hw hs hH wg x y hy k m g O M G
  D F U height wa h V C d dn dp cap Q wd l (fun i=>(X:Nu K)^N i) L db hd S
  (fun i=>lS1 (N i) (wf i)) hL p
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have A:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J h gs cap.le capG
 exact urR hw hs x y g O c f k m b M G N B wc
  D F U height wa h V n wh o wd wb we u v proper A primary rtests L t etests
end
end ProximityPrize.SubmissionBinaryLower.MX
end ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.aCF
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz LA Sc Sf ucb LG BE sY MX lY Og
open KW (TB MY)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open Ef (tM)
open sN
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma Tr{c:qZ}(g:Cert c)(l:c.isTight=true)(A:c.excStep=3)
  {m n:I->K}{q:ℕ}(U:q=1\/q=2)
  (f:Model m n q)(o:Xo f)
  (x: ∀ i,f.k i<=3)(R:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(v:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (u: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (D: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (C:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC m n q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true g.hok
 have N:1<=c.s:=by omega
 have w:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := dwQ g U f o x R d v C
 simp only[l, ↓reduceIte] at hbud
 have rr:=cRR g l q H
 have O:=(hXM c A w (OL f).card T H hT).trans_eq (by rw[ud4])
 have t:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (akd (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud O ⊢;push_cast at hbud O ⊢;linarith only[hbud,O]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (OL f)
 choose L Ln Lb Lf using fun i=>b0n c f le_rfl (e i) (emem i)
 have a (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have p:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.aap (c.Ie f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (akd (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=cR1 (fun j=>c.Ie f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(a j).2.2.1)
  have W:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw[tc,W];exact t
 have y (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have B (i:I)(non:c.abZ f i≠0):
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
  by_cases M:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i M;exact Or.inl ⟨j,hj,(ueH c f i M).2.2.2.symm⟩
  by_cases G:i∈OL f
  ·obtain⟨j,hj⟩ := eonto i G;exact Or.inr ⟨j,hj,(ax4 c f i G).2.2.symm⟩
  ·simp[qZ.abZ,M,G] at non
 have V:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d v).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := u7V
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) N hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow m n q) r e (regular f) c.r f.k (c.Ie f) (c.abZ f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) y B f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF m n q)
  d v.1 v.2.1 V (fun j=>(a j).1) (fun j=>(a j).2.1)
  L (fun _=>2) (fun _=>w) Ln (fun _=>by decide) Lb Lf p
 exact dxI g U f o x R S P Az u D Q E proper qcap ec sc wt ordQ capQ
lemma fUy{c:qZ}(g:Cert c)(l:c.isTight=true)(y:c.e=0)
  {m n:I->K}{q:ℕ}(U:q=1\/q=2)
  (f:Model m n q)(o:Xo f)
  (w: ∀ i,f.k i<=3)(R:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(v:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (u: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (G: ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (B:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
  PC m n q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true g.hok
 have M:1<=c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := dwQ g U f o w R d v B
 have N:c.aec=0:=by unfold qZ.aec;rw[y];simp
 have O:c.aiZ=0:=by unfold qZ.aiZ;rw[y];simp
 simp only[l, ↓reduceIte,N,O,mul_zero,zero_mul,add_zero] at hbud
 have rr:=cRR g l q H
 have D:Fintype.card (akd (Fin 0) c.s (c.J+c.s) T H (fun _=>1))=0:=by simp[akd]
 have C:Fintype.card (alu (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2))=0:=by simp[alu]
 have t:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.aap (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (akd (Fin 0) c.s (c.J+c.s) T H (fun _=>1)) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;rw[D,C];push_cast;rw[rr];dsimp only[T,H,h] at hbud ⊢;push_cast at hbud ⊢;linarith only[hbud]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 have a (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have p:
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.aap (c.Ie f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (akd (Fin 0) c.s (c.J+c.s) T H (fun _=>1)) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (alu (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
  have tc:=cR1 (fun j=>c.Ie f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(a j).2.2.1)
  have W:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw[tc,W];exact t
 have x (i:I)(hi':i∈regular f): ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have A (i:I)(non:c.abZ f i≠0):
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j:Fin 0,Fin.elim0 j=i/\1=c.abZ f i):=by
  by_cases L:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i L;exact Or.inl ⟨j,hj,(ueH c f i L).2.2.2.symm⟩
  ·simp[qZ.abZ,L,y] at non
 have V:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d v).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := u7V
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) M hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow m n q) r (Fin.elim0:Fin 0->I) (regular f) c.r f.k
  (c.Ie f) (c.abZ f) (fun _=>c.r) (fun _=>1) (fun _=>3) x A
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF m n q)
  d v.1 v.2.1 V (fun j=>(a j).1) (fun j=>(a j).2.1)
  (Fin.elim0:Fin 0->Nu K) (fun _=>2) (fun i=>i.elim0) (fun i=>i.elim0)
  (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) p
 exact dxI g U f o w R S P Az u G Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.aCF
namespace ProximityPrize.SubmissionBinaryLower.fl7
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucq ucZ
open ucK uck ucz LA Sc Sf
open ucb LG BE sY
open MX lY Og
open KW (TB MY qJ)
open BE (jS)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open Ef (tM HV)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
section
private lemma mGx:oN 1048575 2454 19269 2455 = ![3014740,4932114640,0,5171689642580680,9519787709580386710,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma mF1:oN 1048575 2454 19269 19269 = ![44284703,453185821968,0,475199270176109068,6134241273266684347633,0,0,0]:=by
 apply Iq 1048575 2454 19269 2455 8407 0 2454 0 2455 0 0 (by decide) _ _ mGx
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma mF2:oN 1048575 2454 19269 19270 = ![44287157,453233108094,0,475248853222669687,6135196688990860915144,0,0,0]:=by
 rw[show (19270:ℕ)=19269+1 by decide,Xp,mF1]
 decide+kernel
lemma Vi:oN 1048575 2454 19269 21724 = ![47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980]:=by
 apply Iq 1048575 2454 19269 19270 1227 1 2454 2 2452 2 (-2) (by decide) _ _ mF2
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lp0:oN 1048575 2453 19265 2454 = ![3012285,4926090070,0,5165372432105215,9504285275073595600,0,0,0]:=
 Uz _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private lemma lqf:oN 1048575 2453 19265 19266 = ![44260527,452861378272,0,474859066677858511,6128880892579625452228,0,0,0]:=by
 apply Iq 1048575 2453 19265 2454 8406 0 2453 0 2454 0 0 (by decide) _ _ lp0
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
private lemma lqj:oN 1048575 2453 19265 21718 = ![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=by
 apply Iq 1048575 2453 19265 19266 1226 1 2452 2 2452 2 (-2) (by decide) _ _ lqf
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·intro j a;constructor<;>simp only[sL,qJ,jS]<;>(try split_ifs)<;>omega
 ·decide+kernel
lemma VA:oN 1048575 2453 19265 21719 = ![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=by
 rw[show (21719:ℕ)=21718+1 by decide,Xp,lqj]
 decide+kernel
def agV(q:ℕ):aax:=
 ⟨true,658,10984006443,182,189,427657,6762875150,(if q=1 then 17744784441 else 32109239460),0,0⟩
lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 6611 29085 31235765601 211044000 q (877638128*q)
   (5936200000000000000*q) (agV q)=true:=by
 rcases a with rfl | rfl<;>decide+kernel
end
section
private def tT:sN.qZ:=
 ⟨6611,2454,999,1797,0,19269,29085,31239808851,211044000,877535060,877638128,5936200000000000000,true,189703192581,3,
  ⟨true,656,10749144252,186,190,427656,6745880499,17492927599,0,0⟩,⟨true,656,10749144252,186,190,427656,6745880499,31614023109,0,0⟩,
  47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980,
  47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910,
  89839765994,474325156950150,89809267625,474130056777872,89779837279,473915624198071,89839765994,474325156950150,89750411840,473701256488810,121703484380,722682989852475,121592569808,721818497750275,150675952079,974170144376647,150508142654,972731066727486⟩
abbrev OO:=tT.OO
abbrev KX:=tT.KX
abbrev MC:=tT.MC
private lemma adI:sN.Cert tT:=
 ⟨Vi,VA,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel)),(lK.oO _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private lemma Xj:tT.agN 22778194725 2454 22772951850 2453 23711348157 (-1998) 1596 (-1998)=true:=by decide+kernel
private lemma acz:tT.DN 1 5 0 (-12586842808067498244428) 41479806235482498 103295208354215980 51643316568956830 (-45967259483354318) 36782996184 (-2642248481077372)=true:=by decide+kernel
private lemma acA:tT.DN 1 42 0 (-12587019857139114804694) 41479804486524651 103295426871658024 51643537264244478 (-45965246928162302) 259655766318 (-2642339558039094)=true:=by decide+kernel
private lemma acB:tT.DN 1 42 37 (-12587314879565662901379) 41479713409562929 103295649467131732 51643759859718186 (-45965424737159318) 482251240026 (-2642157292706504)=true:=by decide+kernel
private lemma acC:tT.DN 2 10 0 (-25173685601792364771924) 82959612423695865 206590416590720390 103286633079062782 (-91934518914325990) 73565992368 (-5284496959143686)=true:=by decide+kernel
private lemma acD:tT.DN 2 84 0 (-25174039699935597892456) 82959608925780171 206590853625604478 103287074469638078 (-91930493803941958) 519311532636 (-5284679113067130)=true:=by decide+kernel
private lemma acE:tT.DN 2 84 74 (-25174629744788694085826) 82959426771856727 206591298816551894 103287519660585494 (-91930849421935990) 964502480052 (-5284314582401950)=true:=by decide+kernel
lemma abt(q:ℕ)(n:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (e:0<=n₀)(f:0<=n₁)(l:0<=n₃)(j:0<=E)(m:0<=tau)
  (b:t+2*(n₀+n₁)<=537680)(h:E+3*n₃<=299639)
  (a:1000*t+1317*(n₀+n₁)<=324779000+1145*n₃)(d:t<=434716)(k:tau<=t)
  (c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<297478*1000000)
  (g:303531*1000000<=1000000*t+2490636*n₀+1245221*n₁-1108016*n₃-63613*tau):
  MC q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply sN.agl Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 ·apply sN.agm Xj;linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acz];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acC];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acA];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acD];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
 · rcases n with rfl | rfl
   ·rw[sN.CI acB];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
   ·rw[sN.CI acE];linarith only[g,e,f,l,j,m,h,k,d,a,b,c]
lemma Tr{c e:I->K}{q:ℕ}(n:q=1\/q=2)
 (f:Model c e q)(b:Xo f)
 (g: ∀ i,f.k i<=3)(m:f.WF<=5677590)(n3:(three f).card<=99880)
 (d:K[X][X])(l:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (a: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
 (j: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (h:MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree):
 PC c e q S P Az (5936200000000000000*q+2097152*(42*q)):=aCF.Tr adI rfl rfl n f b g m n3 d l S P Az a j h
end
end
end ProximityPrize.SubmissionBinaryLower.fl7
end
end UnitGroupOfCrossCompanionPayer6432
section UnitFourthCostLemmas52
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucZ Sf KW LG
open udD (G_val)
open BE (jS)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace ueX
lemma uj1(w s n:ℕ):
  ae3 w s n =
   (oN w s n n 0,oN w s n n 1,
    oN w s n n 3,oN w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   azb w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d b
  have g:d<n:=Finset.mem_range.mp b
  have c:jS n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt g)
  have e:sL s n d=aM2 s d:=by
   simp[sL,aM2,c]
  have f:uqr w s n d=a5g w s d:=by
   simp[uqr,usn,a5g,c,e,aM2,
    Nat.mul_comm]
  simp[azb,ukP,e,f]
 have h:(ae3 w s n).1=oN w s n n 0:=by
  unfold ae3 oN
  change (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have j:(ae3 w s n).2.1=oN w s n n 1:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))
   (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have k:(ae3 w s n).2.2.1=oN w s n n 3:=by
  unfold ae3 oN
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 have l:(ae3 w s n).2.2.2=oN w s n n 4:=by
  unfold ae3 oN
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,azb w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d b=>by rw[a d b];rfl)
 ext<;>assumption
lemma urQ{d e:I->K}{q:ℕ}(f:Model d e q)
  (c: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   G_val f.WF f.k Az:=by
 have a (i:I):(ucU.charge (f.k i):ℤ) =
   (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0):=by
  have g:=c i
  interval_cases h:f.k i<;>simp[ucU.charge]
 have b:(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   -((Az.filter fun i=>f.k i=0).card:ℤ)+((Az.filter fun i=>f.k i=1).card:ℤ) +
   3*((Az.filter fun i=>f.k i=2).card:ℤ)+5*((Az.filter fun i=>3<=f.k i).card:ℤ):=by
  simp only[a,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  ring
 unfold G_val
 rw[b]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end ueX
namespace ucb
lemma uwE{a b:I->K}{q:ℕ}{S:Finset K}
  {P:K->K[X]}{Az:K->Finset I}{cap:ℕ}(h:S.card<=cap):
  PC a b q S P Az cap:=by
 exact⟨S,0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,Finset.subset_union_left,
  fun i=>Fin.elim0 i,by simpa only[Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
lemma dhL{j l:I->K}{q:ℕ}{S V:Finset K}
  {P:K->K[X]}{Az:K->Finset I}{b c:ℕ}
  (o:V⊆S)
  (a:PC j l q V P Az b)(d:PC j l q (S \ V) P Az c):
  PC j l q S P Az (b+c):=by
 classical
 obtain⟨E,m,H,f,u,v,t,x⟩:=a
 obtain⟨F,n,J,g,U,Vv,T,Xb⟩:=d
 refine⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left]
   exact(u k).trans o
  ·rw[Fin.append_right]
   exact(U k).trans Finset.sdiff_subset
 ·intro z p
  by_cases h:z∈V
  ·rcases Finset.mem_union.mp (v h) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
   obtain⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.castAdd n i,Finset.mem_univ _,by rw[Fin.append_left];exact hi⟩)
  ·rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨p,h⟩)) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
   obtain⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.natAdd m i,Finset.mem_univ _,by rw[Fin.append_right];exact hi⟩)
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left,Fin.append_left]
   exact t k
  ·rw[Fin.append_right,Fin.append_right]
   exact T k
 ·rw[Fin.sum_univ_add]
  simp only[Fin.append_left,Fin.append_right]
  have h:=Finset.card_union_le E F
  omega
