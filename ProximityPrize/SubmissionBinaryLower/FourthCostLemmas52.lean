import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section UnitGroupOfCrossCompanionPayer6432
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def seedWidth(q T J h d:ℕ):ℕ:=T+1-q*d-h*cut J d
private theorem width_tax(q T J h d v:ℕ)(grade:v=d-cut J d)
  (room:cut J d*(q+h)<=T):
  T-cut J d*(q+h)+1-q*v=seedWidth q T J h d:=by
 have eq:cut J d*(q+h)+q*v=q*d+h*cut J d:=by
  have e:cut J d+v=d:=by unfold cut at *;omega
  calc
   _=q*(cut J d+v)+h*cut J d:=by ring
   _=_:=by rw[e]
 unfold seedWidth
 omega
noncomputable def uCMq (w W s q T J t h:ℕ):
  GradedSlots w W s q T J t h ≃
   (e:ShearSlots w W s J t)×Fin (seedWidth q T J h e.1.val) where
 toFun:=by
  rintro⟨d,⟨⟨e,k⟩,ge⟩⟩
  change uck.grade e.val=d.val.val-cut J d.val.val at ge
  let z:ShearSlots w W s J t:=⟨d.val,⟨e,⟨by
   unfold uck.grade ucF.grade at *
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val< T-cut J d.val.val*(q+h)+1-q*uck.grade e.val at hk
  rwa [width_tax q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain⟨ge,ws,sl⟩:=he
  have ek:uck.grade e.val=d.val-cut J d.val:=by
   unfold uck.grade ucF.grade at *
   omega
  have time:cut J d.val*(q+h)<=T:=by
   have eq:cut J d.val*(q+h)+q*uck.grade e.val=q*d.val+h*cut J d.val:=by
    have de:cut J d.val+uck.grade e.val=d.val:=by
     unfold cut at *
     omega
    calc
     _=q*(cut J d.val+uck.grade e.val)+h*cut J d.val:=by ring
     _=_:=by rw[de]
   have hk:=k.isLt
   change k.val< seedWidth q T J h d.val at hk
   unfold seedWidth at hk
   omega
  let dd:Grades w W s q T J t h:=⟨d,ws,sl,time⟩
  refine⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val< T-cut J d.val*(q+h)+1-q*uck.grade e.val
  rw[width_tax q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
theorem uCMp(w W s q T J t h:ℕ):
  Fintype.card (GradedSlots w W s q T J t h)=
   ∑ e:ShearSlots w W s J t,seedWidth q T J h e.1.val:=by
 rw[Fintype.card_congr (uCMq w W s q T J t h),Fintype.card_sigma]
 simp only[Fintype.card_fin]
def gradedCount(w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))
theorem uf2(w W s q T J t h:ℕ)(hw:1< w):
  Fintype.card (GradedSlots w W s q T J t h)=gradedCount w W s q T J t h:=by
 rw[uCMp]
 let E:=(uCD5 w W s J t hw).trans (uCD6 w W s J t hw)
 have e (u:NestedSlots w W s J t):
   ((E.symm u:ShearSlots w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have eq:=Fintype.sum_equiv E.symm
  (fun u:NestedSlots w W s J t=>seedWidth q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:ShearSlots w W s J t=>seedWidth q T J h z.1.val) (fun u=>by rw[e])
 rw[<-eq]
 simp only[NestedSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold gradedCount
 have inner (k r:ℕ):
   (∑ b:Fin (J/2+1),flatWidth w W s J t k r b.val*seedWidth q T J h (k+(2*b.val+r)))=
   ∑ b∈Finset.range (J/2+1),flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=>flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 have middle (k:ℕ):
   (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r.val b*seedWidth q T J h (k+(2*b+r.val)))=
   ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=> ∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 simp_rw[inner,middle]
 exact Fin.sum_univ_eq_sum_range
  (fun k:ℕ=> ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) (s+1)
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open udH (diagonalTop u0H uAiV)
open ucF (cut)
open scoped BigOperators
def diagonalWidth(s J d:ℕ):=diagonalTop s d+1-cut J d
private abbrev ShearBlock(s J:ℕ):=
 {a:Fin (s+1)×Fin 2×Fin (J/2+1) //
  a.1.val+a.2.1.val<=s/\2*a.2.2.val+a.2.1.val<=J}
private abbrev GradeBlock(s J:ℕ):=Σ d:Fin (J+s+1),Fin (diagonalWidth s J d.val)
private def uDK8(s J:ℕ)(hs:0< s):ShearBlock s J ≃ GradeBlock s J where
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
  have lo:cut J d<=k:=by unfold cut;dsimp[d];omega
  refine⟨⟨d,?_⟩,⟨k-cut J d,?_⟩⟩
  ·dsimp[d]
   omega
  ·change k-cut J d< diagonalTop s d+1-cut J d
   omega
 invFun a:=by
  let d:=a.1.val
  let k:=cut J d+a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=a.2.isLt
  change a.2.val< diagonalTop s d+1-cut J d at hh
  have kt:k<=diagonalTop s d:=by dsimp[k];omega
  obtain⟨kd,kr⟩:=(u0H hs).mp kt
  change k+r<=s at kr
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r<=J:=by
   have h:d-J<=k:=by change cut J d<=k;dsimp[k];omega
   omega
  exact⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  let d:=k.val+r.val+2*i.val
  have hlo:cut J d<=k.val:=by
   have h:=p.2
   change 2*i.val+r.val<=J at h
   unfold cut
   dsimp[d]
   omega
  have he:cut J d+(k.val-cut J d)=k.val:=by omega
  have rr:=r.isLt
  apply Prod.ext
  ·exact Fin.ext he
  ·apply Prod.ext
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))%2=r.val
    rw[he]
    dsimp[d]
    omega
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))/2=i.val
    rw[he]
    dsimp[d]
    omega
 right_inv a:=by
  obtain⟨d,k⟩:=a
  let x:=cut J d.val+k.val
  have h:=k.isLt
  change k.val< diagonalTop s d.val+1-cut J d.val at h
  have ht:x<=diagonalTop s d.val:=by dsimp[x];omega
  have kh:=(u0H hs).mp ht
  have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·apply(Fin.heq_ext_iff (congrArg (diagonalWidth s J) e)).mpr
   change x-cut J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
   rw[e]
   dsimp[x]
   omega
private theorem uBho{M:Type} [AddCommMonoid M](s J:ℕ)(f:ℕ→ℕ→ℕ->M):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
theorem uDLA{M:Type} [AddCommMonoid M](s J:ℕ)(hs:0< s)(f:ℕ→ℕ->M):
  (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
   if k+r<=s/\2*i+r<=J then f (k+r+2*i) k else 0)=
  ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (diagonalWidth s J d),f d (cut J d+k):=by
 classical
 rw[<-uBho]
 have e:=Fintype.sum_equiv (uDK8 s J hs)
  (fun t:ShearBlock s J=>f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:GradeBlock s J=>f t.1.val (cut J t.1.val+t.2.val))
  (fun t=>by
   have hh:=t.property.2
   have h:cut J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)<=t.val.1.val:=by unfold cut;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
   change f d t.val.1.val=f d (cut J d+(t.val.1.val-cut J d))
   rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have old:(∑ t:ShearBlock s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
   ∑ t:Fin (s+1)×Fin 2×Fin (J/2+1),
    if t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1)×Fin 2×Fin (J/2+1)=>t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J)
   (fun t=>f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[old] at e
 simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=> ∑ k:Fin (diagonalWidth s J d),f d (cut J d+k)) (J+s+1)] at e
 have inner (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=>f d (cut J d+k)) (diagonalWidth s J d)
 simp_rw[inner] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped BigOperators
set_option maxHeartbeats 1800000
def rectangleCharge(w tau J d k:ℕ):ℤ:=(w:ℤ)*d-k+tau*cut J d
def rectangleSeed(q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*cut J d
def rectangleDimension(w W s q T J tau h:ℕ)(rounding:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+rounding-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
  else 0
private theorem uBcD(w tau J k r i:ℕ)(hw:1< w):
  (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k:=by
 have w1:1<=w:=hw.le
 unfold flatCharge rectangleCharge grade
 push_cast [Nat.cast_sub w1]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
theorem ufl(w W s q T J tau h:ℕ)(hw:1< w)
  (spatialRoom:w*(J+s)+tau*s<=W)(seedRoom:q*(J+s)+h*s<=T+1):
  rectangleDimension w W s q T J tau h 1<=2*(gradedCount w W s q T J tau h:ℤ) /\
  2*(gradedCount w W s q T J tau h:ℤ)<=rectangleDimension w W s q T J tau h 2:=by
 classical
 unfold rectangleDimension gradedCount
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have bound (k r i:ℕ):
   (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0) <=
    2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) /\
   2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) <=
    (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0):=by
  by_cases valid:k+r<=s/\2*i+r<=J
  ·let d:=k+r+2*i
   have gradeEq:k+(2*i+r)=d:=by dsimp[d];omega
   have du:d<=J+s:=by dsimp[d];omega
   have eu:cut J d<=s:=by unfold cut;omega
   have wbase:k*(w-1)+r*w+2*i*w<=w*d:=by
    have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have wlim:flatCharge w tau J (k,r,i,0)<=W:=by
    unfold flatCharge grade
    rw[gradeEq]
    simp only[mul_zero,add_zero]
    exact(Nat.add_le_add wbase le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left tau eu)).trans spatialRoom)
   have sl:q*d+h*cut J d<=T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans seedRoom
   have s1:q*d<=T+1:=by omega
   have s2:h*cut J d<=T+1-q*d:=by omega
   have seedEq:(seedWidth q T J h d:ℤ)=rectangleSeed q T J h d:=by
    unfold seedWidth rectangleSeed
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have seedNon:0<=rectangleSeed q T J h d:=by rw[<-seedEq];exact Int.ofNat_zero_le _
   have fOn:k+r<=s/\2*i+r<=J/\flatCharge w tau J (k,r,i,0)<=W:=
    ⟨valid.1,valid.2,wlim⟩
   simp only[ite_eq_left valid,flatWidth,ite_eq_left fOn,gradeEq,seedEq,<-mul_assoc]
   have exactC:=uBcD w tau J k r i hw
   have rem:((W-flatCharge w tau J (k,r,i,0):ℕ):ℤ)=W-rectangleCharge w tau J d k:=by
    rw[Nat.cast_sub wlim,exactC]
   have a:((W:ℤ)+1-rectangleCharge w tau J d k)<=2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ)<=((W:ℤ)+2-rectangleCharge w tau J d k):=by
    omega
   exact⟨mul_le_mul_of_nonneg_right a seedNon,mul_le_mul_of_nonneg_right b seedNon⟩
  ·have off: ¬(k+r<=s/\2*i+r<=J/\flatCharge w tau J (k,r,i,0)<=W):=
    fun h0=>valid ⟨h0.1,h0.2.1⟩
   simp[valid,flatWidth,off]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact(bound k r i).1
 ·exact(bound k r i).2
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open udH (diagonalTop u0H)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def usn(s J d:ℕ):ℕ:=
 cut J d*diagonalWidth s J d+diagonalWidth s J d*(diagonalWidth s J d-1)/2
def uqr(w s J d:ℕ):ℕ:=
 w*d*diagonalWidth s J d-usn s J d
def ukP(w s J d:ℕ):Fin 8→ℕ:=
 let n:=diagonalWidth s J d
 let e:=cut J d
 let c:=uqr w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def affineMoments(w s J len:ℕ):Fin 8→ℕ:=
 ∑ d∈Finset.range len,ukP w s J d
private theorem uBOj(s J d:ℕ):
  (∑ k∈Finset.range (diagonalWidth s J d),(cut J d+k))=usn s J d:=by
 unfold usn
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (diagonalWidth s J d) (cut J d)]
private theorem uCOH(w s J d:ℕ)(hw:1<=w)(hs:0< s):
  usn s J d<=w*d*diagonalWidth s J d:=by
 rw[<-uBOj]
 calc
  _<=∑ _k∈Finset.range (diagonalWidth s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k hk
   have hi:=Finset.mem_range.mp hk
   unfold diagonalWidth at hi
   have kt:cut J d+k<=diagonalTop s d:=by omega
   exact((u0H hs).mp kt).1.trans (Nat.le_mul_of_pos_left _ hw)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
theorem uDGn(w W s q T J tau h:ℕ)(a:ℤ)(hw:1<=w)(hs:0< s):
  rectangleDimension w W s q T J tau h a =
  ∑ d∈Finset.range (J+s+1),
   (((W:ℤ)+a)*diagonalWidth s J d-uqr w s J d-(tau:ℤ)*cut J d*diagonalWidth s J d)*
    rectangleSeed q T J h d:=by
 unfold rectangleDimension
 rw[uDLA s J hs
  (fun d k=>((W:ℤ)+a-rectangleCharge w tau J d k)*rectangleSeed q T J h d)]
 apply Finset.sum_congr rfl
 intro d _
 rw[<-Finset.sum_mul]
 congr 1
 have idx:=congrArg (fun z:ℕ=>(z:ℤ)) (uBOj s J d)
 push_cast at idx
 have up:=uCOH w s J d hw hs
 have C:(uqr w s J d:ℤ)=
   (w:ℤ)*d*diagonalWidth s J d-usn s J d:=by
  unfold uqr
  push_cast [Nat.cast_sub up]<;>rfl
 rw[C,<-idx]
 unfold rectangleCharge
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
theorem ufm(w W s q T J tau h:ℕ)(a:ℤ)(hw:1<=w)(hs:0< s):
  let M:=affineMoments w s J (J+s+1)
  rectangleDimension w W s q T J tau h a =
   ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
    ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
    tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by
 rw[uDGn w W s q T J tau h a hw hs]
 dsimp only[affineMoments]
 simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 simp[ukP,rectangleSeed]
 ring
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
def earlyNumerator(w n:ℤ):Fin 8→ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private theorem earlyIncrement(w s J d:ℕ)(hw:1<=w)(hs:d<=s)(hj:d<=J)
  (i:Fin 8):
  24*((ukP w s J d i:ℕ):ℤ) =
   earlyNumerator w ((d:ℤ)+1) i-earlyNumerator w d i:=by
 have cut0:cut J d=0:=Nat.sub_eq_zero_of_le hj
 have width:diagonalWidth s J d=d+1:=by
  simp[diagonalWidth,diagonalTop,min_eq_right hs,not_lt.mpr hs,cut0]
 have indices:usn s J d=d*(d+1)/2:=by
  simp[usn,cut0,width,Nat.mul_comm]
 have evenHalf:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have smaller:d*(d+1)/2<=w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
 have charge:2*(uqr w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold uqr
  rw[width,indices,Nat.cast_sub smaller]
  push_cast
  have hh:=congrArg (fun k:ℕ=>(k:ℤ)) evenHalf
  push_cast at hh
  linear_combination -hh
 fin_cases i<;>simp[ukP,earlyNumerator,width,cut0]<;>
  first | (ring<;>done) | (linear_combination 12*charge<;>done) | linear_combination 12*(d:ℤ)*charge
theorem uB7w(w s J n:ℕ)(hw:1<=w)(hs:n<=s+1)(hj:n<=J+1)
  (i:Fin 8):
  24*((affineMoments w s J n i:ℕ):ℤ)=earlyNumerator w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[affineMoments,earlyNumerator]
 | succ n ih=>
  have step:=earlyIncrement w s J n hw (by omega) (by omega) i
  have prev:=ih (by omega) (by omega)
  have more:affineMoments w s J (n+1)=affineMoments w s J n+ukP w s J n:=by
   simp[affineMoments,Finset.sum_range_succ]
  rw[more,Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[step,prev]
theorem uel(w s J n:ℕ)(hw:1<=w)(hs:n<=s+1)(hj:n<=J+1)
  (v:Fin 8→ℕ)(hv: ∀ i,earlyNumerator w n i=24*(v i:ℤ)):
  affineMoments w s J n=v:=by
 funext i
 have both:=uB7w w s J n hw hs hj i
 rw[hv i] at both
 exact_mod_cast (by linarith only[both]:(affineMoments w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
def doubleRow(w d e n:ℤ):Fin 8→ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
theorem doubleMoment(w s J d:ℕ)(hw:1<=w)(i:Fin 8):
  2*((ukP w s J d i:ℕ):ℤ) =
   doubleRow w d (cut J d) (diagonalWidth s J d) i:=by
 let n:=diagonalWidth s J d
 let e:=cut J d
 have top:diagonalTop s d<=d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have eBound:e<=d:=Nat.sub_le _ _
 have room:n+e<=d+1:=by unfold n diagonalWidth e;omega
 have tri:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=>decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have indexBound:usn s J d<=w*d*n:=by
  change e*n+n*(n-1)/2<=w*d*n
  by_cases zero:n=0
  ·simp[zero]
  have rng:e+(n-1)<=d:=by omega
  have upper:=Nat.mul_le_mul_right n rng
  have more:=Nat.mul_le_mul_right (d*n) hw
  calc
   e*n+n*(n-1)/2<=e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _<=d*n:=by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
   _<=w*d*n:=by simpa only [Nat.one_mul,Nat.mul_assoc] using more
 have charge:2*(uqr w s J d:ℤ) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-usn s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub indexBound]
  simp only[usn,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases hz:n=0
  ·simp[hz]
  have hh:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=>(k:ℤ)) tri
   simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1<=n),Nat.cast_one] using H
  linear_combination -hh
 dsimp only[e,n] at charge
 fin_cases i<;>simp[ukP,doubleRow]<;>
  first | (ring<;>done) | (linear_combination charge<;>done) |
   (linear_combination (d:ℤ)*charge<;>done) | linear_combination (cut J d:ℤ)*charge
def cubicTotal(f:ℤ→ℤ)(k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0) +
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def rowLine(w d e n ds es ns x:ℤ):Fin 8→ℤ:=
 doubleRow w (d+ds*x) (e+es*x) (n+ns*x)
private theorem uBFK(w d e n ds es ns k:ℤ)(i:Fin 8):
  cubicTotal (fun x=>rowLine w d e n ds es ns x i) (k+1) =
  cubicTotal (fun x=>rowLine w d e n ds es ns x i) k+24*rowLine w d e n ds es ns k i:=by
 fin_cases i<;>simp[cubicTotal,rowLine,doubleRow]<;>ring
theorem uAqJ(w s J d j:ℕ)(b e n es ns:ℤ)(i:Fin 8)(hw:1<=w)
  (hd:(d:ℤ)=b+2*j)(he:(cut J d:ℤ)=e+es*j)
  (hn:(diagonalWidth s J d:ℤ)=n+ns*j):
  2*((ukP w s J d i:ℕ):ℤ)=rowLine w b e n 2 es ns j i:=by
 rw[doubleMoment w s J d hw i]
 unfold rowLine
 rw[<-hd,<-he,<-hn]
theorem momentsNext(w s J a:ℕ):
  affineMoments w s J (a+1)=affineMoments w s J a+ukP w s J a:=by
 simp[affineMoments,Finset.sum_range_succ]
theorem pairInterval(w s J a k:ℕ)(e0 n0 e1 n1 es ns:ℤ)(i:Fin 8)
  (h0: ∀ j< k,2*((ukP w s J (a+2*j) i:ℕ):ℤ) =
   rowLine w a e0 n0 2 es ns j i)
  (h1: ∀ j< k,2*((ukP w s J (a+2*j+1) i:ℕ):ℤ) =
   rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i):
  48*((affineMoments w s J (a+2*k) i:ℕ):ℤ) =
  48*((affineMoments w s J a i:ℕ):ℤ) +
   cubicTotal (fun j=>rowLine w a e0 n0 2 es ns j i) k +
   cubicTotal (fun j=>rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k:=by
 induction k with
 | zero=>simp[cubicTotal]
 | succ k ih=>
  have base:=ih (fun j h=>h0 j (by omega)) (fun j h=>h1 j (by omega))
  have evenRow:=h0 k (by omega)
  have oddRow:=h1 k (by omega)
  have evenDelta:=uBFK w a e0 n0 2 es ns k i
  have oddDelta:=uBFK w ((a:ℤ)+1) e1 n1 2 es ns k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,momentsNext,Pi.add_apply,Nat.cast_add,
   momentsNext w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[base,evenRow,oddRow,evenDelta,oddDelta]
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
theorem udB(w s J a k:ℕ)(e0 n0 e1 n1 es ns:ℤ)
  (hw:1<=w)(v0 v1:Fin 8→ℕ)(hbase:affineMoments w s J a=v0)
  (h0: ∀ j< k,(ucF.cut J (a+2*j):ℤ)=e0+es*j /\
   (diagonalWidth s J (a+2*j):ℤ)=n0+ns*j)
  (h1: ∀ j< k,(ucF.cut J (a+2*j+1):ℤ)=e1+es*j /\
   (diagonalWidth s J (a+2*j+1):ℤ)=n1+ns*j)
  (hv: ∀ i,48*(v0 i:ℤ)+cubicTotal (fun j=>rowLine w a e0 n0 2 es ns j i) k +
   cubicTotal (fun j=>rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k=48*(v1 i:ℤ)):
  affineMoments w s J (a+2*k)=v1:=by
 funext i
 have h:=pairInterval w s J a k e0 n0 e1 n1 es ns i
  (fun j hj=>uAqJ _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
  (fun j hj=>uAqJ _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
 rw[hbase,hv i] at h
 exact_mod_cast (by linarith only[h]:(affineMoments w s J (a+2*k) i:ℤ)=(v1 i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem urR{w W WF s q T H J:ℕ}
  (hw:1< w)(hs:1<=s)
  (x:I↪K)(y:I->K[X])(reg:R->I)(ex:E->I)
  (regularSites:Finset I)(depth:ℕ)
  (k m b:I→ℕ)(br:R→ℕ)(be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (irr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF)(hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w W s q T)(v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->Fibre K)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   excluded.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I)(hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain⟨excluded,loss,zcap,_,captures⟩:=uBXM hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v proper qcap primary regTests L exForm exTests
 obtain⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)):=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s fweight Gw (by simpa using hwf)
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i):=
   (ordGE_iff proper _ _ _).mp (ordR i)
  omega
 ·intro z hz P fits pd onF agree load
  have load':W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=>h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF load'
  rw[eq,uiw.u89] at root
  exact(mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem uCIY(n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem upP{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(reg:R->I)(ex:E->I)
  (regularSites:Finset I)(depth:ℕ)
  (k m b:I→ℕ)(br:R→ℕ)(be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (irr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF)(hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E->Fibre K)(db:E→ℕ)
  (hd: ∀ i,db i<=JB)(hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   excluded.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPQ hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=>(X:Fibre K)^er i) L db hd hLne
  (fun i=>uCIY (er i) (er5 i)) hL surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw uck ucz
open ucK ueS ubo ukq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
theorem udb(m s q T:ℕ)(room:q*(s+2*m)<=T+1):
  Fintype.card (Seeds m s q T)+q*localMoment m s=rankKerD m s*(T+1):=by
 have card:Fintype.card (Seeds m s q T)=
   ∑ e:LocalBasisIdx m s,(T+1-q*localWeight e.val):=by
  simp only[Seeds,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Fintype.card_fin _
 rw[<-uAUn,card]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _ = ∑ _e:LocalBasisIdx m s,(T+1):=by
   apply Finset.sum_congr rfl
   intro e _
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (unw.uAUm m s e)).trans room)
  _=_:=by simp[nsmul_eq_mul,u3v,uAqH,Nat.cast_id]
def feeRows(m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.udH
namespace ProximityPrize.SubmissionBinaryLower.UgZCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Cfg where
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
 q1:CapWitness
 q2:CapWitness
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
def Cfg.pw(c:Cfg)(q:ℕ):CapWitness:=if q=1 then c.q1 else c.q2
def Cfg.regFee(c:Cfg):ℕ:=feeRows (c.b+c.r) c.s c.r c.J
def Cfg.ufrV(c:Cfg):ℤ :=
 (2*((c.s:ℤ)+1)*c.e+(c.excStep:ℤ)*c.e*((c.e:ℤ)-1))/2
def Cfg.uf7V(c:Cfg):ℤ :=
  let s:ℤ:=c.s;let JB:ℤ:=c.J+c.s;let e:ℤ:=c.e;let st:ℤ:=c.excStep
  (6*(s+1)*(JB+1)*e +
   3*(st*(JB+1)+7*(s+1))*(e*(e-1)) +
   7*st*(e*(e-1)*(2*e-1)))/6
noncomputable def excTwo {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):Finset I :=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
noncomputable def Cfg.weight (c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q):ℕ :=
 2*(c.b*A+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card)-1
noncomputable def Cfg.primaryDepth (c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ :=
 c.b+(if i∈regular f then c.r else 0)+(if i∈three f then c.t else 0)+(if i∈excTwo f then c.e else 0)
noncomputable def Cfg.missDepth (c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ :=
 (if i∈regular f then c.r else 0)+(if i∈excTwo f then c.e else 0)
def Cfg.affineWeight(c:Cfg)(n₀ n₁ n₃ E:ℤ):ℤ :=
 ((2*(c.b*1476501+c.r*2097152)-1:ℕ):ℤ) -
  2*(c.r:ℤ)*(n₀+n₁)+(2*(c.t:ℤ)-2*c.r)*n₃+(2*(c.e:ℤ)-2*c.r)*E
def Cfg.localCost(c:Cfg)(q T H m k:ℕ):ℤ :=
 (rankKerD m c.s:ℤ)*(T+1)-q*(localMoment m c.s) -
  ((rankKerD (m-k) (c.s-1):ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) (c.s-1)))
def Cfg.pcVal(rkS lmS rkC lmC:ℕ)(q T H:ℤ):ℤ :=
 (rkS:ℤ)*(T+1)-q*lmS-((rkC:ℤ)*(T-H+1)-q*lmC)
def Cfg.sourcePart(c:Cfg)(q h:ℕ)(W tau:ℤ):ℤ :=
 let T:ℤ:=c.aux1*q
 (W+1)*((T+1)*c.mS0-q*c.mS1-h*c.mS2) -
  (T+1)*c.mS3+q*c.mS4+h*c.mS5 -
  tau*((T+1)*c.mS2-q*c.mS6-h*c.mS7)
def Cfg.cofactorPart(c:Cfg)(q H h:ℕ)(W WF tau:ℤ):ℤ :=
 let T:ℤ:=c.aux1*q
 (W-WF+2)*((T-H+1)*c.mC0-q*c.mC1-h*c.mC2) -
  (T-H+1)*c.mC3+q*c.mC4+h*c.mC5 -
  tau*((T-H+1)*c.mC2-q*c.mC6-h*c.mC7)
def Cfg.groupedDebtVal(c:Cfg)(q H:ℕ)(n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ :=
 let T:ℤ:=c.aux1*q
 let pc0:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let pc1:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H
 let pcE:=Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H
 let pcR:=Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H
 let pc3:=Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 n₀*pc0+n₁*pc1+nₑ*pcE+nᵣ*pcR+n₃*pc3 +
  nᵣ*((c.regFee:ℤ)*(T+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
  nₑ*(2*c.ufrV*(T+1)+c.uf7V*H)
def Cfg.rawMargin(c:Cfg)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ):ℤ :=
 let W:=c.affineWeight n₀ n₁ n₃ E
 c.sourcePart q h W tau-c.cofactorPart q H h W (t+5242874) tau -
  2*c.groupedDebtVal q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def Cfg.udx(c:Cfg)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop :=
 1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.affineWeight n₀ n₁ n₃ E /\
 1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < c.rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < c.rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
def Cfg.udx78(c:Cfg)(reb:ℤ)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ):Prop :=
 1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.affineWeight n₀ n₁ n₃ E /\
 1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < c.rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau+reb /\
 0 < c.rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau+reb /\
 0 < c.rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau+reb
def Cfg.rmCoeffs(c:Cfg)(q H h:ℕ):ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ :=
 let T:ℤ:=c.aux1*q
 let sA:ℤ:=(T+1)*c.mS0-q*c.mS1-h*c.mS2
 let sB:ℤ := -((T+1)*c.mS3)+q*c.mS4+h*c.mS5
 let sTau:ℤ := -((T+1)*c.mS2-q*c.mS6-h*c.mS7)
 let cA:ℤ:=(T-H+1)*c.mC0-q*c.mC1-h*c.mC2
 let cB:ℤ := -((T-H+1)*c.mC3)+q*c.mC4+h*c.mC5
 let cTau:ℤ := -((T-H+1)*c.mC2-q*c.mC6-h*c.mC7)
 let w0:ℤ:=((2*(c.b*1476501+c.r*2097152)-1:ℕ):ℤ)
 let wR:ℤ := -(2*(c.r:ℤ))
 let w3:ℤ:=2*(c.t:ℤ)-2*c.r
 let wE:ℤ:=2*(c.e:ℤ)-2*c.r
 let dA:ℤ:=sA-cA
 let pc0:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H
 let pc1:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H
 let pcE:=Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H
 let pcR:=Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H
 let pc3:=Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
 let regK:ℤ:=pcR+((c.regFee:ℤ)*(T+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0))
 let excK:ℤ:=pcE+(2*c.ufrV*(T+1)+c.uf7V*H)
 let kC:=sA+sB-cA*(2-5242874)-cB+dA*w0-2*(2097152*regK)
 let kT:=cA
 let kN0:=dA*wR-2*(pc0-regK)
 let kN1:=dA*wR-2*(pc1-regK)
 let kN3:=dA*w3-2*(pc3-regK)
 let kE:=dA*wE-2*(excK-regK)
 let kTau:=sTau-cTau
 (kC,kT,kN0,kN1,kN3,kE,kTau)
theorem rawMargin_eq_coeffs(c:Cfg)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ) :
  let v:=c.rmCoeffs q H h
  c.rawMargin q H h t n₀ n₁ n₃ E tau =
   v.1+v.2.1*t+v.2.2.1*n₀+v.2.2.2.1*n₁+v.2.2.2.2.1*n₃ +
   v.2.2.2.2.2.1*E+v.2.2.2.2.2.2*tau:=by
 dsimp only[Cfg.rawMargin,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.affineWeight,Cfg.rmCoeffs]
 ring
def Cfg.checkRM(c:Cfg)(q H h:ℕ)(kC kT k0 k1 k3 kE kTau:ℤ):Bool :=
 let v:=c.rmCoeffs q H h
 v.1 == kC && v.2.1 == kT && v.2.2.1 == k0 && v.2.2.2.1 == k1 &&
 v.2.2.2.2.1 == k3 && v.2.2.2.2.2.1 == kE && v.2.2.2.2.2.2 == kTau
theorem rawMargin_of_check{c:Cfg}{q H h:ℕ}{kC kT k0 k1 k3 kE kTau:ℤ}
  (hchk:c.checkRM q H h kC kT k0 k1 k3 kE kTau=true)
  (t n₀ n₁ n₃ E tau:ℤ) :
  c.rawMargin q H h t n₀ n₁ n₃ E tau =
   kC+kT*t+k0*n₀+k1*n₁+k3*n₃+kE*E+kTau*tau:=by
 unfold Cfg.checkRM at hchk
 simp only[Bool.and_eq_true,beq_iff_eq] at hchk
 obtain⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := hchk
 have heq:=rawMargin_eq_coeffs c q H h t n₀ n₁ n₃ E tau
 dsimp only at heq
 rw [h1,h2,h3,h4,h5,h6,h7] at heq
 exact heq
def Cfg.awCoeffs(c:Cfg):ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ :=
  let w0:ℤ:=((2*(c.b*1476501+c.r*2097152)-1:ℕ):ℤ)
  (1048575*((c.J:ℤ)+c.s),c.s,1048575*((c.J:ℤ)+c.s-5),(c.s:ℤ)-1,
   w0,-(2*(c.r:ℤ)),2*(c.t:ℤ)-2*c.r,2*(c.e:ℤ)-2*c.r)
def Cfg.checkAW(c:Cfg)(l1 s1 l2 s2 w0 wR w3 wE:ℤ):Bool :=
 let v:=c.awCoeffs
 v.1 == l1 && v.2.1 == s1 && v.2.2.1 == l2 && v.2.2.2.1 == s2 &&
 v.2.2.2.2.1 == w0 && v.2.2.2.2.2.1 == wR && v.2.2.2.2.2.2.1 == w3 && v.2.2.2.2.2.2.2 == wE
theorem aw1_of_check{c:Cfg}{l1 s1 l2 s2 w0 wR w3 wE:ℤ}
    (hchk:c.checkAW l1 s1 l2 s2 w0 wR w3 wE=true)(n₀ n₁ n₃ E tau:ℤ)
    (h:l1+s1*tau<=w0+wR*(n₀+n₁)+w3*n₃+wE*E) :
    1048575*((c.J:ℤ)+c.s)+c.s*tau<=c.affineWeight n₀ n₁ n₃ E:=by
  unfold Cfg.checkAW at hchk
  simp only[Bool.and_eq_true,beq_iff_eq] at hchk
  obtain⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hchk
  have h1':1048575*((c.J:ℤ)+c.s)+c.s*tau-c.affineWeight n₀ n₁ n₃ E =
      c.awCoeffs.1+c.awCoeffs.2.1*tau -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+n₁) +
       c.awCoeffs.2.2.2.2.2.2.1*n₃+c.awCoeffs.2.2.2.2.2.2.2*E):=by
    dsimp only[Cfg.awCoeffs,Cfg.affineWeight];ring
  rw [h1,h2,h5,h6,h7,h8] at h1';linarith
theorem aw2_of_check{c:Cfg}{l1 s1 l2 s2 w0 wR w3 wE:ℤ}
    (hchk:c.checkAW l1 s1 l2 s2 w0 wR w3 wE=true)(t n₀ n₁ n₃ E tau:ℤ)
    (h:l2+s2*tau<=w0+wR*(n₀+n₁)+w3*n₃+wE*E-(t+5242874)) :
    1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau<=c.affineWeight n₀ n₁ n₃ E-(t+5242874):=by
  unfold Cfg.checkAW at hchk
  simp only[Bool.and_eq_true,beq_iff_eq] at hchk
  obtain⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hchk
  have h1':1048575*((c.J:ℤ)+c.s-5)+((c.s:ℤ)-1)*tau-(c.affineWeight n₀ n₁ n₃ E-(t+5242874)) =
      c.awCoeffs.2.2.1+c.awCoeffs.2.2.2.1*tau -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+n₁) +
       c.awCoeffs.2.2.2.2.2.2.1*n₃+c.awCoeffs.2.2.2.2.2.2.2*E-(t+5242874)):=by
    dsimp only[Cfg.awCoeffs,Cfg.affineWeight];ring
  rw [h3,h4,h5,h6,h7,h8] at h1';linarith
def Cfg.checksBound77(c:Cfg)(bound77:ℕ):Bool :=
  decide (
    1<=c.b/\2<=c.s/\5<=c.J/\5<=c.J+c.s /\
    2<=c.b+c.e/\2<=c.b+c.r/\3<=c.b+c.t /\
    42<=c.aux1 /\
    5675552<=2*(c.b*1476501)-1 /\
    c.J+43*c.s<=c.aux1 /\
    c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1 /\
    c.aux1+c.s*42<=c.pSeed1 /\
    2*(c.b+c.r)<=c.J+c.s/\c.r<=c.b+c.r /\
    (c.isTight=false\/c.J+4*c.s<=c.aux1) /\
    c.J+4*c.s<=c.pDeg /\
    2*(c.b*1476501+max (296264*c.e) (98754*c.t+2*c.e))-1+c.s*4626978<=c.pWt /\
    bound77<=c.pGap+1
  )
structure BoundedCert77 (c:Cfg)(bound77:ℕ) where
 hufc:affineMoments 1048575 c.s c.J (c.J+c.s+1) = ![c.mS0,c.mS1,c.mS2,c.mS3,c.mS4,c.mS5,c.mS6,c.mS7]
 hufa:affineMoments 1048575 (c.s-1) (c.J-4) ((c.J-4)+(c.s-1)+1) = ![c.mC0,c.mC1,c.mC2,c.mC3,c.mC4,c.mC5,c.mC6,c.mC7]
 hallow1:uhe.allowance c.b c.pDeg c.pWt c.pGap 1 (c.pSeed1*1) (c.pBud1*1) c.q1=true
 hallow2:uhe.allowance c.b c.pDeg c.pWt c.pGap 2 (c.pSeed1*2) (c.pBud1*2) c.q2=true
 husd:c.isTight=false\/ubo.usd (c.b+c.r) c.s c.r c.J=6*c.ttB
 hok:c.checksBound77 bound77=true
 hrkB0s:rankKerD c.b c.s=c.rkB0s/\localMoment c.b c.s=c.lmB0s
 hrkB0c:rankKerD c.b (c.s-1)=c.rkB0c/\localMoment c.b (c.s-1)=c.lmB0c
 hrkB1c:rankKerD (c.b-1) (c.s-1)=c.rkB1c/\localMoment (c.b-1) (c.s-1)=c.lmB1c
 hrkE0s:rankKerD (c.b+c.e) c.s=c.rkE0s/\localMoment (c.b+c.e) c.s=c.lmE0s
 hrkE2c:rankKerD (c.b+c.e-2) (c.s-1)=c.rkE2c/\localMoment (c.b+c.e-2) (c.s-1)=c.lmE2c
 hrkR0s:rankKerD (c.b+c.r) c.s=c.rkR0s/\localMoment (c.b+c.r) c.s=c.lmR0s
 hrkR2c:rankKerD (c.b+c.r-2) (c.s-1)=c.rkR2c/\localMoment (c.b+c.r-2) (c.s-1)=c.lmR2c
 hrkT0s:rankKerD (c.b+c.t) c.s=c.rkT0s/\localMoment (c.b+c.t) c.s=c.lmT0s
 hrkT3c:rankKerD (c.b+c.t-3) (c.s-1)=c.rkT3c/\localMoment (c.b+c.t-3) (c.s-1)=c.lmT3c
abbrev Cfg.checksOk(c:Cfg):=c.checksBound77 (2*c.e*296264+c.s*86000)
abbrev Cert(c:Cfg):=BoundedCert77 c (2*c.e*296264+c.s*86000)
private theorem hAeq:A=1476501:=rfl
private theorem hApos:0 < 1476501:=by decide+kernel
private theorem hwYsub:(wY-1:ℕ)=1048574:=by decide+kernel
private theorem hwY1:1 < wY:=by decide+kernel
theorem ue9{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q) :
 (excTwo f).card=(uc1.exceptions f).card:=rfl
theorem ud4{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q) :
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i => ¬exceptional f i)=regular f:=by unfold B regular;rw [Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw [Finset.filter_filter]
 rw [s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
theorem sum_ufr(c:Cfg) :
  (∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1))=c.ufrV:=by
 have h:2*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)) =
   2*((c.s:ℤ)+1)*c.e+(c.excStep:ℤ)*c.e*((c.e:ℤ)-1):=by
  induction c.e with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih];push_cast;ring
 unfold Cfg.ufrV
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(2:ℤ)≠0) (by rw [mul_comm,h];ring)).symm
theorem sum_uf7(c:Cfg) :
  (∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=c.uf7V:=by
 have h:6*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.excStep*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)) =
   6*((c.s:ℤ)+1)*(((c.J:ℤ)+c.s)+1)*c.e +
   3*((c.excStep:ℤ)*(((c.J:ℤ)+c.s)+1)+7*((c.s:ℤ)+1))*(c.e*((c.e:ℤ)-1)) +
   7*(c.excStep:ℤ)*(c.e*((c.e:ℤ)-1)*(2*c.e-1)):=by
  induction c.e with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih];push_cast;ring
 unfold Cfg.uf7V;dsimp only
 exact(Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ)≠0) (by rw [mul_comm,h];ring)).symm
theorem tail_debt_upP(c:Cfg)(hstep:c.excStep=3)(hJs:2<=c.J+c.s)(n T H:ℕ)(ht:H<=T) :
  (Fintype.card (ExceptionalRows (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)) <=
   n*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
 have single :
    (∑ i:Fin c.e,(((testBox c.s (c.J+c.s) T H i.val).card:ℤ)-(auxBox c.s (c.J+c.s) T H 2 i.val).card)) <=
    2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
  have hsum:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
     2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
    have hsplit:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
      (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)) +
      (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
     rw [Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro i _;ring
    have hu1:=sum_ufr c;have hu2:=sum_uf7 c;rw [hstep] at hu1 hu2
    push_cast at hu1 hu2;rw [hsplit,hu1,hu2];ring
  rw [<- hsum, <- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw [card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=c.J+c.s+5*i.val:=hJs.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((c.s:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((testBox c.s (c.J+c.s) T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((auxBox c.s (c.J+c.s) T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw [hr,hc, <- mul_sub, <- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem charge_gap(wf:ℕ)(k:I->ℕ)(Az:Finset I) :
    (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
  classical
  have hsum:(∑ i∈Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw [hsum];ring
theorem ugr(c:Cfg)(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ)(pass:c.udx q t n₀ n₁ n₃ E tau) :
  0 < c.rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain⟨_,_,p0,p1,p2⟩ := pass
 have eq:37*(q:ℤ)*c.rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*c.rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*c.rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*c.rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold Cfg.rawMargin Cfg.sourcePart Cfg.cofactorPart Cfg.groupedDebtVal Cfg.pcVal;push_cast;ring
 have qp:0 < q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have hc:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg hc p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg hc p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
theorem ugr78(c:Cfg)(reb:ℤ)(q H h:ℕ)(hq:q=1\/q=2)
  (hlo:5*q<=H)(hhi:H<=42*q)(hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ)(pass:c.udx78 reb q t n₀ n₁ n₃ E tau) :
  0 < (c.rawMargin q H h t n₀ n₁ n₃ E tau+reb):=by
 obtain⟨_,_,p0,p1,p2⟩ := pass
 have eq:37*(q:ℤ)*(c.rawMargin q H h t n₀ n₁ n₃ E tau+reb) =
   (42*(q:ℤ)-H)*(c.rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau+reb) +
   ((H:ℤ)-5*q-h)*(c.rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau+reb) +
   (h:ℤ)*(c.rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau+reb):=by
  unfold Cfg.rawMargin Cfg.sourcePart Cfg.cofactorPart Cfg.groupedDebtVal Cfg.pcVal;push_cast;ring
 have qp:0 < q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have hc:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases(show 0 < 42*(q:ℤ)-H\/0 < (H:ℤ)-5*q-h\/0 < (h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg hc p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg hc p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private theorem uf1(c:Cfg)(hb:1<=c.b)(nr n₀ n₁ n₃ E:ℕ)(part:n₀+n₁+n₃+nr+E=2097152) :
    ((2*(c.b*1476501+c.r*nr+c.t*n₃+c.e*E)-1:ℕ):ℤ) =
     c.affineWeight n₀ n₁ n₃ E:=by
  have hbA:1<=c.b*1476501:=Nat.mul_pos hb hApos
  have h1:1<=2*(c.b*1476501+c.r*nr+c.t*n₃+c.e*E) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2:1<=2*(c.b*1476501+c.r*2097152) :=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold Cfg.affineWeight
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  have hp:(nr:ℤ)=2097152-n₀-n₁-n₃-E:=by omega
  push_cast;rw [hp];ring
private theorem ugs(c:Cfg)(hb:1<=c.b){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
    (Az:Finset I)(many:A<=Az.card)(forced:three f⊆Az) :
    c.weight f < ∑ i:I,if i∈Az then 2*c.primaryDepth f i else 2*c.missDepth f i:=by
  classical
  have split (i:I) :
      (if i∈Az then 2*c.primaryDepth f i else 2*c.missDepth f i) =
       (if i∈Az then 2*c.b else 0) +
       (if i∈regular f then 2*c.r else 0) +
       (if i∈three f then 2*c.t else 0) +
       (if i∈excTwo f then 2*c.e else 0):=by
    by_cases hA:i∈Az
    · by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f<;>
       simp only[hA,hR,hT,hE,ite_true,ite_false,Cfg.primaryDepth]<;>ring
    · have nt:i ∉ three f:=fun ht=>hA (forced ht)
      by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f<;>
       simp only[hA,hR,nt,hE,ite_true,ite_false,Cfg.missDepth]<;>ring
  have hsum (S:Finset I)(k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[split,Finset.sum_add_distrib,hsum]
  unfold Cfg.weight;rw [hAeq] at many ⊢
  have hba:c.b*1476501<=c.b*Az.card:=Nat.mul_le_mul_left c.b many
  have hpos:1<=c.b*1476501:=Nat.mul_pos hb hApos
  have hmA:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have hmR:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have hmT:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have hmE:(excTwo f).card*(2*c.e)=2*(c.e*(excTwo f).card):=by ring
  rw [hmA,hmR,hmT,hmE]
  exact(fun bA bAz rR tT eE (h1:bA<=bAz)(h2:1<=bA) =>
    (by omega:2*(bA+rR+tT+eE)-1 < 2*bAz+2*rR+2*tT+2*eE))
    _ _ _ _ _ hba hpos
private theorem order_at(b s k r t e l:ℕ)(hk:k<=3)
  (eq:resultantOrder (b+r+t+e) k s<=l+2*r) :
  (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp [resultantOrder] at eq ⊢<;>omega
private theorem max_te_bound(e t ne nt:ℕ)(h:ne+3*nt<=296264) :
    t*nt+e*ne<=max (296264*e) (98754*t+2*e):=by
  by_cases h3:3*e<=t
  · have hnt:nt<=98754:=by omega
    have hne:ne<=3*(98754-nt)+2:=by omega
    have h1:e*ne<=e*(3*(98754-nt)+2):=Nat.mul_le_mul_left e hne
    have h2:3*e*(98754-nt)<=t*(98754-nt):=Nat.mul_le_mul_right _ h3
    have h3':t*nt+t*(98754-nt)=98754*t:=by rw [<- Nat.mul_add,Nat.add_sub_of_le hnt,Nat.mul_comm]
    have h4:e*(3*(98754-nt)+2)=3*e*(98754-nt)+2*e:=by ring
    exact le_trans (by omega:t*nt+e*ne<=98754*t+2*e) (le_max_right _ _)
  · have hlt:t<=3*e:=by omega
    have h1:3*(t*nt+e*ne)=3*t*nt+3*e*ne:=by ring
    have h2:t*nt<=3*e*nt:=Nat.mul_le_mul_right nt hlt
    have h3e:e*(ne+3*nt)=e*ne+3*e*nt:=by ring
    have h3':t*nt+e*ne<=e*(ne+3*nt):=by omega
    have h4:e*(ne+3*nt)<=e*296264:=Nat.mul_le_mul_left e h
    have h5:e*296264=296264*e:=Nat.mul_comm e 296264
    exact le_trans (by omega:t*nt+e*ne<=296264*e) (le_max_left _ _)
private theorem ufw_aux(w bA rR tT eE M sF sM pW:ℕ)
 (h1:w+2*rR<=2*(bA+rR+tT+eE)-1+sF)
 (h2:tT+eE<=M)(h3:sF<=sM)(h4:2*(bA+M)-1+sM<=pW)(hpos:1<=bA) :
 w<=pW:=by omega
private theorem ufw(c:Cfg)(hb:1<=c.b)
  (hwt:2*(c.b*1476501+max (296264*c.e) (98754*c.t+2*c.e))-1+c.s*4626978<=c.pWt)
  {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5675552)(charge:(excTwo f).card+3*(three f).card<=296264)
  (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1))) :
  ubm Q wY<=c.pWt:=by
 rw [hwYsub] at wt;unfold Cfg.weight at wt;rw [hAeq] at wt
 have hte:=max_te_bound c.e c.t (excTwo f).card (three f).card charge
 have hwf:f.WF-1048574<=4626978:=by omega
 have hs:c.s*(f.WF-1048574)<=c.s*4626978:=Nat.mul_le_mul_left c.s hwf
 have hassoc:2*c.r*(regular f).card=2*(c.r*(regular f).card):=by ring
 rw [hassoc] at wt
 exact ufw_aux _ _ _ _ _ _ _ _ _ wt hte hs hwt (Nat.mul_pos hb hApos)
theorem gapV77{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (Az:Finset I)(many:A<=Az.card)(kcap : ∀ i,f.k i<=3)(forced:three f⊆Az) :
  G_val f.WF f.k Az<=(f.WF:ℤ)-5242874+4*(count f.k 0:ℤ) +
   2*(count f.k 1:ℤ)-235203-2*(count f.k 3:ℤ):=by
 classical
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i) :=
  (charge_gap f.WF f.k Az).symm
 have point (i:I):(if i∈Az then (3:ℤ) else 0) +
   (if f.k i=3 then (2:ℤ) else 0) <=
   (if i∈Az then ucU.charge (f.k i) else 0) +
   (if f.k i=0 then (4:ℤ) else 0)+(if f.k i=1 then (2:ℤ) else 0):=by
  have hf:f.k i=3->i∈Az:=fun h=>forced (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  unfold ucU.charge
  rw [min_eq_left (kcap i)]
  by_cases hh:f.k i=3
  ·simp [hh,hf hh]
  ·split_ifs<;>omega
 have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>point i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
  <- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at all
 rw [hwYsub] at cg
 unfold count
 rw [hAeq] at many
 omega
private theorem ufv(c:Cfg){bound77:ℕ}(hb:1<=c.b)
    (hgap:bound77<=c.pGap+1)
    {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(kcap : ∀ i,f.k i<=3)(forced:three f⊆Az)(hexc:(excTwo f).card<=296264)
    (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))
    (gapHi:2*(c.e:ℤ)*(exceptionalCount f:ℤ)+(c.s:ℤ)*G_val f.WF f.k Az<=(bound77:ℤ)) :
    (ubm Q wY:ℤ) -
     (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=c.pGap:=by
  classical
  have site (i:I) :
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈excTwo f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have h:=order_at c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [Cfg.primaryDepth,mul_ite,mul_zero] using ordQ i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,Finset.sum_const, <- Finset.mul_sum] at sumL
  simp only[nsmul_eq_mul] at sumL
  have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw [min_eq_left (kcap i)]
  rw [chEq,hwYsub] at cg
  have wI:(ubm Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((excTwo f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw [hwYsub] at h hwf
    have hpos:1<=2*(c.b*1476501+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((excTwo f).card:ℤ))-1:=by
      unfold Cfg.weight;rw [hAeq,Nat.cast_sub hpos];push_cast;ring
    push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
  rw [<- ud4,cg] at gapHi
  have hFitExc:(0:ℤ)<=((Az∩excTwo f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have hgapZ:(bound77:ℤ)<=(c.pGap:ℤ)+1:=by exact_mod_cast hgap
  have hmulA:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have hmulT:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw [hAeq];push_cast at sumL gapHi hFitExc ⊢
  linarith only[wI,sumL,gapHi,hFitExc,hgapZ,hmulA,hmulT]
private theorem ugm(c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(kcap : ∀ i,f.k i<=3) :
    (∑ i:I,c.localCost q T H (c.primaryDepth f i) (f.k i)) =
     (count f.k 0:ℤ)*c.localCost q T H c.b 0 +
     (count f.k 1:ℤ)*c.localCost q T H c.b 1 +
     (exceptionalCount f:ℤ)*c.localCost q T H (c.b+c.e) 2 +
     ((regular f).card:ℤ)*c.localCost q T H (c.b+c.r) 2 +
     (count f.k 3:ℤ)*c.localCost q T H (c.b+c.t) 3:=by
  classical
  let s0:=Finset.univ.filter fun i:I=>f.k i=0
  let s1:=Finset.univ.filter fun i:I=>f.k i=1
  let s2e:=excTwo f
  let s2r:=regular f
  let s3:=Finset.univ.filter fun i:I=>f.k i=3
  have hpart : ∀ i:I,
      c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (if i∈s0 then c.localCost q T H c.b 0 else 0) +
      (if i∈s1 then c.localCost q T H c.b 1 else 0) +
      (if i∈s2e then c.localCost q T H (c.b+c.e) 2 else 0) +
      (if i∈s2r then c.localCost q T H (c.b+c.r) 2 else 0) +
      (if i∈s3 then c.localCost q T H (c.b+c.t) 3 else 0):=by
    intro i;have hk:=kcap i
    have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    interval_cases hki:f.k i
    · have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Cfg.primaryDepth]
    · have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,Cfg.primaryDepth]
    · have nt:=notthree (by decide)
      by_cases hex:exceptional f i
      · have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
        have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        simp [s0,s1,s2e,s2r,s3,hki,nr,he,nt,Cfg.primaryDepth]
      · have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
        simp [s0,s1,s2e,s2r,s3,hki,hr,he,nt,Cfg.primaryDepth]
    · have nr:=notreg (by decide);have ne:=notexc (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,ht,Cfg.primaryDepth]
  simp only[hpart,Finset.sum_add_distrib, <- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only[s0,s1,s2e,s2r,s3]
  rw [ud4];rfl
theorem ugg{α:Type*}(s:Finset α)(f g:α->ℕ) :
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw [Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex(S:Finset I) :
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S, ∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine⟨fun r=>(e r).val,fun r=>(e r).property, ?_⟩
 intro i hi;exact⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH(c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(h:i∈regular f) :
  f.k i=2/\evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 /\
   c.primaryDepth f i=c.b+c.r/\c.missDepth f i=c.r:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp [Cfg.primaryDepth,h,nt,ne]
 ·simp [Cfg.missDepth,h,ne]
theorem exc_site(c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I)(h:i∈excTwo f) :
  f.k i=2/\exceptional f i/\c.missDepth f i=c.e:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact⟨fibre.1,fibre.2,by simp [Cfg.missDepth,nr,h]⟩
theorem exc_tail(c:Cfg){u₀ u₁:I->K}{q H:ℕ}(f:Model u₀ u₁ q)
  (height:mixed q f.F<=H)(i:I)(hi:i∈excTwo f) :
  ∃ L:Fibre K,L≠0/\Bounds L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain⟨k,ex,_⟩ := exc_site c f i hi
 obtain⟨L,n,b,e⟩ := ukE f height i ex
 rw [k] at b e;exact⟨L,n,b,e⟩
private theorem depth_le(c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(i:I) :
  c.primaryDepth f i<=c.b+c.r+c.t+c.e:=by
 unfold Cfg.primaryDepth;split_ifs<;>omega
theorem ugn{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)(kcap : ∀ i,f.k i<=3) :
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 omega
theorem three_mem{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q){i:I}(hi:i∈three f) :
 f.k i=3:=(Finset.mem_filter.mp hi).2
theorem ugk{W₁ W₂:ℕ}(h:W₁=W₂)(w s q T J d h₀:ℕ) :
 Fintype.card (GradedSlots w W₁ s q T J d h₀) =
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
theorem ugx{n b:ℕ}(a:Fin n->ℕ)(s v J T:ℕ)(same : ∀ j,a j=b) :
  (∑ j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugxTight{n b:ℕ}(a:Fin n->ℕ)(s v J q T:ℕ)(same : ∀ j,a j=b) :
  (∑ j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
  n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem rr_tests{c:Cfg}(cert:Cert c)(T H:ℕ) :
  (Fintype.card (ubo.Tests (c.b+c.r) c.s c.r c.J (T+c.s*H)):ℤ) =
  (c.regFee:ℤ)*((T:ℤ)+c.s*H+1):=by
 have ok:=of_decide_eq_true cert.hok
 rw [ubo.card_tests (c.b+c.r) c.s c.r c.J _ ok.2.2.2.2.2.2.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
 change ((c.regFee*(T+c.s*H+1):ℕ):ℤ)=(c.regFee:ℤ)*((T:ℤ)+c.s*H+1)
 push_cast;ring
theorem rr_tight{c:Cfg}{bound77:ℕ}(cert:BoundedCert77 c bound77)(htight:c.isTight=true)(q H:ℕ) :
  (Fintype.card (ubo.TightTests (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)):ℤ) =
  (c.regFee:ℤ)*((c.aux1*q:ℕ)+(c.s:ℤ)*H+1)-(c.ttB:ℤ)*q:=by
 have ok:=of_decide_eq_true cert.hok
 have hJs:c.J+4*c.s<=c.aux1:=by
  rcases ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
  ·rw [htight] at h;cases h
  ·exact h
 have hc:q*(c.J+4*c.s)<=c.aux1*q+c.s*H+1:=by
  have:q*(c.J+4*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q hJs
  rw [Nat.mul_comm q c.aux1] at this;omega
 have husd:ubo.usd (c.b+c.r) c.s c.r c.J=6*c.ttB:=by
  rcases cert.husd with h | h
  ·rw [htight] at h;cases h
  ·exact h
 have ct:=ubo.uvV (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)
  ok.2.2.2.2.2.2.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc
 rw [husd] at ct
 change 6*Fintype.card (ubo.TightTests (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H))+q*(6*c.ttB) =
  6*(c.regFee*(c.aux1*q+c.s*H+1)) at ct
 zify at ct
 push_cast at ct ⊢
 linarith only[ct]
theorem setup_budget78(reb:ℤ){c:Cfg}{bound77:ℕ}(cert:BoundedCert77 c bound77){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass:c.udx78 reb q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
    H<=T /\
    (2*(Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) +
      2*((∑ i,(Fintype.card (Seeds (c.primaryDepth f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (exceptionalCount f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H)) <
     2*(Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h):ℤ)+reb):=by
  classical
  have ok:=of_decide_eq_true cert.hok
  have hb:1<=c.b:=ok.1
  have hs2:2<=c.s:=ok.2.1
  have hJ5:5<=c.J:=ok.2.2.1
  have haux42:42<=c.aux1:=ok.2.2.2.2.2.2.2.1
  have hwf_b:5675552<=2*(c.b*1476501)-1:=ok.2.2.2.2.2.2.2.2.1
  have hsr_ok:c.J+43*c.s<=c.aux1:=ok.2.2.2.2.2.2.2.2.2.1
  have hdep_ok:c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1:=ok.2.2.2.2.2.2.2.2.2.2.1
  let H:=mixed q f.F
  let h:=seedDegree d
  let T:=c.aux1*q
  have height:H<=42*q:=window.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q haux42
    omega
  have hseed:h+5*q<=H :=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
  obtain⟨part,h3⟩ := ugn f kcap
  have hW_eq:(c.weight f:ℤ)=c.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
    unfold Cfg.weight;rw [hAeq,h3,ud4];exact uf1 c hb (regular f).card _ _ _ _ part
  have roomS:1048575*(c.J+c.s)+c.s*d.natDegree<=c.weight f:=by
    have:=pass.1;rw [<- hW_eq] at this;exact_mod_cast this
  have hWF_le:f.WF<=c.weight f:=by
    unfold Cfg.weight;rw [hAeq]
    exact Nat.le_trans hi (Nat.le_trans hwf_b (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have roomC:1048575*((c.J-4)+(c.s-1))+(c.s-1)*d.natDegree<=c.weight f-f.WF:=by
    have:=pass.2.1;rw [<- hW_eq] at this
    apply Int.ofNat_le.mp
    rw [Nat.cast_sub hWF_le,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega:4<=c.J),
      Nat.cast_sub (by omega:1<=c.s),Nat.cast_mul,Nat.cast_sub (by omega:1<=c.s)]
    push_cast at this ⊢;linarith only[this]
  have hq1:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    have hh:h<=42*q:=by omega
    have h1:h*c.s<=42*q*c.s:=Nat.mul_le_mul_right c.s hh
    have h2:q*(c.J+43*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q hsr_ok
    have h3':q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    have h4:q*c.aux1=T:=Nat.mul_comm q c.aux1
    omega
  have cr:q*((c.J-4)+(c.s-1))+h*(c.s-1)<=T-H+1:=by
    have h1:h*(c.s-1)<=h*c.s:=Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have h2:q*((c.J-4)+(c.s-1))+5*q=q*(c.J+c.s):=by
      have:(c.J-4)+(c.s-1)+5=c.J+c.s:=by omega
      calc q*((c.J-4)+(c.s-1))+5*q=q*((c.J-4)+(c.s-1)+5):=by ring
        _=q*(c.J+c.s):=by rw [this]
    have hh37:h<=37*q:=by omega
    have hA:h*(c.s-1)<=37*q*(c.s-1):=Nat.mul_le_mul_right _ hh37
    have hB1:37*q*(c.s-1)+37*q=37*q*c.s:=by
      rw [<- Nat.mul_add_one,Nat.sub_add_cancel (by omega:1<=c.s)]
    have hB2:37*q*c.s+5*q*c.s=42*q*c.s:=by ring
    have hB3:5*q<=5*q*c.s:=Nat.le_mul_of_pos_right (5*q) (by omega)
    have hB:37*q*(c.s-1)+42*q<=42*q*c.s+5*q:=by omega
    have hC:q*(c.J+43*c.s)<=T:=by
      rw [show T=q*c.aux1 from Nat.mul_comm c.aux1 q];exact Nat.mul_le_mul_left q hsr_ok
    have hD:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    omega
  have lowG:rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 <=
      2*(Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h):ℤ):=by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG:2*(Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) <=
      rectangleDimension 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2:=by
    rw [uf2 _ _ _ _ _ _ _ _ hwY1]
    exact(ufl 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se:rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 =
      c.sourcePart q h (c.weight f) d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),cert.hufc]
    dsimp only[Cfg.sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:rectangleDimension 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 =
      c.cofactorPart q H h (c.weight f) f.WF d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),cert.hufa,
      Nat.cast_sub hWF_le,Nat.cast_sub hT]
    dsimp only[Cfg.cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have pos:=ugr78 c reb q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=by
    omega
  have local_eq (i:I):c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (c.primaryDepth f i) c.s q T):ℤ) -
       Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H)):=by
    have hd:=depth_le c f i
    have r1:q*(c.s+2*c.primaryDepth f i)<=T+1:=by
      have h1:c.s+2*c.primaryDepth f i<=c.aux1:=by omega
      have h2:q*(c.s+2*c.primaryDepth f i)<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2;omega
    have r2:q*((c.s-1)+2*(c.primaryDepth f i-f.k i))<=T-H+1:=by
      have h1:(c.s-1)+2*(c.primaryDepth f i-f.k i)+42<=c.aux1:=by omega
      have h2:q*((c.s-1)+2*(c.primaryDepth f i-f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s-1)+2*(c.primaryDepth f i-f.k i))+42*q
            = q*((c.s-1)+2*(c.primaryDepth f i-f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2;omega
    have a:=udb (c.primaryDepth f i) c.s q T r1
    have b:=udb (c.primaryDepth f i-f.k i) (c.s-1) q (T-H) r2
    unfold Cfg.localCost;zify [hT] at a b;linarith only[a,b]
  have hpc0:c.localCost q T H c.b 0=Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1*q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[Nat.sub_zero,cert.hrkB0s.1,cert.hrkB0s.2,cert.hrkB0c.1,cert.hrkB0c.2,T];push_cast;ring
  have hpc1:c.localCost q T H c.b 1=Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1*q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[cert.hrkB0s.1,cert.hrkB0s.2,cert.hrkB1c.1,cert.hrkB1c.2,T];push_cast;ring
  have hpcE:c.localCost q T H (c.b+c.e) 2=Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1*q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[cert.hrkE0s.1,cert.hrkE0s.2,cert.hrkE2c.1,cert.hrkE2c.2,T];push_cast;ring
  have hpcR:c.localCost q T H (c.b+c.r) 2=Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1*q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[cert.hrkR0s.1,cert.hrkR0s.2,cert.hrkR2c.1,cert.hrkR2c.2,T];push_cast;ring
  have hpc3:c.localCost q T H (c.b+c.t) 3=Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1*q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[cert.hrkT0s.1,cert.hrkT0s.2,cert.hrkT3c.1,cert.hrkT3c.2,T];push_cast;ring
  have budget:rectangleDimension 1048575 (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h 2 +
      2*((∑ i,c.localCost q T H (c.primaryDepth f i) (f.k i)) +
        ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
        (exceptionalCount f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H)) <
      rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1+reb:=by
    rw [se,ce,ugm c f T H kcap,hpc0,hpc1,hpcE,hpcR,hpc3]
    unfold Cfg.rawMargin Cfg.groupedDebtVal at pos
    rw [<- hW_eq, <- hnr] at pos
    have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
    rw [hwf_sub] at pos
    dsimp only[T] at pos ⊢
    push_cast at pos ⊢
    linarith only[pos]
  simp only[local_eq] at budget
  rw [Finset.sum_sub_distrib] at budget
  refine⟨hT, ?_⟩
  linarith only[lowG,highG,budget]
theorem setup_budget{c:Cfg}{bound77:ℕ}(cert:BoundedCert77 c bound77){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass:c.udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
    H<=T /\
    (2*(Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h):ℤ) +
      2*((∑ i,(Fintype.card (Seeds (c.primaryDepth f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H)):ℤ)) +
           ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1)-(if c.isTight then (c.ttB:ℤ)*q else 0)) +
           (exceptionalCount f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H)) <
     2*(Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h):ℤ)):=by
  have z:c.udx78 0 q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree:=by
    simpa only [Cfg.udx78,add_zero,Cfg.udx] using pass
  simpa only [add_zero] using setup_budget78 0 cert hq f window kcap hi d red z
private lemma gapBound78{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {Az:Finset I}(a : ∀ i,f.k i<=3)(c:three f⊆Az)(d:A<=Az.card) :
  (f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)) <=
   (f.WF:ℤ)-5242874+4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235203:=by
 have e:=ucg.sum_by_k Az f.k a (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e;have g:=ucg.sum_by_k Az f.k a (fun x=>x)
 have b (k:ℕ):(Az.filter (fun i=>f.k i=k)).card<=count f.k k:=by
  unfold count;apply Finset.card_le_card
  intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
 have h3:count f.k 3<=(Az.filter (fun i=>f.k i=3)).card:=by
  unfold count;apply Finset.card_le_card
  intro i hi;exact Finset.mem_filter.mpr ⟨c hi,(Finset.mem_filter.mp hi).2⟩
 have n0:=b 0;have n1:=b 1;change 1476501<=Az.card at d;rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Nat.cast_sum,g,Finset.sum_const];simp only[nsmul_eq_mul,mul_one];omega
private lemma ufv78(c:Cfg)(hb:1<=c.b)(D:ℕ)
    {u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}{Q:BiPoly (Polynomial K)}
    {Az:Finset I}(j : ∀ i,f.k i<=3)(o:three f⊆Az)(aa:(excTwo f).card<=296264)(wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))(y : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))(g:2*(c.e:ℤ)*(exceptionalCount f:ℤ)+c.s*G_val f.WF f.k Az<=(D:ℤ)+1)(ab:A<=Az.card) :
    (ubm Q wY:ℤ) -
     (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(c.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=D:=by
  classical
  have z (i:I) :
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0) +
       (if i∈excTwo f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ)-1) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have h:=order_at c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (j i)
      (by simpa only[Cfg.primaryDepth,mul_ite,mul_zero] using y i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>z i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have n:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have w:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (j i)]
  rw[w,hwYsub] at n
  have wI:(ubm Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((excTwo f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have m:=f.lower;rw[hwYsub] at h m
    have x:1<=2*(c.b*1476501+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((excTwo f).card:ℤ))-1:=by
      unfold Cfg.weight;rw[hAeq,Nat.cast_sub x];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,hW]
  have l:=congrArg (fun G:ℤ=>(c.s:ℤ)*G) n
  rw[<- ud4 f] at g;have d:(0:ℤ)<=((Az∩excTwo f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have p:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have v:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw[hAeq];push_cast at a l d ⊢
  linarith only[wI,a,l,d,g,p,v]
theorem finish78WithGap{c:Cfg}(cert:Cert c){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (W D budget:ℕ)(price:CapWitness)
    (paid:uhe.allowance c.b c.pDeg W D q (c.pSeed1*q) (budget*q) price=true)
    (weight78:2*((c.b:ℤ)*1476501+c.t*(count f.k 3:ℤ)+c.e*(exceptionalCount f:ℤ))-1 +
      c.s*((f.WF:ℤ)-1048574)<=W)
    (gap78:(2*(c.e:ℤ)*(exceptionalCount f:ℤ)+c.s*((f.WF:ℤ)-5242874 +
      4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ)-235203)<=(D:ℤ)+1) \/
      (2*(c.e:ℤ)*(exceptionalCount f:ℤ)+c.s*86000<=(D:ℤ)+1))
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (proper:Q≠0)(qcap:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))
    (capQ : ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.primaryDepth f i else 2*c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0) :
    FamilyPayment u₀ u₁ q S P Az (budget*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.hok
  have hb:1<=c.b:=ok.1
  have hseed1:c.aux1+c.s*42<=c.pSeed1:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDeg:c.J+4*c.s<=c.pDeg:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpWt:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpGap:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=window.height
  have hexc:(excTwo f).card<=296264:=by
    have hc:=window.charge;unfold uc1.charge at hc;rw [ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f kcap
  have rcard:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw [BinaryLargeGap.index_card] at this;exact this
  rw [Fintype.card_fin] at ec
  have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h3':(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q hseed1
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have hcharge:(excTwo f).card+3*(three f).card<=296264:=by
    rw [ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw [he];have ch:=window.charge;unfold uc1.charge at ch;omega
  have wI:(ubm Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ) <=
      2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ) +
        c.e*((excTwo f).card:ℤ))-1+c.s*((f.WF:ℤ)-1048574):=by
    have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw [hwYsub] at h hwf
    have hpos:1<=2*(c.b*1476501+c.r*(regular f).card+c.t*(three f).card+c.e*(excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476501+c.r*((regular f).card:ℤ) +
        c.t*((three f).card:ℤ)+c.e*((excTwo f).card:ℤ))-1:=by
      unfold Cfg.weight;rw [hAeq,Nat.cast_sub hpos];push_cast;ring
    push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
  rw [<- h3, <- ud4 f] at weight78
  have qw:ubm Q wY<=W:=by
    apply Int.ofNat_le.mp;linarith only[wI,weight78]
  have forced (z:K)(hz:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := native z hz;intro i hi'
    rw [<- dz.fitSet];apply dz.forcedFits i;rw [dz.orders];exact three_mem f hi'
  have roots : ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩ := native z hzS
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have root:evalContact (ubu f.F z) (P z)=0:=by
      rw [<- dz.message, <- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
    have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
      rw [ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit (ugs c hb f (Az z) many (forced z hzS))
  have deficit (z:K)(hz:z∈S \ E) :
      (ubm Q wY:ℤ)-(∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=D :=
    by
      have hzS:=(Finset.mem_sdiff.mp hz).1
      obtain⟨dz⟩ := native z hzS
      have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
      refine ufv78 c hb D kcap (forced z hzS) hexc wt ordQ ?_ many
      rcases gap78 with localGap | globalGap
      · have g:=mul_le_mul_of_nonneg_left (gapBound78 kcap (forced z hzS) many) (Int.natCast_nonneg c.s)
        have cg:=(charge_gap f.WF f.k (Az z)).symm
        have chEq:(∑ i∈Az z,ucU.charge (f.k i)) =
            ∑ i∈Az z,(2*(f.k i:ℤ)-1):=by
          apply Finset.sum_congr rfl
          intro i _
          unfold ucU.charge
          rw [min_eq_left (kcap i)]
        rw [chEq,hwYsub] at cg
        norm_num only [Nat.cast_ofNat] at cg
        rw [cg]
        exact(add_le_add (le_refl (2*(c.e:ℤ)*(exceptionalCount f:ℤ))) g).trans localGap
      · have g:G_val f.WF f.k (Az z)<=86000:=by have:=gap z hzS;omega
        have mg:=mul_le_mul_of_nonneg_left g (Int.natCast_nonneg c.s)
        exact(add_le_add (le_refl (2*(c.e:ℤ)*(exceptionalCount f:ℤ))) mg).trans globalGap
  let cost:=budget*q
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1*q) W D
      price paid proper (qcap.trans hpDeg) upper qw roots deficit
  refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
  . intro z hz
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
theorem finishBound77{c:Cfg}{bound77:ℕ}(cert:BoundedCert77 c bound77){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,2*(c.e:ℤ)*(exceptionalCount f:ℤ)+(c.s:ℤ)*G_val f.WF f.k (Az z)<=(bound77:ℤ))
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (proper:Q≠0)(qcap:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))
    (capQ : ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.primaryDepth f i else 2*c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.hok
  have hb:1<=c.b:=ok.1
  have hseed1:c.aux1+c.s*42<=c.pSeed1:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDeg:c.J+4*c.s<=c.pDeg:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpWt:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpGap:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:mixed q f.F<=42*q:=window.height
  have hexc:(excTwo f).card<=296264:=by
    have hc:=window.charge;unfold uc1.charge at hc;rw [ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain⟨_,h3⟩ := ugn f kcap
  have rcard:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw [BinaryLargeGap.index_card] at this;exact this
  rw [Fintype.card_fin] at ec
  have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.pSeed1*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*mixed q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h3':(c.aux1+c.s*42)*q<=c.pSeed1*q:=Nat.mul_le_mul_right q hseed1
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have hcharge:(excTwo f).card+3*(three f).card<=296264:=by
    rw [ue9,h3]
    have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw [he];have ch:=window.charge;unfold uc1.charge at ch;omega
  have qw:ubm Q wY<=c.pWt:=ufw c hb hpWt hi hcharge wt
  have forced (z:K)(hz:z∈S):three f⊆Az z:=by
    obtain⟨dz⟩ := native z hz;intro i hi'
    rw [<- dz.fitSet];apply dz.forcedFits i;rw [dz.orders];exact three_mem f hi'
  have roots : ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain⟨dz⟩ := native z hzS
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
    have root:evalContact (ubu f.F z) (P z)=0:=by
      rw [<- dz.message, <- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
    have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
      rw [ubx.udz, <- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit (ugs c hb f (Az z) many (forced z hzS))
  have deficit (z:K)(hz:z∈S \ E) :
      (ubm Q wY:ℤ)-(∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
      2*(c.b:ℤ)*((Az z).card-(A:ℤ))<=c.pGap :=
    ufv c hb hpGap kcap (forced z (Finset.mem_sdiff.mp hz).1) hexc wt ordQ (gap z (Finset.mem_sdiff.mp hz).1)
  have hpriced:uhe.allowance c.b c.pDeg c.pWt c.pGap q (c.pSeed1*q) (c.pBud1*q) (c.pw q)=true:=by
    rcases hq with rfl | rfl
    ·exact cert.hallow1
    ·exact cert.hallow2
  let cost:=c.pBud1*q
  have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1*q) c.pWt c.pGap
      (c.pw q) hpriced proper (qcap.trans hpDeg) upper qw roots deficit
  refine⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset, ?_,fun _=>ticket, ?_⟩
  · intro z hz
    by_cases zz:z∈E
    ·exact Finset.mem_union_left _ zz
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  ·rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
theorem flatPayment77(c:Cfg){u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
    (window:ResidualWindow f)(Az:Finset I)(small:G_val f.WF f.k Az < 86001) :
    2*(c.e:ℤ)*(exceptionalCount f:ℤ)+(c.s:ℤ)*G_val f.WF f.k Az <=
      ((2*c.e*296264+c.s*86000:ℕ):ℤ):=by
  have he:exceptionalCount f<=296264:=by
    rw [<- ud4,ue9]
    have hc:=window.charge
    unfold uc1.charge at hc
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity))
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))
theorem finish_ugZ{c:Cfg}(cert:Cert c){u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
    (f:Model u₀ u₁ q)(window:ResidualWindow f)(kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)
    (S:Finset K)(P:K->K[X])(Az:K->Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
    (Q:BiPoly (Polynomial K))(E:Finset K)
    (proper:Q≠0)(qcap:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*mixed q f.F)
    (sc : ∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*mixed q f.F)
    (wt:ubm Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*c.r else 0))
    (capQ : ∀ z ∉ E, ∀ (P₀:K[X])(fits:Finset I),P₀.natDegree<=wY->evalContact (ubu f.F z) P₀=0 ->
      (∀ i,i∈fits↔P₀.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i∈fits then 2*c.primaryDepth f i else 2*c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀=0) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
  classical
  exact finishBound77 cert hq f window kcap hi S P Az native (fun z hz=>flatPayment77 c f window (Az z) (gap z hz)) Q E proper qcap ec sc wt ordQ capQ
theorem ugZ{c:Cfg}(cert:Cert c)(htight:c.isTight=false)(hstep:c.excStep=3)
  {u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)(_n3:(three f).card<=98755)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (pass:c.udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
  FamilyPayment u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true cert.hok
 have hs1:1<=c.s:=by omega
 have hJs2:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := setup_budget cert hq f window kcap hi d red pass
 simp only[htight,Bool.false_eq_true, ↓reduceIte,sub_zero] at hbud
 have rr:=rr_tests cert T H
 have td:=(tail_debt_upP c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
 have num_surp :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (regular f).card*Fintype.card (ubo.Tests (c.b+c.r) c.s c.r c.J (T+c.s*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only[T,H,h] at hbud td ⊢;push_cast at hbud td ⊢;linarith only[hbud,td]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have num_full :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (∑ j,Fintype.card (ubo.Tests (c.primaryDepth f (r j)) c.s c.r c.J (T+c.s*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (GradedSlots wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=ugx (fun j=>c.primaryDepth f (r j)) c.s c.r c.J (T+c.s*H) (fun j=>(facts j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw [tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f) : ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have mark (i:I)(non:c.missDepth f i≠0) :
   (∃ j,r j=i/\c.r=c.missDepth f i)\/(∃ j,e j=i/\c.e=c.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain⟨j,hj⟩ := eonto i he;exact Or.inr ⟨j,hj,(exc_site c f i he).2.2.symm⟩
  ·simp [Cfg.missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := upP
  (J:=c.J) (JB:=c.J+c.s) hwY1 hs1 hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>hJs2) Ln (fun _=>by decide) Lb Lf num_full
 exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.UgZCore
section ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem uCPO{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (orders primaryOrder:I→ℕ)(reg:R->I)(bad:B->I)(regularDepth regularPrimary:R→ℕ)(exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (hirr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B->Fibre K)(db:B→ℕ)
  (hd:∀ i,db i<=JB)(hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T)(v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db->K
 let bx:=x∘bad
 let byv:=y∘bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K) :=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i) :=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth->K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C)(h:BRows uvz=0)(i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H :=
  uAHy (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K)×(ExceptionalRows B s JB T H exceptionalDepth->K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   ·exact(uAW8 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact(uBGB dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uCPS{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (orders primaryOrder:I→ℕ)(reg:R->I)(bad:B->I)(regularDepth:R→ℕ)(exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (hirr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B->Fibre K)(db:B→ℕ)
  (hd:∀ i,db i<=JB)(hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.TightTests (primaryOrder (reg r)) s (regularDepth r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T)(v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 uCPO hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r=>primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL surplus
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem uCIZ(n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem u7V{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(reg:R->I)(ex:E->I)
  (regularSites:Finset I)(depth:ℕ)
  (k m b:I→ℕ)(br:R→ℕ)(be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (irr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF)(hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E->Fibre K)(db:E→ℕ)
  (hd: ∀ i,db i<=JB)(hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.TightTests (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   excluded.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPS hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=>(X:Fibre K)^er i) L db hd hLne
  (fun i=>uCIZ (er i) (er5 i)) hL surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.UgZ7VCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open UgZCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ{c:Cfg}(cert:Cert c)(htight:c.isTight=true)(hstep:c.excStep=3)
  {u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)(_n3:(three f).card<=98755)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (pass:c.udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
  FamilyPayment u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true cert.hok
 have hs1:1<=c.s:=by omega
 have hJs2:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := setup_budget cert hq f window kcap hi d red pass
 simp only[htight, ↓reduceIte] at hbud
 have rr:=rr_tight cert htight q H
 have td:=(tail_debt_upP c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
 have num_surp :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (regular f).card*Fintype.card (ubo.TightTests (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only[T,H,h] at hbud td ⊢;push_cast at hbud td ⊢;linarith only[hbud,td]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have num_full :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (GradedSlots wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=ugxTight (fun j=>c.primaryDepth f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(facts j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw [tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f) : ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have mark (i:I)(non:c.missDepth f i≠0) :
   (∃ j,r j=i/\c.r=c.missDepth f i)\/(∃ j,e j=i/\c.e=c.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain⟨j,hj⟩ := eonto i he;exact Or.inr ⟨j,hj,(exc_site c f i he).2.2.symm⟩
  ·simp [Cfg.missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := u7V
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) hs1 hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>hJs2) Ln (fun _=>by decide) Lb Lf num_full
 exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ
theorem ugZ_zero{c:Cfg}(cert:Cert c)(htight:c.isTight=true)(he0:c.e=0)
  {u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:ResidualWindow f)
  (kcap : ∀ i,f.k i<=3)(hi:f.WF<=5675552)(_n3:(three f).card<=98755)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (pass:c.udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
  FamilyPayment u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true cert.hok
 have hs1:1<=c.s:=by omega
 let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := setup_budget cert hq f window kcap hi d red pass
 have hu1:c.ufrV=0:=by unfold Cfg.ufrV;rw [he0];simp
 have hu2:c.uf7V=0:=by unfold Cfg.uf7V;rw [he0];simp
 simp only[htight, ↓reduceIte,hu1,hu2,mul_zero,zero_mul,add_zero] at hbud
 have rr:=rr_tight cert htight q H
 have er0:Fintype.card (ExceptionalRows (Fin 0) c.s (c.J+c.s) T H (fun _=>1))=0:=by simp [ExceptionalRows]
 have ec0:Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2))=0:=by simp [ExceptionalColumns]
 have num_surp :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (regular f).card*Fintype.card (ubo.TightTests (c.b+c.r) c.s c.r c.J q (T+c.s*H)) +
    Fintype.card (ExceptionalRows (Fin 0) c.s (c.J+c.s) T H (fun _=>1)) +
    Fintype.card (GradedSlots wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;rw [er0,ec0];push_cast;rw [rr];dsimp only[T,H,h] at hbud ⊢;push_cast at hbud ⊢;linarith only[hbud]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have num_full :
   (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
    (∑ j,Fintype.card (ubo.TightTests (c.primaryDepth f (r j)) c.s c.r c.J q (T+c.s*H))) +
    Fintype.card (ExceptionalRows (Fin 0) c.s (c.J+c.s) T H (fun _=>1)) +
    Fintype.card (GradedSlots wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (Seeds (c.primaryDepth f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
  have tc:=ugxTight (fun j=>c.primaryDepth f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(facts j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw [tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f) : ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have mark (i:I)(non:c.missDepth f i≠0) :
   (∃ j,r j=i/\c.r=c.missDepth f i)\/(∃ j:Fin 0,Fin.elim0 j=i/\1=c.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
  ·simp [Cfg.missDepth,hr,he0] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := u7V
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) hs1 hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r (Fin.elim0:Fin 0->I) (regular f) c.r f.k
  (c.primaryDepth f) (c.missDepth f) (fun _=>c.r) (fun _=>1) (fun _=>3) cover mark
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  (Fin.elim0:Fin 0->Fibre K) (fun _=>2) (fun i=>i.elim0) (fun i=>i.elim0)
  (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) num_full
 exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.UgZ7VCore
namespace ProximityPrize.SubmissionBinaryLower.uAYU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
section
private theorem uDcF:affineMoments 1048575 2454 19269 2455 = ![3014740,4932114640,0,5171689642580680,9519787709580386710,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uDb4:affineMoments 1048575 2454 19269 19269 = ![44284703,453185821968,0,475199270176109068,6134241273266684347633,0,0,0]:=by
 apply udB 1048575 2454 19269 2455 8407 0 2454 0 2455 0 0 (by decide) _ _ uDcF
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uDb5:affineMoments 1048575 2454 19269 19270 = ![44287157,453233108094,0,475248853222669687,6135196688990860915144,0,0,0]:=by
 rw[show (19270:ℕ)=19269+1 by decide,momentsNext,uDb4]
 decide+kernel
theorem ufc:affineMoments 1048575 2454 19269 21724 = ![47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980]:=by
 apply udB 1048575 2454 19269 19270 1227 1 2454 2 2452 2 (-2) (by decide) _ _ uDb5
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBe0:affineMoments 1048575 2453 19265 2454 = ![3012285,4926090070,0,5165372432105215,9504285275073595600,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide+kernel)
private theorem uBej:affineMoments 1048575 2453 19265 19266 = ![44260527,452861378272,0,474859066677858511,6128880892579625452228,0,0,0]:=by
 apply udB 1048575 2453 19265 2454 8406 0 2453 0 2454 0 0 (by decide) _ _ uBe0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
private theorem uBer:affineMoments 1048575 2453 19265 21718 = ![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=by
 apply udB 1048575 2453 19265 19266 1226 1 2452 2 2452 2 (-2) (by decide) _ _ uBej
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide+kernel
theorem ufa:affineMoments 1048575 2453 19265 21719 = ![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=by
 rw[show (21719:ℕ)=21718+1 by decide,momentsNext,uBer]
 decide+kernel
def priceWitness(q:ℕ):CapWitness:=
 ⟨true,658,10982623705,182,189,427737,6761613240,(if q=1 then 17742139793 else 32104581112),0,0⟩
theorem priced(q:ℕ)(hq:q=1\/q=2):
  uhe.allowance 6611 29085 31231822109 211044000 q (877801935*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide+kernel
end
section
private def _cfg:UgZCore.Cfg :=
 ⟨6611,2454,998,1797,0,19269,29085,31231822109,211044000,877698867,877801935,5936200000000000000,true,189535171497,3,
  ⟨true,658,10982623705,182,189,427737,6761613240,17742139793,0,0⟩,⟨true,658,10982623705,182,189,427737,6761613240,32104581112,0,0⟩,
  47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980,
  47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910,
  89839765994,474325156950150,89809267625,474130056777872,89779837279,473915624198071,89839765994,474325156950150,89750411840,473701256488810,121669139175,722398733698780,121558247183,721534506747652,150675952079,974170144376647,150508142654,972731066727486⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private theorem _cert:UgZCore.Cert _cfg :=
 ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel)),(ubt.ubs _ _ _ _ (by decide+kernel) (by decide+kernel))⟩
private theorem _aw:_cfg.checkAW 22778194725 2454 22772951850 2453 23708211613 (-1996) 1598 (-1996)=true:=by decide+kernel
private theorem _rm10:_cfg.checkRM 1 5 0 (-12562190940689226597288) 41487549250024215 103314490301441338 51652956722807744 (-45975840159369272) 36751074552 (-2642741713455178)=true:=by decide+kernel
private theorem _rm11:_cfg.checkRM 1 42 0 (-12562365671994688775954) 41487547501066368 103314708595824442 51653177195036452 (-45973827827236196) 259400785746 (-2642832790416900)=true:=by decide+kernel
private theorem _rm12:_cfg.checkRM 1 42 37 (-12562660344981548441215) 41487456424104646 103314930968479858 51653399567691868 (-45974005859051504) 481773441162 (-2642650525084310)=true:=by decide+kernel
private theorem _rm20:_cfg.checkRM 2 10 0 (-25124381867066585369484) 82975098452779299 206628980485171106 103305913386764610 (-91951680266355898) 73502149104 (-5285483423899298)=true:=by decide+kernel
private theorem _rm21:_cfg.checkRM 2 84 0 (-25124731329677509726816) 82975094954863605 206629417073937314 103306354331222026 (-91947655602089746) 518801571492 (-5285665577822742)=true:=by decide+kernel
private theorem _rm22:_cfg.checkRM 2 84 74 (-25125320675651229057338) 82974912800940161 206629861819248146 103306799076532858 (-91948011665720362) 963546882324 (-5285301047157562)=true:=by decide+kernel
theorem cross_pass(q:ℕ)(hq:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀)(hn1:0<=n₁)(hv:0<=n₃)(he:0<=E)(hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=535572)(ec:E+3*n₃<=296264)
  (tight42:1000*t+1317*(n₀+n₁)<=324074000+1145*n₃)(upper:t<=432678)(ht:tau<=t)
  (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<296892*1000000)
  (row:302880*1000000<=1000000*t+2490636*n₀+1245221*n₁-1108016*n₃-63613*tau):
  udx q t n₀ n₁ n₃ E tau:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·apply UgZCore.aw1_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 ·apply UgZCore.aw2_of_check _aw;linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm10];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm20];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm11];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm21];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
 · rcases hq with rfl | rfl
   ·rw [UgZCore.rawMargin_of_check _rm12];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
   ·rw [UgZCore.rawMargin_of_check _rm22];linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42,plane,saved]
theorem ugZ{u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
 (f:Model u₀ u₁ q)(window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3)(hi:f.WF<=5675552)(n3:(three f).card<=98755)
 (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K)(P:K->K[X])(Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ _cert rfl rfl hq f window kcap hi n3 d red S P Az native gap pass
end
end
end ProximityPrize.SubmissionBinaryLower.uAYU
end
end UnitGroupOfCrossCompanionPayer6432
section UnitFourthCostLemmas52
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucZ ueS udH udR
open udD (G_val)
open ucF (cut)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace ueX
theorem uj1(w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[hterm d hd];rfl)
 ext<;>assumption
theorem urQ{u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
  (kcap: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   G_val f.WF f.k Az:=by
 have hterm (i:I):(ucU.charge (f.k i):ℤ) =
   (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[ucU.charge]
 have hsum:(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   -((Az.filter fun i=>f.k i=0).card:ℤ)+((Az.filter fun i=>f.k i=1).card:ℤ) +
   3*((Az.filter fun i=>f.k i=2).card:ℤ)+5*((Az.filter fun i=>3<=f.k i).card:ℤ):=by
  simp only[hterm,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  ring
 unfold G_val
 rw[hsum]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end ueX
namespace ucb
theorem uwE{u₀ u₁:I->K}{q:ℕ}{S:Finset K}
  {P:K->K[X]}{Az:K->Finset I}{cap:ℕ}(h:S.card<=cap):
  FamilyPayment u₀ u₁ q S P Az cap:=by
 exact⟨S,0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,Finset.subset_union_left,
  fun i=>Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
theorem uAES{u₀ u₁:I->K}{q:ℕ}{S V:Finset K}
  {P:K->K[X]}{Az:K->Finset I}{b c:ℕ}
  (sub:V⊆S)
  (a:FamilyPayment u₀ u₁ q V P Az b)(d:FamilyPayment u₀ u₁ q (S \ V) P Az c):
  FamilyPayment u₀ u₁ q S P Az (b+c):=by
 classical
 obtain⟨E,m,H,f,u,v,t,x⟩:=a
 obtain⟨F,n,J,g,U,Vv,T,Xb⟩:=d
 refine⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left]
   exact(u k).trans sub
  ·rw[Fin.append_right]
   exact(U k).trans Finset.sdiff_subset
 ·intro z hz
  by_cases h:z∈V
  ·rcases Finset.mem_union.mp (v h) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
   obtain⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.castAdd n i,Finset.mem_univ _,by rw[Fin.append_left];exact hi⟩)
  ·rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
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
end ucb
end ProximityPrize.SubmissionBinaryLower
end UnitFourthCostLemmas52
