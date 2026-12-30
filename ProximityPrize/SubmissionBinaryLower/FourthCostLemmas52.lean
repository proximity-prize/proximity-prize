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
def seedWidth (q T J h d:ℕ):ℕ:=T+1-q*d-h*cut J d
private lemma width_tax (q T J h d v:ℕ)(a:v=d-cut J d)(b:cut J d*(q+h)<= T):
  T-cut J d*(q+h)+1-q*v=seedWidth q T J h d:=by
 have c:cut J d*(q+h)+q*v=q*d+h*cut J d:=by
  have e:cut J d+v=d:=by unfold cut at *;omega
  calc
   _=q*(cut J d+v)+h*cut J d:=by ring
   _=_:=by rw[e]
 unfold seedWidth
 omega
noncomputable def uCMq (w W s q T J t h:ℕ):
  GradedSlots w W s q T J t h ≃
   (e:ShearSlots w W s J t) × Fin (seedWidth q T J h e.1.val) where
 toFun:=by
  rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩
  change uck.grade e.val=d.val.val-cut J d.val.val at ge
  let z:ShearSlots w W s J t:=⟨d.val,⟨e,⟨by
   unfold uck.grade ucF.grade at *
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine ⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val< T-cut J d.val.val*(q+h)+1-q*uck.grade e.val at hk
  rwa[width_tax q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro ⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain ⟨ge,ws,sl⟩:=he
  have ek:uck.grade e.val=d.val-cut J d.val:=by
   unfold uck.grade ucF.grade at *
   omega
  have time:cut J d.val*(q+h)<= T:=by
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
  refine ⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val< T-cut J d.val*(q+h)+1-q*uck.grade e.val
  rw[width_tax q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro ⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
lemma uCMp (w W s q T J t h:ℕ):
  Fintype.card (GradedSlots w W s q T J t h)=
   ∑ e:ShearSlots w W s J t,seedWidth q T J h e.1.val:=by rw[Fintype.card_congr (uCMq w W s q T J t h),Fintype.card_sigma];simp only[Fintype.card_fin]
def gradedCount (w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))
lemma uf2 (w W s q T J t h:ℕ)(a:1< w):
  Fintype.card (GradedSlots w W s q T J t h)=gradedCount w W s q T J t h:=by
 rw[uCMp];let E:=(uCD5 w W s J t a).trans (uCD6 w W s J t a)
 have e (u:NestedSlots w W s J t):
   ((E.symm u:ShearSlots w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have f:=Fintype.sum_equiv E.symm
  (fun u:NestedSlots w W s J t=> seedWidth q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:ShearSlots w W s J t=> seedWidth q T J h z.1.val) (fun u=> by rw[e])
 rw[<-f]
 simp only[NestedSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold gradedCount
 have d (k r:ℕ):
   (∑ b:Fin (J/2+1),flatWidth w W s J t k r b.val*seedWidth q T J h (k+(2*b.val+r)))=
   ∑ b∈Finset.range (J/2+1),flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=> flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 have c (k:ℕ):
   (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r.val b*seedWidth q T J h (k+(2*b+r.val)))=
   ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=> ∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 simp_rw[d,c]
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
def diagonalWidth (s J d:ℕ):=diagonalTop s d+1-cut J d
private abbrev ShearBlock (s J:ℕ):=
 {a:Fin (s+1) × Fin 2 × Fin (J/2+1) //
  a.1.val+a.2.1.val<= s/\2*a.2.2.val+a.2.1.val<= J}
private abbrev GradeBlock (s J:ℕ):=Σ d:Fin (J+s+1),Fin (diagonalWidth s J d.val)
private def uDK8 (s J:ℕ)(hs:0< s):ShearBlock s J ≃ GradeBlock s J where
 toFun a:=by
  let k:=a.val.1.val;let r:=a.val.2.1.val;let i:=a.val.2.2.val;let d:=k+r+2*i;have ok:=a.property;change k+r<= s/\2*i+r<= J at ok;have hr:r<2:=a.val.2.1.isLt;have eq:(d-k)%2=r:=by dsimp[d];omega
  have kd:k<= d:=by dsimp[d];omega
  have top:=(u0H hs).mpr ⟨kd,eq.symm ▸ ok.1⟩;have lo:cut J d<= k:=by unfold cut;dsimp[d];omega
  refine ⟨⟨d,?_⟩,⟨k-cut J d,?_⟩⟩
  .dsimp[d]
   omega
  .change k-cut J d< diagonalTop s d+1-cut J d
   omega
 invFun a:=by
  let d:=a.1.val;let k:=cut J d+a.2.val;let r:=(d-k)%2;let i:=(d-k)/2;have hh:=a.2.isLt;change a.2.val< diagonalTop s d+1-cut J d at hh;have kt:k<= diagonalTop s d:=by dsimp[k];omega
  obtain ⟨kd,kr⟩:=(u0H hs).mp kt;change k+r<= s at kr;have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r<= J:=by
   have h:d-J<= k:=by change cut J d<= k;dsimp[k];omega
   omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a;apply Subtype.ext;let d:=k.val+r.val+2*i.val
  have hlo:cut J d<= k.val:=by
   have h:=p.2;change 2*i.val+r.val<= J at h;unfold cut;dsimp[d];omega
  have he:cut J d+(k.val-cut J d)=k.val:=by omega
  have rr:=r.isLt;apply Prod.ext
  .exact Fin.ext he
  .apply Prod.ext
   .apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))%2=r.val;rw[he];dsimp[d];omega
   .apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))/2=i.val;rw[he];dsimp[d];omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a;let x:=cut J d.val+k.val;have h:=k.isLt;change k.val< diagonalTop s d.val+1-cut J d.val at h;have ht:x<= diagonalTop s d.val:=by dsimp[x];omega
  have kh:=(u0H hs).mp ht;have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  .exact Fin.ext e
  .apply (Fin.heq_ext_iff (congrArg (diagonalWidth s J) e)).mpr
   change x-cut J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val;rw[e];dsimp[x];omega
private lemma uBho {M:Type} [AddCommMonoid M](s J:ℕ)(f:ℕ->ℕ->ℕ-> M):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have a (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have b (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[a,b]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
lemma uDLA {M:Type} [AddCommMonoid M](s J:ℕ)(b:0< s)(f:ℕ->ℕ-> M):
  (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
   if k+r<= s/\2*i+r<= J then f (k+r+2*i) k else 0)=
  ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (diagonalWidth s J d),f d (cut J d+k):=by
 classical
 rw[<-uBho]
 have e:=Fintype.sum_equiv (uDK8 s J b)
  (fun t:ShearBlock s J=> f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:GradeBlock s J=> f t.1.val (cut J t.1.val+t.2.val))
  (fun t=> by
   have c:=t.property.2;have h:cut J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)<= t.val.1.val:=by unfold cut;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val;change f d t.val.1.val=f d (cut J d+(t.val.1.val-cut J d));rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have old:(∑ t:ShearBlock s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
   ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
    if t.1.val+t.2.1.val<= s/\2*t.2.2.val+t.2.1.val<= J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only[Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=> t.1.val+t.2.1.val<= s/\2*t.2.2.val+t.2.1.val<= J)
   (fun t=> f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[old] at e;simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=> ∑ k:Fin (diagonalWidth s J d),f d (cut J d+k)) (J+s+1)] at e
 have a (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=> f d (cut J d+k)) (diagonalWidth s J d)
 simp_rw[a] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped BigOperators
set_option maxHeartbeats 1800000
def rectangleCharge (w tau J d k:ℕ):ℤ:=(w:ℤ)*d-k+tau*cut J d
def rectangleSeed (q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*cut J d
def rectangleDimension (w W s q T J tau h:ℕ)(a:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<= s/\2*i+r<= J then
   ((W:ℤ)+a-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
  else 0
private lemma uBcD (w tau J k r i:ℕ)(a:1< w):
  (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k:=by
 have b:1<= w:=a.le;unfold flatCharge rectangleCharge grade
 push_cast [Nat.cast_sub b]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
lemma ufl (w W s q T J tau h:ℕ)(z:1< w)(n:w*(J+s)+tau*s<= W)(o:q*(J+s)+h*s<= T+1):
  rectangleDimension w W s q T J tau h 1<=2*(gradedCount w W s q T J tau h:ℤ) /\
  2*(gradedCount w W s q T J tau h:ℤ)<=rectangleDimension w W s q T J tau h 2:=by
 classical
 unfold rectangleDimension gradedCount;simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have bound (k r i:ℕ):
   (if k+r<= s/\2*i+r<= J then
    ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0) <=
    2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) /\
   2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r))) <=
    (if k+r<= s/\2*i+r<= J then
    ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
    else 0):=by
  by_cases c:k+r<= s/\2*i+r<= J
  .let d:=k+r+2*i
   have e:k+(2*i+r)=d:=by dsimp[d];omega
   have l:d<= J+s:=by dsimp[d];omega
   have m:cut J d<= s:=by unfold cut;omega
   have t:k*(w-1)+r*w+2*i*w<= w*d:=by
    have y:=Nat.mul_le_mul_left k (Nat.sub_le w 1);dsimp[d];rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)];exact Nat.add_le_add_right (Nat.add_le_add_right y _) _
   have j:flatCharge w tau J (k,r,i,0)<= W:=by
    unfold flatCharge grade;rw[e];simp only[mul_zero,add_zero]
    exact (Nat.add_le_add t le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w l) (Nat.mul_le_mul_left tau m)).trans n)
   have sl:q*d+h*cut J d<= T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q l) (Nat.mul_le_mul_left h m)).trans o
   have s1:q*d<= T+1:=by omega
   have s2:h*cut J d<= T+1-q*d:=by omega
   have g:(seedWidth q T J h d:ℤ)=rectangleSeed q T J h d:=by
    unfold seedWidth rectangleSeed
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have f:0<= rectangleSeed q T J h d:=by rw[<-g];exact Int.ofNat_zero_le _
   have v:k+r<= s/\2*i+r<= J/\flatCharge w tau J (k,r,i,0)<= W:=
    ⟨c.1,c.2,j⟩
   simp only[ite_eq_left c,flatWidth,ite_eq_left v,e,g,<-mul_assoc];have p:=uBcD w tau J k r i z
   have aa:((W-flatCharge w tau J (k,r,i,0):ℕ):ℤ)=W-rectangleCharge w tau J d k:=by
    rw[Nat.cast_sub j,p]
   have a:((W:ℤ)+1-rectangleCharge w tau J d k)<=2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ)<=((W:ℤ)+2-rectangleCharge w tau J d k):=by
    omega
   exact ⟨mul_le_mul_of_nonneg_right a f,mul_le_mul_of_nonneg_right b f⟩
  .have x: ¬(k+r<= s/\2*i+r<= J/\flatCharge w tau J (k,r,i,0)<= W):=
    fun h0=> c ⟨h0.1,h0.2.1⟩
   simp[c,flatWidth,x]
 constructor <;>
  apply Finset.sum_le_sum<;>intro k _ <;>
  apply Finset.sum_le_sum<;>intro r _ <;>
  apply Finset.sum_le_sum<;>intro i _
 .exact (bound k r i).1
 .exact (bound k r i).2
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open udH (diagonalTop u0H)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def usn (s J d:ℕ):ℕ:=
 cut J d*diagonalWidth s J d+diagonalWidth s J d*(diagonalWidth s J d-1)/2
def uqr (w s J d:ℕ):ℕ:=
 w*d*diagonalWidth s J d-usn s J d
def ukP (w s J d:ℕ):Fin 8->ℕ:=
 let n:=diagonalWidth s J d;let e:=cut J d;let c:=uqr w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def affineMoments (w s J a:ℕ):Fin 8->ℕ:=
 ∑ d∈Finset.range a,ukP w s J d
private lemma uBOj (s J d:ℕ):
  (∑ k∈Finset.range (diagonalWidth s J d),(cut J d+k))=usn s J d:=by
 unfold usn
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (diagonalWidth s J d) (cut J d)]
private lemma uCOH (w s J d:ℕ)(c:1<= w)(b:0< s):
  usn s J d<= w*d*diagonalWidth s J d:=by
 rw[<-uBOj]
 calc
  _<=∑ _k∈Finset.range (diagonalWidth s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k hk
   have a:=Finset.mem_range.mp hk
   unfold diagonalWidth at a
   have e:cut J d+k<= diagonalTop s d:=by omega
   exact ((u0H b).mp e).1.trans (Nat.le_mul_of_pos_left _ c)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
lemma uDGn (w W s q T J tau h:ℕ)(a:ℤ)(e:1<= w)(c:0< s):
  rectangleDimension w W s q T J tau h a =
  ∑ d∈Finset.range (J+s+1),
   (((W:ℤ)+a)*diagonalWidth s J d-uqr w s J d-(tau:ℤ)*cut J d*diagonalWidth s J d)*
    rectangleSeed q T J h d:=by
 unfold rectangleDimension
 rw[uDLA s J c
  (fun d k=> ((W:ℤ)+a-rectangleCharge w tau J d k)*rectangleSeed q T J h d)]
 apply Finset.sum_congr rfl;intro d _;rw[<-Finset.sum_mul];congr 1;have b:=congrArg (fun z:ℕ=> (z:ℤ)) (uBOj s J d)
 push_cast at b
 have up:=uCOH w s J d e c
 have C:(uqr w s J d:ℤ)=
   (w:ℤ)*d*diagonalWidth s J d-usn s J d:=by
  unfold uqr
  push_cast [Nat.cast_sub up]<;>rfl
 rw[C,<-b];unfold rectangleCharge
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
lemma ufm (w W s q T J tau h:ℕ)(a:ℤ)(c:1<= w)(b:0< s):
  let M:=affineMoments w s J (J+s+1)
  rectangleDimension w W s q T J tau h a =
   ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
    ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
    tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by rw[uDGn w W s q T J tau h a c b];dsimp only[affineMoments];simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro d _;simp[ukP,rectangleSeed];ring
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
def earlyNumerator (w n:ℤ):Fin 8->ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private lemma earlyIncrement (w s J d:ℕ)(l:1<=w)(e:d<=s)(j:d<=J)(i:Fin 8):
  24*((ukP w s J d i:ℕ):ℤ) =
   earlyNumerator w ((d:ℤ)+1) i-earlyNumerator w d i:=by
 have a:cut J d=0:=Nat.sub_eq_zero_of_le j
 have width:diagonalWidth s J d=d+1:=by
  simp[diagonalWidth,diagonalTop,min_eq_right e,not_lt.mpr e,a]
 have g:usn s J d=d*(d+1)/2:=by
  simp[usn,a,width,Nat.mul_comm]
 have f:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have h:d*(d+1)/2<=w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) l])
 have b:2*(uqr w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold uqr;rw[width,g,Nat.cast_sub h]
  push_cast
  have c:=congrArg (fun k:ℕ=> (k:ℤ)) f
  push_cast at c
  linear_combination -c
 fin_cases i<;>simp[ukP,earlyNumerator,width,a] <;>
  first | (ring<;>done) | (linear_combination 12*b<;>done) | linear_combination 12*(d:ℤ)*b
lemma uB7w (w s J n:ℕ)(d:1<=w)(f:n<=s+1)(e:n<=J+1)(i:Fin 8):
  24*((affineMoments w s J n i:ℕ):ℤ)=earlyNumerator w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[affineMoments,earlyNumerator]
 | succ n ih=>
  have c:=earlyIncrement w s J n d (by omega) (by omega) i
  have b:=ih (by omega) (by omega)
  have a:affineMoments w s J (n+1)=affineMoments w s J n+ukP w s J n:=by
   simp[affineMoments,Finset.sum_range_succ]
  rw[a,Pi.add_apply,Nat.cast_add,Nat.cast_succ];linarith only[c,b]
lemma uel (w s J n:ℕ)(e:1<=w)(c:n<=s+1)(b:n<=J+1)(v:Fin 8->ℕ)(d: ∀ i,earlyNumerator w n i=24*(v i:ℤ)):
  affineMoments w s J n=v:=by funext i;have a:=uB7w w s J n e c b i;rw[d i] at a;exact_mod_cast (by linarith only[a]:(affineMoments w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
def doubleRow (w d e n:ℤ):Fin 8->ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
lemma doubleMoment (w s J d:ℕ)(j:1<=w)(i:Fin 8):
  2*((ukP w s J d i:ℕ):ℤ) =
   doubleRow w d (cut J d) (diagonalWidth s J d) i:=by
 let n:=diagonalWidth s J d
 let e:=cut J d
 have top:diagonalTop s d<=d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have m:e<=d:=Nat.sub_le _ _
 have o:n+e<=d+1:=by unfold n diagonalWidth e;omega
 have g:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=> decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have b:usn s J d<=w*d*n:=by
  change e*n+n*(n-1)/2<=w*d*n
  by_cases zero:n=0
  .simp[zero]
  have f:e+(n-1)<= d:=by omega
  have upper:=Nat.mul_le_mul_right n f
  have c:=Nat.mul_le_mul_right (d*n) j
  calc
   e*n+n*(n-1)/2<=e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _<=d*n:=by simpa only[Nat.add_mul,Nat.mul_comm n (n-1)] using upper
   _<=w*d*n:=by simpa only[Nat.one_mul,Nat.mul_assoc] using c
 have a:2*(uqr w s J d:ℤ) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-usn s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub b]
  simp only[usn,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ))) =
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases l:n=0
  .simp[l]
  have h:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=> (k:ℤ)) g
   simpa only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1<= n),Nat.cast_one] using H
  linear_combination -h
 dsimp only[e,n] at a
 fin_cases i<;>simp[ukP,doubleRow] <;>
  first | (ring<;>done) | (linear_combination a<;>done) |
   (linear_combination (d:ℤ)*a<;>done) | linear_combination (cut J d:ℤ)*a
def cubicTotal (f:ℤ->ℤ)(k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0) +
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def rowLine (w d e n ds a b x:ℤ):Fin 8->ℤ:=
 doubleRow w (d+ds*x) (e+a*x) (n+b*x)
private lemma uBFK (w d e n ds a b k:ℤ)(i:Fin 8):
  cubicTotal (fun x=> rowLine w d e n ds a b x i) (k+1) =
  cubicTotal (fun x=> rowLine w d e n ds a b x i) k+24*rowLine w d e n ds a b k i:=by
 fin_cases i<;>simp[cubicTotal,rowLine,doubleRow]<;>ring
lemma uAqJ (w s J d j:ℕ)(b e n a c:ℤ)(i:Fin 8)(k:1<=w)(f:(d:ℤ)=b+2*j)(g:(cut J d:ℤ)=e+a*j)(h:(diagonalWidth s J d:ℤ)=n+c*j):
  2*((ukP w s J d i:ℕ):ℤ)=rowLine w b e n 2 a c j i:=by rw[doubleMoment w s J d k i];unfold rowLine;rw[<-f,<-g,<-h]
lemma momentsNext (w s J a:ℕ):
  affineMoments w s J (a+1)=affineMoments w s J a+ukP w s J a:=by
 simp[affineMoments,Finset.sum_range_succ]
lemma pairInterval (w s J a k:ℕ)(d n0 e n1 b c:ℤ)(i:Fin 8)(h0: ∀ j< k,2*((ukP w s J (a+2*j) i:ℕ):ℤ) =
   rowLine w a d n0 2 b c j i)(h1: ∀ j< k,2*((ukP w s J (a+2*j+1) i:ℕ):ℤ) =
   rowLine w ((a:ℤ)+1) e n1 2 b c j i):
  48*((affineMoments w s J (a+2*k) i:ℕ):ℤ) =
  48*((affineMoments w s J a i:ℕ):ℤ) +
   cubicTotal (fun j=> rowLine w a d n0 2 b c j i) k +
   cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e n1 2 b c j i) k:=by
 induction k with
 | zero=> simp[cubicTotal]
 | succ k ih=>
  have base:=ih (fun j h=> h0 j (by omega)) (fun j h=> h1 j (by omega))
  have l:=h0 k (by omega)
  have m:=h1 k (by omega)
  have f:=uBFK w a d n0 2 b c k i;have g:=uBFK w ((a:ℤ)+1) e n1 2 b c k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,momentsNext,Pi.add_apply,Nat.cast_add,
   momentsNext w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[base,l,m,f,g]
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
lemma udB (w s J a k:ℕ)(d n0 e n1 b c:ℤ)(g:1<=w)(l f:Fin 8->ℕ)(m:affineMoments w s J a=l)(h0: ∀ j< k,(ucF.cut J (a+2*j):ℤ)=d+b*j /\
   (diagonalWidth s J (a+2*j):ℤ)=n0+c*j)(h1: ∀ j< k,(ucF.cut J (a+2*j+1):ℤ)=e+b*j /\
   (diagonalWidth s J (a+2*j+1):ℤ)=n1+c*j)(n: ∀ i,48*(l i:ℤ)+cubicTotal (fun j=> rowLine w a d n0 2 b c j i) k +
   cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e n1 2 b c j i) k=48*(f i:ℤ)):
  affineMoments w s J (a+2*k)=f:=by
 funext i
 have h:=pairInterval w s J a k d n0 e n1 b c i
  (fun j hj=> uAqJ _ _ _ _ j _ _ _ _ _ i g (by omega) (h0 j hj).1 (h0 j hj).2)
  (fun j hj=> uAqJ _ _ _ _ j _ _ _ _ _ i g (by omega) (h1 j hj).1 (h1 j hj).2)
 rw[m,n i] at h;exact_mod_cast (by linarith only[h]:(affineMoments w s J (a+2*k) i:ℤ)=(f i:ℤ))
def all8 (p:Fin 8->Bool):Bool:=p 0&&p 1&&p 2&&p 3&&p 4&&p 5&&p 6&&p 7
private lemma all8_true {p:Fin 8->Bool}(h:all8 p=true)(i:Fin 8):p i=true:=by
 unfold all8 at h;simp only[Bool.and_eq_true] at h
 fin_cases i<;>simp_all
def chkUel (w s J n:ℕ)(v:Fin 8->ℕ):Bool:=
 Nat.ble 1 w&&Nat.ble n (s+1)&&Nat.ble n (J+1)&&all8 fun i=> earlyNumerator w n i==24*(v i:ℤ)
lemma uel' {w s J n:ℕ} {v:Fin 8->ℕ}(h:chkUel w s J n v=true):affineMoments w s J n=v:=by unfold chkUel at h;simp only[Bool.and_eq_true,Nat.ble_eq] at h;exact uel w s J n h.1.1.1 h.1.1.2 h.1.2 v (fun i=> beq_iff_eq.mp (all8_true h.2 i))
def chkStep (w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 (n==a+1)&&all8 fun i=> b i+ukP w s J a i==c i
lemma udB_s {w s J a n:ℕ} {b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkStep w s J a n b c=true):affineMoments w s J n=c:=by unfold chkStep at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;funext i;rw[h.1,momentsNext,d,Pi.add_apply];exact beq_iff_eq.mp (all8_true h.2 i)
def chkMid (w s J a n:ℕ)(b c:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let n0:ℤ:=(s:ℤ)+1-(p:ℤ);let n1:ℤ:=(s:ℤ)+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble s a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+1)&&
 all8 fun i=> 48*(b i:ℤ)+cubicTotal (fun j=> rowLine w a 0 n0 2 0 0 j i) k+
  cubicTotal (fun j=> rowLine w ((a:ℤ)+1) 0 n1 2 0 0 j i) k==48*(c i:ℤ)
lemma udB_m {w s J a n:ℕ} {b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkMid w s J a n b c=true):affineMoments w s J n=c:=by
 unfold chkMid at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain ⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,han⟩,heven⟩,hnJ⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply udB w s J a ((n-a)/2) 0 ((s:ℤ)+1-(((a-s)%2:ℕ):ℤ)) 0 ((s:ℤ)+(((a-s)%2:ℕ):ℤ)) 0 0 hw b c d
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (all8_true hv i)
def chkTop (w s J a n:ℕ)(d e:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let b:ℤ:=(a:ℤ)-J;let c:ℤ:=b+1
 let n0:ℤ:=(J:ℤ)+s+1-a-(p:ℤ);let n1:ℤ:=(J:ℤ)+s-1-a+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble (s+1) a&&Nat.ble J a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+s+1)&&
 all8 fun i=> 48*(d i:ℤ)+cubicTotal (fun j=> rowLine w a b n0 2 2 (-2) j i) k+
  cubicTotal (fun j=> rowLine w ((a:ℤ)+1) c n1 2 2 (-2) j i) k==48*(e i:ℤ)
lemma udB_t {w s J a n:ℕ} {b c:Fin 8->ℕ}(d:affineMoments w s J a=b)(h:chkTop w s J a n b c=true):affineMoments w s J n=c:=by
 unfold chkTop at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h;obtain ⟨⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,hJa⟩,han⟩,heven⟩,hnJs⟩,hv⟩:=h;have e:a+2*((n-a)/2)=n:=by omega
 rw[<-e];apply udB w s J a ((n-a)/2) ((a:ℤ)-J) ((J:ℤ)+s+1-a-(((a-s)%2:ℕ):ℤ)) ((a:ℤ)-J+1) ((J:ℤ)+s-1-a+(((a-s)%2:ℕ):ℤ)) 2 (-2) hw b c d
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[diagonalWidth,udH.diagonalTop,ucF.cut]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (all8_true hv i)
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.ubt
section
open ubi ubw uf8 ucz unw urJ ueS uf4
def chkUbs (m s A B:ℕ):Bool:=fmR m s==A&&fmL m s==B
lemma ubs' {m s A B:ℕ}(h:chkUbs m s A B=true):
  rankKerD m s=A/\localMoment m s=B:=by unfold chkUbs at h;simp only[Bool.and_eq_true,beq_iff_eq] at h;exact ubs m s A B h.1 h.2
end
end ProximityPrize.SubmissionBinaryLower.ubt
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
lemma urR {w W WF s q T H J:ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(d:Finset I)(depth:ℕ)(k m b:I->ℕ)(g:R->ℕ)(be er:E->ℕ)(aq: ∀ i∈d,∃ r,c r=i/\g r=depth)(av: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\g r=b i)\/(∃ r:E,ex r=i/\be r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(aa:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(aj:Irreducible F)(t:F.natDegree=1)(ai:contactDeriv F=0)(am:wdeg w F<= WF)(aw:w-1<= WF)(an:(F.coeff 1).natDegree=4)(ak: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ad: ∀ r,k (c r)=2)(af: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w W s q T)(v:Aux K m k s 1 q T H)(n:resultant F (source q T u) 1 s≠0)(o:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ac: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) f*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(ab: ∀ r,∀ l< g r,∀ j,2*m (c r)+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(L:E-> Fibre K)(ao: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(er r)*L r)(al: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) f)
   ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*d.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈d then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ah:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ah u;have au:F.coeff 1≠0:=by rw[<-t,coeff_natDegree];exact leadingCoeff_ne_zero.mpr aj.ne_zero
 have ae (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[aa]
  have p:=u2Y ah hs (x i) (y i) f (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (aa ▸ au) (ak i) (ac i)
  simpa only[G,source,resultantOrder] using p
 have ap (r:R):OrdGE Q (x (c r)) (y (c r)) (2*m (c r)+3*s):=by
  simpa only[resultantOrder,ad r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ae (c r)
 have loc (i:I) (hi:i∈d):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=aq i hi;rw[<-hr,<-hb]
  apply ut1.u5O F G (x (c r)) (y (c r)) (m (c r)) (g r) s J
   t.le Gs ai Gi _ o (ap r) (ab r)
  rintro ⟨a,h⟩;exact af r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=uBXM hw hs x y c ex k m b g be er
  av f F aa height aj t ai an ak ad af u v n o ac ab L ao al
 obtain ⟨Q',qn,eq⟩:=factored x d depth Q n loc;have ln:=loc_ne x d depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at o;rw[eq,natDegree_mul ln qn] at o;omega
 have weight:ubm Q' w+2*depth*d.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=by
   simpa only[one_mul] using
    uu4 F G w WF W 1 s am Gw (by simpa using aw)
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h;exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' n eq _ zcap,weight,?_,?_⟩
 .intro i
  have hr:=uAWp x d depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s<= lineOrd Q (x i) (y i):=
   (ordGE_iff n _ _ _).mp (ae i)
  omega
 .intro z hz P fits pd onF agree load
  have ar:W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_);intro i _
   by_cases h:i∈fits
   .simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   .simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have ag:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF ar;rw[eq,uiw.u89] at ag;exact (mul_eq_zero.mp ag).resolve_left (curve_ne x d depth z P)
end
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private lemma uCIY (n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0;change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b;rw[<-map_pow,coeff_C_zero] at b;exact b.mono (by simp) (by simpa using h) (by simp)
lemma upP {w W WF s q T H J JB:ℕ}(p:1< w)(hs:1<= s)(hH:H<= T)(aq:W/(w-1)<= JB\/J+s<= JB)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(n:Finset I)(depth:ℕ)(k m b:I->ℕ)(h:R->ℕ)(g l:E->ℕ)(ai: ∀ i∈n,∃ r,c r=i/\h r=depth)(an: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\h r=b i)\/(∃ r:E,ex r=i/\g r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ab:Irreducible F)(o:F.natDegree=1)(aa:contactDeriv F=0)(ae:wdeg w F<= WF)(ar:w-1<= WF)(af:(F.coeff 1).natDegree=4)(ac: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(ak: ∀ j,(F.coeff j).natDegree<=5)(aj:Irreducible (liftCRat F))(ad: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(hy: ∀ i,(y i).natDegree<= q)(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(am: ∀ r,k (c r)=2)(ao: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(L:E-> Fibre K)(db:E->ℕ)(hd: ∀ i,db i<= JB)(al: ∀ i,L i≠0)(ap: ∀ i,l i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)(ah: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(l r)*L r)(ag:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.Tests (m (c r)) s (h r) J (T+s*H)))+
    Fintype.card (ExceptionalRows E s JB T H g)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns E s JB T H g db)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*n.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈n then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPQ p hs hH aq x y hy k m c ex h g
  f F t height ab o aa aj d dn dp cap ak ac ad (fun i=> (X:Fibre K)^l i) L db hd al
  (fun i=> uCIY (l i) (ap i)) hL ag
 have gs:=(unI ((by decide:0<1).trans p) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J o gs cap.le capG
 exact urR p hs x y c ex n depth k m b h g l ai an
  f F t height ab o aa ae ar af ac am ao u v proper bound primary rtests L ah etests
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw uck ucz
open ucK ueS ubo ukq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
lemma udb (m s q T:ℕ)(a:q*(s+2*m)<= T+1):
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
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (unw.uAUm m s e)).trans a)
  _=_:=by simp[nsmul_eq_mul,u3v,uAqH,Nat.cast_id]
def feeRows (m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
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
  b : ℕ
  s : ℕ
  r : ℕ
  t : ℕ
  e : ℕ
  J : ℕ
  pDeg : ℕ
  pWt : ℕ
  pGap : ℕ
  aux1 : ℕ
  pSeed1 : ℕ
  pBud1 : ℕ
  isTight : Bool
  ttB : ℕ
  excStep : ℕ
  q1 : CapWitness
  q2 : CapWitness
  mS0 : ℕ
  mS1 : ℕ
  mS2 : ℕ
  mS3 : ℕ
  mS4 : ℕ
  mS5 : ℕ
  mS6 : ℕ
  mS7 : ℕ
  mC0 : ℕ
  mC1 : ℕ
  mC2 : ℕ
  mC3 : ℕ
  mC4 : ℕ
  mC5 : ℕ
  mC6 : ℕ
  mC7 : ℕ
  rkB0s : ℕ
  lmB0s : ℕ
  rkB0c : ℕ
  lmB0c : ℕ
  rkB1c : ℕ
  lmB1c : ℕ
  rkE0s : ℕ
  lmE0s : ℕ
  rkE2c : ℕ
  lmE2c : ℕ
  rkR0s : ℕ
  lmR0s : ℕ
  rkR2c : ℕ
  lmR2c : ℕ
  rkT0s : ℕ
  lmT0s : ℕ
  rkT3c : ℕ
  lmT3c : ℕ
def Cfg.pw (c:Cfg)(q:ℕ) : CapWitness:=if q = 1 then c.q1 else c.q2
def Cfg.regFee (c:Cfg) : ℕ:=feeRows (c.b + c.r) c.s c.r c.J
def Cfg.ufrV (c:Cfg) : ℤ :=
  (2 * ((c.s:ℤ) + 1) * c.e + (c.excStep:ℤ) * c.e * ((c.e:ℤ) - 1)) / 2
def Cfg.uf7V (c:Cfg) : ℤ :=
  let s:ℤ:=c.s;let JB:ℤ:=c.J + c.s;let e:ℤ:=c.e;let a:ℤ:=c.excStep
  (6 * (s + 1) * (JB + 1) * e +
   3 * (a * (JB + 1) + 7 * (s + 1)) * (e * (e - 1)) +
   7 * a * (e * (e - 1) * (2 * e - 1))) / 6
noncomputable def excTwo {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i:I=>f.k i = 2 /\ exceptional f i
noncomputable def Cfg.weight (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q) : ℕ :=
  2 * (c.b * A + c.r * (regular f).card + c.t * (three f).card + c.e * (excTwo f).card) - 1
noncomputable def Cfg.primaryDepth (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I) : ℕ :=
  c.b + (if i ∈ regular f then c.r else 0) + (if i ∈ three f then c.t else 0) + (if i ∈ excTwo f then c.e else 0)
noncomputable def Cfg.missDepth (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I) : ℕ :=
  (if i ∈ regular f then c.r else 0) + (if i ∈ excTwo f then c.e else 0)
def Cfg.affineWeight (c:Cfg)(n₀ n₁ n₃ E:ℤ) : ℤ :=
  ((2 * (c.b * 1476660 + c.r * 2097152) - 1:ℕ) : ℤ) -
   2 * (c.r:ℤ) * (n₀ + n₁) + (2 * (c.t:ℤ) - 2 * c.r) * n₃ + (2 * (c.e:ℤ) - 2 * c.r) * E
def Cfg.localCost (c:Cfg)(q T H m k:ℕ) : ℤ :=
  (rankKerD m c.s:ℤ) * (T + 1) - q * (localMoment m c.s) -
   ((rankKerD (m - k) (c.s - 1) : ℤ) * ((T:ℤ) - H + 1) - q * (localMoment (m - k) (c.s - 1)))
def Cfg.pcVal (d b c a:ℕ)(q T H:ℤ) : ℤ :=
  (d:ℤ) * (T + 1) - q * b - ((c:ℤ) * (T - H + 1) - q * a)
def Cfg.sourcePart (c:Cfg)(q h:ℕ)(W tau:ℤ) : ℤ :=
  let T:ℤ:=c.aux1 * q
  (W + 1) * ((T + 1) * c.mS0 - q * c.mS1 - h * c.mS2) -
   (T + 1) * c.mS3 + q * c.mS4 + h * c.mS5 -
   tau * ((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7)
def Cfg.cofactorPart (c:Cfg)(q H h:ℕ)(W WF tau:ℤ) : ℤ :=
  let T:ℤ:=c.aux1 * q
  (W - WF + 2) * ((T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2) -
   (T - H + 1) * c.mC3 + q * c.mC4 + h * c.mC5 -
   tau * ((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7)
def Cfg.groupedDebtVal (c:Cfg)(q H:ℕ)(n₀ n₁ n₃ a b:ℤ) : ℤ :=
  let T:ℤ:=c.aux1 * q;let d:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H;let e:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H;let g:=Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H;let h:=Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H;let f:=Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H
  n₀ * d + n₁ * e + b * g + a * h + n₃ * f +
   a * ((c.regFee:ℤ) * (T + c.s * H + 1) - (if c.isTight then (c.ttB:ℤ) * q else 0)) +
   b * (2 * c.ufrV * (T + 1) + c.uf7V * H)
def Cfg.rawMargin (c:Cfg)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ) : ℤ :=
  let W:=c.affineWeight n₀ n₁ n₃ E
  c.sourcePart q h W tau - c.cofactorPart q H h W (t + 5242874) tau -
   2 * c.groupedDebtVal q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E
def Cfg.udx (c:Cfg)(q:ℕ)(t n₀ n₁ n₃ E tau:ℤ) : Prop :=
  1048575 * ((c.J:ℤ) + c.s) + c.s * tau <= c.affineWeight n₀ n₁ n₃ E /\
  1048575 * ((c.J:ℤ) + c.s - 5) + ((c.s:ℤ) - 1) * tau <= c.affineWeight n₀ n₁ n₃ E - (t + 5242874) /\
  0 < c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau /\
  0 < c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau /\
  0 < c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau
def Cfg.rmCoeffs (c:Cfg)(q H h:ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let T:ℤ:=c.aux1 * q;let g:ℤ:=(T + 1) * c.mS0 - q * c.mS1 - h * c.mS2;let sB:ℤ:=-((T + 1) * c.mS3) + q * c.mS4 + h * c.mS5;let m:ℤ:=-((T + 1) * c.mS2 - q * c.mS6 - h * c.mS7);let f:ℤ:=(T - H + 1) * c.mC0 - q * c.mC1 - h * c.mC2;let cB:ℤ:=-((T - H + 1) * c.mC3) + q * c.mC4 + h * c.mC5;let j:ℤ:=-((T - H + 1) * c.mC2 - q * c.mC6 - h * c.mC7);let w0:ℤ:=((2 * (c.b * 1476660 + c.r * 2097152) - 1:ℕ) : ℤ);let i:ℤ:=-(2 * (c.r:ℤ));let w3:ℤ:=2 * (c.t:ℤ) - 2 * c.r;let wE:ℤ:=2 * (c.e:ℤ) - 2 * c.r;let d:ℤ:=g - f;let v:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q T H;let w:=Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q T H;let y:=Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q T H;let z:=Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q T H;let x:=Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q T H;let a:ℤ:=z + ((c.regFee:ℤ) * (T + c.s * H + 1) - (if c.isTight then (c.ttB:ℤ) * q else 0));let k:ℤ:=y + (2 * c.ufrV * (T + 1) + c.uf7V * H);let kC:=g + sB - f * (2 - 5242874) - cB + d * w0 - 2 * (2097152 * a);let kT:=f;let n:=d * i - 2 * (v - a);let o:=d * i - 2 * (w - a);let p:=d * w3 - 2 * (x - a);let kE:=d * wE - 2 * (k - a);let l:=m - j
  (kC,kT,n,o,p,kE,l)
lemma rawMargin_eq_coeffs (c:Cfg)(q H h:ℕ)(t n₀ n₁ n₃ E tau:ℤ) :
    let v:=c.rmCoeffs q H h
    c.rawMargin q H h t n₀ n₁ n₃ E tau =
      v.1 + v.2.1 * t + v.2.2.1 * n₀ + v.2.2.2.1 * n₁ + v.2.2.2.2.1 * n₃ +
      v.2.2.2.2.2.1 * E + v.2.2.2.2.2.2 * tau:=by dsimp only[Cfg.rawMargin,Cfg.sourcePart,Cfg.cofactorPart,Cfg.groupedDebtVal,Cfg.affineWeight,Cfg.rmCoeffs];ring
def Cfg.checkRM (c:Cfg)(q H h:ℕ)(f i b d e g a:ℤ) : Bool :=
  let v:=c.rmCoeffs q H h
  v.1 == f && v.2.1 == i && v.2.2.1 == b && v.2.2.2.1 == d &&
  v.2.2.2.2.1 == e && v.2.2.2.2.2.1 == g && v.2.2.2.2.2.2 == a
lemma rawMargin_of_check {c:Cfg} {q H h:ℕ} {i k e f g j d:ℤ}(a:c.checkRM q H h i k e f g j d = true)(t n₀ n₁ n₃ E tau:ℤ) :
    c.rawMargin q H h t n₀ n₁ n₃ E tau =
      i + k * t + e * n₀ + f * n₁ + g * n₃ + j * E + d * tau:=by unfold Cfg.checkRM at a;simp only[Bool.and_eq_true,beq_iff_eq] at a;obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩:=a;have b:=rawMargin_eq_coeffs c q H h t n₀ n₁ n₃ E tau;dsimp only at b;rw[h1,h2,h3,h4,h5,h6,h7] at b;exact b
def Cfg.awCoeffs (c:Cfg) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let a:ℤ:=((2 * (c.b * 1476660 + c.r * 2097152) - 1:ℕ) : ℤ)
  (1048575 * ((c.J:ℤ) + c.s),c.s,1048575 * ((c.J:ℤ) + c.s - 5),(c.s:ℤ) - 1,
   a,-(2 * (c.r:ℤ)),2 * (c.t:ℤ) - 2 * c.r,2 * (c.e:ℤ) - 2 * c.r)
def Cfg.checkAW (c:Cfg)(a d b e f i g h:ℤ) : Bool :=
  let v:=c.awCoeffs
  v.1 == a && v.2.1 == d && v.2.2.1 == b && v.2.2.2.1 == e &&
  v.2.2.2.2.1 == f && v.2.2.2.2.2.1 == i && v.2.2.2.2.2.2.1 == g && v.2.2.2.2.2.2.2 == h
lemma aw1_of_check {c:Cfg} {b d k l e i f g:ℤ}(a:c.checkAW b d k l e i f g = true)(n₀ n₁ n₃ E tau:ℤ)(h:b + d * tau <= e + i * (n₀ + n₁) + f * n₃ + g * E) :
    1048575 * ((c.J:ℤ) + c.s) + c.s * tau <= c.affineWeight n₀ n₁ n₃ E:=by
  unfold Cfg.checkAW at a;simp only[Bool.and_eq_true,beq_iff_eq] at a;obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩:=a
  have j : 1048575 * ((c.J:ℤ) + c.s) + c.s * tau - c.affineWeight n₀ n₁ n₃ E =
      c.awCoeffs.1 + c.awCoeffs.2.1 * tau -
      (c.awCoeffs.2.2.2.2.1 + c.awCoeffs.2.2.2.2.2.1 * (n₀ + n₁) +
       c.awCoeffs.2.2.2.2.2.2.1 * n₃ + c.awCoeffs.2.2.2.2.2.2.2 * E):=by
    dsimp only[Cfg.awCoeffs,Cfg.affineWeight];ring
  rw[h1,h2,h5,h6,h7,h8] at j;linarith
lemma aw2_of_check {c:Cfg} {k l b d e i f g:ℤ}(a:c.checkAW k l b d e i f g = true)(t n₀ n₁ n₃ E tau:ℤ)(h:b + d * tau <= e + i * (n₀ + n₁) + f * n₃ + g * E - (t + 5242874)) :
    1048575 * ((c.J:ℤ) + c.s - 5) + ((c.s:ℤ) - 1) * tau <= c.affineWeight n₀ n₁ n₃ E - (t + 5242874):=by
  unfold Cfg.checkAW at a;simp only[Bool.and_eq_true,beq_iff_eq] at a;obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩:=a
  have j : 1048575 * ((c.J:ℤ) + c.s - 5) + ((c.s:ℤ) - 1) * tau - (c.affineWeight n₀ n₁ n₃ E - (t + 5242874)) =
      c.awCoeffs.2.2.1 + c.awCoeffs.2.2.2.1 * tau -
      (c.awCoeffs.2.2.2.2.1 + c.awCoeffs.2.2.2.2.2.1 * (n₀ + n₁) +
       c.awCoeffs.2.2.2.2.2.2.1 * n₃ + c.awCoeffs.2.2.2.2.2.2.2 * E - (t + 5242874)):=by
    dsimp only[Cfg.awCoeffs,Cfg.affineWeight];ring
  rw[h3,h4,h5,h6,h7,h8] at j;linarith
def Cfg.checksOk (c:Cfg) : Bool :=
  decide (
    1 <= c.b /\ 2 <= c.s /\ 5 <= c.J /\ 5 <= c.J + c.s /\
    2 <= c.b + c.e /\ 2 <= c.b + c.r /\ 3 <= c.b + c.t /\
    42 <= c.aux1 /\
    5671510 <= 2 * (c.b * 1476660) - 1 /\
    c.J + 43 * c.s <= c.aux1 /\
    c.s + 2 * (c.b + c.r + c.t + c.e) + 42 <= c.aux1 /\
    c.aux1 + c.s * 42 <= c.pSeed1 /\
    2 * (c.b + c.r) <= c.J + c.s /\ c.r <= c.b + c.r /\
    (c.isTight = false \/ c.J + 4 * c.s <= c.aux1) /\
    c.J + 4 * c.s <= c.pDeg /\
    2 * (c.b * 1476660 + max (289412 * c.e) (96470 * c.t + 2 * c.e)) - 1 + c.s * 4622936 <= c.pWt /\
    2 * c.e * 289412 + c.s * 83300 <= c.pGap + 1
  )
structure Cert (c : Cfg) where
  hufc : affineMoments 1048575 c.s c.J (c.J + c.s + 1) = ![c.mS0, c.mS1, c.mS2, c.mS3, c.mS4, c.mS5, c.mS6, c.mS7]
  hufa : affineMoments 1048575 (c.s - 1) (c.J - 4) ((c.J - 4) + (c.s - 1) + 1) = ![c.mC0, c.mC1, c.mC2, c.mC3, c.mC4, c.mC5, c.mC6, c.mC7]
  hallow1 : uhe.allowance c.b c.pDeg c.pWt c.pGap 1 (c.pSeed1 * 1) (c.pBud1 * 1) c.q1 = true
  hallow2 : uhe.allowance c.b c.pDeg c.pWt c.pGap 2 (c.pSeed1 * 2) (c.pBud1 * 2) c.q2 = true
  husd : c.isTight = false \/ ubo.usd (c.b + c.r) c.s c.r c.J = 6 * c.ttB
  hok : c.checksOk = true
  hrkB0s : rankKerD c.b c.s = c.rkB0s /\ localMoment c.b c.s = c.lmB0s
  hrkB0c : rankKerD c.b (c.s - 1) = c.rkB0c /\ localMoment c.b (c.s - 1) = c.lmB0c
  hrkB1c : rankKerD (c.b - 1) (c.s - 1) = c.rkB1c /\ localMoment (c.b - 1) (c.s - 1) = c.lmB1c
  hrkE0s : rankKerD (c.b + c.e) c.s = c.rkE0s /\ localMoment (c.b + c.e) c.s = c.lmE0s
  hrkE2c : rankKerD (c.b + c.e - 2) (c.s - 1) = c.rkE2c /\ localMoment (c.b + c.e - 2) (c.s - 1) = c.lmE2c
  hrkR0s : rankKerD (c.b + c.r) c.s = c.rkR0s /\ localMoment (c.b + c.r) c.s = c.lmR0s
  hrkR2c : rankKerD (c.b + c.r - 2) (c.s - 1) = c.rkR2c /\ localMoment (c.b + c.r - 2) (c.s - 1) = c.lmR2c
  hrkT0s : rankKerD (c.b + c.t) c.s = c.rkT0s /\ localMoment (c.b + c.t) c.s = c.lmT0s
  hrkT3c : rankKerD (c.b + c.t - 3) (c.s - 1) = c.rkT3c /\ localMoment (c.b + c.t - 3) (c.s - 1) = c.lmT3c
private lemma hAeq:A = 1476660:=rfl
private lemma hApos : 0 < 1476660:=by decide +kernel
private lemma hwYsub : (wY - 1:ℕ) = 1048574:=by decide +kernel
private lemma hwY1 : 1 < wY:=by decide +kernel
lemma ue9 {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q) :
    (excTwo f).card = (uc1.exceptions f).card:=rfl
lemma ud4 {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q) :
    (excTwo f).card = exceptionalCount f:=by
  classical
  let B:=Finset.univ.filter (fun i:I=>f.k i = 2)
  have a:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f);have s:B.filter (fun i=>¬exceptional f i) = regular f:=by unfold B regular;rw[Finset.filter_filter]
  have e:B.filter (exceptional f) = excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
  rw[s,e] at a;have b:exceptionalCount f = B.card - (regular f).card:=rfl;omega
lemma sum_ufr (c:Cfg) :
    (∑ i ∈ Finset.range c.e,((c.s:ℤ) + c.excStep * i + 1)) = c.ufrV:=by
  have h : 2 * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + c.excStep * i + 1)) =
      2 * ((c.s:ℤ) + 1) * c.e + (c.excStep:ℤ) * c.e * ((c.e:ℤ) - 1):=by
    induction c.e with
    | zero=>simp
    | succ n ih=>rw[Finset.sum_range_succ,mul_add,ih];push_cast;ring
  unfold Cfg.ufrV;exact (Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0) (by rw[mul_comm,h];ring)).symm
lemma sum_uf7 (c:Cfg) :
    (∑ i ∈ Finset.range c.e,((c.s:ℤ) + c.excStep * i + 1) * (2 * (i:ℤ) + ((c.J:ℤ) + c.s) + 5 * i + 1)) = c.uf7V:=by
  have h : 6 * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + c.excStep * i + 1) * (2 * (i:ℤ) + ((c.J:ℤ) + c.s) + 5 * i + 1)) =
      6 * ((c.s:ℤ) + 1) * (((c.J:ℤ) + c.s) + 1) * c.e +
      3 * ((c.excStep:ℤ) * (((c.J:ℤ) + c.s) + 1) + 7 * ((c.s:ℤ) + 1)) * (c.e * ((c.e:ℤ) - 1)) +
      7 * (c.excStep:ℤ) * (c.e * ((c.e:ℤ) - 1) * (2 * c.e - 1)):=by
    induction c.e with
    | zero=>simp
    | succ n ih=>rw[Finset.sum_range_succ,mul_add,ih];push_cast;ring
  unfold Cfg.uf7V;dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide : (6:ℤ) ≠ 0) (by rw[mul_comm,h];ring)).symm
lemma tail_debt_upP (c:Cfg)(g:c.excStep = 3)(j : 2 <= c.J + c.s)(n T H:ℕ)(m:H <= T) :
    (Fintype.card (ExceptionalRows (Fin n) c.s (c.J + c.s) T H (fun _=>c.e)) : ℤ) -
     Fintype.card (ExceptionalColumns (Fin n) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)) <=
     n * (2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H):=by
  have f :
      (∑ i:Fin c.e,(((testBox c.s (c.J + c.s) T H i.val).card:ℤ) - (auxBox c.s (c.J + c.s) T H 2 i.val).card)) <=
      2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H:=by
    have h : (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 3 * i + 1) * (2 * ((T:ℤ) + i * H + 1) + ((c.J:ℤ) + c.s + 5 * (i:ℤ) + 1) * H)) =
        2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H:=by
      have d : (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 3 * i + 1) * (2 * ((T:ℤ) + i * H + 1) + ((c.J:ℤ) + c.s + 5 * (i:ℤ) + 1) * H)) =
          (2 * ((T:ℤ) + 1)) * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 3 * i + 1)) +
          (H:ℤ) * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 3 * i + 1) * (2 * (i:ℤ) + ((c.J:ℤ) + c.s) + 5 * i + 1)):=by
        rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
      have a:=sum_ufr c;have b:=sum_uf7 c;rw[g] at a b
      push_cast at a b;rw[d,a,b];ring
    rw[<- h,<- Fin.sum_univ_eq_sum_range];apply Finset.sum_le_sum;intro i _
    unfold testBox auxBox;rw[card_box,card_box]
    have h1:H <= T + i.val * H:=m.trans (Nat.le_add_right ..);have h2 : 2 <= c.J + c.s + 5 * i.val:=j.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
    have o : 0 <= ((c.s:ℤ) + 3 * (i:ℕ) + 1) * (2 * (H:ℤ)):=by positivity
    nlinarith only[o]
  have l : (Fintype.card (ExceptionalRows (Fin n) c.s (c.J + c.s) T H (fun _=>c.e)) : ℤ) =
      (n:ℤ) * (∑ i:Fin c.e,((testBox c.s (c.J + c.s) T H i.val).card:ℤ)):=by
    simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  have k : (Fintype.card (ExceptionalColumns (Fin n) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)) : ℤ) =
      (n:ℤ) * (∑ i:Fin c.e,((auxBox c.s (c.J + c.s) T H 2 i.val).card:ℤ)):=by
    simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  rw[l,k,<- mul_sub,<- Finset.sum_sub_distrib];exact mul_le_mul_of_nonneg_left f (Nat.cast_nonneg n)
private lemma charge_gap (a:ℕ)(k:I -> ℕ)(Az:Finset I) :
    (a:ℤ) - (wY - 1:ℕ) - ∑ i ∈ Az,ucU.charge (k i) = G_val a k Az:=by
  classical
  have b : (∑ i ∈ Az,ucU.charge (k i)) =
      (((Az.filter fun i=>k i = 1).card + 3 * (Az.filter fun i=>k i = 2).card +
        5 * (Az.filter fun i=>3 <= k i).card:ℕ) : ℤ) -
      ((Az.filter fun i=>k i = 0).card:ℤ):=by
    have c (i:I) : ucU.charge (k i) = (if k i = 1 then (1:ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 <= k i then 5 else 0) -
        (if k i = 0 then 1 else 0):=by
      unfold ucU.charge;split_ifs <;> omega
    simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold G_val;rw[b];ring
lemma ugr (c:Cfg)(q H h:ℕ)(g:q = 1 \/ q = 2)(l : 5 * q <= H)(k:H <= 42 * q)(i:h + 5 * q <= H)(t n₀ n₁ n₃ E tau:ℤ)(f:c.udx q t n₀ n₁ n₃ E tau) :
    0 < c.rawMargin q H h t n₀ n₁ n₃ E tau:=by
  obtain ⟨_,_,p0,p1,p2⟩:=f
  have m : 37 * (q:ℤ) * c.rawMargin q H h t n₀ n₁ n₃ E tau =
      (42 * (q:ℤ) - H) * c.rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H:ℤ) - 5 * q - h) * c.rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau +
      (h:ℤ) * c.rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau:=by
    unfold Cfg.rawMargin Cfg.sourcePart Cfg.cofactorPart Cfg.groupedDebtVal Cfg.pcVal;push_cast;ring
  have n : 0 < q:=by rcases g with rfl | rfl <;> decide
  have a : 0 <= 42 * (q:ℤ) - H:=by omega
  have b : 0 <= (H:ℤ) - 5 * q - h:=by omega
  have d : 0 <= (h:ℤ):=by omega
  by_contra! bad
  have j:=mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 <= 37 * (q:ℤ)) bad
  rcases (show 0 < 42 * (q:ℤ) - H \/ 0 < (H:ℤ) - 5 * q - h \/ 0 < (h:ℤ) by omega) with e | e | e
  . have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg d p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg d p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private lemma uf1 (c:Cfg)(f : 1 <= c.b)(a n₀ n₁ n₃ E:ℕ)(h:n₀ + n₁ + n₃ + a + E = 2097152) :
    ((2 * (c.b * 1476660 + c.r * a + c.t * n₃ + c.e * E) - 1:ℕ) : ℤ) =
     c.affineWeight n₀ n₁ n₃ E:=by
  have d : 1 <= c.b * 1476660:=Nat.mul_pos f hApos
  have h1 : 1 <= 2 * (c.b * 1476660 + c.r * a + c.t * n₃ + c.e * E) :=
    Nat.le_trans d (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2 : 1 <= 2 * (c.b * 1476660 + c.r * 2097152) :=
    Nat.le_trans d (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold Cfg.affineWeight;rw[Nat.cast_sub h1,Nat.cast_sub h2];have g : (a:ℤ) = 2097152 - n₀ - n₁ - n₃ - E:=by omega
  push_cast;rw[g];ring
private lemma ugs (c:Cfg)(y : 1 <= c.b) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(Az:Finset I)(h:A <= Az.card)(j:three f ⊆ Az) :
    c.weight f < ∑ i:I,if i ∈ Az then 2 * c.primaryDepth f i else 2 * c.missDepth f i:=by
  classical
  have l (i:I) :
      (if i ∈ Az then 2 * c.primaryDepth f i else 2 * c.missDepth f i) =
       (if i ∈ Az then 2 * c.b else 0) +
       (if i ∈ regular f then 2 * c.r else 0) +
       (if i ∈ three f then 2 * c.t else 0) +
       (if i ∈ excTwo f then 2 * c.e else 0):=by
    by_cases a:i ∈ Az
    . by_cases g:i ∈ regular f <;> by_cases x:i ∈ three f <;> by_cases d:i ∈ excTwo f <;>
       simp only[a,g,x,d,ite_true,ite_false,Cfg.primaryDepth] <;> ring
    . have z:i ∉ three f:=fun ht=>a (j ht)
      by_cases g:i ∈ regular f <;> by_cases d:i ∈ excTwo f <;>
       simp only[a,g,z,d,ite_true,ite_false,Cfg.missDepth] <;> ring
  have n (S:Finset I) (k:ℕ) : (∑ i:I,if i ∈ S then k else 0) = S.card * k:=by
    rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only[l,Finset.sum_add_distrib,n];unfold Cfg.weight;rw[hAeq] at h ⊢
  have o:c.b * 1476660 <= c.b * Az.card:=Nat.mul_le_mul_left c.b h;have m : 1 <= c.b * 1476660:=Nat.mul_pos y hApos;have p:Az.card * (2 * c.b) = 2 * (c.b * Az.card):=by ring
  have v : (regular f).card * (2 * c.r) = 2 * (c.r * (regular f).card):=by ring
  have w : (three f).card * (2 * c.t) = 2 * (c.t * (three f).card):=by ring
  have s : (excTwo f).card * (2 * c.e) = 2 * (c.e * (excTwo f).card):=by ring
  rw[p,v,w,s]
  exact (fun bA bAz rR tT eE (h1:bA <= bAz) (h2 : 1 <= bA) =>
    (by omega : 2 * (bA + rR + tT + eE) - 1 < 2 * bAz + 2 * rR + 2 * tT + 2 * eE))
    _ _ _ _ _ o m
private lemma order_at (b s k r t e l:ℕ)(c:k <= 3)(a:resultantOrder (b + r + t + e) k s <= l + 2 * r) :
    (2 * (b:ℤ)) + 2 * t + 2 * e + s * (2 * (k:ℤ) - 1) <= (l:ℤ):=by
  interval_cases k <;> simp[resultantOrder] at a ⊢ <;> omega
private lemma max_te_bound (e t b a:ℕ)(h:b + 3 * a <= 289412) :
    t * a + e * b <= max (289412 * e) (96470 * t + 2 * e):=by
  by_cases h3 : 3 * e <= t
  . have g:a <= 96470:=by omega
    have f:b <= 3 * (96470 - a) + 2:=by omega
    have h1:e * b <= e * (3 * (96470 - a) + 2):=Nat.mul_le_mul_left e f;have h2 : 3 * e * (96470 - a) <= t * (96470 - a):=Nat.mul_le_mul_right _ h3;have c : t * a + t * (96470 - a) = 96470 * t:=by rw[<- Nat.mul_add,Nat.add_sub_of_le g,Nat.mul_comm]
    have h4:e * (3 * (96470 - a) + 2) = 3 * e * (96470 - a) + 2 * e:=by ring
    exact le_trans (by omega:t * a + e * b <= 96470 * t + 2 * e) (le_max_right _ _)
  . have d:t <= 3 * e:=by omega
    have h1 : 3 * (t * a + e * b) = 3 * t * a + 3 * e * b:=by ring
    have h2:t * a <= 3 * e * a:=Nat.mul_le_mul_right a d;have i:e * (b + 3 * a) = e * b + 3 * e * a:=by ring
    have c : t * a + e * b <= e * (b + 3 * a):=by omega
    have h4:e * (b + 3 * a) <= e * 289412:=Nat.mul_le_mul_left e h;have h5:e * 289412 = 289412 * e:=Nat.mul_comm e 289412;exact le_trans (by omega:t * a + e * b <= 289412 * e) (le_max_left _ _)
private lemma ufw_aux (w a d g b M e f c:ℕ)(h1:w + 2 * d <= 2 * (a + d + g + b) - 1 + e)(h2:g + b <= M)(h3:e <= f)(h4 : 2 * (a + M) - 1 + f <= c)(h : 1 <= a) :
    w <= c:=by omega
private lemma ufw (c:Cfg)(k : 1 <= c.b)(j : 2 * (c.b * 1476660 + max (289412 * c.e) (96470 * c.t + 2 * c.e)) - 1 + c.s * 4622936 <= c.pWt)
    {u₀ u₁:I -> K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}(m:f.WF <= 5671510)(d : (excTwo f).card + 3 * (three f).card <= 289412)(a:ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1))) :
    ubm Q wY <= c.pWt:=by
  rw[hwYsub] at a;unfold Cfg.weight at a;rw[hAeq] at a
  have h:=max_te_bound c.e c.t (excTwo f).card (three f).card d;have i:f.WF - 1048574 <= 4622936:=by omega
  have l:c.s * (f.WF - 1048574) <= c.s * 4622936:=Nat.mul_le_mul_left c.s i;have g : 2 * c.r * (regular f).card = 2 * (c.r * (regular f).card):=by ring
  rw[g] at a;exact ufw_aux _ _ _ _ _ _ _ _ _ a h l j (Nat.mul_pos k hApos)
private lemma ufv (c:Cfg)(hb : 1 <= c.b)(z : 2 * c.e * 289412 + c.s * 83300 <= c.pGap + 1)
    {u₀ u₁:I -> K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
    {Az:Finset I}(g : ∀ i,f.k i <= 3)(o:three f ⊆ Az)(y : (excTwo f).card <= 289412)(wt:ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1)))(ab : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))(ad:G_val f.WF f.k Az < 83301) :
    (ubm Q wY:ℤ) -
     (∑ i ∈ Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
     2 * (c.b:ℤ) * ((Az.card:ℤ) - (A:ℤ)) <= c.pGap:=by
  classical
  have ac (i:I) :
      (2 * (c.b:ℤ)) + (if i ∈ three f then (2 * (c.t:ℤ)) else 0) +
       (if i ∈ excTwo f then (2 * (c.e:ℤ)) else 0) + (c.s:ℤ) * (2 * (f.k i:ℤ) - 1) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have h:=order_at c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (g i)
      (by simpa only[Cfg.primaryDepth,mul_ite,mul_zero] using ab i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>ac i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have cg:G_val f.WF f.k Az = (f.WF:ℤ) - (wY - 1:ℕ) - ∑ i ∈ Az,ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have x : (∑ i ∈ Az,ucU.charge (f.k i)) = ∑ i ∈ Az,(2 * (f.k i:ℤ) - 1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (g i)]
  rw[x,hwYsub] at cg
  have wI : (ubm Q wY:ℤ) + 2 * (c.r:ℤ) * ((regular f).card:ℤ) <=
      2 * ((c.b:ℤ) * 1476660 + c.r * ((regular f).card:ℤ) + c.t * ((three f).card:ℤ) +
        c.e * ((excTwo f).card:ℤ)) - 1 + c.s * ((f.WF:ℤ) - 1048574):=by
    have h:=Int.ofNat_le.mpr wt;have m:=f.lower;rw[hwYsub] at h m
    have aa : 1 <= 2 * (c.b * 1476660 + c.r * (regular f).card + c.t * (three f).card + c.e * (excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW : (c.weight f:ℤ) = 2 * ((c.b:ℤ) * 1476660 + c.r * ((regular f).card:ℤ) +
        c.t * ((three f).card:ℤ) + c.e * ((excTwo f).card:ℤ)) - 1:=by
      unfold Cfg.weight;rw[hAeq,Nat.cast_sub aa];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,hW]
  have n : (f.WF:ℤ) - 1048574 - (∑ i ∈ Az,(2 * (f.k i:ℤ) - 1)) <= 83300:=by omega
  have l : (c.s:ℤ) * ((f.WF:ℤ) - 1048574 - (∑ i ∈ Az,(2 * (f.k i:ℤ) - 1))) <= (c.s:ℤ) * 83300 :=
    mul_le_mul_of_nonneg_left n (Nat.cast_nonneg c.s)
  have j : 2 * (c.e:ℤ) * ((excTwo f).card:ℤ) <= 2 * (c.e:ℤ) * 289412 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast y) (by positivity)
  have d : (0:ℤ) <= ((Az ∩ excTwo f).card:ℤ) * (2 * (c.e:ℤ)):=by positivity
  have p : 2 * (c.e:ℤ) * 289412 + (c.s:ℤ) * 83300 - 1 <= (c.pGap:ℤ):=by
    have:=Int.ofNat_le.mpr z;push_cast at this;linarith
  have v : (Az.card:ℤ) * (2 * (c.b:ℤ)) = 2 * (c.b:ℤ) * (Az.card:ℤ):=by ring
  have w : ((three f).card:ℤ) * (2 * (c.t:ℤ)) = 2 * (c.t:ℤ) * ((three f).card:ℤ):=by ring
  rw[hAeq];push_cast at a n l j d ⊢
  linarith only[wI,a,l,j,d,p,v,w]
private lemma ugm (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(w : ∀ i,f.k i <= 3) :
    (∑ i:I,c.localCost q T H (c.primaryDepth f i) (f.k i)) =
     (count f.k 0:ℤ) * c.localCost q T H c.b 0 +
     (count f.k 1:ℤ) * c.localCost q T H c.b 1 +
     (exceptionalCount f:ℤ) * c.localCost q T H (c.b + c.e) 2 +
     ((regular f).card:ℤ) * c.localCost q T H (c.b + c.r) 2 +
     (count f.k 3:ℤ) * c.localCost q T H (c.b + c.t) 3:=by
  classical
  let s0:=Finset.univ.filter fun i:I=>f.k i = 0
  let j:=Finset.univ.filter fun i:I=>f.k i = 1
  let a:=excTwo f;let d:=regular f;let l:=Finset.univ.filter fun i:I=>f.k i = 3
  have v : ∀ i:I,
      c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (if i ∈ s0 then c.localCost q T H c.b 0 else 0) +
      (if i ∈ j then c.localCost q T H c.b 1 else 0) +
      (if i ∈ a then c.localCost q T H (c.b + c.e) 2 else 0) +
      (if i ∈ d then c.localCost q T H (c.b + c.r) 2 else 0) +
      (if i ∈ l then c.localCost q T H (c.b + c.t) 3 else 0):=by
    intro i;have x:=w i
    have s (h:f.k i ≠ 2) : i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have p (h:f.k i ≠ 2) : i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have o (h:f.k i ≠ 3) : i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    interval_cases hki:f.k i
    . have g:=s (by decide);have m:=p (by decide);have nt:=o (by decide)
      simp[s0,j,a,d,l,hki,g,m,nt,Cfg.primaryDepth]
    . have g:=s (by decide);have m:=p (by decide);have nt:=o (by decide)
      simp[s0,j,a,d,l,hki,g,m,nt,Cfg.primaryDepth]
    . have nt:=o (by decide)
      by_cases n:exceptional f i
      . have g:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 n
        have he:i ∈ excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,n⟩;simp[s0,j,a,d,l,hki,g,he,nt,Cfg.primaryDepth]
      . have hr:i ∈ regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,n⟩
        have he:i ∉ excTwo f:=fun h=>n (Finset.mem_filter.mp h).2.2
        simp[s0,j,a,d,l,hki,hr,he,nt,Cfg.primaryDepth]
    . have g:=s (by decide);have m:=p (by decide)
      have ht:i ∈ three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩;simp[s0,j,a,d,l,hki,g,m,ht,Cfg.primaryDepth]
  simp only[v,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only[s0,j,a,d,l];rw[ud4];rfl
lemma ugg {α:Type*}(s:Finset α)(f g : α -> ℕ) :
    (∑ i ∈ s,((f i:ℤ) - (g i:ℤ))) = ((∑ i ∈ s,f i:ℕ) : ℤ) - ((∑ i ∈ s,g i:ℕ) : ℤ):=by
  rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
lemma uex (S:Finset I) :
    ∃ r:Fin S.card -> I,(∀ j,r j ∈ S) /\ (∀ i ∈ S,∃ j,r j = i):=by
  classical
  let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm;refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
  intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
lemma ueH (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I)(h:i ∈ regular f) :
    f.k i = 2 /\ evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 /\
     c.primaryDepth f i = c.b + c.r /\ c.missDepth f i = c.r:=by have a:=(Finset.mem_filter.mp h).2;have e:i ∉ three f:=fun ht=>(by decide : (2:ℕ) ≠ 3) (a.1.symm.trans (Finset.mem_filter.mp ht).2);have d:i ∉ excTwo f:=fun he=>a.2 (Finset.mem_filter.mp he).2.2;refine ⟨a.1,a.2,?_,?_⟩;{simp[Cfg.primaryDepth,h,e,d]};{simp[Cfg.missDepth,h,d]}
lemma exc_site (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I)(h:i ∈ excTwo f) :
    f.k i = 2 /\ exceptional f i /\ c.missDepth f i = c.e:=by have a:=(Finset.mem_filter.mp h).2;have b:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 a.2;exact ⟨a.1,a.2,by simp[Cfg.missDepth,b,h]⟩
lemma exc_tail (c:Cfg) {u₀ u₁:I -> K} {q H:ℕ}(f:Model u₀ u₁ q)(height:mixed q f.F <= H)(i:I)(a:i ∈ excTwo f) :
    ∃ L:Fibre K,L ≠ 0 /\ Bounds L 0 2 H /\
     (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (Polynomial.X:Fibre K) ^ (2 + 1) * L:=by obtain ⟨k,ex,_⟩:=exc_site c f i a;obtain ⟨L,n,b,e⟩:=ukE f height i ex;rw[k] at b e;exact ⟨L,n,b,e⟩
private lemma depth_le (c:Cfg) {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(i:I) :
    c.primaryDepth f i <= c.b + c.r + c.t + c.e:=by
  unfold Cfg.primaryDepth;split_ifs <;> omega
lemma ugn {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(b : ∀ i,f.k i <= 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 /\
    (three f).card = count f.k 3:=by
  classical
  have a:=ucg.sum_by_k (Finset.univ:Finset I) f.k b (fun _=>1)
  simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at a;change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at a
  have c : (regular f).card <= count f.k 2:=by
    unfold regular count;apply Finset.card_le_card;intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
  have h3 : (three f).card = count f.k 3:=by unfold three count;congr 1
  refine ⟨?_,h3⟩;have d:exceptionalCount f = count f.k 2 - (regular f).card:=rfl;omega
lemma three_mem {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q) {i:I}(a:i ∈ three f) :
    f.k i = 3:=(Finset.mem_filter.mp a).2
lemma ugk {a b:ℕ}(h:a = b)(w s q T J d c:ℕ) :
    Fintype.card (GradedSlots w a s q T J d c) =
    Fintype.card (GradedSlots w b s q T J d c):=by cases h;rfl
lemma ugx {n b:ℕ}(a:Fin n -> ℕ)(s v J T:ℕ)(c : ∀ j,a j = b) :
    (∑ j,Fintype.card (ubo.Tests (a j) s v J T)) =
    n * Fintype.card (ubo.Tests b s v J T):=by
  simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
lemma ugxTight {n b:ℕ}(a:Fin n -> ℕ)(s v J q T:ℕ)(c : ∀ j,a j = b) :
    (∑ j,Fintype.card (ubo.TightTests (a j) s v J q T)) =
    n * Fintype.card (ubo.TightTests b s v J q T):=by
  simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
lemma rr_tests {c:Cfg}(d:Cert c)(T H:ℕ) :
    (Fintype.card (ubo.Tests (c.b + c.r) c.s c.r c.J (T + c.s * H)) : ℤ) =
    (c.regFee:ℤ) * ((T:ℤ) + c.s * H + 1):=by
  have a:=of_decide_eq_true d.hok;rw[ubo.card_tests (c.b + c.r) c.s c.r c.J _ a.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.1];change ((c.regFee * (T + c.s * H + 1) : ℕ) : ℤ) = (c.regFee:ℤ) * ((T:ℤ) + c.s * H + 1)
  push_cast;ring
lemma rr_tight {c:Cfg}(e:Cert c)(d:c.isTight = true)(q H:ℕ) :
    (Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (c.aux1 * q + c.s * H)) : ℤ) =
    (c.regFee:ℤ) * ((c.aux1 * q:ℕ) + (c.s:ℤ) * H + 1) - (c.ttB:ℤ) * q:=by
  have a:=of_decide_eq_true e.hok
  have f:c.J + 4 * c.s <= c.aux1:=by
    rcases a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
    . rw[d] at h;cases h
    . exact h
  have g:q * (c.J + 4 * c.s) <= c.aux1 * q + c.s * H + 1:=by
    have:q * (c.J + 4 * c.s) <= q * c.aux1:=Nat.mul_le_mul_left q f;rw[Nat.mul_comm q c.aux1] at this;omega
  have husd:ubo.usd (c.b + c.r) c.s c.r c.J = 6 * c.ttB:=by
    rcases e.husd with h | h
    . rw[d] at h;cases h
    . exact h
  have ct:=ubo.uvV (c.b + c.r) c.s c.r c.J q (c.aux1 * q + c.s * H)
    a.2.2.2.2.2.2.2.2.2.2.2.2.1 a.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g
  rw[husd] at ct
  change 6 * Fintype.card (ubo.TightTests (c.b + c.r) c.s c.r c.J q (c.aux1 * q + c.s * H)) + q * (6 * c.ttB) =
    6 * (c.regFee * (c.aux1 * q + c.s * H + 1)) at ct
  zify at ct
  push_cast at ct ⊢
  linarith only[ct]
lemma setup_budget {c:Cfg}(g:Cert c) {u₀ u₁:I -> K} {q:ℕ}(x:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(ab:ResidualWindow f)(w : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(d:K[X][X])(ap:IsReduced ((f.F.coeff 1).coeff 4) d)(m:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
    H <= T /\
    (2 * (Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ) +
      2 * ((∑ i,(Fintype.card (Seeds (c.primaryDepth f i) c.s q T) : ℤ)) -
           (∑ i,(Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H)) : ℤ)) +
           ((regular f).card:ℤ) * ((c.regFee:ℤ) * ((T:ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB:ℤ) * q else 0)) +
           (exceptionalCount f:ℤ) * (2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H)) <
     2 * (Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) : ℤ)):=by
  classical
  have j:=of_decide_eq_true g.hok
  have hb : 1 <= c.b:=j.1
  have az : 2 <= c.s:=j.2.1
  have ax : 5 <= c.J:=j.2.2.1
  have aa : 42 <= c.aux1:=j.2.2.2.2.2.2.2.1
  have ad : 5671510 <= 2 * (c.b * 1476660) - 1:=j.2.2.2.2.2.2.2.2.1
  have p:c.J + 43 * c.s <= c.aux1:=j.2.2.2.2.2.2.2.2.2.1
  have aq:c.s + 2 * (c.b + c.r + c.t + c.e) + 42 <= c.aux1:=j.2.2.2.2.2.2.2.2.2.2.1
  let H:=mixed q f.F
  let h:=seedDegree d
  let T:=c.aux1 * q
  have height:H <= 42 * q:=ab.height
  have n:H <= T:=by
    have : 42 * q <= c.aux1 * q:=Nat.mul_le_mul_right q aa
    omega
  have v:h + 5 * q <= H :=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d ap).2.2
  have an : 5 * q <= H:=Nat.le_trans (Nat.le_add_left _ _) v
  obtain ⟨part,h3⟩:=ugn f w
  have l : (c.weight f:ℤ) = c.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
    unfold Cfg.weight;rw[hAeq,h3,ud4];exact uf1 c hb (regular f).card _ _ _ _ part
  have af : 1048575 * (c.J + c.s) + c.s * d.natDegree <= c.weight f:=by
    have:=m.1;rw[<- l] at this;exact_mod_cast this
  have o:f.WF <= c.weight f:=by
    unfold Cfg.weight;rw[hAeq]
    exact Nat.le_trans hi (Nat.le_trans ad (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have ae : 1048575 * ((c.J - 4) + (c.s - 1)) + (c.s - 1) * d.natDegree <= c.weight f - f.WF:=by
    have:=m.2.1;rw[<- l] at this
    apply Int.ofNat_le.mp
    rw[Nat.cast_sub o,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 4 <= c.J),
      Nat.cast_sub (by omega : 1 <= c.s),Nat.cast_mul,Nat.cast_sub (by omega : 1 <= c.s)]
    push_cast at this ⊢;linarith only[this]
  have ay : 1 <= q:=by rcases x with rfl | rfl <;> decide
  have sr:q * (c.J + c.s) + h * c.s <= T + 1:=by
    have hh:h <= 42 * q:=by omega
    have h1:h * c.s <= 42 * q * c.s:=Nat.mul_le_mul_right c.s hh
    have h2:q * (c.J + 43 * c.s) <= q * c.aux1:=Nat.mul_le_mul_left q p
    have ar : q * (c.J + c.s) + 42 * q * c.s = q * (c.J + 43 * c.s):=by ring
    have h4:q * c.aux1 = T:=Nat.mul_comm q c.aux1
    omega
  have cr:q * ((c.J - 4) + (c.s - 1)) + h * (c.s - 1) <= T - H + 1:=by
    have h1:h * (c.s - 1) <= h * c.s:=Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have h2:q * ((c.J - 4) + (c.s - 1)) + 5 * q = q * (c.J + c.s):=by
      have : (c.J - 4) + (c.s - 1) + 5 = c.J + c.s:=by omega
      calc q * ((c.J - 4) + (c.s - 1)) + 5 * q = q * ((c.J - 4) + (c.s - 1) + 5):=by ring
        _ = q * (c.J + c.s):=by rw[this]
    have ag:h <= 37 * q:=by omega
    have hA:h * (c.s - 1) <= 37 * q * (c.s - 1):=Nat.mul_le_mul_right _ ag
    have au : 37 * q * (c.s - 1) + 37 * q = 37 * q * c.s:=by
      rw[<- Nat.mul_add_one,Nat.sub_add_cancel (by omega : 1 <= c.s)]
    have av : 37 * q * c.s + 5 * q * c.s = 42 * q * c.s:=by ring
    have aw : 5 * q <= 5 * q * c.s:=Nat.le_mul_of_pos_right (5 * q) (by omega)
    have hB : 37 * q * (c.s - 1) + 42 * q <= 42 * q * c.s + 5 * q:=by omega
    have hC:q * (c.J + 43 * c.s) <= T:=by
      rw[show T = q * c.aux1 from Nat.mul_comm c.aux1 q];exact Nat.mul_le_mul_left q p
    have hD:q * (c.J + c.s) + 42 * q * c.s = q * (c.J + 43 * c.s):=by ring
    omega
  have am:rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 <=
      2 * (Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) : ℤ):=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact (ufl 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using af) sr).1
  have ac : 2 * (Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) : ℤ) <=
      rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2:=by
    rw[uf2 _ _ _ _ _ _ _ _ hwY1]
    exact (ufl 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h (by decide)
      (by simpa only[Nat.mul_comm d.natDegree] using ae) cr).2
  have se:rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1 =
      c.sourcePart q h (c.weight f) d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufc]
    dsimp only[Cfg.sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 =
      c.cofactorPart q H h (c.weight f) f.WF d.natDegree:=by
    rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),g.hufa,
      Nat.cast_sub o,Nat.cast_sub n]
    dsimp only[Cfg.cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have pos:=ugr c q H h x an height v _ _ _ _ _ _ m
  have ao : ((regular f).card:ℤ) = 2097152 - (count f.k 0:ℤ) - (count f.k 1:ℤ) - (count f.k 3:ℤ) - (exceptionalCount f:ℤ):=by
    omega
  have y (i:I) : c.localCost q T H (c.primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (c.primaryDepth f i) c.s q T) : ℤ) -
       Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H)):=by
    have hd:=depth_le c f i
    have r1:q * (c.s + 2 * c.primaryDepth f i) <= T + 1:=by
      have h1:c.s + 2 * c.primaryDepth f i <= c.aux1:=by omega
      have h2:q * (c.s + 2 * c.primaryDepth f i) <= q * c.aux1:=Nat.mul_le_mul_left q h1
      rw[Nat.mul_comm q c.aux1] at h2;omega
    have r2:q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) <= T - H + 1:=by
      have h1 : (c.s - 1) + 2 * (c.primaryDepth f i - f.k i) + 42 <= c.aux1:=by omega
      have h2:q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) + 42 * q <= q * c.aux1:=by
        calc q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i)) + 42 * q
            = q * ((c.s - 1) + 2 * (c.primaryDepth f i - f.k i) + 42):=by ring
          _ <= q * c.aux1:=Nat.mul_le_mul_left q h1
      rw[Nat.mul_comm q c.aux1] at h2;omega
    have a:=udb (c.primaryDepth f i) c.s q T r1
    have b:=udb (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H) r2
    unfold Cfg.localCost;zify [n] at a b;linarith only[a,b]
  have ah:c.localCost q T H c.b 0 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB0c c.lmB0c q (c.aux1 * q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[Nat.sub_zero,g.hrkB0s.1,g.hrkB0s.2,g.hrkB0c.1,g.hrkB0c.2,T];push_cast;ring
  have ai:c.localCost q T H c.b 1 = Cfg.pcVal c.rkB0s c.lmB0s c.rkB1c c.lmB1c q (c.aux1 * q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[g.hrkB0s.1,g.hrkB0s.2,g.hrkB1c.1,g.hrkB1c.2,T];push_cast;ring
  have ak:c.localCost q T H (c.b + c.e) 2 = Cfg.pcVal c.rkE0s c.lmE0s c.rkE2c c.lmE2c q (c.aux1 * q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[g.hrkE0s.1,g.hrkE0s.2,g.hrkE2c.1,g.hrkE2c.2,T];push_cast;ring
  have al:c.localCost q T H (c.b + c.r) 2 = Cfg.pcVal c.rkR0s c.lmR0s c.rkR2c c.lmR2c q (c.aux1 * q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[g.hrkR0s.1,g.hrkR0s.2,g.hrkR2c.1,g.hrkR2c.2,T];push_cast;ring
  have aj:c.localCost q T H (c.b + c.t) 3 = Cfg.pcVal c.rkT0s c.lmT0s c.rkT3c c.lmT3c q (c.aux1 * q) H:=by
    unfold Cfg.localCost Cfg.pcVal;simp only[g.hrkT0s.1,g.hrkT0s.2,g.hrkT3c.1,g.hrkT3c.2,T];push_cast;ring
  have budget:rectangleDimension 1048575 (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h 2 +
      2 * ((∑ i,c.localCost q T H (c.primaryDepth f i) (f.k i)) +
        ((regular f).card:ℤ) * ((c.regFee:ℤ) * ((T:ℤ) + c.s * H + 1) - (if c.isTight then (c.ttB:ℤ) * q else 0)) +
        (exceptionalCount f:ℤ) * (2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H)) <
      rectangleDimension 1048575 (c.weight f) c.s q T c.J d.natDegree h 1:=by
    rw[se,ce,ugm c f T H w,ah,ai,ak,al,aj]
    unfold Cfg.rawMargin Cfg.groupedDebtVal at pos
    rw[<- l,<- ao] at pos
    have z : ((f.WF:ℤ) - 5242874) + 5242874 = (f.WF:ℤ):=by ring
    rw[z] at pos
    dsimp only[T] at pos ⊢
    push_cast at pos ⊢
    linarith only[pos]
  simp only[y] at budget
  rw[Finset.sum_sub_distrib] at budget
  refine ⟨n,?_⟩
  linarith only[am,ac,budget]
private lemma gapBound78 {u₀ u₁:I -> K} {q:ℕ} {f:Model u₀ u₁ q}
    {Az:Finset I}(a : ∀ i,f.k i <= 3)(c:three f ⊆ Az)(d:A <= Az.card) :
    (f.WF:ℤ) - 1048574 - (∑ i ∈ Az,(2 * (f.k i:ℤ) - 1)) <=
      (f.WF:ℤ) - 5242874 + 4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680:=by
  have e:=ucg.sum_by_k Az f.k a (fun _=>1)
  simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at e;have g:=ucg.sum_by_k Az f.k a (fun x=>x)
  have b (k:ℕ) : (Az.filter (fun i=>f.k i = k)).card <= count f.k k:=by
    unfold count;apply Finset.card_le_card
    intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have h3:count f.k 3 <= (Az.filter (fun i=>f.k i = 3)).card:=by
    unfold count;apply Finset.card_le_card
    intro i hi;exact Finset.mem_filter.mpr ⟨c hi,(Finset.mem_filter.mp hi).2⟩
  have n0:=b 0;have n1:=b 1;change 1476660 <= Az.card at d;rw[Finset.sum_sub_distrib,<- Finset.mul_sum,<- Nat.cast_sum,g,Finset.sum_const];simp only[nsmul_eq_mul,mul_one];omega
private lemma ufv78 (c:Cfg)(hb : 1 <= c.b)(D:ℕ)
    {u₀ u₁:I -> K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
    {Az:Finset I}(j : ∀ i,f.k i <= 3)(o:three f ⊆ Az)(aa : (excTwo f).card <= 289412)(wt:ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1)))(y : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))(g : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * G_val f.WF f.k Az <= (D:ℤ) + 1)(ab:A <= Az.card) :
    (ubm Q wY:ℤ) -
     (∑ i ∈ Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
     2 * (c.b:ℤ) * ((Az.card:ℤ) - (A:ℤ)) <= D:=by
  classical
  have z (i:I) :
      (2 * (c.b:ℤ)) + (if i ∈ three f then (2 * (c.t:ℤ)) else 0) +
       (if i ∈ excTwo f then (2 * (c.e:ℤ)) else 0) + (c.s:ℤ) * (2 * (f.k i:ℤ) - 1) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have h:=order_at c.b c.s (f.k i) (if i ∈ regular f then c.r else 0)
      (if i ∈ three f then c.t else 0) (if i ∈ excTwo f then c.e else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (j i)
      (by simpa only[Cfg.primaryDepth,mul_ite,mul_zero] using y i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  have a:=Finset.sum_le_sum (s:=Az) (fun i _=>z i)
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <- Finset.sum_filter,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr o,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at a
  simp only[nsmul_eq_mul] at a
  have n:G_val f.WF f.k Az = (f.WF:ℤ) - (wY - 1:ℕ) - ∑ i ∈ Az,ucU.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have w : (∑ i ∈ Az,ucU.charge (f.k i)) = ∑ i ∈ Az,(2 * (f.k i:ℤ) - 1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (j i)]
  rw[w,hwYsub] at n
  have wI : (ubm Q wY:ℤ) + 2 * (c.r:ℤ) * ((regular f).card:ℤ) <=
      2 * ((c.b:ℤ) * 1476660 + c.r * ((regular f).card:ℤ) + c.t * ((three f).card:ℤ) +
        c.e * ((excTwo f).card:ℤ)) - 1 + c.s * ((f.WF:ℤ) - 1048574):=by
    have h:=Int.ofNat_le.mpr wt;have m:=f.lower;rw[hwYsub] at h m
    have x : 1 <= 2 * (c.b * 1476660 + c.r * (regular f).card + c.t * (three f).card + c.e * (excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW : (c.weight f:ℤ) = 2 * ((c.b:ℤ) * 1476660 + c.r * ((regular f).card:ℤ) +
        c.t * ((three f).card:ℤ) + c.e * ((excTwo f).card:ℤ)) - 1:=by
      unfold Cfg.weight;rw[hAeq,Nat.cast_sub x];push_cast;ring
    push_cast [Nat.cast_sub m] at h;linarith only[h,hW]
  have l:=congrArg (fun G:ℤ=>(c.s:ℤ)*G) n
  rw[<- ud4 f] at g;have d : (0:ℤ) <= ((Az ∩ excTwo f).card:ℤ) * (2 * (c.e:ℤ)):=by positivity
  have p : (Az.card:ℤ) * (2 * (c.b:ℤ)) = 2 * (c.b:ℤ) * (Az.card:ℤ):=by ring
  have v : ((three f).card:ℤ) * (2 * (c.t:ℤ)) = 2 * (c.t:ℤ) * ((three f).card:ℤ):=by ring
  rw[hAeq];push_cast at a l d ⊢
  linarith only[wI,a,l,d,g,p,v]
theorem finish78WithGap {c : Cfg} (cert : Cert c) {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (kcap : ∀ i, f.k i <= 3) (hi : f.WF <= 5671510)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 83301)
    (W D budget : ℕ) (price : CapWitness)
    (paid : uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (budget * q) price = true)
    (weight78 : 2 * ((c.b : ℤ) * 1476660 + c.t * (count f.k 3 : ℤ) + c.e * (exceptionalCount f : ℤ)) - 1 +
      c.s * ((f.WF : ℤ) - 1048574) <= W)
    (gap78 : (2 * (c.e : ℤ) * (exceptionalCount f : ℤ) + c.s * ((f.WF : ℤ) - 5242874 +
      4 * (count f.k 0 : ℤ) + 2 * (count f.k 1 : ℤ) - 2 * (count f.k 3 : ℤ) - 235680) <= (D : ℤ) + 1) ∨
      (2 * (c.e : ℤ) * (exceptionalCount f : ℤ) + c.s * 83300 <= (D : ℤ) + 1))
    (Q : BiPoly (Polynomial K)) (E : Finset K)
    (proper : Q ≠ 0) (qcap : Q.natDegree <= c.J + 4 * c.s)
    (ec : E.card <= Fintype.card (Fin (regular f).card) * mixed q f.F)
    (sc : ∀ j a, ((Q.coeff j).coeff a).natDegree <= c.aux1 * q + c.s * mixed q f.F)
    (wt : ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))
    (capQ : ∀ z ∉ E, ∀ (P₀ : K[X]) (fits : Finset I), P₀.natDegree <= wY -> evalContact (ubu f.F z) P₀ = 0 ->
      (∀ i, i ∈ fits ↔ P₀.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i, if i ∈ fits then 2 * c.primaryDepth f i else 2 * c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀ = 0) :
    FamilyPayment u₀ u₁ q S P Az (budget * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hb : 1 <= c.b := ok.1
  have hseed1 : c.aux1 + c.s * 42 <= c.pSeed1 := ok.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDeg : c.J + 4 * c.s <= c.pDeg := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpWt := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpGap := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height : mixed q f.F <= 42 * q := window.height
  have hexc : (excTwo f).card <= 289412 := by
    have hc := window.charge; unfold uc1.charge at hc; rw [ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨_, h3⟩ := ugn f kcap
  have rcard : (regular f).card <= 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card <= 2097152 * (42 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree <= c.pSeed1 * q := fun j a => by
    have h1 := sc j a
    have h2 : c.s * mixed q f.F <= c.s * (42 * q) := Nat.mul_le_mul_left c.s height
    have h3' : (c.aux1 + c.s * 42) * q <= c.pSeed1 * q := Nat.mul_le_mul_right q hseed1
    have h4 : c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q := by ring
    omega
  have hcharge : (excTwo f).card + 3 * (three f).card <= 289412 := by
    rw [ue9, h3]
    have he : count f.k 3 = (uc1.forced f).card := by unfold count uc1.forced; rfl
    rw [he]; have ch := window.charge; unfold uc1.charge at ch; omega
  have wI : (ubm Q wY : ℤ) + 2 * (c.r : ℤ) * ((regular f).card : ℤ) <=
      2 * ((c.b : ℤ) * 1476660 + c.r * ((regular f).card : ℤ) + c.t * ((three f).card : ℤ) +
        c.e * ((excTwo f).card : ℤ)) - 1 + c.s * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hwYsub] at h hwf
    have hpos : 1 <= 2 * (c.b * 1476660 + c.r * (regular f).card + c.t * (three f).card + c.e * (excTwo f).card) :=
      Nat.le_trans (Nat.mul_pos hb hApos) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW : (c.weight f : ℤ) = 2 * ((c.b : ℤ) * 1476660 + c.r * ((regular f).card : ℤ) +
        c.t * ((three f).card : ℤ) + c.e * ((excTwo f).card : ℤ)) - 1 := by
      unfold Cfg.weight; rw [hAeq, Nat.cast_sub hpos]; push_cast; ring
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  rw [<- h3, <- ud4 f] at weight78
  have qw : ubm Q wY <= W := by
    apply Int.ofNat_le.mp; linarith only [wI, weight78]
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'
    rw [<- dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact three_mem f hi'
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨dz⟩ := native z hzS
    have pd : (P z).natDegree <= wY := dz.message ▸ dz.D.hPdeg
    have root : evalContact (ubu f.F z) (P z) = 0 := by
      rw [<- dz.message, <- dz.contact]; unfold ubY.ubN.F; exact dz.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [ubx.udz, <- dz.fitSet, dz.fullFits, dz.message, dz.received]
    have many : A <= (Az z).card := dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit (ugs c hb f (Az z) many (forced z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (ubm Q wY : ℤ) - (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b : ℤ) * ((Az z).card - (A : ℤ)) <= D :=
    by
      have hzS := (Finset.mem_sdiff.mp hz).1
      obtain ⟨dz⟩ := native z hzS
      have many : A <= (Az z).card := dz.fitSet ▸ dz.D.hAz_card
      refine ufv78 c hb D kcap (forced z hzS) hexc wt ordQ ?_ many
      rcases gap78 with localGap | globalGap
      · have g := mul_le_mul_of_nonneg_left (gapBound78 kcap (forced z hzS) many) (Int.natCast_nonneg c.s)
        have cg := (charge_gap f.WF f.k (Az z)).symm
        have chEq : (∑ i ∈ Az z, ucU.charge (f.k i)) =
            ∑ i ∈ Az z, (2 * (f.k i : ℤ) - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold ucU.charge
          rw [min_eq_left (kcap i)]
        rw [chEq, hwYsub] at cg
        norm_num only [Nat.cast_ofNat] at cg
        rw [cg]
        exact (add_le_add (le_refl (2 * (c.e : ℤ) * (exceptionalCount f : ℤ))) g).trans localGap
      · have g : G_val f.WF f.k (Az z) <= 83300 := by have := gap z hzS; omega
        have mg := mul_le_mul_of_nonneg_left g (Int.natCast_nonneg c.s)
        exact (add_le_add (le_refl (2 * (c.e : ℤ) * (exceptionalCount f : ℤ))) mg).trans globalGap
  let cost := budget * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1 * q) W D
      price paid proper (qcap.trans hpDeg) upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  . intro z hz
    by_cases zz : z ∈ E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  . rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost

lemma sharpGapOfCoarse78 (c:Cfg)
    {u₀ u₁:I -> K} {q:ℕ}(f:Model u₀ u₁ q)(D:ℕ)(h : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * ((count f.k 0:ℤ) + count f.k 1) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1) :
    2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1:=by
  have bound : (f.WF:ℤ) - 5242874 + 4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) -
      2 * (count f.k 3:ℤ) - 235680 <=
      (f.WF:ℤ) - 5242874 + 4 * ((count f.k 0:ℤ) + count f.k 1) -
      2 * (count f.k 3:ℤ) - 235680:=by omega
  have a:=mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg c.s);exact (add_le_add (le_refl (2 * (c.e:ℤ) * (exceptionalCount f:ℤ))) a).trans h

lemma finish78 {c:Cfg}(v:Cert c) {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(n:ResidualWindow f)(w : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(ab : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D d:ℕ)(g:CapWitness)(y:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (d * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(o : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * ((count f.k 0:ℤ) + count f.k 1) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1)(Q:BiPoly (Polynomial K))(E:Finset K)(m:Q ≠ 0)(aa:Q.natDegree <= c.J + 4 * c.s)(ec:E.card <= Fintype.card (Fin (regular f).card) * mixed q f.F)(sc : ∀ j a,((Q.coeff j).coeff a).natDegree <= c.aux1 * q + c.s * mixed q f.F)(wt:ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1)))(x : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))(p : ∀ z ∉ E,∀ (P₀:K[X])(fits:Finset I),P₀.natDegree <= wY -> evalContact (ubu f.F z) P₀ = 0 ->
      (∀ i,i ∈ fits ↔ P₀.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i ∈ fits then 2 * c.primaryDepth f i else 2 * c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀ = 0) :
    FamilyPayment u₀ u₁ q S P Az (d * q + 2097152 * (42 * q)) :=
  finish78WithGap v hq f n w hi S P Az l ab W D d g y h (.inl (sharpGapOfCoarse78 c f D o)) Q E m aa ec sc wt x p

lemma finish_ugZ {c:Cfg}(g:Cert c) {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(e:ResidualWindow f)(n : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(m : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(an : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(Q:BiPoly (Polynomial K))(E:Finset K)(ab:Q ≠ 0)(am:Q.natDegree <= c.J + 4 * c.s)(p:E.card <= Fintype.card (Fin (regular f).card) * mixed q f.F)(sc : ∀ j a,((Q.coeff j).coeff a).natDegree <= c.aux1 * q + c.s * mixed q f.F)(v:ubm Q wY + 2 * c.r * (regular f).card <= c.weight f + c.s * (f.WF - (wY - 1)))(al : ∀ i,resultantOrder (c.primaryDepth f i) (f.k i) c.s <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * c.r else 0))(ah : ∀ z ∉ E,∀ (P₀:K[X])(fits:Finset I),P₀.natDegree <= wY -> evalContact (ubu f.F z) P₀ = 0 ->
      (∀ i,i ∈ fits ↔ P₀.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) ->
      c.weight f < (∑ i,if i ∈ fits then 2 * c.primaryDepth f i else 2 * c.missDepth f i) ->
      BCHKSSubstitutionVanish.triEval Q z P₀ = 0) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)):=by
  classical
  have d:=of_decide_eq_true g.hok;have l : 1 <= c.b:=d.1;have aa:c.aux1 + c.s * 42 <= c.pSeed1:=d.2.2.2.2.2.2.2.2.2.2.2.1;have ad:c.J + 4 * c.s <= c.pDeg:=d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have aj:=d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1;have ae:=d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2;have height:mixed q f.F <= 42 * q:=e.height
  have ai : (excTwo f).card <= 289412:=by
    have t:=e.charge;unfold uc1.charge at t;rw[ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) t)
  obtain ⟨_,h3⟩:=ugn f n
  have af : (regular f).card <= 2097152:=by
    have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
  rw[Fintype.card_fin] at p;have exc:E.card <= 2097152 * (42 * q):=p.trans (Nat.mul_le_mul af height)
  have upper : ∀ j a,((Q.coeff j).coeff a).natDegree <= c.pSeed1 * q:=fun j a=>by
    have h1:=sc j a;have h2:c.s * mixed q f.F <= c.s * (42 * q):=Nat.mul_le_mul_left c.s height;have ao : (c.aux1 + c.s * 42) * q <= c.pSeed1 * q:=Nat.mul_le_mul_right q aa;have h4:c.aux1 * q + c.s * (42 * q) = (c.aux1 + c.s * 42) * q:=by ring
    omega
  have x : (excTwo f).card + 3 * (three f).card <= 289412:=by
    rw[ue9,h3];have he:count f.k 3 = (uc1.forced f).card:=by unfold count uc1.forced;rfl
    rw[he];have ch:=e.charge;unfold uc1.charge at ch;omega
  have qw:ubm Q wY <= c.pWt:=ufw c l aj hi x v
  have forced (z:K) (hz:z ∈ S) : three f ⊆ Az z:=by
    obtain ⟨dz⟩:=m z hz;intro i hi'
    rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
  have ag : ∀ z ∈ S \ E,BCHKSSubstitutionVanish.triEval Q z (P z) = 0:=by
    intro z hz;have o:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=m z o
    have pd : (P z).natDegree <= wY:=dz.message ▸ dz.D.hPdeg
    have root:evalContact (ubu f.F z) (P z) = 0:=by
      rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
    have fit (i:I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z:=by
      rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
    have ak:A <= (Az z).card:=dz.fitSet ▸ dz.D.hAz_card;exact ah z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit (ugs c l f (Az z) ak (forced z o))
  have w (z:K) (hz:z ∈ S \ E) :
      (ubm Q wY:ℤ) - (∑ i ∈ Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (c.b:ℤ) * ((Az z).card - (A:ℤ)) <= c.pGap :=
    ufv c l ae n (forced z (Finset.mem_sdiff.mp hz).1) ai v al (an z (Finset.mem_sdiff.mp hz).1)
  have y:uhe.allowance c.b c.pDeg c.pWt c.pGap q (c.pSeed1 * q) (c.pBud1 * q) (c.pw q) = true:=by
    rcases hq with rfl | rfl
    . exact g.hallow1
    . exact g.hallow2
  let h:=c.pBud1 * q
  have ac:SliceTicket u₀ u₁ q (S \ E) P Az h :=
    SliceTicket.lineOrder Q c.b c.pDeg (c.pSeed1 * q) c.pWt c.pGap
      (c.pw q) y ab (am.trans ad) upper qw ag w
  refine ⟨E,1,fun _=>S \ E,fun _=>h,fun _=>Finset.sdiff_subset,?_,fun _=>ac,?_⟩
  . intro z hz
    by_cases zz:z ∈ E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc h
lemma ugZ {c:Cfg}(a:Cert c)(aa:c.isTight = false)(ad:c.excStep = 3)
    {u₀ u₁:I -> K} {q:ℕ}(w:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(o:ResidualWindow f)(t : ∀ i,f.k i <= 3)(v:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(ab : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(ag : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(af:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have ah : 1 <= c.s:=by omega
  have p : 2 <= c.J + c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a w f o t v d g af
  simp only[aa,Bool.false_eq_true,↓reduceIte,sub_zero] at hbud
  have rr:=rr_tests a T H
  have n:=(tail_debt_upP c ad p (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have y :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.Tests (c.b + c.r) c.s c.r c.J (T + c.s * H)) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have l (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have x :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.Tests (c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H))) +
       Fintype.card (ExceptionalRows (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ExceptionalColumns (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugx (fun j=>c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H) (fun j=>(l j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact y
  have ac (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ae (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j,e j = i /\ c.e = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases m:i ∈ excTwo f
    . obtain ⟨j,hj⟩:=eonto i m;exact Or.inr ⟨j,hj,(exc_site c f i m).2.2.symm⟩
    . simp[Cfg.missDepth,hr,m] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
    (J:=c.J) (JB:=c.J + c.s) hwY1 ah hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) ac ae f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(l j).1) (fun j=>(l j).2.1)
    L (fun _=>2) (fun _=>p) Ln (fun _=>by decide) Lb Lf x
  exact finish_ugZ a w f o t v S P Az ab ag Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.UgZCore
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
private lemma uDcF:affineMoments 1048575 2454 19269 2455 = ![3014740,4932114640,0,5171689642580680,0x841d147bdeab2196,0,0,0]:=
 uel' (by decide +kernel)
private lemma uDb4:affineMoments 1048575 2454 19269 19269 = ![44284703,453185821968,0,0x6983f37f05f320c,0x14c89b2e16ed09cc4f1,0,0,0]:=udB_m uDcF (by decide +kernel)
private lemma uDb5:affineMoments 1048575 2454 19269 19270 = ![44287157,453233108094,0,0x6986c50643fbd77,0x14c96f532f8d4fab1c8,0,0,0]:=udB_s uDb4 (by decide +kernel)
lemma ufc:affineMoments 1048575 2454 19269 21724 = ![47298215,513717735260,2464550564,0x779bee3d7576278,0x191b5f4efdc6ae7279f,0x2df13486da335b192,50514044120696,3024619302980]:=udB_t uDb5 (by decide +kernel)
private lemma uBe0:affineMoments 1048575 2453 19265 2454 = ![3012285,4926090070,0,5165372432105215,0x83e6011a10bcc8d0,0,0,0]:=
 uel' (by decide +kernel)
private lemma uBej:affineMoments 1048575 2453 19265 19266 = ![44260527,452861378272,0,0x69709ce23b510cf,0x14c3f4efb99379a42c4,0,0,0]:=udB_m uBe0 (by decide +kernel)
private lemma uBer:affineMoments 1048575 2453 19265 21718 = ![47269131,513283673838,2461539506,0x77820efeddfafb9,0x1914840ddbcb1c9e2eb,0x2de041c54a8ceb8bd,50441251796000,3019693212910]:=udB_t uBej (by decide +kernel)
lemma ufa:affineMoments 1048575 2453 19265 21719 = ![47269131,513283673838,2461539506,0x77820efeddfafb9,0x1914840ddbcb1c9e2eb,0x2de041c54a8ceb8bd,50441251796000,3019693212910]:=udB_s uBer (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,784,11167908481,179,162,427923,8056145226,(if q=1 then 19221956555 else 34416948649),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 6618 29085 31235312247 204997024 q (736741609*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
lemma uA6u:rankKerD 6618 2454=90045991244/\localMoment 6618 2454=475828614748027:=
 ubt.ubs' (by decide +kernel)
lemma uA6t:rankKerD 6618 2453=90015417443/\localMoment 6618 2453=475632902035975:=
 ubt.ubs' (by decide +kernel)
lemma uA6v:rankKerD 6619 2454=90075471630/\localMoment 6619 2454=476043654256990:=
 ubt.ubs' (by decide +kernel)
lemma uA6s:rankKerD 6617 2453=89985952748/\localMoment 6617 2453=475418015087602:=
 ubt.ubs' (by decide +kernel)
lemma uA7n:rankKerD 7712 2454=125232482267/\localMoment 7712 2454=752071331642423:=
 ubt.ubs' (by decide +kernel)
lemma uA7m:rankKerD 7710 2453=125119254029/\localMoment 7710 2453=751179530416271:=
 ubt.ubs' (by decide +kernel)
lemma uA77:rankKerD 8409 2454=150714219575/\localMoment 8409 2454=974517227787580:=
 ubt.ubs' (by decide +kernel)
lemma uA76:rankKerD 8406 2453=150546381065/\localMoment 8406 2453=973077761211327:=
 ubt.ubs' (by decide +kernel)
end
section
private def _cfg:UgZCore.Cfg :=
  ⟨6618,2454,1094,1791,1,19269,29085,31235312247,204997024,736638541,736741609,0x52619e72dbac8000,false,0,3,⟨true,784,11167908481,179,162,427923,8056145226,19221956555,0,0⟩,⟨true,784,11167908481,179,162,427923,8056145226,34416948649,0,0⟩,47298215,513717735260,2464550564,0x779bee3d7576278,0x191b5f4efdc6ae7279f,0x2df13486da335b192,50514044120696,3024619302980,47269131,513283673838,2461539506,0x77820efeddfafb9,0x1914840ddbcb1c9e2eb,0x2de041c54a8ceb8bd,50441251796000,3019693212910,90045991244,475828614748027,90015417443,475632902035975,89985952748,475418015087602,90075471630,476043654256990,89985952748,475418015087602,125232482267,752071331642423,125119254029,751179530416271,150714219575,974517227787580,150546381065,973077761211327⟩
abbrev affineWeight:=_cfg.affineWeight
abbrev rawMargin:=_cfg.rawMargin
abbrev udx:=_cfg.udx
private lemma _cert:UgZCore.Cert _cfg :=
  ⟨ufc,ufa,(by decide +kernel),(by decide +kernel),(.inl rfl),by decide +kernel,uA6u,uA6t,uA6s,uA6v,uA6s,uA7n,uA7m,uA77,uA76⟩
private lemma _aw : _cfg.checkAW 22778194725 2454 22772951850 2453 24133640335 (-2188) 1394 (-2186) = true:=by decide +kernel
private lemma _rm10 : _cfg.checkRM 1 5 0 (-0x2394acd88ae5748a2fe) 0x7bb460db1db335 86811680431980108 0x9a324c809ad298 (-0x8965b7bd2274cc) 5717599190808 (-0x7e142932e98de) = true:=by decide +kernel
private lemma _rm11 : _cfg.checkRM 1 42 0 (-0x2394dbdf2384a9e59aa) 0x7bb46072deb89e 86811920134033668 0x9a3284d1ebf7b6 (-0x8963e037224d3e) 5959032948412 (-0x7e157c7cabe98) = true:=by decide +kernel
private lemma _rm12 : _cfg.checkRM 1 42 37 (-0x239527d38be27f6176b) 0x7bb44b3e4292e4 86812163897245116 0x9a32bd9357646e (-0x8964045ffe9c92) 6202573341568 (-0x7e12d57ee7b2a) = true:=by decide +kernel
private lemma _rm20 : _cfg.checkRM 2 10 0 (-0x472959b0465ea9c17b0) 0xf768c1b36a215f 0x268d586d5fb4112 86804901081029272 (-77347823219363164) 0xa6676efe240 (-0xfc285262f3fca) = true:=by decide +kernel
private lemma _rm21 : _cfg.checkRM 2 84 0 (-0x4729b7bd779d1478508) 0xf768c0e2ec2c31 0x268d5f674b16682 86805384845911252 (-77343772863856192) 0xad6e4157188 (-0xfc2af8f678b3e) = true:=by decide +kernel
private lemma _rm22 : _cfg.checkRM 2 84 74 (-0x472a4fa64858bf7008a) 0xf7689679b3e0bd 0x268d667f7883ff2 86805872372334148 (-77344083472555240) 0xb484c5c6b10 (-0xfc25aafaf0462) = true:=by decide +kernel
lemma cross_pass (q:ℕ)(l:q=1\/q=2)(t n₀ n₁ n₃ E tau:ℤ)(d:0<=n₀)(e:0<=n₁)(j:0<=n₃)(h:0<=E)(k:0<=tau)(b:t+2*(n₀+n₁)<=531401)(g:E+3*n₃<=289412)(a:1000*t+1317*(n₀+n₁)<=322680000+1145*n₃)(upper:t<=428636)(i:tau<=t)(c:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295823*1000000)(f:301897*1000000<=1000000*t+2490636*n₀+1245221*n₁-1108016*n₃-63613*tau):
  udx q t n₀ n₁ n₃ E tau:=by refine ⟨?_,?_,?_,?_,?_⟩;{apply UgZCore.aw1_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{apply UgZCore.aw2_of_check _aw;linarith only[f,d,e,j,h,k,g,a,upper,i,b,c]};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm10];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm20];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm11];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm21];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}};{rcases l with rfl | rfl;{rw[UgZCore.rawMargin_of_check _rm12];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]};{rw[UgZCore.rawMargin_of_check _rm22];linarith only[f,d,e,j,h,k,g,i,upper,a,b,c]}}
lemma ugZ {u₀ u₁:I->K} {q:ℕ}(l:q=1\/q=2)(f:Model u₀ u₁ q)(b:ResidualWindow f)(c: ∀ i,f.k i<=3)(j:f.WF<=5671510)(n3:(three f).card<=96471)(d:K[X][X])(h:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(a: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))(g: ∀ z∈S,G_val f.WF f.k (Az z)<83301)(e:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=UgZCore.ugZ _cert rfl rfl l f b c j n3 d h S P Az a g e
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
lemma uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have a: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd;have f:d<n:=Finset.mem_range.mp hd;have b:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt f)
  have c:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,b]
  have e:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,b,c,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,c,e]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments;change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_;rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply];exact Finset.sum_congr rfl (fun d hd=> by rw[a d hd];rfl)
 ext<;>assumption
lemma urQ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(c: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   G_val f.WF f.k Az:=by
 have a (i:I):(ucU.charge (f.k i):ℤ) =
   (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
   (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0):=by
  have d:=c i
  interval_cases h:f.k i<;>simp[ucU.charge]
 have b:(∑ i∈Az,(ucU.charge (f.k i):ℤ)) =
   -((Az.filter fun i=> f.k i=0).card:ℤ)+((Az.filter fun i=> f.k i=1).card:ℤ) +
   3*((Az.filter fun i=> f.k i=2).card:ℤ)+5*((Az.filter fun i=> 3<=f.k i).card:ℤ):=by
  simp only[a,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul];ring
 unfold G_val;rw[b]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end ueX
namespace ucb
lemma uwE {u₀ u₁:I-> K} {q:ℕ} {S:Finset K}
  {P:K-> K[X]} {Az:K-> Finset I} {cap:ℕ}(h:S.card<= cap):
  FamilyPayment u₀ u₁ q S P Az cap:=by
 exact ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,
  fun i=> Fin.elim0 i,by simpa only[Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
lemma uAES {u₀ u₁:I-> K} {q:ℕ} {S V:Finset K}
  {P:K-> K[X]} {Az:K-> Finset I} {b c:ℕ}(j:V ⊆ S)(a:FamilyPayment u₀ u₁ q V P Az b)(d:FamilyPayment u₀ u₁ q (S \ V) P Az c):
  FamilyPayment u₀ u₁ q S P Az (b+c):=by
 classical
 obtain ⟨E,m,H,f,u,v,t,x⟩:=a;obtain ⟨F,n,J,g,U,Vv,T,Xb⟩:=d;refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 .intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  .rw[Fin.append_left]
   exact (u k).trans j
  .rw[Fin.append_right]
   exact (U k).trans Finset.sdiff_subset
 .intro z hz
  by_cases h:z∈V
  .rcases Finset.mem_union.mp (v h) with e|e
   .exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.castAdd n i,Finset.mem_univ _,by rw[Fin.append_left];exact hi⟩)
  .rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
   .exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.natAdd m i,Finset.mem_univ _,by rw[Fin.append_right];exact hi⟩)
 .intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  .rw[Fin.append_left,Fin.append_left]
   exact t k
  .rw[Fin.append_right,Fin.append_right]
   exact T k
 .rw[Fin.sum_univ_add]
  simp only[Fin.append_left,Fin.append_right];have h:=Finset.card_union_le E F;omega
