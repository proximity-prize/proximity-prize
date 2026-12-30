import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section UnitGroupOfCrossCompanionPayer6432
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding ABY
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding ABY
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def Cci (q T J h d:ℕ):ℕ:=T+1-q*d-h*MG J d
private theorem K7 (q T J h d v:ℕ) (ABY:v=d-MG J d)
  (vK:MG J d*(q+h)<=T):
  T-MG J d*(q+h)+1-q*v=Cci q T J h d:=by
 have eq:MG J d*(q+h)+q*v=q*d+h*MG J d:=by
  have e:MG J d+v=d:=by unfold MG at*;omega
  calc
   _=q*(MG J d+v)+h*MG J d:=by ring
   _=_:=by rw[e]
 unfold Cci
 omega
noncomputable def SKu (w W s q T J t h:ℕ):
  AJh w W s q T J t h ≃
   (e:Epm w W s J t) × Fin (Cci q T J h e.1.val) where
 toFun:=by
  rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩
  change uck.ABY e.val=d.val.val-MG J d.val.val at ge
  let z:Epm w W s J t:=⟨d.val,⟨e,⟨by
   unfold uck.ABY ucF.ABY at*
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine ⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val<T-MG J d.val.val*(q+h)+1-q*uck.ABY e.val at hk
  rwa [K7 q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro ⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain ⟨ge,ws,sl⟩:=he
  have ek:uck.ABY e.val=d.val-MG J d.val:=by
   unfold uck.ABY ucF.ABY at*
   omega
  have time:MG J d.val*(q+h)<=T:=by
   have eq:MG J d.val*(q+h)+q*uck.ABY e.val=q*d.val+h*MG J d.val:=by
    have de:MG J d.val+uck.ABY e.val=d.val:=by
     unfold MG at*
     omega
    calc
     _=q*(MG J d.val+uck.ABY e.val)+h*MG J d.val:=by ring
     _=_:=by rw[de]
   have hk:=k.isLt
   change k.val<Cci q T J h d.val at hk
   unfold Cci at hk
   omega
  let dd:DPo w W s q T J t h:=⟨d,ws,sl,time⟩
  refine ⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val<T-MG J d.val*(q+h)+1-q*uck.ABY e.val
  rw[K7 q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro ⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
theorem SKt (w W s q T J t h:ℕ):
  Fintype.card (AJh w W s q T J t h)=
   ∑ e:Epm w W s J t,Cci q T J h e.1.val:=by
 rw[Fintype.card_congr (SKu w W s q T J t h),Fintype.card_sigma]
 simp only[Fintype.card_fin]
def DZJ (w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  C6A w W s J t k r b*Cci q T J h (k+(2*b+r))
theorem uf2 (w W s q T J t h:ℕ) (hw:1<w):
  Fintype.card (AJh w W s q T J t h)=DZJ w W s q T J t h:=by
 rw[SKt]
 let E:=(SDU w W s J t hw).trans (SDV w W s J t hw)
 have e (u:HSX w W s J t):
   ((E.symm u:Epm w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have eq:=Fintype.sum_equiv E.symm
  (fun u:HSX w W s J t=>Cci q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:Epm w W s J t=>Cci q T J h z.1.val) (fun u=>by rw[e])
 rw[<-eq]
 simp only[HSX,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold DZJ
 have inner (k r:ℕ):
   (∑ b:Fin (J/2+1),C6A w W s J t k r b.val*Cci q T J h (k+(2*b.val+r)))=
   ∑ b∈Finset.range (J/2+1),C6A w W s J t k r b*Cci q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=>C6A w W s J t k r b*Cci q T J h (k+(2*b+r))) _
 have middle (k:ℕ):
   (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
    C6A w W s J t k r.val b*Cci q T J h (k+(2*b+r.val)))=
   ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
    C6A w W s J t k r b*Cci q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=>∑ b∈Finset.range (J/2+1),
    C6A w W s J t k r b*Cci q T J h (k+(2*b+r))) _
 simp_rw[inner,middle]
 exact Fin.sum_univ_eq_sum_range
  (fun k:ℕ=>∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   C6A w W s J t k r b*Cci q T J h (k+(2*b+r))) (s+1)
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
open udH (AOD u0H JpV)
open ucF (MG)
open scoped BigOperators
def BTe (s J d:ℕ):=AOD s d+1-MG J d
private abbrev K3 (s J:ℕ):=
 {a:Fin (s+1) × Fin 2 × Fin (J/2+1)//
  a.1.val+a.2.1.val<=s/\2*a.2.2.val+a.2.1.val<=J}
private abbrev K6 (s J:ℕ):=Σ d:Fin (J+s+1),Fin (BTe s J d.val)
private def Mo (s J:ℕ) (hs:0<s):K3 s J ≃ K6 s J where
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
  have lo:MG J d<=k:=by unfold MG;dsimp[d];omega
  refine ⟨⟨d,?_⟩,⟨k-MG J d,?_⟩⟩
  .dsimp[d]
   omega
  .change k-MG J d<AOD s d+1-MG J d
   omega
 invFun a:=by
  let d:=a.1.val
  let k:=MG J d+a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=a.2.isLt
  change a.2.val<AOD s d+1-MG J d at hh
  have kt:k<=AOD s d:=by dsimp[k];omega
  obtain ⟨kd,kr⟩:=(u0H hs).mp kt
  change k+r<=s at kr
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r<=J:=by
   have h:d-J<=k:=by change MG J d<=k;dsimp[k];omega
   omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  let d:=k.val+r.val+2*i.val
  have hlo:MG J d<=k.val:=by
   have h:=p.2
   change 2*i.val+r.val<=J at h
   unfold MG
   dsimp[d]
   omega
  have he:MG J d+(k.val-MG J d)=k.val:=by omega
  have rr:=r.isLt
  apply Prod.ext
  .exact Fin.ext he
  .apply Prod.ext
   .apply Fin.ext
    change (d-(MG J d+(k.val-MG J d)))%2=r.val
    rw[he]
    dsimp[d]
    omega
   .apply Fin.ext
    change (d-(MG J d+(k.val-MG J d)))/2=i.val
    rw[he]
    dsimp[d]
    omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a
  let x:=MG J d.val+k.val
  have h:=k.isLt
  change k.val<AOD s d.val+1-MG J d.val at h
  have ht:x<=AOD s d.val:=by dsimp[x];omega
  have kh:=(u0H hs).mp ht
  have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  .exact Fin.ext e
  .apply (Fin.heq_ext_iff (congrArg (BTe s J) e)).mpr
   change x-MG J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
   rw[e]
   dsimp[x]
   omega
private theorem MT {M:Type} [AddCommMonoid M] (s J:ℕ) (f:ℕ->ℕ->ℕ->M):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=>∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
theorem Sk6 {M:Type} [AddCommMonoid M] (s J:ℕ) (hs:0<s) (f:ℕ->ℕ->M):
  (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
   if k+r<=s/\2*i+r<=J then f (k+r+2*i) k else 0)=
  ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (BTe s J d),f d (MG J d+k):=by
 classical
 rw[<-MT]
 have e:=Fintype.sum_equiv (Mo s J hs)
  (fun t:K3 s J=>f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:K6 s J=>f t.1.val (MG J t.1.val+t.2.val))
  (fun t=>by
   have hh:=t.property.2
   have h:MG J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)<=t.val.1.val:=by unfold MG;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
   change f d t.val.1.val=f d (MG J d+(t.val.1.val-MG J d))
   rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have yL:(∑ t:K3 s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)=
   ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
    if t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=>t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J)
   (fun t=>f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[yL] at e
 simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=>∑ k:Fin (BTe s J d),f d (MG J d+k)) (J+s+1)] at e
 have inner (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=>f d (MG J d+k)) (BTe s J d)
 simp_rw[inner] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped BigOperators
set_option maxHeartbeats 1800000
def EGJ (w MW J d k:ℕ):ℤ:=(w:ℤ)*d-k+MW*MG J d
def EVp (q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*MG J d
def AhM (w W s q T J MW h:ℕ) (Lg:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+Lg-EGJ w MW J (k+r+2*i) k)*EVp q T J h (k+r+2*i)
  else 0
private theorem M9 (w MW J k r i:ℕ) (hw:1<w):
  (CLq w MW J (k,r,i,0):ℤ)=EGJ w MW J (k+r+2*i) k:=by
 have w1:1<=w:=hw.le
 unfold CLq EGJ ABY
 push_cast [Nat.cast_sub w1]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
theorem ufl (w W s q T J MW h:ℕ) (hw:1<w)
  (LC:w*(J+s)+MW*s<=W) (DES:q*(J+s)+h*s<=T+1):
  AhM w W s q T J MW h 1<=2*(DZJ w W s q T J MW h:ℤ)/\
  2*(DZJ w W s q T J MW h:ℤ)<=AhM w W s q T J MW h 2:=by
 classical
 unfold AhM DZJ
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have bound (k r i:ℕ):
   (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+1-EGJ w MW J (k+r+2*i) k)*EVp q T J h (k+r+2*i)
    else 0)<=
    2*((C6A w W s J MW k r i:ℤ)*Cci q T J h (k+(2*i+r)))/\
   2*((C6A w W s J MW k r i:ℤ)*Cci q T J h (k+(2*i+r)))<=
    (if k+r<=s/\2*i+r<=J then
    ((W:ℤ)+2-EGJ w MW J (k+r+2*i) k)*EVp q T J h (k+r+2*i)
    else 0):=by
  by_cases valid:k+r<=s/\2*i+r<=J
  .let d:=k+r+2*i
   have K8:k+(2*i+r)=d:=by dsimp[d];omega
   have du:d<=J+s:=by dsimp[d];omega
   have eu:MG J d<=s:=by unfold MG;omega
   have Lx:k*(w-1)+r*w+2*i*w<=w*d:=by
    have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have L7:CLq w MW J (k,r,i,0)<=W:=by
    unfold CLq ABY
    rw[K8]
    simp only[mul_zero,add_zero]
    exact (Nat.add_le_add Lx le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left MW eu)).trans LC)
   have sl:q*d+h*MG J d<=T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans DES
   have s1:q*d<=T+1:=by omega
   have s2:h*MG J d<=T+1-q*d:=by omega
   have Kj:(Cci q T J h d:ℤ)=EVp q T J h d:=by
    unfold Cci EVp
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have K9:0<=EVp q T J h d:=by rw[<-Kj];exact Int.ofNat_zero_le _
   have N0:k+r<=s/\2*i+r<=J/\CLq w MW J (k,r,i,0)<=W:=
    ⟨valid.1,valid.2,L7⟩
   simp only[ite_eq_left valid,C6A,ite_eq_left N0,K8,Kj,<-mul_assoc]
   have Ls:=M9 w MW J k r i hw
   have rem:((W-CLq w MW J (k,r,i,0):ℕ):ℤ)=W-EGJ w MW J d k:=by
    rw[Nat.cast_sub L7,Ls]
   have a:((W:ℤ)+1-EGJ w MW J d k)<=2*((W-CLq w MW J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-CLq w MW J (k,r,i,0))/2+1:ℕ)<=((W:ℤ)+2-EGJ w MW J d k):=by
    omega
   exact ⟨mul_le_mul_of_nonneg_right a K9,mul_le_mul_of_nonneg_right b K9⟩
  .have off:¬(k+r<=s/\2*i+r<=J/\CLq w MW J (k,r,i,0)<=W):=
    fun h0=>valid ⟨h0.1,h0.2.1⟩
   simp[valid,C6A,off]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 .exact (bound k r i).1
 .exact (bound k r i).2
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open udH (AOD u0H)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def usn (s J d:ℕ):ℕ:=
 MG J d*BTe s J d+BTe s J d*(BTe s J d-1)/2
def uqr (w s J d:ℕ):ℕ:=
 w*d*BTe s J d-usn s J d
def ukP (w s J d:ℕ):Fin 8->ℕ:=
 let n:=BTe s J d
 let e:=MG J d
 let c:=uqr w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def PU (w s J len:ℕ):Fin 8->ℕ:=
 ∑ d∈Finset.range len,ukP w s J d
private theorem L6 (s J d:ℕ):
  (∑ k∈Finset.range (BTe s J d),(MG J d+k))=usn s J d:=by
 unfold usn
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (BTe s J d) (MG J d)]
private theorem Md (w s J d:ℕ) (hw:1<=w) (hs:0<s):
  usn s J d<=w*d*BTe s J d:=by
 rw[<-L6]
 calc
  _<=∑ _k∈Finset.range (BTe s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k hk
   have hi:=Finset.mem_range.mp hk
   unfold BTe at hi
   have kt:MG J d+k<=AOD s d:=by omega
   exact ((u0H hs).mp kt).1.trans (Nat.le_mul_of_pos_left _ hw)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
theorem Si8 (w W s q T J MW h:ℕ) (a:ℤ) (hw:1<=w) (hs:0<s):
  AhM w W s q T J MW h a=
  ∑ d∈Finset.range (J+s+1),
   (((W:ℤ)+a)*BTe s J d-uqr w s J d-(MW:ℤ)*MG J d*BTe s J d)*
    EVp q T J h d:=by
 unfold AhM
 rw[Sk6 s J hs
  (fun d k=>((W:ℤ)+a-EGJ w MW J d k)*EVp q T J h d)]
 apply Finset.sum_congr rfl
 intro d _
 rw[<-Finset.sum_mul]
 congr 1
 have idx:=congrArg (fun z:ℕ=>(z:ℤ)) (L6 s J d)
 push_cast at idx
 have up:=Md w s J d hw hs
 have C:(uqr w s J d:ℤ)=
   (w:ℤ)*d*BTe s J d-usn s J d:=by
  unfold uqr
  push_cast [Nat.cast_sub up]<;>rfl
 rw[C,<-idx]
 unfold EGJ
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
theorem ufm (w W s q T J MW h:ℕ) (a:ℤ) (hw:1<=w) (hs:0<s):
  let M:=PU w s J (J+s+1)
  AhM w W s q T J MW h a=
   ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
    ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
    MW*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by
 rw[Si8 w W s q T J MW h a hw hs]
 dsimp only[PU]
 simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 simp[ukP,EVp]
 ring
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (AOD)
open ucF (MG)
def FC9 (w n:ℤ):Fin 8->ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private theorem L8 (w s J d:ℕ) (hw:1<=w) (hs:d<=s) (hj:d<=J)
  (i:Fin 8):
  24*((ukP w s J d i:ℕ):ℤ)=
   FC9 w ((d:ℤ)+1) i-FC9 w d i:=by
 have Bdl:MG J d=0:=Nat.sub_eq_zero_of_le hj
 have width:BTe s J d=d+1:=by
  simp[BTe,AOD,min_eq_right hs,not_lt.mpr hs,Bdl]
 have indices:usn s J d=d*(d+1)/2:=by
  simp[usn,Bdl,width,Nat.mul_comm]
 have LP:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have HXe:d*(d+1)/2<=w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
 have charge:2*(uqr w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold uqr
  rw[width,indices,Nat.cast_sub HXe]
  push_cast
  have hh:=congrArg (fun k:ℕ=>(k:ℤ)) LP
  push_cast at hh
  linear_combination -hh
 fin_cases i<;>simp[ukP,FC9,width,Bdl]<;>
  first | (ring<;>done) | (linear_combination 12*charge<;>done) | linear_combination 12*(d:ℤ)*charge
theorem ReL (w s J n:ℕ) (hw:1<=w) (hs:n<=s+1) (hj:n<=J+1)
  (i:Fin 8):
  24*((PU w s J n i:ℕ):ℤ)=FC9 w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[PU,FC9]
 | succ n ih=>
  have step:=L8 w s J n hw (by omega) (by omega) i
  have prev:=ih (by omega) (by omega)
  have ABc:PU w s J (n+1)=PU w s J n+ukP w s J n:=by
   simp[PU,Finset.sum_range_succ]
  rw[ABc,Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[step,prev]
theorem uel (w s J n:ℕ) (hw:1<=w) (hs:n<=s+1) (hj:n<=J+1)
  (v:Fin 8->ℕ) (hv:∀ i,FC9 w n i=24*(v i:ℤ)):
  PU w s J n=v:=by
 funext i
 have both:=ReL w s J n hw hs hj i
 rw[hv i] at both
 exact_mod_cast (by linarith only[both]:(PU w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (AOD)
open ucF (MG)
def HTa (w d e n:ℤ):Fin 8->ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
theorem OTS (w s J d:ℕ) (hw:1<=w) (i:Fin 8):
  2*((ukP w s J d i:ℕ):ℤ)=
   HTa w d (MG J d) (BTe s J d) i:=by
 let n:=BTe s J d
 let e:=MG J d
 have top:AOD s d<=d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have N4:e<=d:=Nat.sub_le _ _
 have vK:n+e<=d+1:=by unfold n BTe e;omega
 have tri:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=>decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have LI:usn s J d<=w*d*n:=by
  change e*n+n*(n-1)/2<=w*d*n
  by_cases zero:n=0
  .simp[zero]
  have N2:e+(n-1)<=d:=by omega
  have upper:=Nat.mul_le_mul_right n N2
  have ABc:=Nat.mul_le_mul_right (d*n) hw
  calc
   e*n+n*(n-1)/2<=e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _<=d*n:=by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
   _<=w*d*n:=by simpa only [Nat.one_mul,Nat.mul_assoc] using ABc
 have charge:2*(uqr w s J d:ℤ)=
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-usn s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub LI]
  simp only[usn,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ)))=
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases hz:n=0
  .simp[hz]
  have hh:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=>(k:ℤ)) tri
   simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1<=n),Nat.cast_one] using H
  linear_combination -hh
 dsimp only[e,n] at charge
 fin_cases i<;>simp[ukP,HTa]<;>
  first | (ring<;>done) | (linear_combination charge<;>done) |
   (linear_combination (d:ℤ)*charge<;>done) | linear_combination (MG J d:ℤ)*charge
def DmZ (f:ℤ->ℤ) (k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0)+
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0)+
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def C6a (w d e n ds es ns x:ℤ):Fin 8->ℤ:=
 HTa w (d+ds*x) (e+es*x) (n+ns*x)
private theorem L5 (w d e n ds es ns k:ℤ) (i:Fin 8):
  DmZ (fun x=>C6a w d e n ds es ns x i) (k+1)=
  DmZ (fun x=>C6a w d e n ds es ns x i) k+24*C6a w d e n ds es ns k i:=by
 fin_cases i<;>simp[DmZ,C6a,HTa]<;>ring
theorem MuO (w s J d j:ℕ) (b e n es ns:ℤ) (i:Fin 8) (hw:1<=w)
  (hd:(d:ℤ)=b+2*j) (he:(MG J d:ℤ)=e+es*j)
  (hn:(BTe s J d:ℤ)=n+ns*j):
  2*((ukP w s J d i:ℕ):ℤ)=C6a w b e n 2 es ns j i:=by
 rw[OTS w s J d hw i]
 unfold C6a
 rw[<-hd,<-he,<-hn]
theorem IbT (w s J a:ℕ):
  PU w s J (a+1)=PU w s J a+ukP w s J a:=by
 simp[PU,Finset.sum_range_succ]
theorem OUK (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ) (i:Fin 8)
  (h0:∀ j<k,2*((ukP w s J (a+2*j) i:ℕ):ℤ)=
   C6a w a e0 n0 2 es ns j i)
  (h1:∀ j<k,2*((ukP w s J (a+2*j+1) i:ℕ):ℤ)=
   C6a w ((a:ℤ)+1) e1 n1 2 es ns j i):
  48*((PU w s J (a+2*k) i:ℕ):ℤ)=
  48*((PU w s J a i:ℕ):ℤ)+
   DmZ (fun j=>C6a w a e0 n0 2 es ns j i) k+
   DmZ (fun j=>C6a w ((a:ℤ)+1) e1 n1 2 es ns j i) k:=by
 induction k with
 | zero=>simp[DmZ]
 | succ k ih=>
  have base:=ih (fun j h=>h0 j (by omega)) (fun j h=>h1 j (by omega))
  have Lo:=h0 k (by omega)
  have Lw:=h1 k (by omega)
  have LL:=L5 w a e0 n0 2 es ns k i
  have LR:=L5 w ((a:ℤ)+1) e1 n1 2 es ns k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,IbT,Pi.add_apply,Nat.cast_add,
   IbT w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[base,Lo,Lw,LL,LR]
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
theorem udB (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ)
  (hw:1<=w) (v0 v1:Fin 8->ℕ) (ATm:PU w s J a=v0)
  (h0:∀ j<k,(ucF.MG J (a+2*j):ℤ)=e0+es*j/\
   (BTe s J (a+2*j):ℤ)=n0+ns*j)
  (h1:∀ j<k,(ucF.MG J (a+2*j+1):ℤ)=e1+es*j/\
   (BTe s J (a+2*j+1):ℤ)=n1+ns*j)
  (hv:∀ i,48*(v0 i:ℤ)+DmZ (fun j=>C6a w a e0 n0 2 es ns j i) k+
   DmZ (fun j=>C6a w ((a:ℤ)+1) e1 n1 2 es ns j i) k=48*(v1 i:ℤ)):
  PU w s J (a+2*k)=v1:=by
 funext i
 have h:=OUK w s J a k e0 n0 e1 n1 es ns i
  (fun j hj=>MuO _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
  (fun j hj=>MuO _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
 rw[ATm,hv i] at h
 exact_mod_cast (by linarith only[h]:(PU w s J (a+2*k) i:ℤ)=(v1 i:ℤ))
def FyD (p:Fin 8->Bool):Bool:=p 0&&p 1&&p 2&&p 3&&p 4&&p 5&&p 6&&p 7
private theorem K2 {p:Fin 8->Bool} (h:FyD p=true) (i:Fin 8):p i=true:=by
 unfold FyD at h;simp only[Bool.and_eq_true] at h
 fin_cases i<;>simp_all
def LWU (w s J n:ℕ) (v:Fin 8->ℕ):Bool:=
 Nat.ble 1 w&&Nat.ble n (s+1)&&Nat.ble n (J+1)&&FyD fun i=>FC9 w n i==24*(v i:ℤ)
theorem AGC {w s J n:ℕ} {v:Fin 8->ℕ} (h:LWU w s J n v=true):PU w s J n=v:=by
 unfold LWU at h;simp only[Bool.and_eq_true,Nat.ble_eq] at h
 exact uel w s J n h.1.1.1 h.1.1.2 h.1.2 v (fun i=>beq_iff_eq.mp (K2 h.2 i))
def LRL (w s J a n:ℕ) (v0 v1:Fin 8->ℕ):Bool:=
 (n==a+1)&&FyD fun i=>v0 i+ukP w s J a i==v1 i
theorem AG9 {w s J a n:ℕ} {v0 v1:Fin 8->ℕ} (ATm:PU w s J a=v0)
  (h:LRL w s J a n v0 v1=true):PU w s J n=v1:=by
 unfold LRL at h;simp only[Bool.and_eq_true,beq_iff_eq] at h
 funext i;rw[h.1,IbT,ATm,Pi.add_apply];exact beq_iff_eq.mp (K2 h.2 i)
def LWR (w s J a n:ℕ) (v0 v1:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let n0:ℤ:=(s:ℤ)+1-(p:ℤ);let n1:ℤ:=(s:ℤ)+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble s a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+1)&&
 FyD fun i=>48*(v0 i:ℤ)+DmZ (fun j=>C6a w a 0 n0 2 0 0 j i) k+
  DmZ (fun j=>C6a w ((a:ℤ)+1) 0 n1 2 0 0 j i) k==48*(v1 i:ℤ)
theorem AGB {w s J a n:ℕ} {v0 v1:Fin 8->ℕ} (ATm:PU w s J a=v0)
  (h:LWR w s J a n v0 v1=true):PU w s J n=v1:=by
 unfold LWR at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,han⟩,Dbn⟩,hnJ⟩,hv⟩:=h
 have K4:a+2*((n-a)/2)=n:=by omega
 rw[<-K4]
 apply udB w s J a ((n-a)/2) 0 ((s:ℤ)+1-(((a-s)%2:ℕ):ℤ)) 0 ((s:ℤ)+(((a-s)%2:ℕ):ℤ)) 0 0 hw v0 v1 ATm
 .intro j hj;constructor<;>simp only[BTe,udH.AOD,ucF.MG]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[BTe,udH.AOD,ucF.MG]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (K2 hv i)
def LWS (w s J a n:ℕ) (v0 v1:Fin 8->ℕ):Bool:=
 let k:=(n-a)/2;let p:=(a-s)%2
 let e0:ℤ:=(a:ℤ)-J;let e1:ℤ:=e0+1
 let n0:ℤ:=(J:ℤ)+s+1-a-(p:ℤ);let n1:ℤ:=(J:ℤ)+s-1-a+(p:ℤ)
 Nat.ble 1 w&&Nat.ble 1 s&&Nat.ble (s+1) a&&Nat.ble J a&&Nat.ble a n&&((n-a)%2==0)&&Nat.ble n (J+s+1)&&
 FyD fun i=>48*(v0 i:ℤ)+DmZ (fun j=>C6a w a e0 n0 2 2 (-2) j i) k+
  DmZ (fun j=>C6a w ((a:ℤ)+1) e1 n1 2 2 (-2) j i) k==48*(v1 i:ℤ)
theorem AI6 {w s J a n:ℕ} {v0 v1:Fin 8->ℕ} (ATm:PU w s J a=v0)
  (h:LWS w s J a n v0 v1=true):PU w s J n=v1:=by
 unfold LWS at h;dsimp only at h
 simp only[Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨hw,hs1⟩,hsa⟩,hJa⟩,han⟩,Dbn⟩,hnJs⟩,hv⟩:=h
 have K4:a+2*((n-a)/2)=n:=by omega
 rw[<-K4]
 apply udB w s J a ((n-a)/2) ((a:ℤ)-J) ((J:ℤ)+s+1-a-(((a-s)%2:ℕ):ℤ)) ((a:ℤ)-J+1) ((J:ℤ)+s-1-a+(((a-s)%2:ℕ):ℤ)) 2 (-2) hw v0 v1 ATm
 .intro j hj;constructor<;>simp only[BTe,udH.AOD,ucF.MG]<;>(try split_ifs)<;>omega
 .intro j hj;constructor<;>simp only[BTe,udH.AOD,ucF.MG]<;>(try split_ifs)<;>omega
 .intro i;exact beq_iff_eq.mp (K2 hv i)
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.ubt
section
open ubi ubw uf8 ucz unw urJ ueS uf4
def LWT (m s A B:ℕ):Bool:=fmR m s==A&&fmL m s==B
theorem O3 {m s A B:ℕ} (h:LWT m s A B=true):
  Qc m s=A/\Sv m s=B:=by
 unfold LWT at h;simp only[Bool.and_eq_true,beq_iff_eq] at h
 exact ubs m s A B h.1 h.2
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
theorem urR {w W WF s q T H J:ℕ}
  (hw:1<w) (hs:1<=s)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (u:Ajn K w W s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (AjB:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
  (ABd:∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (m i))
  (Buh:∀ r,∀ l<br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s ->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (L:E->AEG K)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (CWg:∀ r,BW5 (localized (x (ex r)) (y (ex r)) fc)
   ((X:AEG K)^(er r)) (L r) (be r) (ug8.A4t (x (ex r)) (y (ex r)) u)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0<w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Cjl:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have BSt (i:I):Asn Q (x i) (y i) (ALw (m i) (k i) s):=by
  change Asn (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (A4u q (T-H)) (v i)) (heq ▸ Cjl) (ord i) (ABd i)
  simpa only [G,source,ALw] using p
 have regOrd (r:R):Asn Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [ALw,AsU r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using BSt (reg r)
 have loc (i:I) (hi:i∈AZg):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ AjB (regOrd r) (Buh r)
  rintro ⟨a,h⟩
  exact AsA r (by simp[yN,h])
 obtain ⟨AkO,XC,BCL,_,captures⟩:=Rk3 hw hs x y reg ex k m b br be er
  Ya fc F heq height irr slope inv Uu ord AsU AsA u v proper AjB ABd Buh L BTn CWg
 obtain ⟨Q',qn,eq⟩:=CRK x AZg depth Q proper loc
 have ln:=Dn2 x AZg depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at AjB
  rw[eq,natDegree_mul ln qn] at AjB
  omega
 have weight:Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1)):=by
  have h:Vi Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s A5d Gw (by simpa using hwf)
  rw[eq,uwM _ _ _ ln qn,FW5,add_comm] at h
  exact h
 refine ⟨Q',AkO,qn,qp,XC,u8K Q _ Q' proper eq _ BCL,weight,?_,?_⟩
 .intro i
  have hr:=GBe x AZg depth i (y i) Q Q' qn eq
  have ho:ALw (m i) (k i) s<=YJ Q (x i) (y i):=
   (CRI proper _ _ _).mp (BSt i)
  omega
 .intro z hz P AGy pd onF agree load
  have Hen:W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈AGy
   .simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   .simp only[ite_eq_right h,ite_eq_right (fun e=>h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF Hen
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (FFA x AZg depth z P)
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
private theorem MZ (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem upP {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (Aua E s JB T H be)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE E s JB T H be db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,Bkh,ABd,rtests,etests⟩:=SMk hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>MZ (er i) (er5 i)) hL AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 exact urR hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord AsU AsA u v proper bound ABd rtests L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw uck ucz
open ucK ueS ubo ukq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
theorem udb (m s q T:ℕ) (vK:q*(s+2*m)<=T+1):
  Fintype.card (sS m s q T)+q*Sv m s=Qc m s*(T+1):=by
 have card:Fintype.card (sS m s q T)=
   ∑ e:AAY m s,(T+1-q*A1d e.val):=by
  simp only[sS,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Fintype.card_fin _
 rw[<-ICG,card]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _=∑ _e:AAY m s,(T+1):=by
   apply Finset.sum_congr rfl
   intro e _
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (unw.ICF m s e)).trans vK)
  _=_:=by simp[nsmul_eq_mul,u3v,MuM,Nat.cast_id]
def AEF (m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.udH
namespace ProximityPrize.SubmissionBinaryLower.UgZCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure SG where
  b:ℕ
  s:ℕ
  r:ℕ
  t:ℕ
  e:ℕ
  J:ℕ
  CZy:ℕ
  pWt:ℕ
  BSu:ℕ
  aux1:ℕ
  CHI:ℕ
  CHX:ℕ
  DEl:Bool
  oH:ℕ
  C6T:ℕ
  q1:AQc
  q2:AQc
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
  AsP:ℕ
  AsO:ℕ
  Cyj:ℕ
  Cyc:ℕ
  Ftb:ℕ
  FsC:ℕ
  GeY:ℕ
  Gco:ℕ
  GeZ:ℕ
  Gcp:ℕ
  DF1:ℕ
  DFm:ℕ
  Gea:ℕ
  Gcq:ℕ
  DF2:ℕ
  DFn:ℕ
  DF3:ℕ
  DFo:ℕ
def SG.pw (c:SG) (q:ℕ):AQc:=if q=1 then c.q1 else c.q2
def SG.regFee (c:SG):ℕ:=AEF (c.b+c.r) c.s c.r c.J
def SG.ufrV (c:SG):ℤ:=
  (2*((c.s:ℤ)+1)*c.e+(c.C6T:ℤ)*c.e*((c.e:ℤ) -1))/2
def SG.uf7V (c:SG):ℤ:=
  let s:ℤ:=c.s;let JB:ℤ:=c.J+c.s;let e:ℤ:=c.e;let st:ℤ:=c.C6T
  (6*(s+1)*(JB+1)*e+
   3*(st*(JB+1)+7*(s+1))*(e*(e -1))+
   7*st*(e*(e -1)*(2*e -1)))/6
noncomputable def AH6 {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
  Finset.univ.filter fun i:I=>f.k i=2/\ yY f i
noncomputable def SG.weight (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):ℕ:=
  2*(c.b*A+c.r*(regular f).card+c.t*(three f).card+c.e*(AH6 f).card) -1
noncomputable def SG.lH (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
  c.b+(if i∈regular f then c.r else 0)+(if i∈three f then c.t else 0)+(if i∈AH6 f then c.e else 0)
noncomputable def SG.AOV (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I):ℕ:=
  (if i∈regular f then c.r else 0)+(if i∈AH6 f then c.e else 0)
def SG.AA7 (c:SG) (n₀ LG Lc E:ℤ):ℤ:=
  ((2*(c.b*1476660+c.r*2097152) -1:ℕ):ℤ) -
   2*(c.r:ℤ)*(n₀+LG)+(2*(c.t:ℤ) -2*c.r)*Lc+(2*(c.e:ℤ) -2*c.r)*E
def SG.tW (c:SG) (q T H m k:ℕ):ℤ:=
  (Qc m c.s:ℤ)*(T+1) -q*(Sv m c.s) -
   ((Qc (m -k) (c.s -1):ℤ)*((T:ℤ) -H+1) -q*(Sv (m -k) (c.s -1)))
def SG.pcVal (rkS lmS rkC lmC:ℕ) (q T H:ℤ):ℤ:=
  (rkS:ℤ)*(T+1) -q*lmS -((rkC:ℤ)*(T -H+1) -q*lmC)
def SG.AgX (c:SG) (q h:ℕ) (W MW:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  (W+1)*((T+1)*c.mS0 -q*c.mS1 -h*c.mS2) -
   (T+1)*c.mS3+q*c.mS4+h*c.mS5 -
   MW*((T+1)*c.mS2 -q*c.mS6 -h*c.mS7)
def SG.AgV (c:SG) (q H h:ℕ) (W WF MW:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  (W -WF+2)*((T -H+1)*c.mC0 -q*c.mC1 -h*c.mC2) -
   (T -H+1)*c.mC3+q*c.mC4+h*c.mC5 -
   MW*((T -H+1)*c.mC2 -q*c.mC6 -h*c.mC7)
def SG.groupedDebtVal (c:SG) (q H:ℕ) (n₀ LG Lc ABk nX:ℤ):ℤ:=
  let T:ℤ:=c.aux1*q
  let pc0:=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H
  let pc1:=SG.pcVal c.AsP c.AsO c.Ftb c.FsC q T H
  let K5:=SG.pcVal c.GeY c.Gco c.GeZ c.Gcp q T H
  let pcR:=SG.pcVal c.DF1 c.DFm c.Gea c.Gcq q T H
  let pc3:=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q T H
  n₀*pc0+LG*pc1+nX*K5+ABk*pcR+Lc*pc3+
   ABk*((c.regFee:ℤ)*(T+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))+
   nX*(2*c.ufrV*(T+1)+c.uf7V*H)
def SG.ACW (c:SG) (q H h:ℕ) (t n₀ LG Lc E MW:ℤ):ℤ:=
  let W:=c.AA7 n₀ LG Lc E
  c.AgX q h W MW -c.AgV q H h W (t+5242874) MW -
   2*c.groupedDebtVal q H n₀ LG Lc (2097152 -n₀ -LG -Lc -E) E
def SG.udx (c:SG) (q:ℕ) (t n₀ LG Lc E MW:ℤ):Prop:=
  1048575*((c.J:ℤ)+c.s)+c.s*MW<=c.AA7 n₀ LG Lc E/\
  1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW<=c.AA7 n₀ LG Lc E -(t+5242874)/\
  0<c.ACW q (5*q) 0 t n₀ LG Lc E MW/\
  0<c.ACW q (42*q) 0 t n₀ LG Lc E MW/\
  0<c.ACW q (42*q) (37*q) t n₀ LG Lc E MW
def SG.rmCoeffs (c:SG) (q H h:ℕ):ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ:=
  let T:ℤ:=c.aux1*q
  let sA:ℤ:=(T+1)*c.mS0 -q*c.mS1 -h*c.mS2
  let sB:ℤ:= -((T+1)*c.mS3)+q*c.mS4+h*c.mS5
  let EOX:ℤ:= -((T+1)*c.mS2 -q*c.mS6 -h*c.mS7)
  let cA:ℤ:=(T -H+1)*c.mC0 -q*c.mC1 -h*c.mC2
  let cB:ℤ:= -((T -H+1)*c.mC3)+q*c.mC4+h*c.mC5
  let ELw:ℤ:= -((T -H+1)*c.mC2 -q*c.mC6 -h*c.mC7)
  let w0:ℤ:=((2*(c.b*1476660+c.r*2097152) -1:ℕ):ℤ)
  let wR:ℤ:= -(2*(c.r:ℤ))
  let w3:ℤ:=2*(c.t:ℤ) -2*c.r
  let wE:ℤ:=2*(c.e:ℤ) -2*c.r
  let dA:ℤ:=sA -cA
  let pc0:=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q T H
  let pc1:=SG.pcVal c.AsP c.AsO c.Ftb c.FsC q T H
  let K5:=SG.pcVal c.GeY c.Gco c.GeZ c.Gcp q T H
  let pcR:=SG.pcVal c.DF1 c.DFm c.Gea c.Gcq q T H
  let pc3:=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q T H
  let C2d:ℤ:=pcR+((c.regFee:ℤ)*(T+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))
  let M5:ℤ:=K5+(2*c.ufrV*(T+1)+c.uf7V*H)
  let kC:=sA+sB -cA*(2 -5242874) -cB+dA*w0 -2*(2097152*C2d)
  let kT:=cA
  let kN0:=dA*wR -2*(pc0 -C2d)
  let kN1:=dA*wR -2*(pc1 -C2d)
  let kN3:=dA*w3 -2*(pc3 -C2d)
  let kE:=dA*wE -2*(M5 -C2d)
  let Cfo:=EOX -ELw
  (kC,kT,kN0,kN1,kN3,kE,Cfo)
theorem GRO (c:SG) (q H h:ℕ) (t n₀ LG Lc E MW:ℤ):
    let v:=c.rmCoeffs q H h
    c.ACW q H h t n₀ LG Lc E MW=
      v.1+v.2.1*t+v.2.2.1*n₀+v.2.2.2.1*LG+v.2.2.2.2.1*Lc+
      v.2.2.2.2.2.1*E+v.2.2.2.2.2.2*MW:=by
  dsimp only [SG.ACW,SG.AgX,SG.AgV,SG.groupedDebtVal,SG.AA7,SG.rmCoeffs]
  ring
def SG.checkRM (c:SG) (q H h:ℕ) (kC kT k0 k1 k3 kE Cfo:ℤ):Bool:=
  let v:=c.rmCoeffs q H h
  v.1==kC && v.2.1==kT && v.2.2.1==k0 && v.2.2.2.1==k1 &&
  v.2.2.2.2.1==k3 && v.2.2.2.2.2.1==kE && v.2.2.2.2.2.2==Cfo
theorem UH {c:SG} {q H h:ℕ} {kC kT k0 k1 k3 kE Cfo:ℤ}
    (AM9:c.checkRM q H h kC kT k0 k1 k3 kE Cfo=true)
    (t n₀ LG Lc E MW:ℤ):
    c.ACW q H h t n₀ LG Lc E MW=
      kC+kT*t+k0*n₀+k1*LG+k3*Lc+kE*E+Cfo*MW:=by
  unfold SG.checkRM at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩:=AM9
  have heq:=GRO c q H h t n₀ LG Lc E MW
  dsimp only at heq
  rw [h1,h2,h3,h4,h5,h6,h7] at heq
  exact heq
def SG.awCoeffs (c:SG):ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ:=
  let w0:ℤ:=((2*(c.b*1476660+c.r*2097152) -1:ℕ):ℤ)
  (1048575*((c.J:ℤ)+c.s),c.s,1048575*((c.J:ℤ)+c.s -5),(c.s:ℤ) -1,
   w0, -(2*(c.r:ℤ)),2*(c.t:ℤ) -2*c.r,2*(c.e:ℤ) -2*c.r)
def SG.checkAW (c:SG) (l1 s1 l2 s2 w0 wR w3 wE:ℤ):Bool:=
  let v:=c.awCoeffs
  v.1==l1 && v.2.1==s1 && v.2.2.1==l2 && v.2.2.2.1==s2 &&
  v.2.2.2.2.1==w0 && v.2.2.2.2.2.1==wR && v.2.2.2.2.2.2.1==w3 && v.2.2.2.2.2.2.2==wE
theorem AVy {c:SG} {l1 s1 l2 s2 w0 wR w3 wE:ℤ}
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wE=true) (n₀ LG Lc E MW:ℤ)
    (h:l1+s1*MW<=w0+wR*(n₀+LG)+w3*Lc+wE*E):
    1048575*((c.J:ℤ)+c.s)+c.s*MW<=c.AA7 n₀ LG Lc E:=by
  unfold SG.checkAW at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,_⟩,_⟩,h5⟩,h6⟩,h7⟩,h8⟩:=AM9
  have h1':1048575*((c.J:ℤ)+c.s)+c.s*MW -c.AA7 n₀ LG Lc E=
      c.awCoeffs.1+c.awCoeffs.2.1*MW -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+LG)+
       c.awCoeffs.2.2.2.2.2.2.1*Lc+c.awCoeffs.2.2.2.2.2.2.2*E):=by
    dsimp only [SG.awCoeffs,SG.AA7];ring
  rw [h1,h2,h5,h6,h7,h8] at h1';linarith
theorem AVz {c:SG} {l1 s1 l2 s2 w0 wR w3 wE:ℤ}
    (AM9:c.checkAW l1 s1 l2 s2 w0 wR w3 wE=true) (t n₀ LG Lc E MW:ℤ)
    (h:l2+s2*MW<=w0+wR*(n₀+LG)+w3*Lc+wE*E -(t+5242874)):
    1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW<=c.AA7 n₀ LG Lc E -(t+5242874):=by
  unfold SG.checkAW at AM9
  simp only [Bool.and_eq_true,beq_iff_eq] at AM9
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩:=AM9
  have h1':1048575*((c.J:ℤ)+c.s -5)+((c.s:ℤ) -1)*MW -(c.AA7 n₀ LG Lc E -(t+5242874))=
      c.awCoeffs.2.2.1+c.awCoeffs.2.2.2.1*MW -
      (c.awCoeffs.2.2.2.2.1+c.awCoeffs.2.2.2.2.2.1*(n₀+LG)+
       c.awCoeffs.2.2.2.2.2.2.1*Lc+c.awCoeffs.2.2.2.2.2.2.2*E -(t+5242874)):=by
    dsimp only [SG.awCoeffs,SG.AA7];ring
  rw [h3,h4,h5,h6,h7,h8] at h1';linarith
def SG.checksOk (c:SG):Bool:=
  decide (
    1<=c.b/\ 2<=c.s/\ 5<=c.J/\ 5<=c.J+c.s/\
    2<=c.b+c.e/\ 2<=c.b+c.r/\ 3<=c.b+c.t/\
    42<=c.aux1/\
    5671550<=2*(c.b*1476660) -1/\
    c.J+43*c.s<=c.aux1/\
    c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1/\
    c.aux1+c.s*42<=c.CHI/\
    2*(c.b+c.r)<=c.J+c.s/\ c.r<=c.b+c.r/\
    (c.DEl=false \/c.J+4*c.s<=c.aux1)/\
    c.J+4*c.s<=c.CZy/\
    2*(c.b*1476660+max (289412*c.e) (96470*c.t+2*c.e)) -1+c.s*4622976<=c.pWt/\
    2*c.e*289412+c.s*82994<=c.BSu+1
  )
structure Cert (c:SG) where
  F1x:PU 1048575 c.s c.J (c.J+c.s+1)=![c.mS0,c.mS1,c.mS2,c.mS3,c.mS4,c.mS5,c.mS6,c.mS7]
  F1w:PU 1048575 (c.s -1) (c.J -4) ((c.J -4)+(c.s -1)+1)=![c.mC0,c.mC1,c.mC2,c.mC3,c.mC4,c.mC5,c.mC6,c.mC7]
  FnG:uhe.A1e c.b c.CZy c.pWt c.BSu 1 (c.CHI*1) (c.CHX*1) c.q1=true
  FnH:uhe.A1e c.b c.CZy c.pWt c.BSu 2 (c.CHI*2) (c.CHX*2) c.q2=true
  EeI:c.DEl=false \/ubo.usd (c.b+c.r) c.s c.r c.J=6*c.oH
  RI:c.checksOk=true
  CRd:Qc c.b c.s=c.AsP/\ Sv c.b c.s=c.AsO
  EH0:Qc c.b (c.s -1)=c.Cyj/\ Sv c.b (c.s -1)=c.Cyc
  HaE:Qc (c.b -1) (c.s -1)=c.Ftb/\ Sv (c.b -1) (c.s -1)=c.FsC
  HaF:Qc (c.b+c.e) c.s=c.GeY/\ Sv (c.b+c.e) c.s=c.Gco
  HaG:Qc (c.b+c.e -2) (c.s -1)=c.GeZ/\ Sv (c.b+c.e -2) (c.s -1)=c.Gcp
  EH1:Qc (c.b+c.r) c.s=c.DF1/\ Sv (c.b+c.r) c.s=c.DFm
  HaH:Qc (c.b+c.r -2) (c.s -1)=c.Gea/\ Sv (c.b+c.r -2) (c.s -1)=c.Gcq
  EH2:Qc (c.b+c.t) c.s=c.DF2/\ Sv (c.b+c.t) c.s=c.DFn
  EH3:Qc (c.b+c.t -3) (c.s -1)=c.DF3/\ Sv (c.b+c.t -3) (c.s -1)=c.DFo
private theorem DeL:A=1476660:=rfl
private theorem CHM:0<1476660:=by decide+kernel
private theorem Erx:(wY -1:ℕ)=1048574:=by decide+kernel
private theorem B6k:1<wY:=by decide+kernel
theorem ue9 {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):
    (AH6 f).card=(uc1.BO0 f).card:=rfl
theorem ud4 {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q):
    (AH6 f).card=VF f:=by
  classical
  let B:=Finset.univ.filter (fun i:I=>f.k i=2)
  have eq:=Finset.card_filter_add_card_filter_not (s:=B) (yY f)
  have s:B.filter (fun i=>¬yY f i)=regular f:=by unfold B regular;rw [Finset.filter_filter]
  have e:B.filter (yY f)=AH6 f:=by unfold B AH6;rw [Finset.filter_filter]
  rw [s,e] at eq
  have hec:VF f=B.card -(regular f).card:=rfl
  omega
theorem ErC (c:SG):
    (∑ i∈Finset.range c.e,((c.s:ℤ)+c.C6T*i+1))=c.ufrV:=by
  have h:2*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.C6T*i+1))=
      2*((c.s:ℤ)+1)*c.e+(c.C6T:ℤ)*c.e*((c.e:ℤ) -1):=by
    induction c.e with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih];push_cast;ring
  unfold SG.ufrV
  exact (Int.ediv_eq_of_eq_mul_right (by decide:(2:ℤ) ≠ 0) (by rw [mul_comm,h];ring)).symm
theorem ErB (c:SG):
    (∑ i∈Finset.range c.e,((c.s:ℤ)+c.C6T*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=c.uf7V:=by
  have h:6*(∑ i∈Finset.range c.e,((c.s:ℤ)+c.C6T*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1))=
      6*((c.s:ℤ)+1)*(((c.J:ℤ)+c.s)+1)*c.e+
      3*((c.C6T:ℤ)*(((c.J:ℤ)+c.s)+1)+7*((c.s:ℤ)+1))*(c.e*((c.e:ℤ) -1))+
      7*(c.C6T:ℤ)*(c.e*((c.e:ℤ) -1)*(2*c.e -1)):=by
    induction c.e with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih];push_cast;ring
  unfold SG.uf7V;dsimp only
  exact (Int.ediv_eq_of_eq_mul_right (by decide:(6:ℤ) ≠ 0) (by rw [mul_comm,h];ring)).symm
theorem LFU (c:SG) (A96:c.C6T=3) (hJs:2<=c.J+c.s) (n T H:ℕ) (ht:H<=T):
    (Fintype.card (Aua (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) -
     Fintype.card (AyE (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2))<=
     n*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
  have single:
      (∑ i:Fin c.e,(((EHW c.s (c.J+c.s) T H i.val).card:ℤ) -(EHp c.s (c.J+c.s) T H 2 i.val).card))<=
      2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
    have ACa:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H))=
        2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
      have A4x:(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H))=
          (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1))+
          (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+3*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
        rw [Finset.mul_sum,Finset.mul_sum, <-Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro i _;ring
      have hu1:=ErC c;have hu2:=ErB c;rw [A96] at hu1 hu2
      push_cast at hu1 hu2;rw [A4x,hu1,hu2];ring
    rw [<-ACa, <-Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum;intro i _
    unfold EHW EHp;rw [BMC,BMC]
    have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
    have h2:2<=c.J+c.s+5*i.val:=hJs.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
    have nn:0<=((c.s:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
    nlinarith only [nn]
  have hr:(Fintype.card (Aua (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.e,((EHW c.s (c.J+c.s) T H i.val).card:ℤ)):=by
    simp only [Aua,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  have hc:(Fintype.card (AyE (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.e,((EHp c.s (c.J+c.s) T H 2 i.val).card:ℤ)):=by
    simp only [AyE,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  rw [hr,hc, <-mul_sub, <-Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
private theorem CWV (wf:ℕ) (k:I ->ℕ) (Az:Finset I):
    (wf:ℤ) -(wY -1:ℕ) -∑ i∈Az,ucU.charge (k i)=VJ wf k Az:=by
  classical
  have ACa:(∑ i∈Az,ucU.charge (k i))=
      (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card+
        5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
      ((Az.filter fun i=>k i=0).card:ℤ):=by
    have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0)+
        (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
        (if k i=0 then 1 else 0):=by
      unfold ucU.charge;split_ifs<;>omega
    simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
      Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
    push_cast;ring
  unfold VJ;rw [ACa];ring
theorem ugr (c:SG) (q H h:ℕ) (hq:q=1 \/q=2)
    (hlo:5*q<=H) (hhi:H<=42*q) (AYG:h+5*q<=H)
    (t n₀ LG Lc E MW:ℤ) (pass:c.udx q t n₀ LG Lc E MW):
    0<c.ACW q H h t n₀ LG Lc E MW:=by
  obtain ⟨_,_,p0,p1,p2⟩:=pass
  have eq:37*(q:ℤ)*c.ACW q H h t n₀ LG Lc E MW=
      (42*(q:ℤ) -H)*c.ACW q (5*q) 0 t n₀ LG Lc E MW+
      ((H:ℤ) -5*q -h)*c.ACW q (42*q) 0 t n₀ LG Lc E MW+
      (h:ℤ)*c.ACW q (42*q) (37*q) t n₀ LG Lc E MW:=by
    unfold SG.ACW SG.AgX SG.AgV SG.groupedDebtVal SG.pcVal;push_cast;ring
  have qp:0<q:=by rcases hq with rfl | rfl<;>decide
  have a:0<=42*(q:ℤ) -H:=by omega
  have b:0<=(H:ℤ) -5*q -h:=by omega
  have hc:0<=(h:ℤ):=by omega
  by_contra! KG
  have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) KG
  rcases (show 0<42*(q:ℤ) -H \/0<(H:ℤ) -5*q -h \/0<(h:ℤ) by omega) with e | e | e
  . have:=mul_pos e p0;have:=mul_nonneg b p1.le;have:=mul_nonneg hc p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_pos e p1;have:=mul_nonneg hc p2.le;omega
  . have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos e p2;omega
private theorem uf1 (c:SG) (hb:1<=c.b) (nr n₀ LG Lc E:ℕ) (part:n₀+LG+Lc+nr+E=2097152):
    ((2*(c.b*1476660+c.r*nr+c.t*Lc+c.e*E) -1:ℕ):ℤ)=
     c.AA7 n₀ LG Lc E:=by
  have hbA:1<=c.b*1476660:=Nat.mul_pos hb CHM
  have h1:1<=2*(c.b*1476660+c.r*nr+c.t*Lc+c.e*E):=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))))
  have h2:1<=2*(c.b*1476660+c.r*2097152):=
    Nat.le_trans hbA (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by decide)))
  unfold SG.AA7
  rw [Nat.cast_sub h1,Nat.cast_sub h2]
  have hp:(nr:ℤ)=2097152 -n₀ -LG -Lc -E:=by omega
  push_cast;rw [hp];ring
private theorem ugs (c:SG) (hb:1<=c.b) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q)
    (Az:Finset I) (many:A<=Az.card) (ACC:three f ⊆ Az):
    c.weight f<∑ i:I,if i∈Az then 2*c.lH f i else 2*c.AOV f i:=by
  classical
  have split (i:I):
      (if i∈Az then 2*c.lH f i else 2*c.AOV f i)=
       (if i∈Az then 2*c.b else 0)+
       (if i∈regular f then 2*c.r else 0)+
       (if i∈three f then 2*c.t else 0)+
       (if i∈AH6 f then 2*c.e else 0):=by
    by_cases hA:i∈Az
    . by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈AH6 f<;>
       simp only [hA,hR,hT,hE,ite_true,ite_false,SG.lH]<;>ring
    . have nt:i ∉ three f:=fun ht=>hA (ACC ht)
      by_cases hR:i∈regular f<;>by_cases hE:i∈AH6 f<;>
       simp only [hA,hR,nt,hE,ite_true,ite_false,SG.AOV]<;>ring
  have ACa (S:Finset I) (k:ℕ):(∑ i:I,if i∈S then k else 0)=S.card*k:=by
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
  simp only [split,Finset.sum_add_distrib,ACa]
  unfold SG.weight;rw [DeL] at many ⊢
  have hba:c.b*1476660<=c.b*Az.card:=Nat.mul_le_mul_left c.b many
  have AGG:1<=c.b*1476660:=Nat.mul_pos hb CHM
  have hmA:Az.card*(2*c.b)=2*(c.b*Az.card):=by ring
  have hmR:(regular f).card*(2*c.r)=2*(c.r*(regular f).card):=by ring
  have hmT:(three f).card*(2*c.t)=2*(c.t*(three f).card):=by ring
  have hmE:(AH6 f).card*(2*c.e)=2*(c.e*(AH6 f).card):=by ring
  rw [hmA,hmR,hmT,hmE]
  exact (fun bA bAz rR tT eE (h1:bA<=bAz) (h2:1<=bA)=>
    (by omega:2*(bA+rR+tT+eE) -1<2*bAz+2*rR+2*tT+2*eE))
    _ _ _ _ _ hba AGG
private theorem BfO (b s k r t e l:ℕ) (hk:k<=3)
    (eq:ALw (b+r+t+e) k s<=l+2*r):
    (2*(b:ℤ))+2*t+2*e+s*(2*(k:ℤ) -1)<=(l:ℤ):=by
  interval_cases k<;>simp [ALw] at eq ⊢<;>omega
private theorem L9 (e t ne nt:ℕ) (h:ne+3*nt<=289412):
    t*nt+e*ne<=max (289412*e) (96470*t+2*e):=by
  by_cases h3:3*e<=t
  . have hnt:nt<=96470:=by omega
    have UA:ne<=3*(96470 -nt)+2:=by omega
    have h1:e*ne<=e*(3*(96470 -nt)+2):=Nat.mul_le_mul_left e UA
    have h2:3*e*(96470 -nt)<=t*(96470 -nt):=Nat.mul_le_mul_right _ h3
    have h3':t*nt+t*(96470 -nt)=96470*t:=by rw [<-Nat.mul_add,Nat.add_sub_of_le hnt,Nat.mul_comm]
    have h4:e*(3*(96470 -nt)+2)=3*e*(96470 -nt)+2*e:=by ring
    exact le_trans (by omega:t*nt+e*ne<=96470*t+2*e) (le_max_right _ _)
  . have hlt:t<=3*e:=by omega
    have h1:3*(t*nt+e*ne)=3*t*nt+3*e*ne:=by ring
    have h2:t*nt<=3*e*nt:=Nat.mul_le_mul_right nt hlt
    have N5:e*(ne+3*nt)=e*ne+3*e*nt:=by ring
    have h3':t*nt+e*ne<=e*(ne+3*nt):=by omega
    have h4:e*(ne+3*nt)<=e*289412:=Nat.mul_le_mul_left e h
    have h5:e*289412=289412*e:=Nat.mul_comm e 289412
    exact le_trans (by omega:t*nt+e*ne<=289412*e) (le_max_left _ _)
private theorem Lq (w bA rR tT eE M sF sM pW:ℕ)
    (h1:w+2*rR<=2*(bA+rR+tT+eE) -1+sF)
    (h2:tT+eE<=M) (h3:sF<=sM) (h4:2*(bA+M) -1+sM<=pW) (AGG:1<=bA):
    w<=pW:=by omega
private theorem ufw (c:SG) (hb:1<=c.b)
    (hwt:2*(c.b*1476660+max (289412*c.e) (96470*c.t+2*c.e)) -1+c.s*4622976<=c.pWt)
    {Kc Kl:I ->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
    (hi:f.WF<=5671550) (charge:(AH6 f).card+3*(three f).card<=289412)
    (wt:Vi Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF -(wY -1))):
    Vi Q wY<=c.pWt:=by
  rw [Erx] at wt;unfold SG.weight at wt;rw [DeL] at wt
  have N1:=L9 c.e c.t (AH6 f).card (three f).card charge
  have hwf:f.WF -1048574<=4622976:=by omega
  have hs:c.s*(f.WF -1048574)<=c.s*4622976:=Nat.mul_le_mul_left c.s hwf
  have EYS:2*c.r*(regular f).card=2*(c.r*(regular f).card):=by ring
  rw [EYS] at wt
  exact Lq _ _ _ _ _ _ _ _ _ wt N1 hs hwt (Nat.mul_pos hb CHM)
private theorem ufv (c:SG) (hb:1<=c.b)
    (DIe:2*c.e*289412+c.s*82994<=c.BSu+1)
    {Kc Kl:I ->K} {q:ℕ} {f:Model Kc Kl q} {Q:Nd (Polynomial K)}
    {Az:Finset I} (US:∀ i,f.k i<=3) (ACC:three f ⊆ Az) (BBB:(AH6 f).card<=289412)
    (wt:Vi Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF -(wY -1)))
    (A0b:∀ i,ALw (c.lH f i) (f.k i) c.s<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2*c.r else 0))
    (BbC:VJ f.WF f.k Az<82995):
    (Vi Q wY:ℤ) -
     (∑ i∈Az,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
     2*(c.b:ℤ)*((Az.card:ℤ) -(A:ℤ))<=c.BSu:=by
  classical
  have site (i:I):
      (2*(c.b:ℤ))+(if i∈three f then (2*(c.t:ℤ)) else 0)+
       (if i∈AH6 f then (2*(c.e:ℤ)) else 0)+(c.s:ℤ)*(2*(f.k i:ℤ) -1)<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):=by
    have h:=BfO c.b c.s (f.k i) (if i∈regular f then c.r else 0)
      (if i∈three f then c.t else 0) (if i∈AH6 f then c.e else 0)
      (YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)) (US i)
      (by simpa only [SG.lH,mul_ite,mul_zero] using A0b i)
    push_cast [mul_ite,mul_zero] at h ⊢
    split_ifs at h ⊢<;>linarith
  have A0e:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    <-Finset.sum_filter, <-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ACC,
    Finset.sum_const,Finset.sum_const,Finset.sum_const, <-Finset.mul_sum] at A0e
  simp only [nsmul_eq_mul] at A0e
  have cg:VJ f.WF f.k Az=(f.WF:ℤ) -(wY -1:ℕ) -∑ i∈Az,ucU.charge (f.k i):=
    (CWV f.WF f.k Az).symm
  have B6E:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ) -1):=by
    apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw [min_eq_left (US i)]
  rw [B6E,Erx] at cg
  have wI:(Vi Q wY:ℤ)+2*(c.r:ℤ)*((regular f).card:ℤ)<=
      2*((c.b:ℤ)*1476660+c.r*((regular f).card:ℤ)+c.t*((three f).card:ℤ)+
        c.e*((AH6 f).card:ℤ)) -1+c.s*((f.WF:ℤ) -1048574):=by
    have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw [Erx] at h hwf
    have AGG:1<=2*(c.b*1476660+c.r*(regular f).card+c.t*(three f).card+c.e*(AH6 f).card):=
      Nat.le_trans (Nat.mul_pos hb CHM) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_left _ (by decide)))))
    have hW:(c.weight f:ℤ)=2*((c.b:ℤ)*1476660+c.r*((regular f).card:ℤ)+
        c.t*((three f).card:ℤ)+c.e*((AH6 f).card:ℤ)) -1:=by
      unfold SG.weight;rw [DeL,Nat.cast_sub AGG];push_cast;ring
    push_cast [Nat.cast_sub hwf] at h;linarith only [h,hW]
  have hG:(f.WF:ℤ) -1048574 -(∑ i∈Az,(2*(f.k i:ℤ) -1))<=82994:=by omega
  have hsG:(c.s:ℤ)*((f.WF:ℤ) -1048574 -(∑ i∈Az,(2*(f.k i:ℤ) -1)))<=(c.s:ℤ)*82994:=
    mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg c.s)
  have hEC:2*(c.e:ℤ)*((AH6 f).card:ℤ)<=2*(c.e:ℤ)*289412:=
    mul_le_mul_of_nonneg_left (by exact_mod_cast BBB) (by positivity)
  have Bx5:(0:ℤ)<=((Az ∩ AH6 f).card:ℤ)*(2*(c.e:ℤ)):=by positivity
  have IuK:2*(c.e:ℤ)*289412+(c.s:ℤ)*82994 -1<=(c.BSu:ℤ):=by
    have:=Int.ofNat_le.mpr DIe;push_cast at this;linarith
  have IuS:(Az.card:ℤ)*(2*(c.b:ℤ))=2*(c.b:ℤ)*(Az.card:ℤ):=by ring
  have IuU:((three f).card:ℤ)*(2*(c.t:ℤ))=2*(c.t:ℤ)*((three f).card:ℤ):=by ring
  rw [DeL];push_cast at A0e hG hsG hEC Bx5 ⊢
  linarith only [wI,A0e,hsG,hEC,Bx5,IuK,IuS,IuU]
private theorem ugm (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (T H:ℕ) (US:∀ i,f.k i<=3):
    (∑ i:I,c.tW q T H (c.lH f i) (f.k i))=
     (count f.k 0:ℤ)*c.tW q T H c.b 0+
     (count f.k 1:ℤ)*c.tW q T H c.b 1+
     (VF f:ℤ)*c.tW q T H (c.b+c.e) 2+
     ((regular f).card:ℤ)*c.tW q T H (c.b+c.r) 2+
     (count f.k 3:ℤ)*c.tW q T H (c.b+c.t) 3:=by
  classical
  let s0:=Finset.univ.filter fun i:I=>f.k i=0
  let s1:=Finset.univ.filter fun i:I=>f.k i=1
  let s2e:=AH6 f
  let s2r:=regular f
  let s3:=Finset.univ.filter fun i:I=>f.k i=3
  have AoV:∀ i:I,
      c.tW q T H (c.lH f i) (f.k i)=
      (if i∈s0 then c.tW q T H c.b 0 else 0)+
      (if i∈s1 then c.tW q T H c.b 1 else 0)+
      (if i∈s2e then c.tW q T H (c.b+c.e) 2 else 0)+
      (if i∈s2r then c.tW q T H (c.b+c.r) 2 else 0)+
      (if i∈s3 then c.tW q T H (c.b+c.t) 3 else 0):=by
    intro i;have hk:=US i
    have notreg (h:f.k i ≠ 2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    have notexc (h:f.k i ≠ 2):i ∉ AH6 f:=fun he=>h (Finset.mem_filter.mp he).2.1
    have notthree (h:f.k i ≠ 3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
    interval_cases hki:f.k i
    . have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,SG.lH]
    . have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,nt,SG.lH]
    . have nt:=notthree (by decide)
      by_cases hex:yY f i
      . have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
        have he:i∈AH6 f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        simp [s0,s1,s2e,s2r,s3,hki,nr,he,nt,SG.lH]
      . have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
        have he:i ∉ AH6 f:=fun h=>hex (Finset.mem_filter.mp h).2.2
        simp [s0,s1,s2e,s2r,s3,hki,hr,he,nt,SG.lH]
    . have nr:=notreg (by decide);have ne:=notexc (by decide)
      have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
      simp [s0,s1,s2e,s2r,s3,hki,nr,ne,ht,SG.lH]
  simp only [AoV,Finset.sum_add_distrib, <-Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  dsimp only [s0,s1,s2e,s2r,s3]
  rw [ud4];rfl
theorem ugg {α:Type*} (s:Finset α) (f g:α ->ℕ):
    (∑ i∈s,((f i:ℤ) -(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ) -((∑ i∈s,g i:ℕ):ℤ):=by
  rw [Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
theorem uex (S:Finset I):
    ∃ r:Fin S.card ->I,(∀ j,r j∈S)/\ (∀ i∈S,∃ j,r j=i):=by
  classical
  let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
  intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
theorem ueH (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (h:i∈regular f):
    f.k i=2/\ yN (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0/\
     c.lH f i=c.b+c.r/\ c.AOV f i=c.r:=by
  have AQS:=(Finset.mem_filter.mp h).2
  have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ) ≠ 3) (AQS.1.symm.trans (Finset.mem_filter.mp ht).2)
  have ne:i ∉ AH6 f:=fun he=>AQS.2 (Finset.mem_filter.mp he).2.2
  refine ⟨AQS.1,AQS.2,?_,?_⟩
  . simp [SG.lH,h,nt,ne]
  . simp [SG.AOV,h,ne]
theorem BK2 (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I) (h:i∈AH6 f):
    f.k i=2/\ yY f i/\ c.AOV f i=c.e:=by
  have AQS:=(Finset.mem_filter.mp h).2
  have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 AQS.2
  exact ⟨AQS.1,AQS.2,by simp [SG.AOV,nr,h]⟩
theorem EWg (c:SG) {Kc Kl:I ->K} {q H:ℕ} (f:Model Kc Kl q)
    (height:UT q f.F<=H) (i:I) (hi:i∈AH6 f):
    ∃ L:AEG K,L ≠ 0/\ Bounds L 0 2 H/\
     (localized (BinaryIRSProfile.domain i) (Tg Kc Kl q i) f.fc).coeff 0=(Polynomial.X:AEG K) ^ (2+1)*L:=by
  obtain ⟨k,ex,_⟩:=BK2 c f i hi
  obtain ⟨L,n,b,e⟩:=ukE f height i ex
  rw [k] at b e;exact ⟨L,n,b,e⟩
private theorem B09 (c:SG) {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (i:I):
    c.lH f i<=c.b+c.r+c.t+c.e:=by
  unfold SG.lH;split_ifs<;>omega
theorem ugn {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) (US:∀ i,f.k i<=3):
    count f.k 0+count f.k 1+count f.k 3+(regular f).card+VF f=2097152/\
    (three f).card=count f.k 3:=by
  classical
  have Bzs:=ucg.Cib (Finset.univ:Finset I) f.k US (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.AsL,mul_one] at Bzs
  change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at Bzs
  have Ctr:(regular f).card<=count f.k 2:=by
    unfold regular count;apply Finset.card_le_card;intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
  have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
  refine ⟨?_,h3⟩
  have hec:VF f=count f.k 2 -(regular f).card:=rfl
  omega
theorem B89 {Kc Kl:I ->K} {q:ℕ} (f:Model Kc Kl q) {i:I} (hi:i∈three f):
    f.k i=3:=(Finset.mem_filter.mp hi).2
theorem ugk {AT4 B1v:ℕ} (h:AT4=B1v) (w s q T J d h₀:ℕ):
    Fintype.card (AJh w AT4 s q T J d h₀)=
    Fintype.card (AJh w B1v s q T J d h₀):=by cases h;rfl
theorem ugx {n b:ℕ} (a:Fin n ->ℕ) (s v J T:ℕ) (oY:∀ j,a j=b):
    (∑ j,Fintype.card (ubo.ATL (a j) s v J T))=
    n*Fintype.card (ubo.ATL b s v J T):=by
  simp only [oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem HU0 {n b:ℕ} (a:Fin n ->ℕ) (s v J q T:ℕ) (oY:∀ j,a j=b):
    (∑ j,Fintype.card (ubo.ARz (a j) s v J q T))=
    n*Fintype.card (ubo.ARz b s v J q T):=by
  simp only [oY,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem LKq {c:SG} (cert:Cert c) (T H:ℕ):
    (Fintype.card (ubo.ATL (c.b+c.r) c.s c.r c.J (T+c.s*H)):ℤ)=
    (c.regFee:ℤ)*((T:ℤ)+c.s*H+1):=by
  have ok:=of_decide_eq_true cert.RI
  rw [ubo.CRD (c.b+c.r) c.s c.r c.J _ ok.2.2.2.2.2.2.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  change ((c.regFee*(T+c.s*H+1):ℕ):ℤ)=(c.regFee:ℤ)*((T:ℤ)+c.s*H+1)
  push_cast;ring
theorem HUv {c:SG} (cert:Cert c) (Bo9:c.DEl=true) (q H:ℕ):
    (Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)):ℤ)=
    (c.regFee:ℤ)*((c.aux1*q:ℕ)+(c.s:ℤ)*H+1) -(c.oH:ℤ)*q:=by
  have ok:=of_decide_eq_true cert.RI
  have hJs:c.J+4*c.s<=c.aux1:=by
    rcases ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
    . rw [Bo9] at h;cases h
    . exact h
  have hc:q*(c.J+4*c.s)<=c.aux1*q+c.s*H+1:=by
    have:q*(c.J+4*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q hJs
    rw [Nat.mul_comm q c.aux1] at this;omega
  have EeI:ubo.usd (c.b+c.r) c.s c.r c.J=6*c.oH:=by
    rcases cert.EeI with h | h
    . rw [Bo9] at h;cases h
    . exact h
  have ct:=ubo.uvV (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H)
    ok.2.2.2.2.2.2.2.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc
  rw [EeI] at ct
  change 6*Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (c.aux1*q+c.s*H))+q*(6*c.oH)=
    6*(c.regFee*(c.aux1*q+c.s*H+1)) at ct
  zify at ct
  push_cast at ct ⊢
  linarith only [ct]
theorem GSG {c:SG} (cert:Cert c) {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f) (US:∀ i,f.k i<=3) (hi:f.WF<=5671550)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
    H<=T/\
    (2*(Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h):ℤ)+
      2*((∑ i,(Fintype.card (sS (c.lH f i) c.s q T):ℤ)) -
           (∑ i,(Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)):ℤ))+
           ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))+
           (VF f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H))<
     2*(Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h):ℤ)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hb:1<=c.b:=ok.1
  have hs2:2<=c.s:=ok.2.1
  have hJ5:5<=c.J:=ok.2.2.1
  have Ero:42<=c.aux1:=ok.2.2.2.2.2.2.2.1
  have Ldg:5671550<=2*(c.b*1476660) -1:=ok.2.2.2.2.2.2.2.2.1
  have Fo6:c.J+43*c.s<=c.aux1:=ok.2.2.2.2.2.2.2.2.2.1
  have FGk:c.s+2*(c.b+c.r+c.t+c.e)+42<=c.aux1:=ok.2.2.2.2.2.2.2.2.2.2.1
  let H:=UT q f.F
  let h:=AND d
  let T:=c.aux1*q
  have height:H<=42*q:=Wv.height
  have hT:H<=T:=by
    have:42*q<=c.aux1*q:=Nat.mul_le_mul_right q Ero
    omega
  have AYG:h+5*q<=H:=
    (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).2.2
  have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) AYG
  obtain ⟨part,h3⟩:=ugn f US
  have A1n:(c.weight f:ℤ)=c.AA7 (count f.k 0) (count f.k 1) (count f.k 3) (VF f):=by
    unfold SG.weight;rw [DeL,h3,ud4];exact uf1 c hb (regular f).card _ _ _ _ part
  have BXQ:1048575*(c.J+c.s)+c.s*d.natDegree<=c.weight f:=by
    have:=pass.1;rw [<-A1n] at this;exact_mod_cast this
  have BSF:f.WF<=c.weight f:=by
    unfold SG.weight;rw [DeL]
    exact Nat.le_trans hi (Nat.le_trans Ldg (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) 1))
  have Bfk:1048575*((c.J -4)+(c.s -1))+(c.s -1)*d.natDegree<=c.weight f -f.WF:=by
    have:=pass.2.1;rw [<-A1n] at this
    apply Int.ofNat_le.mp
    rw [Nat.cast_sub BSF,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega:4<=c.J),
      Nat.cast_sub (by omega:1<=c.s),Nat.cast_mul,Nat.cast_sub (by omega:1<=c.s)]
    push_cast at this ⊢;linarith only [this]
  have hq1:1<=q:=by rcases hq with rfl | rfl<;>decide
  have sr:q*(c.J+c.s)+h*c.s<=T+1:=by
    have hh:h<=42*q:=by omega
    have h1:h*c.s<=42*q*c.s:=Nat.mul_le_mul_right c.s hh
    have h2:q*(c.J+43*c.s)<=q*c.aux1:=Nat.mul_le_mul_left q Fo6
    have h3':q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    have h4:q*c.aux1=T:=Nat.mul_comm q c.aux1
    omega
  have cr:q*((c.J -4)+(c.s -1))+h*(c.s -1)<=T -H+1:=by
    have h1:h*(c.s -1)<=h*c.s:=Nat.mul_le_mul_left h (Nat.sub_le c.s 1)
    have h2:q*((c.J -4)+(c.s -1))+5*q=q*(c.J+c.s):=by
      have:(c.J -4)+(c.s -1)+5=c.J+c.s:=by omega
      calc q*((c.J -4)+(c.s -1))+5*q=q*((c.J -4)+(c.s -1)+5):=by ring
        _=q*(c.J+c.s):=by rw [this]
    have M8:h<=37*q:=by omega
    have hA:h*(c.s -1)<=37*q*(c.s -1):=Nat.mul_le_mul_right _ M8
    have hB1:37*q*(c.s -1)+37*q=37*q*c.s:=by
      rw [<-Nat.mul_add_one,Nat.sub_add_cancel (by omega:1<=c.s)]
    have hB2:37*q*c.s+5*q*c.s=42*q*c.s:=by ring
    have hB3:5*q<=5*q*c.s:=Nat.le_mul_of_pos_right (5*q) (by omega)
    have hB:37*q*(c.s -1)+42*q<=42*q*c.s+5*q:=by omega
    have hC:q*(c.J+43*c.s)<=T:=by
      rw [show T=q*c.aux1 from Nat.mul_comm c.aux1 q];exact Nat.mul_le_mul_left q Fo6
    have hD:q*(c.J+c.s)+42*q*c.s=q*(c.J+43*c.s):=by ring
    omega
  have A15:AhM 1048575 (c.weight f) c.s q T c.J d.natDegree h 1<=
      2*(Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h):ℤ):=by
    rw [uf2 _ _ _ _ _ _ _ _ B6k]
    exact (ufl 1048575 (c.weight f) c.s q T c.J d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using BXQ) sr).1
  have ByK:2*(Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h):ℤ)<=
      AhM 1048575 (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2:=by
    rw [uf2 _ _ _ _ _ _ _ _ B6k]
    exact (ufl 1048575 (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using Bfk) cr).2
  have se:AhM 1048575 (c.weight f) c.s q T c.J d.natDegree h 1=
      c.AgX q h (c.weight f) d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),cert.F1x]
    dsimp only [SG.AgX,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have ce:AhM 1048575 (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2=
      c.AgV q H h (c.weight f) f.WF d.natDegree:=by
    rw [ufm _ _ _ _ _ _ _ _ _ (by decide) (by omega),cert.F1w,
      Nat.cast_sub BSF,Nat.cast_sub hT]
    dsimp only [SG.AgV,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    push_cast;ring
  have pos:=ugr c q H h hq hlo height AYG _ _ _ _ _ _ pass
  have hnr:((regular f).card:ℤ)=2097152 -(count f.k 0:ℤ) -(count f.k 1:ℤ) -(count f.k 3:ℤ) -(VF f:ℤ):=by
    omega
  have BXD (i:I):c.tW q T H (c.lH f i) (f.k i)=
      (Fintype.card (sS (c.lH f i) c.s q T):ℤ) -
       Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)):=by
    have hd:=B09 c f i
    have r1:q*(c.s+2*c.lH f i)<=T+1:=by
      have h1:c.s+2*c.lH f i<=c.aux1:=by omega
      have h2:q*(c.s+2*c.lH f i)<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2;omega
    have r2:q*((c.s -1)+2*(c.lH f i -f.k i))<=T -H+1:=by
      have h1:(c.s -1)+2*(c.lH f i -f.k i)+42<=c.aux1:=by omega
      have h2:q*((c.s -1)+2*(c.lH f i -f.k i))+42*q<=q*c.aux1:=by
        calc q*((c.s -1)+2*(c.lH f i -f.k i))+42*q
            =q*((c.s -1)+2*(c.lH f i -f.k i)+42):=by ring
          _<=q*c.aux1:=Nat.mul_le_mul_left q h1
      rw [Nat.mul_comm q c.aux1] at h2;omega
    have a:=udb (c.lH f i) c.s q T r1
    have b:=udb (c.lH f i -f.k i) (c.s -1) q (T -H) r2
    unfold SG.tW;zify [hT] at a b;linarith only [a,b]
  have F1u:c.tW q T H c.b 0=SG.pcVal c.AsP c.AsO c.Cyj c.Cyc q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [Nat.sub_zero,cert.CRd.1,cert.CRd.2,cert.EH0.1,cert.EH0.2,T];push_cast;ring
  have Hr6:c.tW q T H c.b 1=SG.pcVal c.AsP c.AsO c.Ftb c.FsC q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.CRd.1,cert.CRd.2,cert.HaE.1,cert.HaE.2,T];push_cast;ring
  have I8T:c.tW q T H (c.b+c.e) 2=SG.pcVal c.GeY c.Gco c.GeZ c.Gcp q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.HaF.1,cert.HaF.2,cert.HaG.1,cert.HaG.2,T];push_cast;ring
  have FRt:c.tW q T H (c.b+c.r) 2=SG.pcVal c.DF1 c.DFm c.Gea c.Gcq q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.EH1.1,cert.EH1.2,cert.HaH.1,cert.HaH.2,T];push_cast;ring
  have FRs:c.tW q T H (c.b+c.t) 3=SG.pcVal c.DF2 c.DFn c.DF3 c.DFo q (c.aux1*q) H:=by
    unfold SG.tW SG.pcVal;simp only [cert.EH2.1,cert.EH2.2,cert.EH3.1,cert.EH3.2,T];push_cast;ring
  have budget:AhM 1048575 (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h 2+
      2*((∑ i,c.tW q T H (c.lH f i) (f.k i))+
        ((regular f).card:ℤ)*((c.regFee:ℤ)*((T:ℤ)+c.s*H+1) -(if c.DEl then (c.oH:ℤ)*q else 0))+
        (VF f:ℤ)*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H))<
      AhM 1048575 (c.weight f) c.s q T c.J d.natDegree h 1:=by
    rw [se,ce,ugm c f T H US,F1u,Hr6,I8T,FRt,FRs]
    unfold SG.ACW SG.groupedDebtVal at pos
    rw [<-A1n, <-hnr] at pos
    have Bx6:((f.WF:ℤ) -5242874)+5242874=(f.WF:ℤ):=by ring
    rw [Bx6] at pos
    dsimp only [T] at pos ⊢
    push_cast at pos ⊢
    linarith only [pos]
  simp only [BXD] at budget
  rw [Finset.sum_sub_distrib] at budget
  refine ⟨hT,?_⟩
  linarith only [A15,ByK,budget]
theorem GSv {c:SG} (cert:Cert c) {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f) (US:∀ i,f.k i<=3) (hi:f.WF<=5671550)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (Q:Nd (Polynomial K)) (E:Finset K)
    (proper:Q ≠ 0) (AjB:Q.natDegree<=c.J+4*c.s)
    (ec:E.card<=Fintype.card (Fin (regular f).card)*UT q f.F)
    (sc:∀ j a,((Q.coeff j).coeff a).natDegree<=c.aux1*q+c.s*UT q f.F)
    (wt:Vi Q wY+2*c.r*(regular f).card<=c.weight f+c.s*(f.WF -(wY -1)))
    (A0b:∀ i,ALw (c.lH f i) (f.k i) c.s<=
      YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i)+(if i∈regular f then 2*c.r else 0))
    (BRB:∀ z ∉ E,∀ (lN:K[X]) (AGy:Finset I),lN.natDegree<=wY ->ABm (ZG f.F z) lN=0 ->
      (∀ i,i∈AGy↔lN.eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z) ->
      c.weight f<(∑ i,if i∈AGy then 2*c.lH f i else 2*c.AOV f i) ->
      BCHKSSubstitutionVanish.triEval Q z lN=0):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hb:1<=c.b:=ok.1
  have GYj:c.aux1+c.s*42<=c.CHI:=ok.2.2.2.2.2.2.2.2.2.2.2.1
  have FKR:c.J+4*c.s<=c.CZy:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have FRr:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Fr8:=ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have height:UT q f.F<=42*q:=Wv.height
  have BBB:(AH6 f).card<=289412:=by
    have hc:=Wv.charge;unfold uc1.charge at hc;rw [ue9]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨_,h3⟩:=ugn f US
  have ByS:(regular f).card<=2097152:=by
    have:=Finset.card_le_univ (regular f);rw [BinaryLargeGap.AsL] at this;exact this
  rw [Fintype.card_fin] at ec
  have ZJ:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul ByS height)
  have upper:∀ j a,((Q.coeff j).coeff a).natDegree<=c.CHI*q:=fun j a=>by
    have h1:=sc j a
    have h2:c.s*UT q f.F<=c.s*(42*q):=Nat.mul_le_mul_left c.s height
    have h3':(c.aux1+c.s*42)*q<=c.CHI*q:=Nat.mul_le_mul_right q GYj
    have h4:c.aux1*q+c.s*(42*q)=(c.aux1+c.s*42)*q:=by ring
    omega
  have Bc0:(AH6 f).card+3*(three f).card<=289412:=by
    rw [ue9,h3]
    have he:count f.k 3=(uc1.ACC f).card:=by unfold count uc1.ACC;rfl
    rw [he];have ch:=Wv.charge;unfold uc1.charge at ch;omega
  have qw:Vi Q wY<=c.pWt:=ufw c hb FRr hi Bc0 wt
  have ACC (z:K) (hz:z∈S):three f ⊆ Az z:=by
    obtain ⟨dz⟩:=native z hz;intro i hi'
    rw [<-dz.ARs];apply dz.BO1 i;rw [dz.orders];exact B89 f hi'
  have roots:∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
    intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
    have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.Azg
    have root:ABm (ZG f.F z) (P z)=0:=by
      rw [<-dz.message, <-dz.AV0];unfold ubY.Mt.F;exact dz.D.A1m
    have SP (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(Tg Kc Kl q i).eval z:=by
      rw [ubx.udz, <-dz.ARs,dz.BR9,dz.message,dz.Atw]
    have many:A<=(Az z).card:=dz.ARs ▸ dz.D.A5a
    exact BRB z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root SP (ugs c hb f (Az z) many (ACC z hzS))
  have AsM (z:K) (hz:z∈S \ E):
      (Vi Q wY:ℤ) -(∑ i∈Az z,(YJ Q (BinaryIRSProfile.domain i) (Tg Kc Kl q i):ℤ))+
      2*(c.b:ℤ)*((Az z).card -(A:ℤ))<=c.BSu:=
    ufv c hb Fr8 US (ACC z (Finset.mem_sdiff.mp hz).1) BBB wt A0b (O1 z (Finset.mem_sdiff.mp hz).1)
  have IiW:uhe.A1e c.b c.CZy c.pWt c.BSu q (c.CHI*q) (c.CHX*q) (c.pw q)=true:=by
    rcases hq with rfl | rfl
    . exact cert.FnG
    . exact cert.FnH
  let cost:=c.CHX*q
  have AOE:AaN Kc Kl q (S \ E) P Az cost:=
    AaN.lineOrder Q c.b c.CZy (c.CHI*q) c.pWt c.BSu
      (c.pw q) IiW proper (AjB.trans FKR) upper qw roots AsM
  refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>AOE,?_⟩
  . intro z hz
    by_cases zz:z∈E
    . exact Finset.mem_union_left _ zz
    . exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  . rw [Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left ZJ cost
theorem ugZ {c:SG} (cert:Cert c) (Bo9:c.DEl=false) (A96:c.C6T=3)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  have DSv:2<=c.J+c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=GSG cert hq f Wv US hi d red pass
  simp only [Bo9,Bool.false_eq_true,↓reduceIte,sub_zero] at Bsu
  have rr:=LKq cert T H
  have td:=(LFU c A96 DSv (AH6 f).card T H hT).trans_eq (by rw [ud4])
  have Bco:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ATL (c.b+c.r) c.s c.r c.J (T+c.s*H))+
       Fintype.card (Aua (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only [T,H,h] at Bsu td ⊢;push_cast at Bsu td ⊢;linarith only [Bsu,td]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (AH6 f)
  choose L Ln Lb Lf using fun i=>EWg c f le_rfl (e i) (emem i)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have Bcn:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (∑ j,Fintype.card (ubo.ATL (c.lH f (r j)) c.s c.r c.J (T+c.s*H)))+
       Fintype.card (Aua (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugx (fun j=>c.lH f (r j)) c.s c.r c.J (T+c.s*H) (fun j=>(facts j).2.2.1)
    have gc:=ugk (congrArg (c.weight f -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j,e j=i/\ c.e=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈AH6 f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 c f i he).2.2.symm⟩
    . simp [SG.AOV,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=upP
    (J:=c.J) (JB:=c.J+c.s) B6k hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k (c.lH f) (c.AOV f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    L (fun _=>2) (fun _=>DSv) Ln (fun _=>by decide) Lb Lf Bcn
  exact GSv cert hq f Wv US hi S P Az native O1 Q E proper AjB ec sc wt A0b BRB
end ProximityPrize.SubmissionBinaryLower.UgZCore
section ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
theorem SMi {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)))+
    Fintype.card (Aua B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (AyE B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=AyE B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] D2M K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (AWH i):=
  (ug8.Acf (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](Aua B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod BDt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  G4N (by omega) _ _ (hy (KG r)) fc F heq height AY6 j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.Acf (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.HTO (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ARz (regularPrimary r) s (AJv r) J q (T+s*H)->K)×(Aua B s JB T H AWH->K)))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.Dtj F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GBp F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.Acf (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   .exact (IC6 hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (M5C dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.HW1 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem SMm {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ARz (AJg (reg r)) s (AJv r) J q (T+s*H)))+
    Fintype.card (Aua B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (AyE B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=
 SMi hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 ord ATb a L db hd A6n ha hL AN3
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem Mc (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem u7V {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ARz (m (reg r)) s (br r) J q (T+s*H)))+
    Fintype.card (Aua E s JB T H be)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (AyE E s JB T H be db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,Bkh,ABd,rtests,etests⟩:=SMm hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>Mc (er i) (er5 i)) hL AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 exact urR hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord AsU AsA u v proper bound ABd rtests L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end ProofsFourTight69
namespace ProximityPrize.SubmissionBinaryLower.UgZ7VCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb AEF)
open udj (regular three)
open ucg (count)
open ubx (A Tg)
open udD (VJ)
open ucu (VF)
open UgZCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ugZ {c:SG} (cert:Cert c) (Bo9:c.DEl=true) (A96:c.C6T=3)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  have DSv:2<=c.J+c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=GSG cert hq f Wv US hi d red pass
  simp only [Bo9,↓reduceIte] at Bsu
  have rr:=HUv cert Bo9 q H
  have td:=(LFU c A96 DSv (AH6 f).card T H hT).trans_eq (by rw [ud4])
  have Bco:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H))+
       Fintype.card (Aua (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only [T,H,h] at Bsu td ⊢;push_cast at Bsu td ⊢;linarith only [Bsu,td]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (AH6 f)
  choose L Ln Lb Lf using fun i=>EWg c f le_rfl (e i) (emem i)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have Bcn:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (∑ j,Fintype.card (ubo.ARz (c.lH f (r j)) c.s c.r c.J q (T+c.s*H)))+
       Fintype.card (Aua (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=HU0 (fun j=>c.lH f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(facts j).2.2.1)
    have gc:=ugk (congrArg (c.weight f -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j,e j=i/\ c.e=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈AH6 f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 c f i he).2.2.symm⟩
    . simp [SG.AOV,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=u7V
    (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k (c.lH f) (c.AOV f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    L (fun _=>2) (fun _=>DSv) Ln (fun _=>by decide) Lb Lf Bcn
  exact GSv cert hq f Wv US hi S P Az native O1 Q E proper AjB ec sc wt A0b BRB
theorem LLF {c:SG} (cert:Cert c) (Bo9:c.DEl=true) (he0:c.e=0)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=GSG cert hq f Wv US hi d red pass
  have hu1:c.ufrV=0:=by unfold SG.ufrV;rw [he0];simp
  have hu2:c.uf7V=0:=by unfold SG.uf7V;rw [he0];simp
  simp only [Bo9,↓reduceIte,hu1,hu2,mul_zero,zero_mul,add_zero] at Bsu
  have rr:=HUv cert Bo9 q H
  have sL:Fintype.card (Aua (Fin 0) c.s (c.J+c.s) T H (fun _=>1))=0:=by simp [Aua]
  have ec0:Fintype.card (AyE (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2))=0:=by simp [AyE]
  have Bco:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ARz (c.b+c.r) c.s c.r c.J q (T+c.s*H))+
       Fintype.card (Aua (Fin 0) c.s (c.J+c.s) T H (fun _=>1))+
       Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;rw [sL,ec0];push_cast;rw [rr];dsimp only [T,H,h] at Bsu ⊢;push_cast at Bsu ⊢;linarith only [Bsu]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have Bcn:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (∑ j,Fintype.card (ubo.ARz (c.lH f (r j)) c.s c.r c.J q (T+c.s*H)))+
       Fintype.card (Aua (Fin 0) c.s (c.J+c.s) T H (fun _=>1))+
       Fintype.card (AJh wY (c.weight f -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (AyE (Fin 0) c.s (c.J+c.s) T H (fun _=>1) (fun _=>2)):=by
    have tc:=HU0 (fun j=>c.lH f (r j)) c.s c.r c.J q (T+c.s*H) (fun j=>(facts j).2.2.1)
    have gc:=ugk (congrArg (c.weight f -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j:Fin 0,Fin.elim0 j=i/\ 1=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    . simp [SG.AOV,hr,he0] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=u7V
    (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r (Fin.elim0:Fin 0 ->I) (regular f) c.r f.k
    (c.lH f) (c.AOV f) (fun _=>c.r) (fun _=>1) (fun _=>3) cover Ya
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    (Fin.elim0:Fin 0 ->AEG K) (fun _=>2) (fun i=>i.elim0) (fun i=>i.elim0)
    (fun i=>i.elim0) (fun i=>i.elim0) (fun i=>i.elim0) Bcn
  exact GSv cert hq f Wv US hi S P Az native O1 Q E proper AjB ec sc wt A0b BRB
end ProximityPrize.SubmissionBinaryLower.UgZ7VCore

namespace ProximityPrize.SubmissionBinaryLower.uAYU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY LY)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb AEF AOD)
open ucF (MG)
open udj (regular three)
open ueK (yY)
open ucg (count ueQ)
open ubx (A Tg)
open udD (VJ)
open ucu (VF sK)
open ucV (yN YJ)
open ucT.Weighted (Vi)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
section
private theorem Mx:PU 1048575 2454 19269 2455=![3014740,4932114640,0,5171689642580680,9519787709580386710,0,0,0]:=
 AGC (by decide+kernel)
private theorem Mp:PU 1048575 2454 19269 19269=![44284703,453185821968,0,475199270176109068,6134241273266684347633,0,0,0]:=AGB Mx (by decide+kernel)
private theorem Mr:PU 1048575 2454 19269 19270=![44287157,453233108094,0,475248853222669687,6135196688990860915144,0,0,0]:=AG9 Mp (by decide+kernel)
theorem ufc:PU 1048575 2454 19269 21724=![47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980]:=AI6 Mr (by decide+kernel)
private theorem MM:PU 1048575 2453 19265 2454=![3012285,4926090070,0,5165372432105215,9504285275073595600,0,0,0]:=
 AGC (by decide+kernel)
private theorem MN:PU 1048575 2453 19265 19266=![44260527,452861378272,0,474859066677858511,6128880892579625452228,0,0,0]:=AGB MM (by decide+kernel)
private theorem MP:PU 1048575 2453 19265 21718=![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=AI6 MN (by decide+kernel)
theorem ufa:PU 1048575 2453 19265 21719=![47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910]:=AG9 MP (by decide+kernel)
theorem RVG:Qc 6618 2454=90045991244/\Sv 6618 2454=475828614748027:=
 ubt.O3 (by decide+kernel)
theorem RVF:Qc 6618 2453=90015417443/\Sv 6618 2453=475632902035975:=
 ubt.O3 (by decide+kernel)
theorem RVH:Qc 6619 2454=90075471630/\Sv 6619 2454=476043654256990:=
 ubt.O3 (by decide+kernel)
theorem Mqs:Qc 6617 2453=89985952748/\Sv 6617 2453=475418015087602:=
 ubt.O3 (by decide+kernel)
theorem RVs:Qc 7712 2454=125232482267/\Sv 7712 2454=752071331642423:=
 ubt.O3 (by decide+kernel)
theorem RVr:Qc 7710 2453=125119254029/\Sv 7710 2453=751179530416271:=
 ubt.O3 (by decide+kernel)
theorem RVM:Qc 8409 2454=150714219575/\Sv 8409 2454=974517227787580:=
 ubt.O3 (by decide+kernel)
theorem RVL:Qc 8406 2453=150546381065/\Sv 8406 2453=973077761211327:=
 ubt.O3 (by decide+kernel)
end
section
private def SI:UgZCore.SG:=
  ⟨6618,2454,1094,1791,1,19269,29085,31235410407,204246099,739322855,739425923,5936200000000000000,true,205126536523,3,⟨true,729,10923801192,183,173,427912,8026910623,18948614663,0,0⟩,⟨true,729,10923801192,183,173,427912,8026910623,33884882166,0,0⟩,47298215,513717735260,2464550564,538671516227166840,7410255741702677931935,52967759278161375634,50514044120696,3024619302980,47269131,513283673838,2461539506,538216370330906553,7402350778529276879595,52891431073680898237,50441251796000,3019693212910,90045991244,475828614748027,90015417443,475632902035975,89985952748,475418015087602,90075471630,476043654256990,89985952748,475418015087602,125232482267,752071331642423,125119254029,751179530416271,150714219575,974517227787580,150546381065,973077761211327⟩
abbrev AA7:=SI.AA7
abbrev ACW:=SI.ACW
abbrev udx:=SI.udx
private theorem ASK:UgZCore.Cert SI:=
  ⟨ufc,ufa,(by decide+kernel),(by decide+kernel),(.inr (by decide+kernel)),by decide+kernel,RVG,RVF,Mqs,RVH,Mqs,RVs,RVr,RVM,RVL⟩
private theorem _aw:SI.checkAW 22778194725 2454 22772951850 2453 24133640335 (-2188) 1394 (-2186)=true:=by decide+kernel
private theorem AKD:SI.checkRM 1 5 0 (-10538989312032493615286) 34946635411538643 87127613808226386 43560198959632242 (-38815252572272506) 5326544331490 (-2226083515514482)=true:=by decide+kernel
private theorem AKE:SI.checkRM 1 42 0 (-10539201097256193945442) 34946633662580796 87127853510279946 43560440842073232 (-38813227394519020) 5567978089094 (-2226174592476204)=true:=by decide+kernel
private theorem AKF:SI.checkRM 1 42 37 (-10539543166893655502115) 34946542585619074 87128097273491394 43560684605284680 (-38813382698868544) 5811518482250 (-2225992327143614)=true:=by decide+kernel
private theorem AKG:SI.checkRM 2 10 0 (-21077978609810998117152) 69893270775808155 174255227498603806 87120397860344908 (-77630505092043448) 10653088655828 (-4452167028017906)=true:=by decide+kernel
private theorem AKH:SI.checkRM 2 84 0 (-21078402180258398777464) 69893267277892461 174255706902710926 87120881625226888 (-77626454736536476) 11135956171036 (-4452349181941350)=true:=by decide+kernel
private theorem AKI:SI.checkRM 2 84 74 (-21079086319533321890810) 69893085123969017 174256194429133822 87121369151649784 (-77626765345235524) 11623036957348 (-4451984651276170)=true:=by decide+kernel
theorem AQ4 (q:ℕ) (hq:q=1\/q=2) (t n₀ LG Lc E MW:ℤ)
  (Sf:0<=n₀) (TI:0<=LG) (hv:0<=Lc) (he:0<=E) (hz:0<=MW)
  (Sk:t+2*(n₀+LG)<=531402) (ec:E+3*Lc<=289412)
  (Rl:1000*t+1317*(n₀+LG)<=322680000+1145*Lc) (upper:t<=428676) (ht:MW<=t)
  (saved:1000000*t+2434298*n₀+1217079*LG-1122903*Lc-74742*MW+31034*E<295767*1000000)
  (row:301874*1000000<=1000000*t+2490636*n₀+1245221*LG-1108016*Lc-63613*MW):
  udx q t n₀ LG Lc E MW:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 . apply UgZCore.AVy _aw;linarith only[row,Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,saved]
 . apply UgZCore.AVz _aw;linarith only[row,Sf,TI,hv,he,hz,ec,Rl,upper,ht,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKD];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKG];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKE];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKH];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
 . rcases hq with rfl | rfl
   . rw [UgZCore.UH AKF];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
   . rw [UgZCore.UH AKI];linarith only[row,Sf,TI,hv,he,hz,ec,ht,upper,Rl,Sk,saved]
theorem ugZ {Kc Kl:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model Kc Kl q) (Wv:ANY f)
  (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (n3:(three f).card<=96471)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
  AFe Kc Kl q S P Az (5936200000000000000*q+2097152*(42*q)):=UgZ7VCore.ugZ ASK rfl rfl hq f Wv US hi n3 d red S P Az native O1 pass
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
open udD (VJ)
open ucF (MG)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace ueX
theorem uj1 (w s n:ℕ):
  AiE w s n=
   (PU w s n n 0,PU w s n n 1,
    PU w s n n 3,PU w s n n 4):=by
 have Axc:∀ d∈Finset.range n,
   Bch w s d=
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have C1N:MG n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:BTe s n d=CCi s d:=by
   simp[BTe,CCi,C1N]
  have hch:uqr w s n d=Cws w s d:=by
   simp[uqr,usn,Cws,C1N,hdw,CCi,
    Nat.mul_comm]
  simp[Bch,ukP,hdw,hch]
 have h1:(AiE w s n).1=PU w s n n 0:=by
  unfold AiE PU
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h2:(AiE w s n).2.1=PU w s n n 1:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h3:(AiE w s n).2.2.1=PU w s n n 3:=by
  unfold AiE PU
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 have h4:(AiE w s n).2.2.2=PU w s n n 4:=by
  unfold AiE PU
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,Bch w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=>by rw[Axc d hd];rfl)
 ext<;>assumption
theorem urQ {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q)
  (US:∀ i,f.k i<=3) (Az:Finset I):
  (f.WF:ℤ)-1048574-(∑ i∈Az,(ucU.charge (f.k i):ℤ))=
   VJ f.WF f.k Az:=by
 have Axc (i:I):(ucU.charge (f.k i):ℤ)=
   (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0):=by
  have hk:=US i
  interval_cases h:f.k i<;>simp[ucU.charge]
 have ACa:(∑ i∈Az,(ucU.charge (f.k i):ℤ))=
   -((Az.filter fun i=>f.k i=0).card:ℤ)+((Az.filter fun i=>f.k i=1).card:ℤ)+
   3*((Az.filter fun i=>f.k i=2).card:ℤ)+5*((Az.filter fun i=>3<=f.k i).card:ℤ):=by
  simp only[Axc,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  ring
 unfold VJ
 rw[ACa]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end ueX
namespace ucb
theorem uwE {Kc Kl:I->K} {q:ℕ} {S:Finset K}
  {P:K->K[X]} {Az:K->Finset I} {Kw:ℕ} (h:S.card<=Kw):
  AFe Kc Kl q S P Az Kw:=by
 exact ⟨S,0,Fin.elim0,Fin.elim0,fun i=>Fin.elim0 i,Finset.subset_union_left,
  fun i=>Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
theorem G1q {Kc Kl:I->K} {q:ℕ} {S V:Finset K}
  {P:K->K[X]} {Az:K->Finset I} {b c:ℕ}
  (sub:V ⊆ S)
  (a:AFe Kc Kl q V P Az b) (d:AFe Kc Kl q (S \ V) P Az c):
  AFe Kc Kl q S P Az (b+c):=by
 classical
 obtain ⟨E,m,H,f,u,v,t,x⟩:=a
 obtain ⟨F,n,J,g,U,Vv,T,Xb⟩:=d
 refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 .intro i
  refine Fin.addCases (fun k=>?_) (fun k=>?_) i
  .rw[Fin.append_left]
   exact (u k).trans sub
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
  refine Fin.addCases (fun k=>?_) (fun k=>?_) i
  .rw[Fin.append_left,Fin.append_left]
   exact t k
  .rw[Fin.append_right,Fin.append_right]
   exact T k
 .rw[Fin.sum_univ_add]
  simp only[Fin.append_left,Fin.append_right]
  have h:=Finset.card_union_le E F
  omega
end ucb
end ProximityPrize.SubmissionBinaryLower
end UnitFourthCostLemmas52
