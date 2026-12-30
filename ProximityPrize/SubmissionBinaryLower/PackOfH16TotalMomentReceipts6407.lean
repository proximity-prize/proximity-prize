import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.udH
open ubw uck
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def EGS (w W s J k r i:ℕ):ℕ:=
 let charge:=k*(w-1)+r*w+2*i*w
 if k+r<=s/\k+r+2*i<=J/\charge<=W then (W-charge)/2+1 else 0
theorem M5T (w W s J k r i x:ℕ):
  x<EGS w W s J k r i↔
   k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w+2*x<=W:=by
 unfold EGS
 dsimp only
 split_ifs with h
 .obtain ⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 .constructor
  .intro
   omega
  .rintro ⟨hs,hj,hw⟩
   exact (h ⟨hs,hj,by omega⟩).elim
abbrev Lq5 (w W s q T J:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (EGS w W s J k.val r.val i.val) × Fin (T+1-q*(k.val+r.val+2*i.val))
noncomputable def Ogq (w W s q T J:ℕ) (hw:0<w):
  AMF w W s q T J ≃ Lq5 w W s q T J where
 toFun a:=by
  obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,Kw⟩:=a
  obtain ⟨hr,hs,hw'⟩:=(uew w W s hw k r i x).mp mem
  have hj:k+r+2*i<=J:=by change 2*i+r+k<=J at Kw;omega
  have K6:z.val<T+1-q*(k+r+2*i):=by
   have zr:=z.isLt
   change z.val<T+1-q*(2*i+r+k) at zr
   rwa [show k+r+2*i=2*i+r+k by omega]
  exact ⟨⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩,
   ⟨⟨x,(M5T w W s J k r i x).mpr ⟨hs,hj,hw'⟩⟩,⟨z.val,K6⟩⟩⟩
 invFun a:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  have hh:x<EGS w W s J k r i:=hx
  obtain ⟨hs,hj,hw'⟩:=(M5T w W s J k r i x).mp hh
  let e:UK w W s:=⟨(k,r,i,x),(uew w W s hw _ _ _ _).mpr ⟨hr,hs,hw'⟩⟩
  have hz':z<width q T e:=by
   change z<T+1-q*(k+r+2*i) at hz
   change z<T+1-q*(2*i+r+k)
   rwa [show 2*i+r+k=k+r+2*i by omega]
  have K5:ABY e.val<=J:=by change 2*i+r+k<=J;omega
  exact ⟨⟨e,⟨z,hz'⟩⟩,K5⟩
 left_inv a:=by
  obtain ⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,Kw⟩:=a
  rfl
 right_inv a:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  rfl
end ProximityPrize.SubmissionBinaryLower.udH
section
namespace ProximityPrize.SubmissionBinaryLower.udH
open scoped BigOperators
theorem JpV (s J:ℕ) (f:ℕ->ℕ->ℕ->ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=>∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
def AUh (w W s q T J correction:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\k+r+2*i<=J then
   (W-(k*(w-1)+r*w+2*i*w)+correction)*(T+1-q*(k+r+2*i))
  else 0
theorem uki (w W s q T J:ℕ) (hw:0<w) (vK:w*J<=W):
  AUh w W s q T J 1<=2*Fintype.card (AMF w W s q T J)/\
  2*Fintype.card (AMF w W s q T J)<=AUh w W s q T J 2:=by
 classical
 have eq:Fintype.card (AMF w W s q T J)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
    EGS w W s J k r i*(T+1-q*(k+r+2*i)):=by
  rw[Fintype.card_congr (Ogq w W s q T J hw)]
  simp only[Lq5,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact JpV s J (fun k r i=>EGS w W s J k r i*(T+1-q*(k+r+2*i)))
 rw[eq]
 simp only[AUh,Finset.mul_sum]
 have AoU (k r i:ℕ):
   (if k+r<=s/\k+r+2*i<=J then
    (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0)<=
     2*(EGS w W s J k r i*(T+1-q*(k+r+2*i)))/\
   2*(EGS w W s J k r i*(T+1-q*(k+r+2*i)))<=
   (if k+r<=s/\k+r+2*i<=J then
    (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0):=by
  by_cases valid:k+r<=s/\k+r+2*i<=J
  .have ht:=Nat.mul_le_mul_right w valid.2
   have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
   have hc:k*(w-1)+r*w+2*i*w<=(k+r+2*i)*w:=by
    rw[add_mul,add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have weight:k*(w-1)+r*w+2*i*w<=W:=
    hc.trans (ht.trans (by simpa only [Nat.mul_comm] using vK))
   have on:k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w<=W:=
    ⟨valid.1,valid.2,weight⟩
   simp only[ite_eq_left valid,EGS,ite_eq_left on,<-mul_assoc]
   constructor<;>apply Nat.mul_le_mul_right<;>omega
  .have neg:¬(k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w<=W):=
    fun hh=>valid ⟨hh.1,hh.2.1⟩
   simp[valid,EGS,neg]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 .exact (AoU k r i).1
 .exact (AoU k r i).2
end ProximityPrize.SubmissionBinaryLower.udH
section
namespace ProximityPrize.SubmissionBinaryLower.udH
open scoped BigOperators
def AOD (s d:ℕ):ℕ:=min s d-(if s<d/\(d-s)%2=1 then 1 else 0)
theorem u0H {s d k:ℕ} (hs:0<s):
  k<=AOD s d↔k<=d/\k+(d-k)%2<=s:=by
 unfold AOD
 by_cases h:s<d/\(d-s)%2=1
 .rw[if_pos h,min_eq_left (by omega:s<=d)]
  constructor
  .intro hk
   omega
  .rintro ⟨hk,hr⟩
   by_contra hn
   have e:k=s:=by omega
   rw[e,h.2] at hr
   omega
 .rw[if_neg h,Nat.sub_zero]
  constructor
  .intro hk
   have hk':=le_min_iff.mp hk
   by_cases e:k=s
   .subst k
    have hz:(d-s)%2=0:=by omega
    omega
   .omega
  .rintro ⟨hk,hr⟩
   exact le_min (by omega) hk
private abbrev K2 (s J:ℕ):=
 { a:Fin (s+1) × Fin 2 × Fin (J/2+1)//
  a.1.val+a.2.1.val<=s/\a.1.val+a.2.1.val+2*a.2.2.val<=J}
private abbrev K3 (s J:ℕ):=Σ d:Fin (J+1),Fin (AOD s d.val+1)
def ORK (s J:ℕ) (hs:0<s):K2 s J ≃ K3 s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  obtain ⟨ACX,AM1⟩:=a.property
  change k+r<=s at ACX
  change d<=J at AM1
  have hr:r<2:=a.val.2.1.isLt
  have e:(d-k)%2=r:=by dsimp[d];omega
  exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((u0H hs).mpr ⟨by dsimp[d];omega,e.symm ▸ ACX⟩)⟩⟩
 invFun a:=by
  let d:=a.1.val
  let k:=a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=(u0H hs).mp (Nat.le_of_lt_succ a.2.isLt)
  change k<=d/\k+r<=s at hh
  have hd:d<=J:=a.1.isLt |>Nat.le_of_lt_succ
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have e:k+r+2*i=d:=by dsimp[r,i];omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  apply Prod.ext
  .apply Fin.ext
   rfl
  .apply Prod.ext
   .apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)%2=r.val
    have:=r.isLt
    omega
   .apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)/2=i.val
    have:=r.isLt
    omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a
  have hh:=(u0H hs).mp (Nat.le_of_lt_succ k.isLt)
  have e:k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val:=by omega
  apply Sigma.ext
  .exact Fin.ext e
  .exact (Fin.heq_ext_iff (congrArg (fun a=>AOD s a+1) e)).mpr rfl
theorem Jk0 (s J:ℕ) (hs:0<s) (f:ℕ->ℕ->ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
   if k.val+r.val<=s/\k.val+r.val+2*i.val<=J then f (k.val+r.val+2*i.val) k.val else 0)=
   ∑ d:Fin (J+1),∑ k:Fin (AOD s d.val+1),f d.val k.val:=by
 classical
 have e:=Fintype.sum_equiv (ORK s J hs)
  (fun t:K2 s J=>f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:K3 s J=>f t.1.val t.2.val)
  (fun _=>rfl)
 rw[Fintype.sum_sigma] at e
 have eq:(∑ t:K2 s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)=
   ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
    if t.1.val+t.2.1.val<=s/\t.1.val+t.2.1.val+2*t.2.2.val<=J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=>
    t.1.val+t.2.1.val<=s/\t.1.val+t.2.1.val+2*t.2.2.val<=J)
   (fun t=>f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[eq,Fintype.sum_prod_type] at e
 simpa only [Fintype.sum_prod_type] using e
theorem SNv (w W s q T J c:ℕ) (hs:0<s) (w':1<=w) (vK:w*J<=W):
  AUh w W s q T J c=
   ∑ d∈Finset.range (J+1),
    let a:=AOD s d
    ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d):=by
 classical
 let f (d k:ℕ):=(W-w*d+c+k)*(T+1-q*d)
 unfold AUh
 rw[<-JpV]
 calc
  _=∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
    if k.val+r.val<=s/\k.val+r.val+2*i.val<=J
    then f (k.val+r.val+2*i.val) k.val else 0:=by
   apply Finset.sum_congr rfl
   intro k _
   apply Finset.sum_congr rfl
   intro r _
   apply Finset.sum_congr rfl
   intro i _
   by_cases h:k.val+r.val<=s/\k.val+r.val+2*i.val<=J
   .simp only[ite_eq_left h,f]
    have t:w*(k.val+r.val+2*i.val)<=W:=(Nat.mul_le_mul_left _ h.2).trans vK
    have c':w*(k.val+r.val+2*i.val)=
      k.val*(w-1)+r.val*w+2*i.val*w+k.val:=by
     have h':=Nat.mul_sub_left_distrib k.val w 1
     rw[Nat.mul_one] at h'
     have hk:=Nat.mul_le_mul_left k.val w'
     rw[mul_one] at hk
     rw[mul_add,mul_add,show w*k.val=k.val*w by ring,
      show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
     omega
    exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
   .simp[h]
  _=∑ d:Fin (J+1),∑ k:Fin (AOD s d.val+1),f d.val k.val:=
   Jk0 s J hs f
  _=_:=by
   rw[Fin.sum_univ_eq_sum_range (fun d=>∑ k:Fin (AOD s d+1),f d k) (J+1)]
   apply Finset.sum_congr rfl
   intro d _
   rw[Fin.sum_univ_eq_sum_range]
   change (∑ k∈Finset.range (AOD s d+1),(W-w*d+c+k)*(T+1-q*d))=_
   rw[<-Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_range_id]
   rw[Nat.add_sub_cancel,Nat.mul_comm (AOD s d+1)]
   simp only[Nat.cast_id]
end ProximityPrize.SubmissionBinaryLower.udH
end
section
namespace ProximityPrize.SubmissionBinaryLower.udH
open scoped BigOperators
def CCi (s d:ℕ):ℕ:=AOD s d+1
def Cws (w s d:ℕ):ℕ:=
 w*d*CCi s d-(AOD s d)*CCi s d/2
def Bch (w s d:ℕ):ℕ×ℕ×ℕ×ℕ:=
 (CCi s d,d*CCi s d,Cws w s d,d*Cws w s d)
def AiE (w s n:ℕ):ℕ×ℕ×ℕ×ℕ:=
 ∑ d∈Finset.range n,Bch w s d
theorem ulF (w W s q T J c:ℕ) (hs:0<s) (hw:1<=w)
  (vK:w*J<=W) (K4:q*J<=T+1):
  let m:=AiE w s (J+1)
  AUh w W s q T J c+(W+c)*q*m.2.1+(T+1)*m.2.2.1=
  (W+c)*(T+1)*m.1+q*m.2.2.2:=by
 rw[SNv w W s q T J c hs hw vK]
 have p1:((AiE w s (J+1)).1)=∑ d∈Finset.range (J+1),CCi s d:=by
  exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
 have p2:((AiE w s (J+1)).2.1)=∑ d∈Finset.range (J+1),d*CCi s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
 have p3:((AiE w s (J+1)).2.2.1)=∑ d∈Finset.range (J+1),Cws w s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 have p4:((AiE w s (J+1)).2.2.2)=∑ d∈Finset.range (J+1),d*Cws w s d:=by
  exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 dsimp only
 rw[p1,p2,p3,p4]
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d hd
 have dj:d<=J:=Nat.le_of_lt_succ (Finset.mem_range.mp hd)
 let n:=CCi s d
 let a:=AOD s d
 let C:=Cws w s d
 have a0:a<=d:=(u0H hs).mp (le_refl a) |>.1
 have n0:a*(a+1)/2<=w*d*n:=by
  apply (Nat.div_le_self _ _).trans
  change a*n<=w*d*n
  exact Nat.mul_le_mul_right _ (a0.trans (Nat.le_mul_of_pos_left _ hw))
 have ch:C+a*(a+1)/2=w*d*n:=Nat.sub_add_cancel n0
 have cw:W-w*d+w*d=W:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans vK)
 have cg:T+1-q*d+q*d=T+1:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans K4)
 have l:(a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n:=by
  change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
  rw[add_assoc,add_comm _ C,ch,mul_comm n,<-add_mul,
   add_right_comm (W-w*d) c (w*d),cw]
 change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
  (W+c)*(T+1)*n+q*(d*C)
 have fact:=congrArg (fun x:ℕ=>x*(T+1-q*d)) l
 rw[Nat.add_mul] at fact
 have ga:=congrArg (fun x:ℕ=>(W+c)*n*x) cg
 have gb:=congrArg (C*·) cg
 rw[Nat.mul_add] at ga gb
 ring_nf at fact ga gb ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.udH
end
section
namespace ProximityPrize.SubmissionBinaryLower.uD2S
open udH
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
