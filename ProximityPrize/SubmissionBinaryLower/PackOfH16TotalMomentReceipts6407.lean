import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.KW
open ubw uck
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def bFH(w W s J k r i:ℕ):ℕ:=
 let a:=k*(w-1)+r*w+2*i*w
 if k+r<=s/\k+r+2*i<=J/\a<=W then (W-a)/2+1 else 0
lemma hSD(w W s J k r i x:ℕ):
  x< bFH w W s J k r i ↔
   k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w+2*x<=W:=by
 unfold bFH
 dsimp only
 split_ifs with h
 ·obtain⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 ·constructor
  ·intro
   omega
  ·rintro⟨hs,hj,hw⟩
   exact(h ⟨hs,hj,by omega⟩).elim
abbrev gAq(w W s q T J:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (bFH w W s J k.val r.val i.val)×Fin (T+1-q*(k.val+r.val+2*i.val))
noncomputable def iDL (w W s q T J:ℕ)(hw:0< w):
  Tg w W s q T J ≃ gAq w W s q T J where
 toFun a:=by
  obtain⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩:=a
  obtain⟨hr,hs,hw'⟩:=(uew w W s hw k r i x).mp mem
  have hj:k+r+2*i<=J:=by change 2*i+r+k<=J at cap;omega
  have castZ:z.val< T+1-q*(k+r+2*i):=by
   have zr:=z.isLt
   change z.val< T+1-q*(2*i+r+k) at zr
   rwa [show k+r+2*i=2*i+r+k by omega]
  exact⟨⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩,
   ⟨⟨x,(hSD w W s J k r i x).mpr ⟨hs,hj,hw'⟩⟩,⟨z.val,castZ⟩⟩⟩
 invFun a:=by
  obtain⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  have hh:x< bFH w W s J k r i:=hx
  obtain⟨hs,hj,hw'⟩:=(hSD w W s J k r i x).mp hh
  let e:KerDIdx w W s:=⟨(k,r,i,x),(uew w W s hw _ _ _ _).mpr ⟨hr,hs,hw'⟩⟩
  have hz':z< width q T e:=by
   change z< T+1-q*(k+r+2*i) at hz
   change z< T+1-q*(2*i+r+k)
   rwa [show 2*i+r+k=k+r+2*i by omega]
  have grade':grade e.val<=J:=by change 2*i+r+k<=J;omega
  exact⟨⟨e,⟨z,hz'⟩⟩,grade'⟩
 left_inv a:=by
  obtain⟨⟨⟨⟨k,r,i,x⟩,mem⟩,z⟩,cap⟩:=a
  rfl
 right_inv a:=by
  obtain⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩,⟨z,hz⟩⟩:=a
  rfl
end ProximityPrize.SubmissionBinaryLower.KW
section
namespace ProximityPrize.SubmissionBinaryLower.KW
open scoped BigOperators
lemma ftW(s J:ℕ)(f:ℕ->ℕ->ℕ->ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have a (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have b (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[a,b]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
def aay(w W s q T J a:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2, ∑ i∈Finset.range (J/2+1),
  if k+r<=s/\k+r+2*i<=J then
   (W-(k*(w-1)+r*w+2*i*w)+a)*(T+1-q*(k+r+2*i))
  else 0
lemma uki(w W s q T J:ℕ)(m:0< w)(d:w*J<=W):
  aay w W s q T J 1<=2*Fintype.card (Tg w W s q T J) /\
  2*Fintype.card (Tg w W s q T J)<=aay w W s q T J 2:=by
 classical
 have g:Fintype.card (Tg w W s q T J)=
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2, ∑ i∈Finset.range (J/2+1),
    bFH w W s J k r i*(T+1-q*(k+r+2*i)):=by
  rw[Fintype.card_congr (iDL w W s q T J m)]
  simp only[gAq,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact ftW s J (fun k r i=>bFH w W s J k r i*(T+1-q*(k+r+2*i)))
 rw[g]
 simp only[aay,Finset.mul_sum]
 have b (k r i:ℕ):
   (if k+r<=s/\k+r+2*i<=J then
    (W-(k*(w-1)+r*w+2*i*w)+1)*(T+1-q*(k+r+2*i)) else 0) <=
     2*(bFH w W s J k r i*(T+1-q*(k+r+2*i))) /\
   2*(bFH w W s J k r i*(T+1-q*(k+r+2*i))) <=
   (if k+r<=s/\k+r+2*i<=J then
    (W-(k*(w-1)+r*w+2*i*w)+2)*(T+1-q*(k+r+2*i)) else 0):=by
  by_cases a:k+r<=s/\k+r+2*i<=J
  ·have l:=Nat.mul_le_mul_right w a.2
   have j:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
   have h:k*(w-1)+r*w+2*i*w<=(k+r+2*i)*w:=by
    rw[add_mul,add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add_right j _) _
   have c:k*(w-1)+r*w+2*i*w<=W:=
    h.trans (l.trans (by simpa only[Nat.mul_comm] using d))
   have on:k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w<=W:=
    ⟨a.1,a.2,c⟩
   simp only[ite_eq_left a,bFH,ite_eq_left on,<-mul_assoc]
   constructor<;>apply Nat.mul_le_mul_right<;>omega
  ·have e: ¬(k+r<=s/\k+r+2*i<=J/\k*(w-1)+r*w+2*i*w<=W):=
    fun f=>a ⟨f.1,f.2.1⟩
   simp[a,bFH,e]
 constructor<;>
  apply Finset.sum_le_sum<;>intro k _<;>
  apply Finset.sum_le_sum<;>intro r _<;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact(b k r i).1
 ·exact(b k r i).2
end ProximityPrize.SubmissionBinaryLower.KW
section
namespace ProximityPrize.SubmissionBinaryLower.KW
open scoped BigOperators
def qJ(s d:ℕ):ℕ:=min s d-(if s< d/\(d-s)%2=1 then 1 else 0)
lemma u0H{s d k:ℕ}(f:0< s):
  k<=qJ s d↔k<=d/\k+(d-k)%2<=s:=by
 unfold qJ
 by_cases h:s< d/\(d-s)%2=1
 ·rw[if_pos h,min_eq_left (by omega:s<=d)]
  constructor
  ·intro a
   omega
  ·rintro⟨a,hr⟩
   by_contra c
   have e:k=s:=by omega
   rw[e,h.2] at hr
   omega
 ·rw[if_neg h,Nat.sub_zero]
  constructor
  ·intro a
   have b:=le_min_iff.mp a
   by_cases e:k=s
   ·subst k
    have g:(d-s)%2=0:=by omega
    omega
   ·omega
  ·rintro⟨a,hr⟩
   exact le_min (by omega) a
private abbrev erE(s J:ℕ):=
 {a:Fin (s+1)×Fin 2×Fin (J/2+1) //
  a.1.val+a.2.1.val<=s/\a.1.val+a.2.1.val+2*a.2.2.val<=J}
private abbrev fFL(s J:ℕ):=Σ d:Fin (J+1),Fin (qJ s d.val+1)
def ikH(s J:ℕ)(hs:0< s):erE s J ≃ fFL s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  obtain⟨h₁,h₂⟩:=a.property
  change k+r<=s at h₁
  change d<=J at h₂
  have hr:r<2:=a.val.2.1.isLt
  have e:(d-k)%2=r:=by dsimp[d];omega
  exact⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((u0H hs).mpr ⟨by dsimp[d];omega,e.symm ▸ h₁⟩)⟩⟩
 invFun a:=by
  let d:=a.1.val
  let k:=a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=(u0H hs).mp (Nat.le_of_lt_succ a.2.isLt)
  change k<=d/\k+r<=s at hh
  have hd:d<=J:=a.1.isLt |> Nat.le_of_lt_succ
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have e:k+r+2*i=d:=by dsimp[r,i];omega
  exact⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
 left_inv a:=by
  obtain⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  apply Prod.ext
  ·apply Fin.ext
   rfl
  ·apply Prod.ext
   ·apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)%2=r.val
    have:=r.isLt
    omega
   ·apply Fin.ext
    change (k.val+r.val+2*i.val-k.val)/2=i.val
    have:=r.isLt
    omega
 right_inv a:=by
  obtain⟨d,k⟩:=a
  have hh:=(u0H hs).mp (Nat.le_of_lt_succ k.isLt)
  have e:k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·exact(Fin.heq_ext_iff (congrArg (fun a=>qJ s a+1) e)).mpr rfl
lemma fo4(s J:ℕ)(b:0< s)(f:ℕ->ℕ->ℕ):
  (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
   if k.val+r.val<=s/\k.val+r.val+2*i.val<=J then f (k.val+r.val+2*i.val) k.val else 0)=
   ∑ d:Fin (J+1),∑ k:Fin (qJ s d.val+1),f d.val k.val:=by
 classical
 have e:=Fintype.sum_equiv (ikH s J b)
  (fun t:erE s J=>f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:fFL s J=>f t.1.val t.2.val)
  (fun _=>rfl)
 rw[Fintype.sum_sigma] at e
 have a:(∑ t:erE s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)=
   ∑ t:Fin (s+1)×Fin 2×Fin (J/2+1),
    if t.1.val+t.2.1.val<=s/\t.1.val+t.2.1.val+2*t.2.2.val<=J
    then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<- Finset.sum_filter]
  simpa only[Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1)×Fin 2×Fin (J/2+1)=>
    t.1.val+t.2.1.val<=s/\t.1.val+t.2.1.val+2*t.2.2.val<=J)
   (fun t=>f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[a,Fintype.sum_prod_type] at e
 simpa only[Fintype.sum_prod_type] using e
lemma lZQ(w W s q T J c:ℕ)(j:0< s)(l:1<=w)(b:w*J<=W):
  aay w W s q T J c=
   ∑ d∈Finset.range (J+1),
    let a:=qJ s d
    ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d):=by
 classical
 let f (d k:ℕ):=(W-w*d+c+k)*(T+1-q*d)
 unfold aay
 rw[<- ftW]
 calc
  _= ∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),
    if k.val+r.val<=s/\k.val+r.val+2*i.val<=J
    then f (k.val+r.val+2*i.val) k.val else 0:=by
   apply Finset.sum_congr rfl
   intro k _
   apply Finset.sum_congr rfl
   intro r _
   apply Finset.sum_congr rfl
   intro i _
   by_cases h:k.val+r.val<=s/\k.val+r.val+2*i.val<=J
   ·simp only[ite_eq_left h,f]
    have t:w*(k.val+r.val+2*i.val)<=W:=(Nat.mul_le_mul_left _ h.2).trans b
    have m:w*(k.val+r.val+2*i.val)=
      k.val*(w-1)+r.val*w+2*i.val*w+k.val:=by
     have e:=Nat.mul_sub_left_distrib k.val w 1
     rw[Nat.mul_one] at e
     have g:=Nat.mul_le_mul_left k.val l
     rw[mul_one] at g
     rw[mul_add,mul_add,show w*k.val=k.val*w by ring,
      show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
     omega
    exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
   ·simp[h]
  _= ∑ d:Fin (J+1),∑ k:Fin (qJ s d.val+1),f d.val k.val:=
   fo4 s J j f
  _=_:=by
   rw[Fin.sum_univ_eq_sum_range (fun d=> ∑ k:Fin (qJ s d+1),f d k) (J+1)]
   apply Finset.sum_congr rfl
   intro d _
   rw[Fin.sum_univ_eq_sum_range]
   change (∑ k∈Finset.range (qJ s d+1),(W-w*d+c+k)*(T+1-q*d))=_
   rw[<-Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Finset.sum_range_id]
   rw[Nat.add_sub_cancel,Nat.mul_comm (qJ s d+1)]
   simp only[Nat.cast_id]
end ProximityPrize.SubmissionBinaryLower.KW
end
section
namespace ProximityPrize.SubmissionBinaryLower.KW
open scoped BigOperators
def aM2(s d:ℕ):ℕ:=qJ s d+1
def a5g(w s d:ℕ):ℕ:=
 w*d*aM2 s d-(qJ s d)*aM2 s d/2
def azb(w s d:ℕ):ℕ×ℕ×ℕ×ℕ:=
 (aM2 s d,d*aM2 s d,a5g w s d,d*a5g w s d)
def ae3(w s n:ℕ):ℕ×ℕ×ℕ×ℕ:=
 ∑ d∈Finset.range n,azb w s d
lemma ulF(w W s q T J c:ℕ)(o:0< s)(p:1<=w)
  (f:w*J<=W)(b:q*J<=T+1):
  let m:=ae3 w s (J+1)
  aay w W s q T J c+(W+c)*q*m.2.1+(T+1)*m.2.2.1=
  (W+c)*(T+1)*m.1+q*m.2.2.2:=by
 rw[lZQ w W s q T J c o p f]
 have z:((ae3 w s (J+1)).1)= ∑ d∈Finset.range (J+1),aM2 s d:=by
  exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
 have A:((ae3 w s (J+1)).2.1)= ∑ d∈Finset.range (J+1),d*aM2 s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
 have B:((ae3 w s (J+1)).2.2.1)= ∑ d∈Finset.range (J+1),a5g w s d:=by
  exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 have D:((ae3 w s (J+1)).2.2.2)= ∑ d∈Finset.range (J+1),d*a5g w s d:=by
  exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
 dsimp only
 rw[z,A,B,D]
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d v
 have h:d<=J:=Nat.le_of_lt_succ (Finset.mem_range.mp v)
 let n:=aM2 s d
 let a:=qJ s d
 let C:=a5g w s d
 have r:a<=d:=(u0H o).mp (le_refl a) |>.1
 have y:a*(a+1)/2<=w*d*n:=by
  apply(Nat.div_le_self _ _).trans
  change a*n<=w*d*n
  exact Nat.mul_le_mul_right _ (r.trans (Nat.le_mul_of_pos_left _ p))
 have t:C+a*(a+1)/2=w*d*n:=Nat.sub_add_cancel y
 have u:W-w*d+w*d=W:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ h).trans f)
 have g:T+1-q*d+q*d=T+1:=Nat.sub_add_cancel ((Nat.mul_le_mul_left _ h).trans b)
 have l:(a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n:=by
  change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
  rw[add_assoc,add_comm _ C,t,mul_comm n,<-add_mul,
   add_right_comm (W-w*d) c (w*d),u]
 change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
  (W+c)*(T+1)*n+q*(d*C)
 have e:=congrArg (fun x:ℕ=>x*(T+1-q*d)) l
 rw[Nat.add_mul] at e
 have j:=congrArg (fun x:ℕ=>(W+c)*n*x) g
 have k:=congrArg (C*·) g
 rw[Nat.mul_add] at j k
 ring_nf at e j k ⊢
 omega
end ProximityPrize.SubmissionBinaryLower.KW
end
section
namespace ProximityPrize.SubmissionBinaryLower.nUF
open KW
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
