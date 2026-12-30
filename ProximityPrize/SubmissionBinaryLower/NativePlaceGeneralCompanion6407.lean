import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP
open ucB ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2500000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
noncomputable def umN (D:Mt) (q:K[X]):E:=
 Ou (KT q*ABB (udN D))
noncomputable def ud5 {D:Mt} (S:Ra D) (q r:K[X]):E:=
 (KT r+KT q*(iV S)^2)/(KT LY)^2
noncomputable def udG (p q r:K[X]):E:=
 ((KT p)^2+KT q*KT r)/(KT LY)^2
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun e=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
private theorem mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem ukF {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  udG p q r≠0:=by
 have e:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
  unfold udG
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have z:=u4q S (KT p) (KT q) (KT r) (KT LY)
  (udG p q r) (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2])
  (by rw[<-map_pow,r2]) e
 intro h
 simp only[h,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
 exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
  (nz _ (mt (uhb _).mp S.ut9)) z.symm
private theorem K2 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (M:FractionRing F[X]):
  Ou (M^5)=M^4*Ou M:=by
 rw[show (5:ℕ)=4+1 by decide,pow_add,pow_one,ugO,
  u5L,zero_mul,zero_add]
private theorem K3 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (a b c M f O lam q r v R T:FractionRing F[X])
  (ab:a*b=M*f) (Mf:Ou f=O^2)
  (Md:Ou M=lam)
  (qd:Ou (a*b)=q^2) (rd:Ou (b*c)=r^2)
  (h:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4)):
  q*v^2+r=M^2*(O*R^2+q*T^2):=by
 let H:=a*v^4+b*v^2+c
 have qf:q^2=lam*f+M*O^2:=by
  rw[<-qd,ab,ugO,Md,Mf]
 have AdM:Ou (b*H)=(q*v^2+r)^2:=by
  have e:b*H=(a*b)*v^4+b^2*v^2+b*c:=by unfold H;ring
  rw[e,ufR,ufR,ugO (a*b) _,
   ugO (b^2) _,u5L,uhJ,
   uhJ,qd,rd,mul_zero,zero_mul,mul_zero,add_zero,zero_add,
   add_pow_char _ _ 2,mul_pow,<-pow_mul]<;>ring
 have Af5:Ou (b*H)=(M^2*(O*R^2+q*T^2))^2:=by
  have e:b*H=M^4*f*R^4+M^5*f*T^4:=by
   unfold H
   rw[h]
   linear_combination (M^3*R^4+M^4*T^4)*ab
  have first:Ou (M^4*f*R^4)=M^4*O^2*R^4:=by
   rw[ugO,ugO,u5L,
    u5L,Mf,zero_mul,zero_add,mul_zero,add_zero]
  have second:Ou (M^5*f*T^4)=M^4*q^2*T^4:=by
   rw[ugO,ugO,K2,Md,Mf,
    u5L,mul_zero,add_zero,qf]
   ring
  rw[e,ufR,first,second,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,
   <-pow_mul,<-pow_mul,<-pow_mul]
  ring
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp (AdM.symm.trans Af5)).elim id
  (fun h=>h.trans (CharTwo.neg_eq _))
theorem u4w {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  let v:=iV S
  let M:=KT LY
  let a:=KT (D.gj 2)
  let O:=ABB (udN D)
  let lam:=KT (C (LY.coeff 1))
  let k:=((KT p)^2+KT q*KT r)/M^2
  KT q*v^2+KT r=M^2*(O*R^2+KT q*T^2)/\
  k=lam*a^2*R^4+KT q*O*R^2+(KT q)^2*T^2/\
  Ou k=Ou (KT q*O)*R^2:=by
 let v:=iV S
 let M:=KT LY
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 let f:=udN D
 let O:=ABB f
 let lam:=KT (C (LY.coeff 1))
 let k:=((KT p)^2+KT q*KT r)/M^2
 have Md:Ou M=lam:=by
  dsimp only[M,lam]
  rw[ufU,ue4.1]
 have ab:a*b=M*f:=by
  unfold a b M f udN
  rw[<-map_mul,mul_comm (KT LY),div_mul_cancel₀ _ mn]
 have fn:Ou f=O^2:=rfl
 have qf:Ou (a*b)=(KT q)^2:=by
  unfold a b
  rw[<-map_mul,ufU,<-q2,map_pow]
 have rf:Ou (b*c)=(KT r)^2:=by
  unfold b c
  rw[<-map_mul,ufU,<-r2,map_pow]
 have form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at norm
  simpa only [Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C] using norm
 have H:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4):=
  ((div_eq_iff (nz _ D.ucc)).mp form).trans (mul_comm _ _)
 have comp:=K3 a b c M f O lam (KT q) (KT r) v R T ab fn Md qf rf H
 obtain ⟨gamma,Civ,line⟩:=u0r S p q p2 q2 R T norm
 have g:(KT (C gamma))^4=lam:=by rw[<-map_pow,<-C_pow,Civ]
 have sq:(KT q*v+KT p)^2=lam*M^2*a^2*R^4:=by
  change (KT q*v+KT p)^2=_
  rw[show KT q*v+KT p=M*a*(KT (C gamma)*R)^2 from line,
   mul_pow,mul_pow,<-pow_mul,mul_pow,g]
  ring
 have rhs:k=lam*a^2*R^4+KT q*O*R^2+(KT q)^2*T^2:=by
  unfold k
  apply (div_eq_iff (pow_ne_zero 2 mn)).mpr
  rw[add_pow_char _ _ 2,mul_pow] at sq
  linear_combination sq+(KT q)*comp-((KT q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
 refine ⟨comp,rhs,?_⟩
 change Ou k=Ou (KT q*O)*R^2
 have ld:Ou lam=0:=by
  dsimp only[lam]
  rw[ufU,derivative_C,map_zero]
 have ACX:Ou (lam*a^2*R^4)=0:=by
  rw[ugO,ugO,u5L,
   uhJ,ld,zero_mul,mul_zero,add_zero,zero_mul,mul_zero,add_zero]
 have AM1:Ou ((KT q)^2*T^2)=0:=by
  rw[<-mul_pow,uhJ]
 rw[rhs,ufR,ufR,ACX,AM1,zero_add,add_zero,
  ugO,uhJ,mul_zero,add_zero]
theorem utn {D:Mt} (S:Ra D)
  (p q r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  KT q*ud5 S q r=
   udG p q r+
    KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4:=by
 obtain ⟨u,k,_⟩:=u4w S p q r p2 q2 r2 R T norm
 let qM:=KT q
 let b:=KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4
 have bQ:ud5 S q r=
   ABB (udN D)*R^2+qM*T^2:=by
  unfold ud5
  rw[add_comm (KT r),u,mul_comm ((KT LY)^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 change udG p q r=b+qM*ABB (udN D)*R^2+qM^2*T^2 at k
 rw[bQ,k]
 linear_combination -b*CharTwo.two_eq_zero (R:=E)
