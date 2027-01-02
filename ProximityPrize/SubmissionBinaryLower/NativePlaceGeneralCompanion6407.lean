import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv
open Fl ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2500000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
noncomputable def umN (D:kA)(q:K[X]):E:=
 rationalDerivative (ji q*Hj (St D))
noncomputable def Uy {D:kA}(S:pX D)(q r:K[X]):E:=
 (ji r+ji q*(Ec S)^2)/(ji jF)^2
noncomputable def PE (p q r:K[X]):E:=
 ((ji p)^2+ji q*ji r)/(ji jF)^2
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun e=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
private lemma mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma ukF{D:kA}(S:pX D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative):
  PE p q r≠0:=by
 have e:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
  unfold PE
  rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ mn)]
 have z:=u4q S (ji p) (ji q) (ji r) (ji jF)
  (PE p q r) (by rw[<-map_pow,p2]) (by rw[<-map_pow,a])
  (by rw[<-map_pow,b]) e
 intro h
 simp only[h,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at z
 exact mul_ne_zero (pow_ne_zero 2 (nz _ (mt (uhb _).mp S.hp)))
  (nz _ (mt (uhb _).mp S.ut9)) z.symm
private lemma lOO{F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (M:FractionRing F[X]):
  rationalDerivative (M^5)=M^4*rationalDerivative M:=by
 rw[show (5:ℕ)=4+1 by decide,pow_add,pow_one,TA,
  u5L,zero_mul,zero_add]
private lemma mjv{F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (a b c M f O lam q r v R T:FractionRing F[X])
  (m:a*b=M*f)(k:rationalDerivative f=O^2)
  (l:rationalDerivative M=lam)
  (n:rationalDerivative (a*b)=q^2)(p:rationalDerivative (b*c)=r^2)
  (h:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4)):
  q*v^2+r=M^2*(O*R^2+q*T^2):=by
 let H:=a*v^4+b*v^2+c
 have o:q^2=lam*f+M*O^2:=by
  rw[<-n,m,TA,l,k]
 have g:rationalDerivative (b*H)=(q*v^2+r)^2:=by
  have e:b*H=(a*b)*v^4+b^2*v^2+b*c:=by unfold H;ring
  rw[e,ufR,ufR,TA (a*b) _,
   TA (b^2) _,u5L,uhJ,
   uhJ,n,p,mul_zero,zero_mul,mul_zero,add_zero,zero_add,
   add_pow_char _ _ 2,mul_pow,<-pow_mul]<;>ring
 have j:rationalDerivative (b*H)=(M^2*(O*R^2+q*T^2))^2:=by
  have e:b*H=M^4*f*R^4+M^5*f*T^4:=by
   unfold H
   rw[h]
   linear_combination (M^3*R^4+M^4*T^4)*m
  have first:rationalDerivative (M^4*f*R^4)=M^4*O^2*R^4:=by
   rw[TA,TA,u5L,
    u5L,k,zero_mul,zero_add,mul_zero,add_zero]
  have d:rationalDerivative (M^5*f*T^4)=M^4*q^2*T^4:=by
   rw[TA,TA,lOO,l,k,
    u5L,mul_zero,add_zero,o]
   ring
  rw[e,ufR,first,d,mul_pow,add_pow_char _ _ 2,mul_pow,mul_pow,
   <-pow_mul,<-pow_mul,<-pow_mul]
  ring
 exact(sq_eq_sq_iff_eq_or_eq_neg.mp (g.symm.trans j)).elim id
  (fun h=>h.trans (CharTwo.neg_eq _))
lemma u4w{D:kA}(S:pX D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (n:q^2=(D.gj 2*D.gj 1).derivative)(y:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  let v:=Ec S
  let M:=ji jF
  let a:=ji (D.gj 2)
  let O:=Hj (St D)
  let d:=ji (C (jF.coeff 1))
  let k:=((ji p)^2+ji q*ji r)/M^2
  ji q*v^2+ji r=M^2*(O*R^2+ji q*T^2) /\
  k=d*a^2*R^4+ji q*O*R^2+(ji q)^2*T^2 /\
  rationalDerivative k=rationalDerivative (ji q*O)*R^2:=by
 let v:=Ec S
 let M:=ji jF
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 let f:=St D
 let O:=Hj f
 let d:=ji (C (jF.coeff 1))
 let k:=((ji p)^2+ji q*ji r)/M^2
 have s:rationalDerivative M=d:=by
  dsimp only[M,d]
  rw[ufU,ue4.1]
 have t:a*b=M*f:=by
  unfold a b M f St
  rw[<-map_mul,mul_comm (ji jF),div_mul_cancel₀ _ mn]
 have u:rationalDerivative f=O^2:=rfl
 have x:rationalDerivative (a*b)=(ji q)^2:=by
  unfold a b
  rw[<-map_mul,ufU,<-n,map_pow]
 have z:rationalDerivative (b*c)=(ji r)^2:=by
  unfold b c
  rw[<-map_mul,ufU,<-y,map_pow]
 have h:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at norm
  simpa only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] using norm
 have H:a*v^4+b*v^2+c=a*(M^3*R^4+M^4*T^4):=
  ((div_eq_iff (nz _ D.GV)).mp h).trans (mul_comm _ _)
 have e:=mjv a b c M f O d (ji q) (ji r) v R T t u s x z H
 obtain⟨gamma,gamma4,line⟩:=u0r S p q p2 n R T norm
 have g:(ji (C gamma))^4=d:=by rw[<-map_pow,<-C_pow,gamma4]
 have o:(ji q*v+ji p)^2=d*M^2*a^2*R^4:=by
  change (ji q*v+ji p)^2=_
  rw[show ji q*v+ji p=M*a*(ji (C gamma)*R)^2 from line,
   mul_pow,mul_pow,<-pow_mul,mul_pow,g]
  ring
 have m:k=d*a^2*R^4+ji q*O*R^2+(ji q)^2*T^2:=by
  unfold k
  apply(div_eq_iff (pow_ne_zero 2 mn)).mpr
  rw[add_pow_char _ _ 2,mul_pow] at o
  linear_combination o+(ji q)*e-((ji q)^2*v^2)*CharTwo.two_eq_zero (R:=E)
 refine⟨e,m,?_⟩
 change rationalDerivative k=rationalDerivative (ji q*O)*R^2
 have w:rationalDerivative d=0:=by
  dsimp only[d]
  rw[ufU,derivative_C,map_zero]
 have j:rationalDerivative (d*a^2*R^4)=0:=by
  rw[TA,TA,u5L,
   uhJ,w,zero_mul,mul_zero,add_zero,zero_mul,mul_zero,add_zero]
 have l:rationalDerivative ((ji q)^2*T^2)=0:=by
  rw[<-mul_pow,uhJ]
 rw[m,ufR,ufR,j,l,zero_add,add_zero,
  TA,uhJ,mul_zero,add_zero]
lemma utn{D:kA}(S:pX D)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (d:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ji q*Uy S q r=
   PE p q r+
    ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4:=by
 obtain⟨u,k,_⟩:=u4w S p q r p2 d e R T norm
 let a:=ji q
 let b:=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4
 have c:Uy S q r=
   Hj (St D)*R^2+a*T^2:=by
  unfold Uy
  rw[add_comm (ji r),u,mul_comm ((ji jF)^2),
   mul_div_cancel_right₀ _ (pow_ne_zero _ mn)]
 change PE p q r=b+a*Hj (St D)*R^2+a^2*T^2 at k
 rw[c,k]
 linear_combination -b*CharTwo.two_eq_zero (R:=E)
