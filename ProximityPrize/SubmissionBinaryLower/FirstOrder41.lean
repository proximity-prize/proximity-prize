import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY lY.kA
open Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma u5M(v:E)(on:Hj v≠0):
  2*jO (Hj v)+1<=jO v:=by
 have c:=ujh v (pow_ne_zero 2 on)
 change jO ((Hj v)^2)<=_ at c
 rw[El on] at c
 omega
private lemma lM5(v:E)(on:Hj v≠0)(b:awj v≠0)
  (j:v≠0):2*jO (awj v)<=jO v:=by
 let a:=ji (X:K[X])
 have c:a≠0:=nz _ X_ne_zero
 have g:jO a=1:=by dsimp only[a];rw[spatialDegree_algebraMap,natDegree_X];rfl
 have e:(awj v)^2=v+a*(Hj v)^2:=by
  have h:v=(awj v)^2+a*(Hj v)^2:=utC v
  linear_combination -h-(a*(Hj v)^2)*CharTwo.two_eq_zero (R:=E)
 have d:=u5M v on
 have f:=ukm (e ▸ pow_ne_zero 2 b)
 rw[<-e,El b,EU c (pow_ne_zero _ on),g,El on] at f
 change 2*jO (awj v)<=max (jO v) (1+2*jO (Hj v)) at f
 have q:1+2*jO (Hj v)<=jO v:=by omega
 rw[max_eq_left q] at f
 exact f
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma fre(A:CQ s p q R T)(c:D.gj 1≠0)(f:A.P≠0):
  2*jO A.P<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-
   jO A.lU.next-1:=by
 have g:St D≠0:=div_ne_zero (nz _ (mul_ne_zero D.GV c)) Mn
 have b:A.lU.next*ji A.Y=St D/A.lU.next:=by
  have h:St D=A.lU.next^2*ji A.Y:=A.lU.factor
  apply(eq_div_iff A.lU.next_ne).mpr
  calc
   _=A.lU.next^2*ji A.Y:=by ring
   _=_:=h.symm
 change Hj (A.lU.next*ji A.Y)≠0 at f
 have d:=u5M _ f
 have e:jO (A.lU.next*ji A.Y)=
   jO (St D)-jO A.lU.next:=by
  rw[b,ufz g A.lU.next_ne]
 rw[e] at d
 have a:jO (St D)=
   ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
  unfold St
  rw[ufz (nz _ (mul_ne_zero D.GV c)) Mn,spatialDegree_algebraMap,
   spatialDegree_algebraMap,natDegree_mul D.GV c,UZ]
  push_cast
  ring
 rw[a] at d
 change 2*jO (Hj (A.lU.next*ji A.Y))<=_
 omega
lemma lvS(A:CQ s p q R T)(n:A.aAP≠0):
  4*jO A.aAP<=jO A.lU.next+
   2*jO (Hj A.lU.next):=by
 let f:=A.lU.next
 let U:=Hj f
 let H:=awj f
 let η:=ji (C A.eta)
 let v:=H+η*ji (X:K[X])*U
 have u:A.aAP=Hj (v*U):=rfl
 have l:U≠0:=A.nextOdd_ne
 let d:=rationalDerivative (H*U)
 let h:=η*U^2
 have k:A.aAP^2=d+h:=by
  rw[u]
  change rationalDerivative (v*U)=_
  have e:v*U=H*U+(η*ji (X:K[X]))*U^2:=by unfold v;ring
  have ηd:rationalDerivative η=0:=by dsimp only[η];rw[ufU,derivative_C,map_zero]
  have ηX:rationalDerivative (η*ji (X:K[X]))=η:=by
   rw[TA,ηd,ufU,derivative_X,map_one,zero_mul,mul_one,zero_add]
  rw[e,ufR,TA _ (U^2),uhJ,ηX,mul_zero,add_zero]
 have b:d+h≠0:=k ▸ pow_ne_zero 2 n
 have r:2*jO U+1<=jO f:=u5M _ l
 have g (dn:d≠0):2*jO d<=jO f+2*jO U:=by
  have o:H≠0:=fun z=>dn (by unfold d;rw[z,zero_mul,umm])
  have c:=ujh (H*U) dn
  rw[EU o l] at c
  have e:=lM5 f l o A.lU.next_ne
  change jO d<=jO H+jO U-1 at c
  change 2*jO H<=jO f at e
  linarith only[c,e]
 have j (hn:h≠0):2*jO h<=jO f+2*jO U:=by
  have w:=left_ne_zero_of_mul hn
  unfold h
  rw[EU w (pow_ne_zero _ l),El l]
  dsimp only[η]
  rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add]
  omega
 have a:2*jO (d+h)<=jO f+2*jO U:=by
  by_cases m:d=0
  ·rw[m,zero_add]
   exact j (fun z=>b (by rw[m,z,zero_add]))
  by_cases t:h=0
  ·rw[t,add_zero]
   exact g m
  have c:=le_max_iff.mp (ukm b)
  rcases c with c|c
  ·have e:=g m
   omega
  ·have e:=j t
   omega
 rw[<-k,El n] at a
 change 4*jO A.aAP<=jO f+2*jO U
 omega
lemma frf(A:CQ s p q R T)
  (B:D.gj 1≠0)(n:q≠0)(I:A.P≠0)(r:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(N:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (Q:Hj (St D)≠0):
  let J:=jO A.P
  let M:ℤ:=A.lU.den.natDegree
  let t:ℤ:=(D.W_F:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=jO (Hj (St D))
  let ε:=max 0 (jO (Ec s)-wY)
  2*(J+jO R)<=2*M+t-4 \/
   4*(J+jO R)<=4*M+2*(h+t-φ)-ε-7:=by
 let b:=ji (D.gj 1)
 let v:=Ec s
 let o:=ji p/ji q
 let P:=A.P
 let G:=ji A.G
 let γ:=ji (C A.gamma)
 let left:=Hj (b*v)
 let right:=Hj (b*o)
 let a:=γ*ji jF*R/G*P
 have S:left=right+a:=(A.cMT n).1
 have c:a=left+right:=by
  rw[S,add_comm right a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have y:G≠0:=by
  have e:ji q=A.lU.next*G^2:=A.lU.wronskian
  intro z
  exact nz _ n (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:a≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) r) y) I
 have U:=A.cuo B n N width
 have td:jO a=(1572864:ℤ)-(A.lU.den.natDegree:ℤ)+jO R+jO P:=by
  unfold a
  rw[EU (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) r) y) I,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) r) y,
   EU (mul_ne_zero γn Mn) r,EU γn Mn]
  dsimp only[γ,G]
  rw[spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,UZ,U]
  push_cast
  ring
 have l (H:left≠0):
   2*jO left<=(D.W_F:ℤ)-2*wY:=by
  have V:left^2=ji ((D.Pj 1).comp (X^2)):=us8 s 1
  have h:=congrArg jO V
  rw[El H,spatialDegree_algebraMap,ujX] at h
  have f:=D.ulA 1
  change 2*(D.Pj 1).natDegree<=D.W_F-2*wY at f
  have wf:5*wY<=D.W_F+1:=D.hWF_lo
  omega
 have j (rn:right≠0):
   2*jO right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have x:p≠0:=fun z=>rn (by
   unfold right o
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have d:=u5M (b*o) rn
  unfold o at d
  rw[EU (nz _ B) (div_ne_zero (nz _ x) (nz _ n)),
   ufz (nz _ x) (nz _ n),spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
  change 2*jO right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have m:(left≠0/\jO a<=jO left) \/
   (right≠0/\jO a<=jO right):=by
  by_cases u:left=0
  ·have rn:right≠0:=fun z=>g (by rw[c,u,z,zero_add])
   right
   refine⟨rn,?_⟩
   rw[c,u,zero_add]
  by_cases O:right=0
  ·left
   refine⟨u,?_⟩
   rw[c,O,add_zero]
  have h:=ukm (c ▸ g)
  rw[<-c] at h
  exact(le_max_iff.mp h).elim (fun h=>Or.inl ⟨u,h⟩) (fun h=>Or.inr ⟨O,h⟩)
 rcases m with ⟨H,h⟩|⟨rn,h⟩
 ·left
  have k:=l H
  change 2*(jO P+jO R)<=2*(A.lU.den.natDegree:ℤ)+((D.W_F:ℤ)-5242874)-4
  omega
 ·right
  have x:p≠0:=fun z=>rn (by
   unfold right o
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have W:=u2V s 2 0 p x p2
  change 2*(p.natDegree:ℤ)+max 0 (jO v-wY)<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at W
  have i:=utm B q n N width Q
  have F:=j rn
  change 4*(jO P+jO R)<=4*(A.lU.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.W_F:ℤ)-5242874)-
     jO (Hj (St D)))-max 0 (jO v-wY)-7
  omega
end CQ
end ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Hv Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma hJl(A:CQ s p q R T):
  ji jF*A.P^2+ji A.Y*A.Q^2=A.lU.next*(ji A.G)^4:=by
 have b (p:K[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have a (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have c:A.Y.derivative=A.lU.den^4:=by
  change (Kr (C A.eta) A.lU.num A.lU.den).derivative=_
  simp only[Kr,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have d:ji jF*(ji A.lU.den)^4=
   (ji (C A.gamma))^4*ji A.Y+(ji A.G)^4:=by
  have h:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
  simpa only[map_mul,map_add,map_pow] using congrArg ji h
 change ji jF*rationalDerivative (A.lU.next*ji A.Y)+
  ji A.Y*rationalDerivative (ji jF*A.lU.next)=_
 rw[TA,TA,ufU,
   ufU,c,ue4.1,<-A.gamma_eq,C_pow,map_pow,map_pow]
 linear_combination A.lU.next*d+(ji jF*ji A.Y*rationalDerivative A.lU.next+
  A.lU.next*ji A.Y*(ji (C A.gamma))^4)*CharTwo.two_eq_zero (R:=E)
lemma lPi(A:CQ s p q R T)(x:L)
  (f:ext A.lU.next≠0)(a:ext (ji A.G)≠0)
  (g:ext (ji jF)≠0)(yn:ext (ji A.Y)≠0)
  (d:ext A.P≠0)(e:ext A.Q≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) <=
   ord x (ext A.lU.next)/2+2*ord x (ext (ji A.G)):=by
 have b:=congrArg ext A.hJl
 simp only[map_add,map_mul,map_pow] at b
 have c:=ulG x (mul_ne_zero g (pow_ne_zero 2 d)) (mul_ne_zero yn (pow_ne_zero 2 e))
  (b.symm ▸ mul_ne_zero f (pow_ne_zero _ a))
 rw[b,sC _ f (pow_ne_zero _ a),sC _ g (pow_ne_zero _ d),sC _ yn (pow_ne_zero _ e),
   tI _ a,tI _ d,tI _ e] at c
 have m:0<=ord x (ext (ji jF)):=by rw[LD];positivity
 have y:0<=ord x (ext (ji A.Y)):=by rw[LD];positivity
 omega
