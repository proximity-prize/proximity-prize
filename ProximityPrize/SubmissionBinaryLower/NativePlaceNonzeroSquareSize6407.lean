import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY lY.kA
open Hv Fl uu7
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma bnv:jF≠0:=fun e=>by
 have h:=UZ
 rw[e,natDegree_zero] at h
 omega
lemma hWb{D:kA}{q:K[X]}
  (b:D.gj 1≠0)(c:q≠0)
  (a:C (jF.coeff 1)*(D.gj 2*D.gj 1)=jF*q^2):
  2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
 have e:=congrArg natDegree a
 rw[natDegree_C_mul ue4.2.1,
  natDegree_mul D.GV b,natDegree_mul bnv (pow_ne_zero _ c),
  natDegree_pow,UZ] at e
 omega
lemma hTO{a b c:E}{e db f:ℤ}
  (l:a=0\/jO a<=e)(m:b=0\/jO b<=db)
  (g:c=0\/jO c<=f)(j:a+b+c≠0):
  jO (a+b+c)<=max (max e db) f:=by
 have d {u v:E}{du dv:ℤ}(hu:u=0\/jO u<=du)
   (hv:v=0\/jO v<=dv)(h:u+v≠0):
   jO (u+v)<=max du dv:=by
  rcases hu with n | k
  ·rw[n,zero_add] at h ⊢
   exact(hv.resolve_left h).trans (le_max_right _ _)
  rcases hv with p | o
  ·rw[p,add_zero] at h ⊢
   exact k.trans (le_max_left _ _)
  exact(ukm h).trans (max_le_max k o)
 by_cases z:a+b=0
 ·exact d (Or.inl z) g j
 exact d (Or.inr (d l m z)) g j
end
section
open Polynomial ubl lY Hv
open Fl ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma mn:ji jF≠0:=nz _ (fun e=>by
 have d:=UZ
 rw[e,natDegree_zero] at d
 omega)
lemma gb1{D:kA}(S:pX D)
  (i j:Fin 3)(u:K[X])(t:u≠0)(s:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+max 0 (jO (Ec S)-wY)<=
   2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY:=by
 let w:=wY
 let I:=2*i.val*w
 let J:=2*j.val*w
 change 2*(u.natDegree:ℤ)+max 0 (jO (Ec S)-w)<=
  2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-(2*(i.val:ℤ)*w)-(2*(j.val:ℤ)*w)-2*w
 have q:(I:ℤ)=2*(i.val:ℤ)*w:=by unfold I;push_cast;rfl
 have r:(J:ℤ)=2*(j.val:ℤ)*w:=by unfold J;push_cast;rfl
 rw[<-q,<-r]
 have G:(I:ℤ)%2=0:=by unfold I;rw[Nat.mul_assoc];omega
 have M:(J:ℤ)%2=0:=by unfold J;rw[Nat.mul_assoc];omega
 have P:5*w<=D.W_F+1:=D.hWF_lo
 have H:I+w<=5*w:=by
  have h:2*i.val+1<=5:=by have e:=i.isLt;omega
  simpa only[Nat.add_mul,one_mul,I] using Nat.mul_le_mul_right w h
 have N:J+w<=5*w:=by
  have h:2*j.val+1<=5:=by have e:=j.isLt;omega
  simpa only[Nat.add_mul,one_mul,J] using Nat.mul_le_mul_right w h
 have L:I<=D.W_F:=by
  have n:0< w:=by decide
  omega
 have O:J<=D.W_F:=by
  have n:0< w:=by decide
  omega
 have f (k:Fin 3):=D.uh3 k
 have C:((D.gj i).natDegree:ℤ)<=(D.W_F:ℤ)+1-I-w:=by
  have h:(D.gj i).natDegree<=D.W_F+1-(I+w):=by
   simpa only[Nat.add_mul,one_mul,I] using f i
  omega
 have gj:((D.gj j).natDegree:ℤ)<=(D.W_F:ℤ)+1-J-w:=by
  have h:(D.gj j).natDegree<=D.W_F+1-(J+w):=by
   simpa only[Nat.add_mul,one_mul,J] using f j
  omega
 have g:2*(u.natDegree:ℤ)<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-I-J-2*w:=by
  have x:(D.gj i*D.gj j).derivative≠0:=fun z=>pow_ne_zero _ t (s.trans z)
  have v:(D.gj i*D.gj j).natDegree≠0:=fun z=>x (derivative_of_natDegree_zero z)
  have l:=natDegree_derivative_lt v
  rw[<-s,natDegree_pow] at l
  have m:(D.gj i*D.gj j).natDegree<=(D.gj i).natDegree+(D.gj j).natDegree:=natDegree_mul_le
  omega
 by_cases n:w< jO (Ec S)
 ·have y:Ec S≠0:=fun z=>by
   rw[z,show jO (0:E)=0 by simp[jO]] at n
   omega
  let a:=(D.Pj i).comp (X^2)
  let c:=(D.Pj j).comp (X^2)
  have A:(a.natDegree:ℤ)<=(D.W_F:ℤ)-I-(D.W_F:ℤ)%2:=by
   have d:=D.ulA i
   change 2*(D.Pj i).natDegree<=D.W_F-I at d
   have h:a.natDegree=2*(D.Pj i).natDegree:=ujX _
   omega
  have B:(c.natDegree:ℤ)<=(D.W_F:ℤ)-J-(D.W_F:ℤ)%2:=by
   have d:=D.ulA j
   change 2*(D.Pj j).natDegree<=D.W_F-J at d
   have h:c.natDegree=2*(D.Pj j).natDegree:=ujX _
   omega
  have o:=uy7 S i j
  change ji (D.gj i*D.gj j).derivative*Ec S=
   ji (D.gj i*c+D.gj j*a) at o
  rw[<-s,map_pow] at o
  have p:=congrArg jO o
  rw[EU (pow_ne_zero _ (nz _ t)) y,El (nz _ t),
   spatialDegree_algebraMap,spatialDegree_algebraMap] at p
  have h:((D.gj i*c+D.gj j*a).natDegree:ℤ)<=
    max (((D.gj i).natDegree:ℤ)+c.natDegree) (((D.gj j).natDegree:ℤ)+a.natDegree):=by
   exact_mod_cast (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  have b:(max (((D.gj i).natDegree:ℤ)+c.natDegree)
    (((D.gj j).natDegree:ℤ)+a.natDegree))<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-I-J-w:=
   max_le (by omega) (by omega)
  rw[max_eq_right (by omega)]
  omega
 ·rw[max_eq_left (by omega),add_zero]
  exact g
lemma l5u{D:kA}(S:pX D)
  {p q r:K[X]}(d:p^2+q*r≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(s:q^2=(D.gj 2*D.gj 1).derivative)
  (t:r^2=(D.gj 1*D.gj 0).derivative):
  ((p^2+q*r).natDegree:ℤ)+max 0 (jO (Ec S)-wY)<=
   2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY:=by
 let ε:=max 0 (jO (Ec S)-wY)
 change ((p^2+q*r).natDegree:ℤ)+ε<=_
 have g (u:K[X])(i j:Fin 3)(un:u≠0)(sq:u^2=(D.gj i*D.gj j).derivative):=
  gb1 S i j u un sq
 have f:p=0\/(2*(p.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY):=by
  by_cases z:p=0
  ·exact Or.inl z
  right
  have h:=g p 2 0 z p2
  change 2*(p.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  linarith only[h]
 have c:q*r=0\/(((q.natDegree:ℤ)+r.natDegree)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY):=by
  by_cases z:q*r=0
  ·exact Or.inl z
  right
  have m:=g q 2 1 (left_ne_zero_of_mul z) s
  have n:=g r 1 0 (right_ne_zero_of_mul z) t
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at m
  change 2*(r.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at n
  linarith only[m,n]
 have a:((p^2+q*r).natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-(D.W_F:ℤ)%2-6*wY:=by
  rcases f with z|h<;>rcases c with e|k
  ·exact False.elim (d (by rw[z,e,zero_pow (by decide:(2:ℕ)≠0),zero_add]))
  ·rw[z,zero_pow (by decide:(2:ℕ)≠0),zero_add]
   have b:((q*r).natDegree:ℤ)<=(q.natDegree:ℤ)+r.natDegree:=by exact_mod_cast natDegree_mul_le
   linarith only[b,k]
  ·rw[e,add_zero,natDegree_pow]
   push_cast
   linarith only[h]
  ·have l:((p^2+q*r).natDegree:ℤ)<=max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree):=by
    exact_mod_cast (natDegree_add_le _ _).trans (max_le_max (by rw[natDegree_pow]) natDegree_mul_le)
   have o:((p^2+q*r).natDegree:ℤ)+ε<=
     max (2*(p.natDegree:ℤ)) ((q.natDegree:ℤ)+r.natDegree)+ε:=
    add_le_add l le_rfl
   rw[<-max_add_add_right] at o
   exact o.trans (max_le h k)
 exact a
lemma gb2{D:kA}(S:pX D)
  {p q r:K[X]}(b:((ji p)^2+ji q*ji r)/(ji jF)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)
  (f:r^2=(D.gj 1*D.gj 0).derivative):
  jO (((ji p)^2+ji q*ji r)/(ji jF)^2)+
   max 0 (jO (Ec S)-wY)+5+(D.W_F:ℤ)%2<=2*((D.W_F:ℤ)+1-5*wY):=by
 have d:((ji p)^2+ji q*ji r)/(ji jF)^2=
   ji (p^2+q*r)/(ji jF)^2:=by simp only[map_add,map_mul,map_pow]
 have a:p^2+q*r≠0:=fun h=>b (by rw[d,h,map_zero,zero_div])
 have c:=l5u S a p2 e f
 rw[d,ufz (nz _ a) (pow_ne_zero _ mn),El mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,UZ]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 linarith only[c,w]
lemma u2V{D:kA}(S:pX D)
  (i j:Fin 3)(u:K[X])(b:u≠0)(a:u^2=(D.gj i*D.gj j).derivative):
  2*(u.natDegree:ℤ)+max 0 (jO (Ec S)-wY)<=
   2*(D.W_F:ℤ)+1-2*(i.val:ℤ)*wY-2*(j.val:ℤ)*wY-2*wY:=by
 have h:=gb1 S i j u b a
 omega
lemma u4z{D:kA}(S:pX D)
  {p q r:K[X]}(a:((ji p)^2+ji q*ji r)/(ji jF)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(b:q^2=(D.gj 2*D.gj 1).derivative)
  (c:r^2=(D.gj 1*D.gj 0).derivative):
  jO (((ji p)^2+ji q*ji r)/(ji jF)^2)+
   max 0 (jO (Ec S)-wY)+5<=2*((D.W_F:ℤ)+1-5*wY):=by
 have h:=gb2 S a p2 b c
 omega
