import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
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
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
lemma ftK{D:kA}(S:pX D){ix:ℕ}(H:uj3 D ix)
  {p q r:K[X]}(d:p^2+q*r≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(s:q^2=(D.gj 2*D.gj 1).derivative)
  (t:r^2=(D.gj 1*D.gj 0).derivative):
  ((p^2+q*r).natDegree:ℤ)+max (2*(ix:ℤ)) (max 0 (jO (Ec S)-wY))<=
   2*(D.W_F:ℤ)+1-6*wY-3*ix:=by
 let ε:=max (2*(ix:ℤ)) (max 0 (jO (Ec S)-wY))
 change ((p^2+q*r).natDegree:ℤ)+ε<=_
 have g (u:K[X])(i j:Fin 3)(un:u≠0)(sq:u^2=(D.gj i*D.gj j).derivative):=
  hCh S H i j u un sq
 have f:p=0\/(2*(p.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix):=by
  by_cases z:p=0
  ·exact Or.inl z
  right
  have h:=g p 2 0 z p2
  change 2*(p.natDegree:ℤ)+2*(2:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at h
  linarith only[h]
 have c:q*r=0\/(((q.natDegree:ℤ)+r.natDegree)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix):=by
  by_cases z:q*r=0
  ·exact Or.inl z
  right
  have m:=g q 2 1 (left_ne_zero_of_mul z) s
  have n:=g r 1 0 (right_ne_zero_of_mul z) t
  change 2*(q.natDegree:ℤ)+2*(2:ℤ)*ix+2*(1:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY+ix at m
  change 2*(r.natDegree:ℤ)+2*(1:ℤ)*ix+2*(0:ℤ)*ix+ε<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY+ix at n
  linarith only[m,n]
 have a:((p^2+q*r).natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-6*wY-3*ix:=by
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
lemma l6q{D:kA}(S:pX D){ix:ℕ}(H:uj3 D ix)
  {p q r:K[X]}(b:((ji p)^2+ji q*ji r)/(ji jF)^2≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)
  (f:r^2=(D.gj 1*D.gj 0).derivative):
  jO (((ji p)^2+ji q*ji r)/(ji jF)^2)+
   max (2*(ix:ℤ)) (max 0 (jO (Ec S)-wY))+3*ix+5<=2*((D.W_F:ℤ)+1-5*wY):=by
 have d:((ji p)^2+ji q*ji r)/(ji jF)^2=
   ji (p^2+q*r)/(ji jF)^2:=by simp only[map_add,map_mul,map_pow]
 have a:p^2+q*r≠0:=fun h=>b (by rw[d,h,map_zero,zero_div])
 have c:=ftK S H a p2 e f
 rw[d,ufz (nz _ a) (pow_ne_zero _ mn),El mn,
  spatialDegree_algebraMap,spatialDegree_algebraMap,UZ]
 have w:(2:ℤ)*wY+2=2097152:=by decide
 push_cast
 linarith only[c,w]
