import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY lY.kA
open Fl Hv ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.HE.Iu.NO.uez
lemma l6a{D:kA}(S:pX D)(ix:ℕ)
  (q r:K[X])(g:q≠0)(j:Uy S q r≠0)
  (c:(q.natDegree:ℤ)=1048576+jO (Hj (St D)))
  (e:(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1):
  let φ:=jO (Hj (St D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (jO (Ec S)-wY)
  let b:=jO (ji q*Uy S q r)
  b+ix<=φ+t-4\/b<=2*φ+2*ε-2:=by
 let v:=Ec S
 let p:=ji r+ji q*v^2
 have f:p≠0:=fun z=>j (by change p/(ji jF)^2=0;rw[z,zero_div])
 have k:jO (ji q*Uy S q r)=
   (q.natDegree:ℤ)+jO p-4194304:=by
  rw[EU (nz _ g) j,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+jO (p/(ji jF)^2)=_
  rw[ufz f (pow_ne_zero _ Mn),El Mn,spatialDegree_algebraMap,UZ]
  norm_num
  ring
 dsimp only
 rw[k]
 have m:(wY:ℤ)=1048575:=by decide
 have l:jO p<=r.natDegree \/
   jO p<=q.natDegree+2*jO v:=by
  by_cases d:v=0
  ·left
   unfold p
   rw[d,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  ·have h:=ukm f
   change jO p<=max (jO (ji r)) (jO (ji q*v^2)) at h
   rw[spatialDegree_algebraMap,EU (nz _ g) (pow_ne_zero _ d),
    spatialDegree_algebraMap,El d] at h
   exact le_max_iff.mp h
 rcases l with first|a
 ·left;omega
 ·right
  have h:=le_max_right (0:ℤ) (jO v-wY)
  change (q.natDegree:ℤ)+jO p-4194304<=
   2*jO (Hj (St D))+
    2*max 0 (jO v-wY)-2
  linarith only[a,h,c,m]
lemma mj5{D:kA}{ix:ℕ}(H:uj3 D ix)(r:K[X])
  (a:r^2=(D.gj 1*D.gj 0).derivative):(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have b:=(u07 H 1).1
 have c:=(u07 H 0).1
 simp[wY] at b c ⊢
 by_cases n:r=0
 ·rw[n,natDegree_zero]
  have:=D.hWF_lo
  simp[wY] at this
  lia
 have f:(D.gj 1*D.gj 0).derivative≠0:=fun z=>pow_ne_zero 2 n (a.trans z)
 have e:(D.gj 1*D.gj 0).natDegree≠0:=fun z=>f (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt e
 rw[<-a,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 1) (q:=D.gj 0)
 lia
lemma mj4{D:kA}(q:K[X])(c:q≠0)
  (a:q^2=(D.gj 2*D.gj 1).derivative):
  2*(q.natDegree:ℤ)+1<=(D.gj 2).natDegree+((D.gj 1).natDegree:ℤ):=by
 have e:(D.gj 2*D.gj 1).derivative≠0:=fun z=>pow_ne_zero 2 c (a.trans z)
 have b:(D.gj 2*D.gj 1).natDegree≠0:=fun z=>e (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt b
 rw[<-a,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=D.gj 1)
 lia
