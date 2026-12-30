import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.Mt
open ucB ucP ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.Wz ub2.Wz.vP.AAA.Reduced.uez
theorem SS6 {D:Mt} (S:Ra D) (ix:ℕ)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (I7T:(q.natDegree:ℤ)=1048576+Mb (ABB (udN D)))
  (Hpd:(r.natDegree:ℤ)+ix<=(D.Mg:ℤ)-5242874+3*wY-1):
  let φ:=Mb (ABB (udN D))
  let t:=(D.Mg:ℤ)-5242874
  let ε:=max 0 (Mb (iV S)-wY)
  let AS6:=Mb (KT q*ud5 S q r)
  AS6+ix<=φ+t-4\/AS6<=2*φ+2*ε-2:=by
 let v:=iV S
 let p:=KT r+KT q*v^2
 have pn:p≠0:=fun z=>un (by change p/(KT LY)^2=0;rw[z,zero_div])
 have de:Mb (KT q*ud5 S q r)=
   (q.natDegree:ℤ)+Mb p-4194304:=by
  rw[uc8 (nz _ qn) un,AAJ]
  change (q.natDegree:ℤ)+Mb (p/(KT LY)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,AAJ,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:Mb p<=r.natDegree \/
   Mb p<=q.natDegree+2*Mb v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,AAJ]
  .have h:=ukm pn
   change Mb p<=max (Mb (KT r)) (Mb (KT q*v^2)) at h
   rw[AAJ,uc8 (nz _ qn) (pow_ne_zero _ vn),
    AAJ,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .left;omega
 .right
  have h:=le_max_right (0:ℤ) (Mb v-wY)
  change (q.natDegree:ℤ)+Mb p-4194304<=
   2*Mb (ABB (udN D))+
    2*max 0 (Mb v-wY)-2
  linarith only[second,h,I7T,nn]
theorem SjI {D:Mt} {ix:ℕ} (H:uj3 D ix) (r:K[X])
  (r2:r^2=(D.gj 1*D.gj 0).derivative):(r.natDegree:ℤ)+ix<=(D.Mg:ℤ)-5242874+3*wY-1:=by
 have b:=(u07 H 1).1
 have c:=(u07 H 0).1
 simp[wY] at b c ⊢
 by_cases n:r=0
 .rw[n,natDegree_zero]
  have:=D.ARc
  simp[wY] at this
  lia
 have rn:(D.gj 1*D.gj 0).derivative≠0:=fun z=>pow_ne_zero 2 n (r2.trans z)
 have hn:(D.gj 1*D.gj 0).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-r2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 1) (q:=D.gj 0)
 lia
theorem SjH {D:Mt} (q:K[X]) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative):
  2*(q.natDegree:ℤ)+1<=(D.gj 2).natDegree+((D.gj 1).natDegree:ℤ):=by
 have rn:(D.gj 2*D.gj 1).derivative≠0:=fun z=>pow_ne_zero 2 qn (q2.trans z)
 have hn:(D.gj 2*D.gj 1).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-q2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=D.gj 1)
 lia
