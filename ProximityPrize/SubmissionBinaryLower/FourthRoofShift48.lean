import ProximityPrize.SubmissionBinaryLower.FourthRoofDet48
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.ubN
open ucB ucP ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z=> by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
open ub2 ub2.ubr ub2.ubr.LinearJet.Pencil.Reduced.uez
theorem uCai {D:ubN} (S:ubh D) (ix:ℕ)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (degq:(q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)))
  (capr:(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1):
  let φ:=spatialDegree (rationalOdd (udN D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (spatialDegree (planeValue S)-wY)
  let E₀:=spatialDegree (planeMap q*ud5 S q r)
  E₀+ix<=φ+t-4\/E₀<=2*φ+2*ε-2:=by
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z=> un (by change p/(planeMap Ndom)^2=0;rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 have hp:spatialDegree p<= r.natDegree \/
   spatialDegree p<= q.natDegree+2*spatialDegree v:=by
  by_cases vn:v=0
  .left
   unfold p
   rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
  .have h:=ukm pn
   change spatialDegree p<= max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
   rw[spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
    spatialDegree_algebraMap,udA vn] at h
   exact le_max_iff.mp h
 rcases hp with first|second
 .left;omega
 .right
  have h:=le_max_right (0:ℤ) (spatialDegree v-wY)
  change (q.natDegree:ℤ)+spatialDegree p-4194304<=
   2*spatialDegree (rationalOdd (udN D))+
    2*max 0 (spatialDegree v-wY)-2
  linarith only[second,h,degq,nn]
theorem uDH3 {D:ubN} {ix:ℕ} (H:uj3 D ix) (r:K[X])
  (r2:r^2=(D.gj 1*D.gj 0).derivative):(r.natDegree:ℤ)+ix<=(D.W_F:ℤ)-5242874+3*wY-1:=by
 have b:=(u07 H 1).1
 have c:=(u07 H 0).1
 simp[wY] at b c ⊢
 by_cases n:r=0
 .rw[n,natDegree_zero]
  have:=D.hWF_lo
  simp[wY] at this
  lia
 have rn:(D.gj 1*D.gj 0).derivative≠0:=fun z=>pow_ne_zero 2 n (r2.trans z)
 have hn:(D.gj 1*D.gj 0).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-r2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 1) (q:=D.gj 0)
 lia
theorem uDH2 {D:ubN} (q:K[X]) (qn:q≠0)
  (q2:q^2=(D.gj 2*D.gj 1).derivative):
  2*(q.natDegree:ℤ)+1<=(D.gj 2).natDegree+((D.gj 1).natDegree:ℤ):=by
 have rn:(D.gj 2*D.gj 1).derivative≠0:=fun z=>pow_ne_zero 2 qn (q2.trans z)
 have hn:(D.gj 2*D.gj 1).natDegree≠0:=fun z=>rn (derivative_of_natDegree_zero z)
 have d:=natDegree_derivative_lt hn
 rw[<-q2,natDegree_pow] at d
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=D.gj 1)
 lia
