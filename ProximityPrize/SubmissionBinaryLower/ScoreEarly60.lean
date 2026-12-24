import ProximityPrize.SubmissionBinaryLower.EarlyPsi64
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.EarlySkip64
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 5000000
set_option maxRecDepth 6400
/-- At height sixteen retain the second valuation from the same
    partition. The bounds on the motion are common to both applications. -/
theorem early60 {x:ℕ→ℚ} {z db dt back δ:ℚ} (b:Plain53 x z) (_ri:wall1RowI x) (_le:lossE x)
 (a:Early53 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 (dn:0≤db) (tn:0≤δ) (un:2*δ≤dt):False:=by
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have row:=duo ⟨1000008,1000008,-926382,323880,446407,-770271,-224582,57431,43813,540551,0,0,-231445,6,31250,0,7012⟩ 7224 ⟨by decide,by decide,by decide,earlypsi64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
  ·rw[max_eq_right cut] at fee mfee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
 | aux =>
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
 | skip =>
  have row:=duo ⟨25004,25004,-23471,8040,11269,-6062,-7077,756,1904,0,0,21405,-4351,1,309,472,189⟩ 0 ⟨by decide,by decide,by decide,earlyskip64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
