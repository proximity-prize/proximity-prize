import ProximityPrize.SubmissionBinaryLower.H16PayP267
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.StableGuard63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passP267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Fits60 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.op1,b.op2,b.op3,b.short39,b.tight42,b.r0,b.r1,b.r2,b.r3,b.odd,b.s,b.cor,gate.cross3,gate.cross13,gate.cross18,ri,le,mn,b.n1,gate.short41b,gate.short63,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.short39,b.r0,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p10,b.short39,b.tight42,b.op1,b.r0,gate.short41b,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.short39,b.r0,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.short39,b.r0,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p10,b.short39,b.tight42,b.op1,b.r0,gate.cross18,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p10,b.tight42,b.op3,b.op2,b.r0,gate.cross13,bad1,hy,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.op1,b.op2,b.op3,b.short39,b.tight42,b.r0,b.r1,b.r2,b.r3,b.odd,b.s,b.cor,gate.cross3,gate.cross13,gate.cross18,ri,le,mn,b.n1,gate.short41b,gate.short63,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.short39,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p8,b.p10,b.short39,b.tight42,b.op1,gate.short41b,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.short39,b.tight42,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,b.short39,gate.cross13,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p8,b.p10,b.short39,b.tight42,b.op1,gate.short41b,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short41b,gate.cross15,hy,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.p10,b.tight42,b.op3,b.op2,b.r0,gate.cross13,mn,bad1,hy,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
