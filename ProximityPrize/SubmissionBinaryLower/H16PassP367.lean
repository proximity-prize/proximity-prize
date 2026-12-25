import ProximityPrize.SubmissionBinaryLower.H16PayP367
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.StableGuard63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passP367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.dn,b.un,b.ht,b.r0,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p10,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.cross13,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,gate.cross3,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_,?_⟩
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r6,gate.short41b,gate.cross15,fit.volume,h0,h4,h5,h7,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r6,gate.short63,gate.cross15,mn,fit.range,fit.variation,h1,h4,h5,h7,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,gate.cross13,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.cross3,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_,?_⟩
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r6,gate.short41b,gate.cross15,mn,fit.volume,h0,h4,h5,h7,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.un,b.r0,b.r6,gate.short63,gate.cross15,mn,fit.range,fit.variation,h1,h4,h5,h7,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
