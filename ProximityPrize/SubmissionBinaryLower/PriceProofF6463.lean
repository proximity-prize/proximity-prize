import ProximityPrize.SubmissionBinaryLower.PointF6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteF64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276920000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p0:=prices ⟨1461612126,1418115826,-1331634534,342144218,757856022,-510587919,-115133494,0,251161218,0,20000000,235094868,-530314195,2120,27928572,0,13953401⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have new0:=prices ⟨18749382,17447872,-16386552,4236474,9303938,-13539812,-1367497,0,2998384,50,246343,3392806,-6487400,0,347232,26426,167308⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  have new2:=prices ⟨18126111,17655739,-16583202,4312066,9390168,-13701634,-1473912,0,3163428,16583352,249286,2832521,-6684964,0,353179,0,175743⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_2_63⟩
  norm_num[Line53.total,Line53.offset] at new2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,band.cc,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p0,p1,new0,new2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p0,p1,new0,new2,fee,cut]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r4,b.r6,u0,band.cap,p1,new1,jn,lm,gn,failure,fee,i0,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r4,b.r6,u0,band.cap,p1,new1,jn,lm,gn,failure,fee,i0,i2]
    ·linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cap,band.cc,p1,new1,jn,lm,gn,failure,fee,i1,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cc,p1,new2,jn,lm,gn,failure,fee,i1,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cc,p1,new2,jn,lm,gn,failure,fee,i0,i2]
    ·linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,lm,gn,failure,fee,i0]
   ·rw[max_eq_right cut] at fee
    rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.op1,b.tn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,ri,band.cap,p1,new1,jn,lm,gn,failure,fee,i0,i2]
    ·linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.op1,b.tn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,ri,band.cap,p1,new1,jn,lm,gn,failure,fee,i0,i2]
    ·linarith only[b.n3,b.p9,b.p10,b.p15,b.op1,b.tn,b.ht,b.ixn,b.r4,u0,ri,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee,i1,i2]
    ·linarith only[b.n1,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,mn,band.cc,p1,new2,jn,lm,gn,failure,fee,cut,i1,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,mn,band.cc,p1,new2,jn,lm,gn,failure,fee,cut,i0,i2]
    ·linarith only[b.hz,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ixn,b.r4,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,lm,gn,failure,fee,cut,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,mn,band.cap,band.cc,p1,low,new1,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.op1,b.bn,b.tn,b.un,b.sn,b.ht,b.ha,b.hm,mn,band.cap,band.cc,p1,low,new1,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,mn,band.cap,band.cc,p1,new1,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,mn,band.cap,band.cc,p1,new1,jt,jo,ln,lm,gn,failure,fee,cut]
