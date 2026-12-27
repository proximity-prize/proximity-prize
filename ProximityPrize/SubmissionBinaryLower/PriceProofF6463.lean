import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.F64Full72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF3263x65
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.PointF6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have new0:=prices ⟨18749382,17447872,-16386552,4236474,9303938,-13539812,-1367497,0,2998384,50,246343,3392806,-6487400,0,347232,26426,167308⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  have new2:=prices ⟨18126111,17655739,-16583202,4312066,9390168,-13701634,-1473912,0,3163428,16583352,249286,2832521,-6684964,0,353179,0,175743⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF64_2_63⟩
  norm_num[Line53.total,Line53.offset] at new2
  have aff68_0:=prices ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF64x68p25939a5650⟩
  norm_num[Line53.total,Line53.offset] at aff68_0
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p17,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.short41b,band.cc,mn,band.cap,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.short41b,band.cc,mn,band.cap,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p1,new0,fee,layer]
    ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.xx,p1,new0,new2,aff68_0,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,cut,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p1,new0,fee,cut,layer]
    ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,band.xx,p1,new2,aff68_0,fee,cut,layer]
  intro j l g jn jt jo ln lm gn gm failure
  have rpay71PriceProofF6463x64:=prices ⟨30000003000,30000003000,-17008199340,951949758,23782710275,-24734644033,951941758,0,8038768506,30000005000,1328465767,7860092163,-16538743677,100,785200542,0,446598250⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x64⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x64
  have rpay71PriceProofF6463x69p1r1:=prices ⟨3478357827,2970412758,-4395489036,754966188,1959427733,-2714393521,-278331918,0,623850613,4395489256,60847223,323454181,-1358904068,10,75195590,4792405,34791490⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p1r1⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p1r1
  have rpay71PriceProofF6463x69p2r0:=prices ⟨20000000100,20000000100,861288520,1251759459,10556636002,-11808395062,-1333919753,0,1099259259,20000000120,630123462,3642663523,-6012762146,10,389151235,684537037,80084877⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p2r0⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p2r0
  have rpay71PriceProofF6463x69p3r0:=prices ⟨20000000100,20000000100,-19999999900,837679205,16486618872,-17324297676,-382635574,0,2861044976,120,1033445502,6020340415,-10199764062,10,635544644,753698451,179883011⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p3r0⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p3r0
  have lowF64x72Pay:=prices _ lowF64x72
  norm_num[Line53.total,Line53.offset] at lowF64x72Pay
  have middleF64x72Pay:=prices _ middleF64x72
  norm_num[Line53.total,Line53.offset] at middleF64x72Pay
  have highF64x72Pay:=prices _ highF64x72
  norm_num[Line53.total,Line53.offset] at highF64x72Pay
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.price64 rfl with layer|layer|⟨layer,_,c0,c1⟩
    ·right;right;right;left;linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.r6,band.cap,band.cc,band.xx,fee,mn,new1,jn,lm,gn,gm,failure,layer,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,ln,gn,gm,failure,fee,layer]
    ·by_contra fail
     push Not at fail
     obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
     rcases band.envelope64 rfl with loY|⟨loY,_⟩|midY|hiY
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,rpay71PriceProofF6463x64,lowF64x72Pay,jn,lm,failure,bad3,bad4,fee,c1,loY]
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,rpay71PriceProofF6463x64,lowF64x72Pay,jn,lm,failure,bad3,bad4,fee,c1,loY]
     ·linarith only[b.n0,b.n3,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r6,u0,band.cc,band.xx,rpay71PriceProofF6463x64,middleF64x72Pay,highF64x72Pay,jn,lm,gn,failure,bad3,bad4,fee,midY]
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,aff68_0,rpay71PriceProofF6463x64,highF64x72Pay,jn,lm,gn,failure,bad3,fee,c1,hiY]
   ·rw[max_eq_right cut] at fee
    rcases band.price64 rfl with layer|layer|⟨layer,_,c0,c1⟩
    ·right;right;right;left;linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.sn,b.ha,band.cap,band.cc,band.xx,fee,mn,new1,jn,lm,gn,gm,failure,layer,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p2r0]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,ln,gn,gm,failure,fee,cut,layer]
    ·by_contra fail
     push Not at fail
     obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
     rcases band.envelope64 rfl with loY|⟨loY,_⟩|midY|hiY
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,u0,band.cc,mn,band.xx,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p2r0,lowF64x72Pay,jn,lm,failure,bad3,fee,c1,loY]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,u0,band.cc,mn,band.xx,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p2r0,lowF64x72Pay,jn,lm,failure,bad3,fee,c1,loY]
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,u0,band.cc,mn,band.xx,p1,aff68_0,rpay71PriceProofF6463x69p2r0,middleF64x72Pay,lowF64x72Pay,jn,lm,gn,failure,bad3,fee,midY]
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,u0,band.cc,mn,band.xx,p1,rpay71PriceProofF6463x69p2r0,highF64x72Pay,jn,lm,gn,failure,bad3,bad5,fee,c1,hiY]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee,cut]
