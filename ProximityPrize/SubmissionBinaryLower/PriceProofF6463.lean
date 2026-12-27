


import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF6463x83tr0
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF6463x64



import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.PointF6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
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
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,fee,p1,band.mn]
   ·rw[max_eq_right cut] at fee
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,fee,p1,band.mn]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0; left
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p1,new0,fee,layer]
    ·have extra72a50x0:=prices ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x73tr10⟩
     norm_num[Line53.total,Line53.offset] at extra72a50x0
     have extra72a50x1:=prices ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x81tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a50x1
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,p1,layer,band.mn,extra72a50x0,extra72a50x1]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p1,new1,fee,cut,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p1,new0,fee,cut,layer]
    ·have extra72a55x0:=prices ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x73tr10⟩
     norm_num[Line53.total,Line53.offset] at extra72a55x0
     have extra72a55x1:=prices ⟨38058492293,35233687096,-39999997000,8652685321,23995937114,-32648622036,-2828480003,0,6129214370,35605387282,722874910,1972170910,-16697440330,10,1170361673,469731276,353560000⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x82tr0⟩
     norm_num[Line53.total,Line53.offset] at extra72a55x1
     have extra72a55x2:=prices ⟨36687183897,35239162672,-39999997000,8714555157,23934309465,-32648864222,-2674897496,0,5736138809,120,722764345,1930189833,-16397433701,10,1168071236,564761115,334362187⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x83tr0⟩
     norm_num[Line53.total,Line53.offset] at extra72a55x2
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,band.xx,fee,p1,layer,band.mn,extra72a55x0,extra72a55x1,extra72a55x2]
  intro j l g jn jt jo ln lm gn gm failure
  have aff68_0:=prices ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashF64x68p25939a5650⟩
  norm_num[Line53.total,Line53.offset] at aff68_0
  have rpay71PriceProofF6463x64:=prices ⟨30000003000,30000003000,-17008199340,951949758,23782710275,-24734644033,951941758,0,8038768506,30000005000,1328465767,7860092163,-16538743677,100,785200542,0,446598250⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x64⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x64
  have rpay71PriceProofF6463x69p1r1:=prices ⟨3478357827,2970412758,-4395489036,754966188,1959427733,-2714393521,-278331918,0,623850613,4395489256,60847223,323454181,-1358904068,10,75195590,4792405,34791490⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p1r1⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p1r1
  have rpay71PriceProofF6463x69p2r0:=prices ⟨20000000100,20000000100,861288520,1251759459,10556636002,-11808395062,-1333919753,0,1099259259,20000000120,630123462,3642663523,-6012762146,10,389151235,684537037,80084877⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p2r0⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p2r0
  have rpay71PriceProofF6463x69p3r0:=prices ⟨20000000100,20000000100,-19999999900,837679205,16486618872,-17324297676,-382635574,0,2861044976,120,1033445502,6020340415,-10199764062,10,635544644,753698451,179883011⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF6463x69p3r0⟩
  norm_num[Line53.total,Line53.offset] at rpay71PriceProofF6463x69p3r0
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.price64 rfl with layer|layer|⟨layer,_,c0,c1⟩
    ·right;right;right;linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.r6,band.cap,band.cc,band.xx,fee,mn,new1,jn,lm,gn,gm,failure,layer,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,ln,gn,gm,failure,fee,layer]
    ·have extra72a73x0:=prices ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x73tr10⟩
     norm_num[Line53.total,Line53.offset] at extra72a73x0
     have extra72a73x1:=prices ⟨36687183897,35239162672,-39999997000,8714555157,23934309465,-32648864222,-2674897496,0,5736138809,120,722764345,1930189833,-16397433701,10,1168071236,564761115,334362187⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x83tr0⟩
     norm_num[Line53.total,Line53.offset] at extra72a73x1
     right;right;right
     linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mn,jn,lm,gn,failure,aff68_0,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p3r0,c1,extra72a73x0,extra72a73x1]
   ·rw[max_eq_right cut] at fee
    rcases band.price64 rfl with layer|layer|⟨layer,_,c0,c1⟩
    ·right;right;right;linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.sn,b.ha,band.cap,band.cc,band.xx,fee,mn,new1,jn,lm,gn,gm,failure,layer,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p2r0]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,u0,mn,band.cap,band.cc,band.xx,p1,new0,jn,ln,gn,gm,failure,fee,cut,layer]
    ·right;right;right
     rcases band.envelope64 rfl with step710|⟨step710,step711⟩|⟨step710,step711⟩|step710
     ·linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,fee,jn,lm,gm,failure,c1,band.mn,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p2r0,step710]
     ·have extra72a81x0:=prices ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x81tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a81x0
      linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gn,failure,rpay71PriceProofF6463x64,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p2r0,step710,step711,extra72a81x0]
     ·have extra72a82x0:=prices ⟨38058492293,35233687096,-39999997000,8652685321,23995937114,-32648622036,-2828480003,0,6129214370,35605387282,722874910,1972170910,-16697440330,10,1170361673,469731276,353560000⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x82tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a82x0
      linarith only[u0,b.n1,b.p9,b.p10,b.p13,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,p1,jn,lm,gn,failure,rpay71PriceProofF6463x69p1r1,rpay71PriceProofF6463x69p2r0,rpay71PriceProofF6463x69p3r0,step711,extra72a82x0]
     ·have extra72a83x0:=prices ⟨36687183897,35239162672,-39999997000,8714555157,23934309465,-32648864222,-2674897496,0,5736138809,120,722764345,1930189833,-16397433701,10,1168071236,564761115,334362187⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF6463x83tr0⟩
      norm_num[Line53.total,Line53.offset] at extra72a83x0
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,p1,jn,lm,gn,failure,rpay71PriceProofF6463x69p2r0,rpay71PriceProofF6463x69p3r0,c1,step710,band.mn,extra72a83x0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,p1,new1,jn,ln,lm,gn,failure,fee,cut]
