import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF3263x34



import ProximityPrize.SubmissionBinaryLower.PointF3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have new0:=prices ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have extra72a34x0:=prices ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF3263x34⟩
    norm_num[Line53.total,Line53.offset] at extra72a34x0
    linarith only[gate.short41b,gate.crossFour68,fit65.volume,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,fee,mn,extra72a34x0]
   ·rw[max_eq_right cut] at fee
    have extra72a36x0:=prices ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF3263x34⟩
    norm_num[Line53.total,Line53.offset] at extra72a36x0
    linarith only[gate.short41b,gate.crossFour68,fit65.volume,b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,fee,mn,extra72a36x0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p2,fee,cut]
  ·intro db0 dt0 du0 ix0; left
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cap,band.cc,p2,new1,fee,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,p2,new0,fee,layer]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cc,band.xx,p2,new0,new1,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,fit65.range,mn,band.cap,band.cc,p2,new1,fee,cut,layer]
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p2,new0,fee,cut,layer]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,fit65.range,mn,band.cc,band.xx,p2,new0,new1,fee,cut,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.price32 rfl with layer|layer|⟨layer,extra⟩
    ·right;right;right
     rcases band.band66 rfl with edge69|edge69|⟨_,edge69⟩
     ·have fresh71:=prices ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x59⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r3,b.r6,band.cap,band.cc,band.xx,band.zn,fee,p2,new1,jn,lm,gm,failure,edge69,fresh71]
     ·linarith only[layer,edge69]
     ·have fresh71:=prices ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x59⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r3,b.r6,band.cc,band.xx,band.zn,fee,p2,new1,jn,lm,gm,failure,layer,edge69,fresh71]
    ·left;linarith only[b.n0,b.n1,b.p15,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new0,jn,ln,gn,gm,failure,fee,layer]
    ·rcases extra with c0|c0
     ·left;linarith only[b.n0,b.n1,b.p10,b.p15,b.p17,b.sn,b.ha,b.hm,b.ixn,fit65.variation,band.cc,u0,fee,mn,p2,new1,jn,lm,gn,gm,failure,layer,c0,cut,b.n3,band.xx,band.cap]
     ·right;right;right
      have fresh71:=prices ⟨30000003000,11470642262,-29999997000,6027327800,17499697316,-23527009116,-1177513021,0,4648632291,18453950441,838006664,1428356525,-12913372829,100,1126850430,171719119,263027325⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x65⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      have extra72a74x0:=prices ⟨30000003000,30000003000,-27785437411,7891783772,15095706379,-22987474151,-2964433299,0,4930306653,26580872922,407920485,2306089109,-10786444059,100,642318076,0,273905925⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF3263x74⟩
      norm_num[Line53.total,Line53.offset] at extra72a74x0
      linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,new1,jn,lm,gm,failure,c0,fresh71,band.mn,extra72a74x0]
   ·rw[max_eq_right cut] at fee
    rcases band.price32 rfl with layer|layer|⟨layer,extra⟩
    ·right;right;right
     rcases band.band66 rfl with edge69|edge69|⟨_,edge69⟩
     ·have fresh71:=prices ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x59⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.r3,band.cap,band.cc,band.xx,fee,mn,p2,new1,jn,lm,gm,failure,cut,edge69,fresh71]
     ·linarith only[layer,edge69]
     ·have fresh71:=prices ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x59⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.r3,band.cc,band.xx,fee,mn,p2,new1,jn,lm,gm,failure,cut,layer,edge69,fresh71]
    ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.sn,b.hb,b.r4,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p2,new0,jn,ln,gn,gm,failure,fee,cut,layer]
    ·rcases extra with c0|c0
     ·left;linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.sn,b.ha,b.hb,b.ixn,fit65.variation,band.cc,u0,fee,mn,p2,new1,jn,lm,gn,gm,failure,cut,layer,c0,b.n3,band.xx,band.cap]
     ·right;right;right
      have fresh71:=prices ⟨30000003000,11470642262,-29999997000,6027327800,17499697316,-23527009116,-1177513021,0,4648632291,18453950441,838006664,1428356525,-12913372829,100,1126850430,171719119,263027325⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF3263x65⟩
      norm_num[Line53.total,Line53.offset] at fresh71
      have extra72a92x0:=prices ⟨30000003000,30000003000,-27785437411,7891783772,15095706379,-22987474151,-2964433299,0,4930306653,26580872922,407920485,2306089109,-10786444059,100,642318076,0,273905925⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF3263x74⟩
      norm_num[Line53.total,Line53.offset] at extra72a92x0
      linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,new1,jn,lm,gm,failure,c0,fresh71,band.mn,extra72a92x0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,band.cap,band.cc,band.xx,p2,new0,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,p2,new1,jt,ln,lm,gn,failure,fee,cut]
