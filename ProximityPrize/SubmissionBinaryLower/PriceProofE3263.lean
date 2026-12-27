

import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE3263x90p0r1
import ProximityPrize.SubmissionBinaryLower.PriceLive3x74q4N70


import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4
  have new1:=prices ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·have co_SpanE32new69:=prices ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE32new69⟩⟩
   norm_num[Line53.total,Line53.offset] at co_SpanE32new69
   linarith only[b.tn,gate.cross15,gate.crossFour68,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r7,band.cap,band.cc,mn,p2,co_SpanE32new69]
  ·linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,ri,mn,band.cap,band.cc,p2]
  ·intro db0 dt0 du0 ix0
   have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
    ·left;linarith only[gate.crossFour68,fit65.spread,fit65.volume,b.n1,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.r6,b.r7,band.cap,band.cc,mn,p3,p4,du0,ix0,locpi1,step710]
    ·left;linarith only[layer,step710]
    ·have taxU72x0:=prices ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay72PriceProofE3263x48tr7⟩⟩
     norm_num[Line53.total,Line53.offset] at taxU72x0
     by_cases unitFail72:341668128000 - 1100000 * x 1 - 20000 * back - 1433000 * x 4 - 1403000 * x 5 + 1346750 * x 6≤0
     ·exact .inl unitFail72
     right
     refine ⟨?_,?_,?_⟩
     ·linarith only[gate.short41b,gate.cross15,fit65.volume,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p3,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0,unitFail72]
     ·linarith only[gate.crossFour68,fit65.spread,fit65.volume,ri,b.n3,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0]
     ·linarith only[gate.crossFour68,fit65.spread,fit65.volume,ri,b.n3,b.p9,b.p11,b.p13,b.p16,b.tn,b.r6,b.r7,band.cc,p4,db0,du0,ix0,layer,step712,band.mn,taxU72x0]
   ·left;linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,layer]
   ·left;linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,fit65.volume,mn,band.cc,p2,new1,locpi1,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have locpi1:=prices ⟨1832886221,1700111931,-1597977550,650039748,669843171,-1088393516,-794344290,4380964,268812681,1788309899,23367056,152677581,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cLocalE32At32x65_1⟩⟩
   norm_num[Line53.total,Line53.offset] at locpi1
   rcases band.layer32 rfl with layer|layer|layer
   ·have co_fixed69x810:=prices ⟨1600002000,787412158,-1599999000,620734352,455783559,-729247294,-629409867,0,182311824,1108634808,3472806,50069406,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x810⟩⟩
    norm_num[Line53.total,Line53.offset] at co_fixed69x810
    have co_fixed69x811:=prices ⟨69188205,44153737,-97759282,25021012,27674507,-44272810,-31876860,0,11068203,80936866,1082057,7288354,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,fixed69x811⟩⟩
    norm_num[Line53.total,Line53.offset] at co_fixed69x811

    rcases  mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·have price3x74q3:=prices ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q3⟩⟩
     norm_num[Line53.total,Line53.offset] at price3x74q3
     right;right;right
     rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cap,band.cc,jn,ln,gm,failure,locpi1,roof,price3x74q3,band.mn,step710]
     ·linarith only[layer,step710]
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cc,jn,ln,gm,failure,locpi1,roof,price3x74q3,band.mn,step711,step712]


    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     have price3x74q3:=prices ⟨1580845962,1094411252,-2315073130,595407597,670854951,-1101237013,-768026398,7337340,269806248,1985062060,27384414,34513939,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q3⟩⟩
     norm_num[Line53.total,Line53.offset] at price3x74q3
     right;right;right
     rcases band.medium68 rfl with step710|step710|⟨step710,step711,step712⟩
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r6,band.cap,band.cc,jn,ln,gm,failure,locpi1,a2,price3x74q3,band.mn,step710]
     ·linarith only[layer,step710]
     ·linarith only[b.tn,crs3,b.n0,b.n1,b.n3,b.p11,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.ixn,b.r1,band.cc,mn,jn,ln,gm,failure,locpi1,layer,a0,a1,a2,price3x74q3,step712]
















   ·left;linarith only[b.tn,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r6,b.r7,fit65.volume,mn,band.cap,band.cc,p1,p2,jn,ln,gm,failure,layer]
   ·have price3x74q4:=prices ⟨2017870472,1236265091,-2322243505,640883560,697261361,-1163415306,-809773289,12581560,281417656,1972824275,27213467,23962430,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cost703x74q4⟩⟩
    norm_num[Line53.total,Line53.offset] at price3x74q4
    have fresh71:=prices ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE3263x90p0r1⟩⟩
    norm_num[Line53.total,Line53.offset] at fresh71
    right;right;right
    rcases mv.roof.fst with roof72|roof72
    ·linarith only[gate.cross3,b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r6,band.cc,mn,new1,jn,ln,gm,failure,locpi1,layer,price3x74q4,fresh71,roof72]
    ·linarith only[gate.cross3,b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,mn,new1,jn,ln,gm,failure,locpi1,layer,price3x74q4,fresh71,roof72]


  ·have extraWide105:=prices ⟨10442324946,844254363,-13936585837,4285009282,3111238354,-985119457,-4195692889,662329053,937701534,120,47853748,200,38291538,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,wide71PriceProofE3263x105r0⟩⟩
   norm_num[Line53.total,Line53.offset] at extraWide105
   linarith only[b.tn,b.p13,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,fit65.area,fit65.range,band.cap,band.cc,p1,lm,b.n0,b.p17,b.r4,fit65.variation,gate.cross15,band.mn,jt,gn,failure,extraWide105]
