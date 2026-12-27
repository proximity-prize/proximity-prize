import ProximityPrize.SubmissionBinaryLower.CaseGPay32x72p4
import ProximityPrize.SubmissionBinaryLower.CaseGPay32x72p3

import ProximityPrize.SubmissionBinaryLower.CaseGPay32x72p1
import ProximityPrize.SubmissionBinaryLower.CaseGPay32x72p0
import ProximityPrize.SubmissionBinaryLower.CompactGate32a71
import ProximityPrize.SubmissionBinaryLower.CompactGate32b71

import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60Part3N71
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,_,jB72,j72,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p4:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
  norm_num[Line53.total,Line53.offset] at p4
  have p5:=prices ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y61⟩
  norm_num[Line53.total,Line53.offset] at p5
  have p6:=prices ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p6⟩
  norm_num[Line53.total,Line53.offset] at p6
  have p7:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
  norm_num[Line53.total,Line53.offset] at p7
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have p71G32y60x44q0:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
    norm_num[Line53.total,Line53.offset] at p71G32y60x44q0
    linarith only[b.tn,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r6,fit65.volume,gate.crossFour68,band.cap,band.cc,band.xx,fee,mn,p4,p71G32y60x44q0]
   ·rw[max_eq_right cut] at fee
    have p71G32y60x44q0:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
    norm_num[Line53.total,Line53.offset] at p71G32y60x44q0
    linarith only[b.tn,b.n0,b.n1,b.p10,b.p15,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,fit65.volume,gate.crossFour68,band.cap,band.cc,band.xx,fee,mn,p4,cut,p71G32y60x44q0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p4,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p4,fee,cut]
  ·intro db0 dt0 du0 ix0; left
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·have ppShared71:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
     norm_num[Line53.total,Line53.offset] at ppShared71
     have paid72x0:=prices ⟨10000003000,9790651988,-9398112841,2258771929,5417432239,7676203768,-1636806762,0,486840934,120,139567346,200628253,-3086233367,10,381437151,0,173387218⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x64r3⟩
     norm_num[Line53.total,Line53.offset] at paid72x0
     linarith only[gate.wr72,gate.cross15,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fee,mn,p4,layer,ppShared71,paid72x0]


    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,fit65.range,fit65.variation,mn,band.cap,band.cc,band.xx,p4,p5,fee,layer]
    ·rcases band.highLine32 rfl with tiny70|far70|cut70
     ·have ppShared71:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at ppShared71
      have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x0
      linarith only[gate.short41b,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.r6,band.cc,band.xx,fee,du0,ix0,layer,tiny70,ppShared71,band.mn,paid72x0]


     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,fit65.variation,band.cc,band.xx,fee,mn,p4,p5,layer,far70,b.n1,b.n3,db0,dt0,du0,ix0]
     ·have ppShared71:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at ppShared71
      have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x0
      have paid72x1:=prices ⟨10000003000,9790651988,-9398112841,2517571290,5158632878,-7676203768,-1687599160,0,373366108,11147237406,139567346,200628253,-2932850228,10,320568737,128292037,140633263⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x90r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x1
      linarith only[b.tn,gate.crossFour68,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,fee,p4,p5,du0,ix0,cut70,ppShared71,band.mn,paid72x0,paid72x1]


   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·rcases band.medium68 rfl with tiny70|far70|⟨_,_,cut70⟩
     ·linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cap,band.cc,band.xx,ri,fee,mn,p4,p6,tiny70,b.n3,b.r6,db0,dt0,du0,ix0,layer]
     ·linarith only[far70,layer]
     ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cc,band.xx,ri,fee,mn,p4,p6,layer,cut70,b.n3,b.r6,db0,dt0,du0,ix0]
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.range,fit65.variation,mn,band.cap,band.cc,band.xx,p4,p5,fee,cut,layer]
    ·rcases band.highLine32 rfl with tiny70|far70|cut70
     ·have ppShared71:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at ppShared71
      have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x0
      have paid72x1:=prices ⟨10000003000,9790651988,-9398112841,2517571290,5158632878,-7676203768,-1687599160,0,373366108,11147237406,139567346,200628253,-2932850228,10,320568737,128292037,140633263⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x90r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x1
      linarith only[gate.crossFour68,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,band.cc,band.xx,fee,p4,p7,du0,layer,tiny70,ppShared71,band.mn,paid72x0,paid72x1]


     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.range,fit65.variation,band.cc,band.xx,fee,mn,p4,p5,cut,layer,far70,b.n1,b.n3,b.r6,db0,dt0,du0,ix0]
     ·have ppShared71:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at ppShared71
      have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x0
      have paid72x1:=prices ⟨10000003000,9790651988,-9398112841,2517571290,5158632878,-7676203768,-1687599160,0,373366108,11147237406,139567346,200628253,-2932850228,10,320568737,128292037,140633263⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x90r1⟩
      norm_num[Line53.total,Line53.offset] at paid72x1
      linarith only[gate.crossFour68,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,band.cc,band.xx,fee,p4,p5,p7,du0,cut70,band.mn,paid72x0,paid72x1]


  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc1:=duo ⟨1749103091,1786704536,-1678353542,434880934,951764641,1386645510,-324495875,0,96087264,10,25227644,145058969,-525004201,0,61899026,0,30823122⟩ 0 ⟨by decide,by decide,by decide,cLocalG32At32x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      have mixploc2:=duo ⟨1777330381,1777330381,-1669426983,468958113,910373409,-1379324503,-346223573,0,70055065,1539643146,25094585,136446642,-470869166,10000,41794282,0,13223695⟩ 30781130 ⟨by decide,by decide,by decide,cLocalG32At32x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have price1x89q3:=duo ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297 ⟨by decide,by decide,by decide,cost701x89q3⟩
       norm_num[Line53.total,Line53.offset] at price1x89q3
       have p71G32y60x91q3:=duo ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x91q3⟩
       norm_num[Line53.total,Line53.offset] at p71G32y60x91q3
       right;right;right;linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.variation,gate.cross15,band.cap,band.cc,band.xx,u0,fee,mn,p4,jn,lm,gn,gm,failure,layer,p71G32y60x91q3]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp0,layer]
      ·have aff68_0:=duo ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301 ⟨by decide,by decide,by decide,cashG32x68pc70e8dc82a⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       rcases band.highLine32 rfl with hi70|hi70|hi70
       ·have price1x80q0:=duo ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420 ⟨by decide,by decide,by decide,cost701x80q0⟩
        norm_num[Line53.total,Line53.offset] at price1x80q0
        have price1x93q0:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
        norm_num[Line53.total,Line53.offset] at price1x93q0
        have ppShared71:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
        norm_num[Line53.total,Line53.offset] at ppShared71
        have paid72x0:=duo ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800 ⟨by decide,by decide,by decide,by exact payCase72x32x130r3⟩
        norm_num[Line53.total,Line53.offset] at paid72x0
        have paid72x1:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
        norm_num[Line53.total,Line53.offset] at paid72x1
        by_contra! no72
        obtain ⟨no0,no1,no2,no3⟩:=no72
        linarith only[gate.cross3,u0,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mn,p4,jn,lm,gm,failure,mfee,layer,hi70,paid72x0,paid72x1,no0,no3]


       ·right;right;left;linarith only[b.n1,b.n3,b.p8,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,gate.short41b,band.cc,u0,fee,mn,jn,lm,gn,gm,failure,mfee,mixp0,layer,hi70]
       ·have ppShared71:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
        norm_num[Line53.total,Line53.offset] at ppShared71
        have paid72x0:=duo ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800 ⟨by decide,by decide,by decide,by exact payCase72x32x130r3⟩
        norm_num[Line53.total,Line53.offset] at paid72x0
        have paid72x1:=duo ⟨40000003000,35514899452,-39999997000,9389619364,23277654616,-32667273580,-6548813508,0,742054630,25013806780,631498837,807947235,-12721661203,10,1336601715,0,735813184⟩ 125489314 ⟨by decide,by decide,by decide,by exact payCase72x32x136r3⟩
        norm_num[Line53.total,Line53.offset] at paid72x1
        have paid72x2:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
        norm_num[Line53.total,Line53.offset] at paid72x2
        right;right;right
        linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,jn,lm,gn,failure,mfee,hi70,ppShared71,paid72x0,paid72x1,paid72x2]


     ·rw[max_eq_right cut] at fee mfee
      have mixploc0:=duo ⟨17547086,17848850,-16765892,4423612,9428956,-11835856,-3257110,0,945316,25687974,252019,1449180,-5217718,0,619825,0,238578⟩ 98545 ⟨by decide,by decide,by decide,cLocalG32At32x65_0⟩
      norm_num[Line53.total,Line53.offset] at mixploc0
      have mixploc2:=duo ⟨1777330381,1777330381,-1669426983,468958113,910373409,-1379324503,-346223573,0,70055065,1539643146,25094585,136446642,-470869166,10000,41794282,0,13223695⟩ 30781130 ⟨by decide,by decide,by decide,cLocalG32At32x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have price1x89q3:=duo ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297 ⟨by decide,by decide,by decide,cost701x89q3⟩
       norm_num[Line53.total,Line53.offset] at price1x89q3
       rcases band.medium68 rfl with small71|far71|⟨low71,near71,joint71⟩
       ·right;right;right;linarith only[b.n1,b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.ixn,b.r4,gate.short41b,band.cap,band.cc,fee,mn,jn,lm,gn,gm,failure,mfee,aff68_0,small71,b.p8,b.p12,b.p13,b.p14,b.p17,b.n0,b.s,b.dn,b.bn,b.en,b.hz,b.ht,b.r0,b.r3,b.r6,fit65.den,fit65.high,fit65.range,band.xx,band.zn,p4,jt,jo,ln,cut]
       ·exfalso;linarith only[layer,far71]
       ·right;right;left;linarith only[b.n1,b.n3,b.p9,b.p10,b.p15,b.tn,b.ixn,b.r4,gate.short41b,band.cc,u0,ri,fee,mn,jn,lm,gn,gm,failure,mfee,mixploc0,layer,joint71]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp0,layer]
      ·have aff68_0:=duo ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301 ⟨by decide,by decide,by decide,cashG32x68pc70e8dc82a⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have price1x93q0:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
       norm_num[Line53.total,Line53.offset] at price1x93q0
       have p71G32y60x102q0:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
       norm_num[Line53.total,Line53.offset] at p71G32y60x102q0
       have paid72x0:=duo ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800 ⟨by decide,by decide,by decide,by exact payCase72x32x130r3⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       have paid72x1:=duo ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ 984997987 ⟨by decide,by decide,by decide,by exact payCase72x32x160r0⟩
       norm_num[Line53.total,Line53.offset] at paid72x1
       by_contra! no72
       obtain ⟨no0,no1,no2,no3⟩:=no72
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,band.cc,fee,jn,lm,gm,failure,mfee,cut,layer,p71G32y60x102q0,paid72x0,paid72x1,no0,no3]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp1:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have paid72x0:=duo ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ 807608346 ⟨by decide,by decide,by decide,by exact payCase72x32x170r11⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       right;right;right
       linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cap,band.cc,band.xx,fee,p4,jn,lm,gm,failure,mfee,mixp1,layer,band.mn,paid72x0]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.hb,b.hm,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·have price1x105q0:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
       norm_num[Line53.total,Line53.offset] at price1x105q0
       right;right;left;linarith only[b.n1,b.n3,b.p9,b.p15,b.p17,b.tn,b.sn,b.hb,b.hm,b.ixn,gate.short41b,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,mfee,mixp2,layer,price1x105q0]
     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have paid72x0:=duo ⟨40000003000,16341214572,-39999997000,9689104149,21744602718,31433706467,206204487,0,9476556034,120,1097540355,2195080901,-20094063849,4845650084,1531073502,0,206182762⟩ 807608346 ⟨by decide,by decide,by decide,by exact payCase72x32x170r11⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       by_contra! no72
       obtain ⟨no0,no1,no2,no3⟩:=no72
       linarith only[b.tn,u0,ri,le,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.cap,band.cc,fee,jn,gm,failure,mfee,mixp1,layer,band.mn,paid72x0,no1,no3]
      ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·have price1x105q0:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
       norm_num[Line53.total,Line53.offset] at price1x105q0
       right;right;left;linarith only[b.n1,b.n3,b.p10,b.p15,b.tn,b.sn,b.ha,b.hm,b.ixn,gate.short41b,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,mfee,mixp2,cut,layer,price1x105q0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;right;right;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r6,gate.short41b,band.cap,band.cc,fee,mn,jn,lm,gn,gm,failure,layer,aff68_0]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.r0,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,ln,gm,failure,fee,mixp0,layer]
      ·have aff68_0:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have ppShared71:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
       norm_num[Line53.total,Line53.offset] at ppShared71
       by_contra! bad71
       obtain ⟨no0,no1,no2,no3⟩:=bad71
       have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       rcases band.price32 rfl with step710|step710|⟨_,step710|step710⟩
       ·linarith only[b.tn,fit65.high,u0,b.n0,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p6,jn,lm,gm,failure,layer,band.mn,paid72x0,step710,no0,no1]
       ·linarith only[b.tn,gate.crossFour68,fit65.variation,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,band.cc,band.xx,fee,p4,jn,gm,failure,mixp0,layer,band.mn,step710,no0,no2,no3]
       ·linarith only[gate.crossFour68,u0,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,layer,ppShared71,band.mn,paid72x0,step710,no0,no1]
       ·linarith only[gate.crossFour68,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,mixp0,ppShared71,band.mn,step710,no0,no1,no3]


     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
       norm_num[Line53.total,Line53.offset] at aff68_0


       have ppShared71:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
       norm_num[Line53.total,Line53.offset] at ppShared71
       by_contra! bad71
       obtain ⟨no0,no1,no2,no3⟩:=bad71
       have paid72x0:=duo ⟨40000003000,40000003000,-30861891746,5084580538,24392237421,31073967591,-10885502214,798575016,4881713837,120,775158632,200,-7552515981,10,0,1122967437,464845986⟩ 0 ⟨by decide,by decide,by decide,by exact payCase72x32x214r1⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       linarith only[gate.crossFour68,b.n1,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.r0,b.r4,band.cap,band.cc,band.xx,fee,p4,jn,lm,gm,failure,layer,aff68_0,band.mn,paid72x0,no1,no3]


      ·left;linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ha,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,ln,gn,gm,failure,fee,cut,mixp0,layer]
      ·have aff68_0:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have ppShared71:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
       norm_num[Line53.total,Line53.offset] at ppShared71
       by_contra! bad71
       obtain ⟨no0,no1,no2,no3⟩:=bad71
       have paid72x0:=prices ⟨10000003000,8267581509,-9398112841,2296733890,5379470278,-7676203768,-1644257240,0,432558877,12326803876,139567346,200628253,-3026097363,10,334871661,0,187401213⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payCase72x32x71r1⟩
       norm_num[Line53.total,Line53.offset] at paid72x0
       rcases band.price32 rfl with step710|step710|⟨_,step710|step710⟩
       ·linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r4,band.cc,band.xx,fee,p4,p6,jn,lm,gm,failure,mixp1,layer,band.mn,step710,no0,no1,no3]
       ·linarith only[b.tn,gate.crossFour68,fit65.variation,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,band.cc,band.xx,fee,p4,jn,gm,failure,mixp0,layer,band.mn,step710,no0,no2,no3]
       ·linarith only[gate.crossFour68,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.r0,b.r4,band.cc,band.xx,fee,jn,lm,gm,failure,layer,ppShared71,band.mn,paid72x0,step710,no0,no1,no3]
       ·linarith only[gate.crossFour68,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,mixp0,ppShared71,band.mn,step710,no0,no1,no3]


  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee,cut]
