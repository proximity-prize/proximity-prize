import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.CompactGate64a71
import ProximityPrize.SubmissionBinaryLower.CompactGate64b71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part0N71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part1N71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part3N71
import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<280606000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,sw,band,fee,prices,mfee,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.p17,gate.crossFour68,crs3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,gate.crossFour68,crs3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have locpi6:=prices ⟨1302730273,1275457545,-1224315182,267814527,732201473,-1000000000,-216963382,0,45661829,1424326000,18182318,1257621046,-380973942,100,34847257,5135726,25131526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_6⟩
    norm_num[Line53.total,Line53.offset] at locpi6
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.high,mn,band.cap,band.cc,band.xx,p3,fee,locpi6,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·rcases band.sharp64 rfl with tiny70|far70|cut70
     ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,band.cc,band.xx,fee,mn,p3,locpi6,layer,tiny70,b.n3,db0,dt0,du0,ix0]
     ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,fit65.variation,band.cc,band.xx,fee,mn,p2,p3,layer,far70,b.n3,db0,dt0,du0,ix0]
     ·have p71G64y60x62q0:=prices ⟨65139364,63775727,-61212909,13667564,36348436,-50000000,-10548280,0,1718958,48463799,909591,62902078,-19064192,100,1741884,343062,1230386⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG64y60x62q0⟩
      norm_num[Line53.total,Line53.offset] at p71G64y60x62q0
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,gate.crossFour68,band.cc,band.xx,fee,mn,p2,p3,cut70,p71G64y60x62q0,b.n3,b.p12,b.p13,b.p14,b.p17,band.zn,band.cap,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,cut]
   ·rw[max_eq_right cut] at fee
    have locpi6:=prices ⟨1302730273,1275457545,-1224315182,267814527,732201473,-1000000000,-216963382,0,45661829,1424326000,18182318,1257621046,-380973942,100,34847257,5135726,25131526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_6⟩
    norm_num[Line53.total,Line53.offset] at locpi6
    have locpi7:=prices ⟨1302730273,1275457545,-1224315182,295765405,704250595,-1000000000,-221537162,0,40975421,1391801342,18182318,15000006000,-372715727,100,35355455,21715679,18461430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_7⟩
    norm_num[Line53.total,Line53.offset] at locpi7
    rcases band.layer64 rfl with layer|layer|layer
    ·cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_right cut] at mfee
       have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
       norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
       linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.den,band.cap,band.cc,band.xx,fee,mn,p3,locpi6,layer,mfee,p71G64y60x148q3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn,cut]
     | aux =>
       simp only[MixFee62] at mfee
       have p71G64y60x745q0:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
       norm_num[Line53.total,Line53.offset] at p71G64y60x745q0
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.high,gate.crossFour68,band.cap,band.cc,band.xx,fee,mn,p3,cut,layer,mfee,p71G64y60x745q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
     | skip =>
       simp only[MixFee62] at mfee
       have p71G64y60x746q0:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
       norm_num[Line53.total,Line53.offset] at p71G64y60x746q0
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.high,gate.crossFour68,band.cap,band.cc,band.xx,fee,mn,p3,cut,layer,p71G64y60x746q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,230460642,537175735,-767620377,-166405501,0,28325877,798563498,13957234,20000006000,-286464875,100,27136010,17707570,13867125⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cashG64x68p71bec59460⟩
     norm_num[Line53.total,Line53.offset] at sale690
     rcases band.sharp64 rfl with tiny70|far70|cut70
     ·cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_right cut] at mfee
        have ppShared71:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
        norm_num[Line53.total,Line53.offset] at ppShared71
        linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.den,band.cc,band.xx,fee,mn,p3,locpi6,layer,tiny70,mfee,ppShared71,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn,cut]


      | aux =>
        simp only[MixFee62] at mfee
        have p71G64y60x745q0:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x745q0
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.variation,gate.cross15,band.cc,band.xx,fee,mn,p3,cut,layer,tiny70,mfee,p71G64y60x745q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
      | skip =>
        simp only[MixFee62] at mfee
        have p71G64y60x746q0:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x746q0
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.variation,gate.cross15,band.cc,band.xx,fee,mn,p3,cut,layer,tiny70,p71G64y60x746q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
     ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.variation,band.cc,band.xx,fee,mn,p2,p3,layer,far70,b.n3,b.r6,db0,dt0,du0,ix0]
     ·cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_right cut] at mfee
        have ppShared71:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
        norm_num[Line53.total,Line53.offset] at ppShared71
        linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.den,band.cc,band.xx,fee,mn,p2,p3,cut,cut70,mfee,ppShared71,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]


      | aux =>
        simp only[MixFee62] at mfee
        have p71G64y60x745q0:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x745q0
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,gate.crossFour68,band.cc,band.xx,fee,mn,p2,p3,cut,cut70,mfee,p71G64y60x745q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
      | skip =>
        simp only[MixFee62] at mfee
        have p71G64y60x746q0:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x746q0
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,gate.crossFour68,band.cc,band.xx,fee,mn,p2,p3,cut,cut70,p71G64y60x746q0,b.n3,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.sn,b.hz,b.en,b.ht,b.ha,b.hb,b.hm,b.ixn]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     have mixp2:=duo ⟨18158463,17644949,-16572994,4170276,9523559,-13693234,-3174463,0,297784,50,249133,2077499,-4724355,20,377374,0,171865⟩ 278021 ⟨by decide,by decide,by decide,mixG64_psi_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc2:=duo ⟨1812241900,1841757060,-1730424397,383637104,1045885143,-1429506248,-300024697,0,50413631,1392910039,26007331,58637867,-547787791,100,49678752,0,31500109⟩ 10929634 ⟨by decide,by decide,by decide,cLocalG64At64x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      have mixploc4:=duo ⟨1787460555,1850021895,-1738243236,377198049,1058758253,748440086,-310310167,0,67874894,5000,26124313,38055902,-550284832,100,50934787,0,33691973⟩ 7220654 ⟨by decide,by decide,by decide,cLocalG64At64x65_4⟩
      norm_num[Line53.total,Line53.offset] at mixploc4
      rcases band.layer64 rfl with layer|layer|layer
      ·have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
       norm_num[Line53.total,Line53.offset] at price0x120q3
       have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
       norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
       right;right;right;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.high,gate.cross15,band.cap,band.cc,u0,fee,p3,jn,lm,gn,gm,failure,mfee,layer,p71G64y60x148q3,b.p8,b.n3,b.p9,b.p11,b.p12,b.p13,band.zn,band.xx,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,b.hm,mn,cut,jt,jo,ln]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp2,layer]
      ·have aff68_0:=duo ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800 ⟨by decide,by decide,by decide,cashG64x68pc00a6ed276⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have mix69:=duo ⟨1833714479,1834595732,-1723649518,404422863,1019524395,-1423931258,-305086617,0,51982806,1600690970,25905967,36705412,-539410729,100,49930576,0,13103945⟩ 36959820 ⟨by decide,by decide,by decide,cLocalG64At64x65_3⟩
       norm_num[Line53.total,Line53.offset] at mix69
       have extra69:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,by exact cashG64x68pb2b4915753⟩
       norm_num[Line53.total,Line53.offset] at extra69
       rcases band.envelope64 rfl with hi69|⟨hi69,cap69⟩|⟨lo69,cap69⟩|lo69
       ·right;left;linarith only[b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,band.cc,band.xx,u0,fee,p3,jn,lm,gn,gm,failure,mfee,layer,extra69,hi69,b.p9,b.r4]
       ·have price0x92q4:=duo ⟨1605016368,1216364328,-1615945489,320828657,999914474,-1320727132,-258686936,0,44459767,1288935010,28754150,60584976,-528375681,100,49234664,0,28556658⟩ 12405517 ⟨by decide,by decide,by decide,cost700x92q4⟩
        norm_num[Line53.total,Line53.offset] at price0x92q4
        have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at price0x120q3
        have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
        right;right;right;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.sn,b.ha,b.r0,b.r6,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,p3,jn,lm,gn,gm,failure,mfee,hi69,cap69,p71G64y60x148q3,b.p8,b.n3,b.p11,b.p12,b.p13,band.zn,band.cap,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,b.hm,b.ixn,mn,cut,jt,jo,ln]
       ·have price0x92q4:=duo ⟨1605016368,1216364328,-1615945489,320828657,999914474,-1320727132,-258686936,0,44459767,1288935010,28754150,60584976,-528375681,100,49234664,0,28556658⟩ 12405517 ⟨by decide,by decide,by decide,cost700x92q4⟩
        norm_num[Line53.total,Line53.offset] at price0x92q4
        have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at price0x120q3


        have p71G64y60x114q3:=duo ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x114q3⟩
        norm_num[Line53.total,Line53.offset] at p71G64y60x114q3
        right;right;right;linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.tn,b.sn,b.ha,b.r0,b.r4,b.r6,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,lo69,cap69,p71G64y60x114q3,b.p8,b.n0,b.n3,b.p11,b.p12,b.p13,b.p14,b.p17,band.zn,band.cap,b.bn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,b.hm,b.ixn,cut,jt,jo,ln]
       ·rcases band.sharp64 rfl with hi69|big69|cap69
        ·linarith only[lo69,hi69]
        ·right;right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p16,b.op1,b.tn,b.sn,b.ht,b.hb,b.r6,mv.core.plain53.r0,band.cc,u0,fee,mn,jn,lm,gn,gm,failure,mfee,mixp2,layer,big69,band.xx,b.r4]
        ·have price0x130q3:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
         norm_num[Line53.total,Line53.offset] at price0x130q3
         have p71G64y60x114q3:=duo ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x114q3⟩
         norm_num[Line53.total,Line53.offset] at p71G64y60x114q3
         right;right;right;linarith only[b.n1,b.p10,b.p15,b.p16,b.p17,b.tn,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,p3,jn,lm,gn,gm,failure,mfee,lo69,cap69,price0x130q3,p71G64y60x114q3,b.p8,b.n0,b.n3,b.p9,b.p11,b.p12,b.p13,b.p14,band.zn,band.cap,b.bn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,b.hm,mn,cut,jt,jo,ln]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc2:=duo ⟨1812241900,1841757060,-1730424397,383637104,1045885143,-1429506248,-300024697,0,50413631,1392910039,26007331,58637867,-547787791,100,49678752,0,31500109⟩ 10929634 ⟨by decide,by decide,by decide,cLocalG64At64x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      have mixploc3:=duo ⟨1833714479,1834595732,-1723649518,404422863,1019524395,-1423931258,-305086617,0,51982806,1600690970,25905967,36705412,-539410729,100,49930576,0,13103945⟩ 36959820 ⟨by decide,by decide,by decide,cLocalG64At64x65_3⟩
      norm_num[Line53.total,Line53.offset] at mixploc3
      have mixploc4:=duo ⟨1787460555,1850021895,-1738243236,377198049,1058758253,748440086,-310310167,0,67874894,5000,26124313,38055902,-550284832,100,50934787,0,33691973⟩ 7220654 ⟨by decide,by decide,by decide,cLocalG64At64x65_4⟩
      norm_num[Line53.total,Line53.offset] at mixploc4
      have mixploc5:=duo ⟨1803520195,1844665839,-1733176209,398791151,1032995539,719865883,-313121656,0,63655721,5000,26048502,37945482,-541983632,100,51199431,0,14721175⟩ 34116889 ⟨by decide,by decide,by decide,cLocalG64At64x65_5⟩
      norm_num[Line53.total,Line53.offset] at mixploc5
      rcases band.layer64 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1680286798,1193612884,-1720506552,365671594,997413861,707370391,-290035470,0,59742782,5000,27718387,38729519,-525791882,100,50382760,0,12309596⟩ 35580081 ⟨by decide,by decide,by decide,cashG64x68pc8befe29c4⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
       norm_num[Line53.total,Line53.offset] at price0x120q3
       have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
       norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
       right;right;right;linarith only[b.n0,b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.high,gate.cross15,band.cap,band.cc,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,cut,layer,p71G64y60x148q3,b.p8,b.n3,b.p9,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.xx,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,jt,jo,ln]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp2,layer]
      ·have aff68_0:=duo ⟨1679267813,1193952726,-1720828055,373218967,990131050,-1363334017,-280940196,0,44767992,1458679026,27723197,38736239,-527873361,100,50365977,0,10554982⟩ 38570102 ⟨by decide,by decide,by decide,cashG64x68p078beaa947⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800 ⟨by decide,by decide,by decide,cashG64x68pc00a6ed276⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       rcases band.sharp64 rfl with lowY|bigY|smallJ
       ·have sale690:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,by exact cashG64x68pb2b4915753⟩
        norm_num[Line53.total,Line53.offset] at sale690
        rcases band.envelope64 rfl with hi69|⟨hi69,cap69⟩|⟨lo69,cap69⟩|lo69
        ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,cut,layer,sale690,hi69,b.r4]
        ·have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
         norm_num[Line53.total,Line53.offset] at price0x120q3
         have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
         norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
         right;right;right;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.sn,b.ht,b.ha,b.hm,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,lowY,cap69,p71G64y60x148q3,b.p8,b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.hb,b.ixn,cut,jt,jo,ln]
        ·linarith only[lowY,lo69]
        ·linarith only[lowY,lo69]
       ·left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,fee,mn,p3,jn,ln,gn,gm,failure,mfee,mixp2,cut,layer,bigY]
       ·have sale690:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,by exact cashG64x68pb2b4915753⟩
        norm_num[Line53.total,Line53.offset] at sale690
        rcases band.envelope64 rfl with hi69|⟨hi69,cap69⟩|⟨lo69,cap69⟩|lo69
        ·right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,cut,smallJ,sale690,hi69,b.r4]
        ·have price0x120q3:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
         norm_num[Line53.total,Line53.offset] at price0x120q3
         have p71G64y60x148q3:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
         norm_num[Line53.total,Line53.offset] at p71G64y60x148q3
         right;right;right;linarith only[b.n1,b.p9,b.p10,b.p15,b.sn,b.ht,b.ha,b.hm,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,mn,p3,jn,ln,lm,gn,gm,failure,mfee,hi69,cap69,p71G64y60x148q3,b.p8,b.n0,b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.hb,b.ixn,cut,jt,jo]
        ·have price0x130q3:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
         norm_num[Line53.total,Line53.offset] at price0x130q3
         have price0x129q3:=duo ⟨1600091663,1136551943,-1591224819,336504563,961450413,-1297938975,-258941968,0,45294185,1505229988,29043655,64509888,-514933251,100,49324293,0,7863430⟩ 41145201 ⟨by decide,by decide,by decide,cost700x129q3⟩
         norm_num[Line53.total,Line53.offset] at price0x129q3
         have ppShared71:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
         norm_num[Line53.total,Line53.offset] at ppShared71
         right;right;right;linarith only[b.p9,b.p10,b.p15,b.tn,b.sn,b.hb,b.hm,gate.crossFour68,band.cc,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,cut,aff68_1,cap69,price0x130q3,price0x129q3,ppShared71,b.p8,b.n0,b.n1,b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,band.xx,b.bn,b.dn,b.un,b.hz,b.en,b.ht,b.ha,b.ixn,jt,jo,ln]


        ·have price0x130q3:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
         norm_num[Line53.total,Line53.offset] at price0x130q3
         right;right;right;linarith only[b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.variation,gate.cross15,band.cc,band.xx,u0,fee,mn,p3,jn,ln,lm,gn,gm,failure,mfee,cut,smallJ,lo69,price0x130q3,b.p8,b.n0,b.n3,b.p9,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,band.cap,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.ht,b.hb,jt,jo]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18168937,17641456,-16569690,5183502,8507612,-13690515,-532528,0,4117170,9782528,249083,2899739,-7574152,2116351,351873,0,97315⟩ 352725 ⟨by decide,by decide,by decide,mixG64_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316 ⟨by decide,by decide,by decide,mixG64_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17828283,17755068,-16677171,5355542,8424017,-13778960,-916887,0,3717934,18778975,250692,2365049,-7322535,1924587,362263,124817,76407⟩ 320761 ⟨by decide,by decide,by decide,mixG64_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·have sale690:=duo ⟨330168777,260222239,-358433305,97791434,196400381,193252401,-3139980,0,88171513,5000,5968736,8419306,-175756607,45640935,10229961,0,2304520⟩ 7606806 ⟨by decide,by decide,by decide,by exact cashG64x68p998037d103⟩
       norm_num[Line53.total,Line53.offset] at sale690
       left;linarith only[band.cap,band.cc,band.xx,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,layer,sale690]
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp1,layer]
      ·have aff68_0:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.p17,b.sn,b.hb,b.hm,b.r0,b.r6,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,mixp1,layer,aff68_0]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·have sale690:=duo ⟨330168777,260222239,-358433305,97791434,196400381,193252401,-3139980,0,88171513,5000,5968736,8419306,-175756607,45640935,10229961,0,2304520⟩ 7606806 ⟨by decide,by decide,by decide,by exact cashG64x68p998037d103⟩
       norm_num[Line53.total,Line53.offset] at sale690
       have sale691:=duo ⟨347354212,254490719,-353011075,110831589,178898320,162534111,-16356209,0,61022267,5000,5887610,8230639,-158323865,32978046,10515359,7185469,1363017⟩ 5496324 ⟨by decide,by decide,by decide,by exact cashG64x68p3d3930c75f⟩
       norm_num[Line53.total,Line53.offset] at sale691
       right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.sn,b.ht,b.ha,b.hm,gate.cross15,band.cap,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,layer,sale690,sale691,b.p8,b.n3,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,band.zn,b.bn,b.tn,b.dn,b.un,b.hz,b.en,b.hb,b.ixn,cut,jt,jo,ln]
      ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,cut,mixp1,layer]
      ·have aff68_0:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,mixp1,cut,layer,aff68_0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·have sale690:=duo ⟨370039852,246924823,-345853460,70113437,213726532,122675712,-91042821,0,31800315,5000,5780521,8327236,-80117186,100,0,8209830,6165966⟩ 0 ⟨by decide,by decide,by decide,by exact cashG64x68pa10a60593a⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,band.cap,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,layer,sale690]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp1,layer]
      ·have aff68_0:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mixp1,layer,aff68_0]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·have sale690:=duo ⟨370039852,246924823,-345853460,70113437,213726532,122675712,-91042821,0,31800315,5000,5780521,8327236,-80117186,100,0,8209830,6165966⟩ 0 ⟨by decide,by decide,by decide,by exact cashG64x68pa10a60593a⟩
       norm_num[Line53.total,Line53.offset] at sale690
       right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.ht,b.r4,band.cap,band.cc,band.xx,u0,fee,mn,p3,jn,lm,gn,gm,failure,cut,layer,sale690]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp1,layer]
      ·have aff68_0:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.sn,b.ha,b.hm,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mixp1,cut,layer,aff68_0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have extraWide300:=prices ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceCaseG64y60x300r2⟩
    norm_num[Line53.total,Line53.offset] at extraWide300
    linarith only[b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r6,mn,band.cap,band.cc,band.xx,p2,p3,lm,gn,failure,fee,b.p9,b.p10,b.p11,b.ht,b.hm,fit65.volume,gate.short41b,gate.cross15,jt,extraWide300]
   ·rw[max_eq_right cut] at fee
    have extraWide302:=prices ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceCaseG64y60x300r2⟩
    norm_num[Line53.total,Line53.offset] at extraWide302
    linarith only[b.p15,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,mn,band.cap,band.cc,lm,gn,failure,fee,b.n0,b.n3,b.p8,b.p11,b.p14,b.s,b.ht,gate.cross15,jt,extraWide302]
