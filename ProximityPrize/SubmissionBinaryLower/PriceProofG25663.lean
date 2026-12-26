import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At512x65
import ProximityPrize.SubmissionBinaryLower.PointG25663
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60

set_option Elab.async false
section Batch68PriceCaseG64y60
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,sw,band,fee,prices,mfee,duo⟩:=w
  have coin63:=prices ⟨1302730273,1275457545,-1224315182,295765405,704250595,-1000000000,-221537162,0,40975421,1391801342,18182318,15000006000,-372715727,100,35355455,21715679,18461430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_7⟩
  have coin258:=prices ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p2⟩
  have coin293:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
  have coin294:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
  have coin314:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
  norm_num[Line53.total,Line53.offset] at coin63 coin258 coin293 coin294 coin314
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
    linarith only[b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.volume,mn,band.cap,band.cc,band.xx,p3,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee


    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,gate.cross15,fee,mn,dt0,layer,coin63,p3,coin314]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,mn,dt0,layer,coin294,coin63,p2]
   ·rw[max_eq_right cut] at fee


    have locpi7:=prices ⟨1302730273,1275457545,-1224315182,295765405,704250595,-1000000000,-221537162,0,40975421,1391801342,18182318,15000006000,-372715727,100,35355455,21715679,18461430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_7⟩
    norm_num[Line53.total,Line53.offset] at locpi7
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,band.cap,band.cc,band.xx,gate.cross15,fee,mn,dt0,cut,layer,locpi7,p3,coin314]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.un,b.sn,b.hm,b.ixn,band.cc,band.xx,fee,mn,dt0,cut,layer,coin294,locpi7,p2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee


     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee


      have mixploc4:=duo ⟨1787460555,1850021895,-1738243236,377198049,1058758253,748440086,-310310167,0,67874894,5000,26124313,38055902,-550284832,100,50934787,0,33691973⟩ 7220654 ⟨by decide,by decide,by decide,cLocalG64At64x65_4⟩
      norm_num[Line53.total,Line53.offset] at mixploc4
      rcases band.layer64 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixploc4,layer]
      ·left;linarith only[b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,gate.crossFour68,u0,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800 ⟨by decide,by decide,by decide,cashG64x68pc00a6ed276⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r0,b.r4,band.cc,band.xx,mv.core.plain53.r0,u0,fee,mn,jn,ln,lm,gn,failure,mfee,layer,coin293,aff68_0,coin258,p3]
     ·rw[max_eq_right cut] at fee mfee




      have mixploc4:=duo ⟨1787460555,1850021895,-1738243236,377198049,1058758253,748440086,-310310167,0,67874894,5000,26124313,38055902,-550284832,100,50934787,0,33691973⟩ 7220654 ⟨by decide,by decide,by decide,cLocalG64At64x65_4⟩
      norm_num[Line53.total,Line53.offset] at mixploc4


      rcases band.layer64 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1680286798,1193612884,-1720506552,365671594,997413861,707370391,-290035470,0,59742782,5000,27718387,38729519,-525791882,100,50382760,0,12309596⟩ 35580081 ⟨by decide,by decide,by decide,cashG64x68pc8befe29c4⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,band.cap,band.cc,band.xx,u0,fee,mn,jn,ln,lm,gn,gm,failure,mfee,layer,coin293,mixploc4,aff68_0,p3]
      ·left;linarith only[b.n0,b.n1,b.p10,b.p15,b.cor,b.sn,b.ht,b.ha,b.hm,b.ixn,band.cc,band.xx,gate.cross15,u0,ri,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1679267813,1193952726,-1720828055,373218967,990131050,-1363334017,-280940196,0,44767992,1458679026,27723197,38736239,-527873361,100,50365977,0,10554982⟩ 38570102 ⟨by decide,by decide,by decide,cashG64x68p078beaa947⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800 ⟨by decide,by decide,by decide,cashG64x68pc00a6ed276⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       right;left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,mfee,layer,aff68_0,coin293,aff68_1,coin258,p3]
   | aux =>
     simp only[MixFee62] at mfee




     have mixp2:=duo ⟨17828283,17755068,-16677171,5355542,8424017,-13778960,-916887,0,3717934,18778975,250692,2365049,-7322535,1924587,362263,124817,76407⟩ 320761 ⟨by decide,by decide,by decide,mixG64_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·left;linarith only[b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,gate.crossFour68,u0,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.sn,b.ha,b.ixn,b.r0,band.cc,band.xx,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,mixp2,layer,aff68_0]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,cut,mixp2,layer]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.cor,b.sn,b.ht,b.hb,b.ixn,b.r0,band.cc,band.xx,gate.cross15,u0,ri,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mfee,mixp2,cut,layer,aff68_0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0


     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp0,layer]
      ·left;linarith only[b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,gate.crossFour68,u0,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mixp0,layer,aff68_0]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp0,layer]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.cor,b.sn,b.ht,b.hb,b.ixn,b.r0,band.cc,band.xx,gate.cross15,u0,ri,fee,mn,jn,lm,gn,gm,failure,layer,coin258]
      ·have aff68_0:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,fit65.den,u0,fee,mn,p3,jn,lm,gn,gm,failure,mixp0,cut,layer,aff68_0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,crs3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,crs3,jn,ln,lm,gn,failure,fee,cut]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceCaseG64y60

section Batch68PriceProofG25663
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have narrow:2*joint+510≤x 15-2*x 19 ∨ 5120≤x 15-2*x 19:=by
      rcases band.p256 heq with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      exact .inr u
     rcases narrow with hit|hit
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,crs3,fee,pp,p1,q0,locpi0,hit]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,fee,pp,p1,q0,fine256,locpi0,hit]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have coin46:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at coin46
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,p1,q0,fee,hpp,locpi0,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,p1,q0,fee,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,fee,hpp,locpi0,i0,i1]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,band.cc,band.xx,gate.cross15,fee,i0,i1,locpi1,p1,q0,hpp]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,band.cc,band.xx,gate.cross15,band.mn,fee,hpp,fine256,i0,coin46,p1,q0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,crs3,fee,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have narrow:2*joint+510≤x 15-2*x 19 ∨ 5120≤x 15-2*x 19:=by
      rcases band.p256 heq with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      exact .inr u
     rcases narrow with hit|hit
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,crs3,fee,pp,p1,q0,cut,locpi0,hit]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,fee,pp,p1,q0,cut,fine256,locpi0,hit]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have coin46:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at coin46
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,p1,q0,fee,cut,hpp,locpi0,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.xx,p1,q0,fee,cut,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,locpi0,i0,i1]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,p1,q0,fee,cut,hpp,locpi1,i0,i1,i2]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cc,band.xx,gate.cross15,band.mn,fee,cut,hpp,fine256,i0,coin46,p1,q0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,fine2048,locpi0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp0:=prices ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_0_63⟩
       norm_num[Line53.total,Line53.offset] at exactp0
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc7:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       have mixploc8:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p14,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,exactp0,i0,i1,i3,i4,aff68_0,b.op1]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p14,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.xx,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,exactp0,i0,i1,i3,aff68_0,b.op1]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.p17,b.sn,b.hb,b.r0,b.r4,b.r6,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,mixploc8,i0,i1,aff68_0,b.op1]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.sn,b.ha,b.hb,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,mixploc8,i0,i2,mv.core.plain53.r0,aff68_0,b.op1]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.sn,b.ha,b.hb,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,mixploc7,i0,i2,mv.core.plain53.r0,aff68_0,b.op1]
       ·have aff68_0:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.sn,b.ha,b.hb,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gn,gm,failure,mfee,exactp2,i0,i2,mv.core.plain53.r0,aff68_0,b.op1]
       ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega




       have mixploc11:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at mixploc11
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1,i2,i3,i4]
       ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,band.xx,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1,i2,i3]
       ·left;linarith only[mfee,b.n1,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1]
       ·left;linarith only[mfee,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,jn,ln,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1]
       ·have aff68_0:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.p17,b.sn,b.hb,b.r0,b.r4,b.r6,band.cc,band.xx,fit65.den,u0,fee,p1,jn,lm,gn,gm,failure,mfee,hpp,fine256,i0,aff68_0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have locpi1:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
       norm_num[Line53.total,Line53.offset] at locpi1


       have mixploc6:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
       ·have aff68_0:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n3,b.p8,b.p9,b.sn,b.ha,b.r0,b.r3,b.r6,fit65.den,u0,fee,p1,jn,lm,gn,gm,failure,mfee,hpp,locpi1,i0,i1,i2,i3,i4,mv.core.plain53.n0,mv.core.plain53.p15,mv.core.plain53.p16,aff68_0]
       ·have aff68_0:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,band.cc,band.xx,fit65.den,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,mfee,hpp,fine256,i0,aff68_0]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc1:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n1,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,fine2048,mixploc1]
     ·rw[max_eq_right cut] at fee mfee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp0:=prices ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_0_63⟩
       norm_num[Line53.total,Line53.offset] at exactp0
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc7:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       have mixploc8:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p8,b.p9,b.p11,b.p15,b.un,b.sn,b.hb,b.hm,fit65.den,u0,fee,p1,jn,ln,lm,gn,failure,mfee,hpp,exactp0,mixploc8,i0,i1,i2,i3,i4,mv.core.plain53.n3,aff68_0]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p10,b.dn,b.sn,b.ha,b.r4,band.xx,fit65.den,u0,fee,pp,p1,jn,ln,lm,gn,failure,mfee,exactp0,mixploc8,i0,i1,i2,i3,mv.core.plain53.n3,mv.core.plain53.p9,mv.core.plain53.p15,aff68_0]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n3,b.p15,b.sn,b.ha,b.hm,b.ixn,b.r3,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,gm,failure,mfee,cut,mixploc8,i0,i1,aff68_0]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p15,b.un,b.ixn,b.r3,b.r4,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,failure,mfee,cut,mixploc8,i0,i2,mv.core.plain53.n3,mv.core.plain53.p9,aff68_0]
       ·have aff68_0:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p8,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,gm,failure,mfee,cut,mixploc7,i0,i2,mv.core.plain53.n3,mv.core.plain53.p9,aff68_0]
       ·have aff68_0:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p10,b.p15,b.un,b.sn,b.ha,b.r0,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,failure,mfee,exactp2,mixploc7,i0,i2,mv.core.plain53.n3,mv.core.plain53.p8,mv.core.plain53.p9,aff68_0]
       ·have aff68_0:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n3,b.p9,b.p15,b.dn,b.ixn,b.r3,b.r4,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,jo,ln,lm,gn,failure,mfee,fine256,exactp2,i0,aff68_0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega


       have mixploc11:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at mixploc11
       have mixploc12:=duo ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_12⟩
       norm_num[Line53.total,Line53.offset] at mixploc12
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·have aff68_0:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.n3,b.p14,b.p15,b.ixn,b.r3,b.r4,fit65.den,u0,fee,p1,jn,ln,lm,gn,gm,failure,mfee,hpp,mixploc11,mixploc12,i0,i1,i3,i4,mv.core.plain53.p9,aff68_0]
       ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.xx,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,mixploc12,i0,i1,i2,i3]
       ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,failure,fee,hpp,mixploc11,mixploc12,i0,i1]
       ·have aff68_0:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        have aff68_1:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
        norm_num[Line53.total,Line53.offset] at aff68_1
        right;left;linarith only[b.n3,b.p8,b.p11,b.p15,b.sn,b.ha,b.hb,b.ixn,band.cc,band.xx,u0,fee,p1,jn,ln,lm,gn,gm,failure,mfee,hpp,mixploc11,mixploc12,i0,i1,aff68_0,aff68_1,b.op1]
       ·have aff68_0:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,fit65.den,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,mfee,cut,hpp,fine256,i0,aff68_0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have locpi1:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
       norm_num[Line53.total,Line53.offset] at locpi1


       have mixploc6:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       have mixploc9:=duo ⟨1771487005,1855349239,-1743283100,380208232,1059895330,-1440087563,-280925635,0,32641154,2219054258,26199718,39216022,-568946921,564,56066134,0,8522229⟩ 44664720 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
       ·have aff68_0:=duo ⟨1641972478,1206391106,-1732595221,335564549,1037468567,-1373017116,-256374861,0,31747378,2404512491,27899254,41765130,-557198443,386,54988949,0,5257072⟩ 48322500 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p4889f8cd69⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        right;left;linarith only[b.p8,b.p15,b.sn,b.ha,b.hb,fit65.den,u0,fee,p1,jn,lm,gn,gm,failure,mfee,hpp,locpi1,mixploc9,i0,i1,i2,i3,i4,mv.core.plain53.n0,mv.core.plain53.n3,mv.core.plain53.p10,mv.core.plain53.p11,aff68_0]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc1:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc1]
   | aux =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have coin42:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at coin42
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)


       have mixploc6:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.ht,b.r0,b.r4,b.r6,gate.cross15,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i3,i4,coin42,p1,q0,hpp]
       ·left;linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.ht,b.r0,b.r4,b.r6,band.xx,gate.cross15,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i3,coin42,p1,q0,hpp]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.ht,b.ixn,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega




       have aff68_0:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p15,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r4,band.cap,band.cc,band.xx,fit65.den,band.mn,u0,fee,jn,ln,lm,gn,gm,failure,mfee,hpp,fine256,aff68_0,p1]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc7:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       left;linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.hb,b.r0,b.r4,b.r6,u0,fit65.gap,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,hpp,fine256,mixploc7]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n1,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,fine2048,mixploc3]
     ·rw[max_eq_right cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have coin42:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at coin42
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)


       have mixploc6:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.p8,b.p11,b.p14,b.p15,b.sn,b.ht,b.ha,b.hb,b.ixn,gate.cross15,u0,fee,jn,lm,gn,gm,failure,mfee,cut,i0,i1,i3,i4,coin42,p1,q0,hpp]
       ·left;linarith only[b.n0,b.p8,b.p11,b.p14,b.p15,b.sn,b.ht,b.ha,b.hb,b.ixn,band.xx,gate.cross15,u0,fee,jn,lm,gn,gm,failure,mfee,cut,i0,i1,i3,coin42,p1,q0,hpp]
       ·left;linarith only[mfee,b.n0,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega




       have aff68_0:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cap,band.cc,band.xx,fit65.den,band.mn,u0,fee,jn,ln,lm,gn,gm,failure,mfee,cut,hpp,fine256,aff68_0,p1]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc7:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       left;linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.sn,b.hm,b.r4,u0,fit65.gap,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,mixploc7]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc3]
   | skip =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have coin41:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       have coin108:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
       norm_num[Line53.total,Line53.offset] at coin41 coin108
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2


       have mixploc4:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       norm_num[Line53.total,Line53.offset] at mixploc4
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,gate.cross15,mv.core.plain53.r0,u0,fee,jn,ln,gn,gm,failure,i0,i1,i2,i3,i4,coin41,coin108,p1,hpp]
       ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,band.xx,gate.cross15,mv.core.plain53.r0,u0,fee,jn,ln,gn,gm,failure,i0,i1,i2,i3,coin41,coin108,p1,hpp]
       ·left;linarith only[mfee,b.n0,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have coin54:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at coin54
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega


       have mixploc9:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,gate.cross15,u0,fee,jn,ln,gn,gm,failure,i0,i1,i2,i3,i4,coin54,p1,q0,hpp]
       ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,band.xx,gate.cross15,u0,fee,jn,ln,gn,gm,failure,i0,i1,i2,i3,coin54,p1,q0,hpp]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,mixploc9,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,hpp,mixploc9,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,fine256,mixploc9,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc8:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       left;linarith only[mfee,b.n0,b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,fine256,mixploc8]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
       norm_num[Line53.total,Line53.offset] at mixploc2
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,hpp,fine2048,mixploc2]
     ·rw[max_eq_right cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have coin41:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       have coin108:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
       norm_num[Line53.total,Line53.offset] at coin41 coin108
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2


       have mixploc4:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       norm_num[Line53.total,Line53.offset] at mixploc4
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.n1,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.cross15,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i2,i3,i4,coin41,coin108,p1,hpp]
       ·left;linarith only[b.n0,b.n1,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.xx,gate.cross15,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i2,i3,coin41,coin108,p1,hpp]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·have aff68_0:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
        norm_num[Line53.total,Line53.offset] at aff68_0
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,fit65.den,band.mn,u0,fee,pp,p1,jn,lm,gn,gm,failure,cut,fine256,i0,aff68_0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have coin54:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at coin54
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega


       have mixploc9:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.ht,b.ixn,b.r4,gate.cross15,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i2,i3,i4,coin54,p1,q0,hpp]
       ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.ht,b.ixn,b.r4,band.xx,gate.cross15,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i2,i3,coin54,p1,q0,hpp]
       ·left;linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc9,i0,i1]
       ·left;linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc9,i0,i1,i2]
       ·left;linarith only[mfee,b.n0,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,mixploc9,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc8:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       left;linarith only[mfee,b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,mixploc8]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
       norm_num[Line53.total,Line53.offset] at mixploc2
       left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc2]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee,cut]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofG25663
