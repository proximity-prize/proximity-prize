import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.FreshF12864

set_option Elab.async false
section Batch68PriceCaseG32y60
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have coin226:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
  have coin255:=prices ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y61⟩
  have coin257:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
  have coin290:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
  have coin291:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
  norm_num[Line53.total,Line53.offset] at coin226 coin255 coin257 coin290 coin291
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
    linarith only[b.n0,b.n1,b.n3,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r6,mn,band.cap,band.cc,band.xx,p4,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.ht,b.r4,mn,band.cap,band.cc,band.xx,p4,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p4,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p4,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,fit65.den,mn,band.cap,band.cc,band.xx,p4,p6,fee,layer]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,b.r6,fit65.range,fit65.variation,mn,band.cap,band.cc,band.xx,p4,p5,fee,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p4,p5,p7,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,ri,mn,band.cap,band.cc,band.xx,p4,p6,fee,layer]
    ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.range,fit65.variation,mn,band.cap,band.cc,band.xx,p4,p5,fee,cut,layer]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,mn,band.cc,band.xx,p4,p5,p7,fee,cut,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee


     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee




      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.r0,b.r6,band.cap,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,mfee,layer,aff68_0,coin290,p4]
      ·left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,b.r6,band.cap,band.cc,band.xx,fit65.den,u0,fee,mn,jn,jo,lm,gn,gm,failure,layer,coin255,p4]
      ·have aff68_0:=duo ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301 ⟨by decide,by decide,by decide,cashG32x68pc70e8dc82a⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n1,b.p9,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.hm,b.r0,band.cc,band.xx,gate.short41b,gate.cross15,mv.core.plain53.r0,u0,fee,mn,jn,lm,gn,gm,failure,mfee,layer,aff68_0,coin226,coin291]
     ·rw[max_eq_right cut] at fee mfee




      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.cap,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,mfee,cut,layer,aff68_0,coin290,p4]
      ·left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r0,band.cap,band.cc,band.xx,fit65.den,u0,fee,mn,jn,lm,gm,failure,cut,layer,coin255,p4]
      ·have aff68_0:=duo ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301 ⟨by decide,by decide,by decide,cashG32x68pc70e8dc82a⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n3,b.p9,b.p10,b.p15,b.cor,b.ixn,b.r4,band.cc,band.xx,gate.short41b,gate.cross15,u0,ri,fee,mn,jn,lm,gn,gm,failure,mfee,layer,aff68_0,coin226,coin257]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp1:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp1,layer]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.hb,b.hm,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·left;linarith only[mfee,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,ln,lm,gn,gm,failure,fee,mixp1,mixp2,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·left;linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp1,layer]
      ·left;linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·left;linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp1,mixp2,layer]
   | skip =>
     have coin112:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
     norm_num[Line53.total,Line53.offset] at coin112
     simp only[MixFee62] at mfee




     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.r0,b.r6,band.cap,band.cc,band.xx,fit65.den,u0,fee,mn,p4,jn,lm,gn,gm,failure,layer,aff68_0]
      ·left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.hb,b.r0,b.r6,band.cap,band.cc,band.xx,fit65.den,u0,fee,mn,jn,ln,lm,gm,failure,layer,coin255,p4]
      ·have aff68_0:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,fit65.variation,gate.cross15,u0,fee,mn,jn,lm,gn,gm,failure,layer,aff68_0,coin255,p4]
     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·have aff68_0:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cap,band.cc,band.xx,u0,ri,fee,mn,jn,ln,gm,failure,layer,coin112,aff68_0,coin290,p4]
      ·left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r0,band.cap,band.cc,band.xx,fit65.den,u0,fee,mn,jn,lm,gm,failure,cut,layer,coin255,p4]
      ·have aff68_0:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       left;linarith only[b.n0,b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,band.cc,band.xx,fit65.variation,gate.cross15,u0,fee,mn,jn,lm,gn,gm,failure,cut,layer,aff68_0,coin255,p4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee,cut]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceCaseG32y60

section Batch68PriceProofG12863
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have coin207:=prices ⟨17990050,17701117,-16626131,4262410,9475149,-13736960,-2879602,0,385246,50,249928,2052059,-5107979,0,486639,333924,239967⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_2_63⟩
  have coin209:=prices ⟨18001552,17697281,-16622502,4173165,9561409,-13733973,-2982692,0,444628,16622652,249874,2053796,-5104558,0,488341,304742,248558⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_4_63⟩
  have coin250:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  have coin287:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by omega)⟩
  have coin342:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin207 coin209 coin250 coin287 coin342
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1








  have new2:=prices ⟨17990050,17701117,-16626131,4262410,9475149,-13736960,-2879602,0,385246,50,249928,2052059,-5107979,0,486639,333924,239967⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_2_63⟩
  norm_num[Line53.total,Line53.offset] at new2


  have new4:=prices ⟨18001552,17697281,-16622502,4173165,9561409,-13733973,-2982692,0,444628,16622652,249874,2053796,-5104558,0,488341,304742,248558⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_4_63⟩
  norm_num[Line53.total,Line53.offset] at new4
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,fit65.high,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p10,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,fit65.high,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short63,fee,i0,i1,i2,i3,i4,coin287,coin209]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,gate.short41b,fee,i0,i1,i2,i3,coin287,coin209]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,gate.short63,fee,mn,i0,i1,coin287,coin209]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,gate.short41b,fee,mn,i1,i2,coin287,coin209]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,gate.short41b,fee,i1,i2,coin287,coin209]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,gate.short41b,fee,mn,fine,i0,coin287,coin207]
   ·rw[max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,gate.short63,fee,cut,i0,i1,i2,i3,i4,coin287,coin209]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,band.xx,gate.short41b,fee,cut,i0,i1,i2,i3,coin287,coin209]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.cc,band.xx,gate.short63,fee,mn,cut,i0,i1,coin287,new4]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,gate.short41b,fee,mn,cut,i1,i2,coin287,new4]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,gate.short41b,fee,cut,i0,i2,coin287,new4]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,gate.short41b,fee,mn,fine,cut,i0,coin287,new2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·cases sel with
   | psi =>
     have coin23:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
     have coin103:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
     have coin105:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
     norm_num[Line53.total,Line53.offset] at coin23 coin103 coin105
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc6:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
      norm_num[Line53.total,Line53.offset] at mixploc6


      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.tn,b.sn,b.ha,b.r4,mv.core.plain53.r0,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,mixploc6,coin342,coin103]
      ·left;linarith only[b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.tn,b.sn,b.ha,b.r4,mv.core.plain53.r0,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,mixploc6,coin342,coin103]
      ·left;linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.tn,b.sn,b.ha,b.r0,b.r4,b.r6,band.cc,u0,fee,mn,jn,lm,gn,gm,failure,mfee,i0,i1,mixploc6,coin342,coin103]
      ·left;linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,u0,fee,mn,jn,lm,gn,gm,failure,mfee,i1,i2,mixploc6,coin342,coin103]
      ·left;linarith only[b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.tn,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,u0,fee,jn,lm,gn,gm,failure,mfee,i2,mixploc6,coin342,coin105,coin103]
      ·have aff68_0:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p8,b.p15,b.p16,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,fine,jn,ln,lm,gn,gm,failure,mfee,i0,aff68_0,p1]
     ·rw[max_eq_right cut] at fee mfee








      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,i4,coin23,p1,aff68_0]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,band.xx,u0,fee,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,coin23,p1,aff68_0]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,band.cc,band.xx,u0,fee,mn,jn,ln,lm,gn,gm,failure,mfee,i0,i1,coin23,p1,aff68_0]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p15,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,mn,jn,ln,lm,gn,gm,failure,mfee,i1,i2,coin23,p1,aff68_0]
      ·have aff68_0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,jn,ln,lm,gn,gm,failure,mfee,i1,i2,coin23,p1,aff68_0]
      ·have aff68_0:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,cashG128x68p30fd66c929⟩
       norm_num[Line53.total,Line53.offset] at aff68_0
       have aff68_1:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       norm_num[Line53.total,Line53.offset] at aff68_1
       right;left;linarith only[b.n1,b.n3,b.p8,b.p9,b.p15,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,u0,fee,mn,fine,jn,ln,lm,gn,gm,failure,mfee,i0,aff68_1,p1,aff68_0]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.sn,b.ht,b.ha,fit65.high,gate.cross15,u0,fee,jn,lm,gm,failure,mfee,i0,i1,i3,i4,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.sn,b.ht,b.ha,b.ixn,band.xx,fit65.high,gate.cross15,u0,fee,jn,lm,gm,failure,mfee,i0,i1,i3,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.sn,b.ht,b.ha,band.cc,band.xx,fit65.high,gate.cross15,u0,fee,mn,jn,lm,gn,gm,failure,mfee,i0,i1,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p17,b.sn,b.ht,b.ha,b.hb,b.r0,band.cc,band.xx,fit65.high,gate.cross15,u0,fee,mn,jn,lm,gn,gm,failure,mfee,i1,i2,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p17,b.sn,b.ha,b.hb,b.r0,band.cc,band.xx,fit65.high,gate.short63,u0,fee,jn,lm,gn,gm,failure,mfee,i1,i2,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p17,b.sn,b.ha,b.r0,band.cc,band.xx,fit65.high,gate.short63,u0,fee,mn,fine,jn,lm,gn,gm,failure,mfee,i0,mixp0]
     ·rw[max_eq_right cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,fit65.high,gate.cross15,u0,ri,fee,jn,lm,gm,failure,mfee,i0,i1,i3,i4,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.xx,fit65.high,gate.cross15,u0,ri,fee,jn,lm,gm,failure,mfee,i0,i1,i3,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,fit65.high,gate.cross15,u0,ri,fee,mn,jn,lm,gn,gm,failure,mfee,i0,i1,mixp1]
      ·left;linarith only[b.n1,b.p8,b.p15,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.high,gate.cross15,u0,ri,fee,mn,jn,ln,lm,gn,gm,failure,mfee,i1,i2,mixp1]
      ·left;linarith only[b.n1,b.p8,b.p14,b.p15,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.high,gate.cross15,u0,ri,fee,jn,ln,lm,gn,gm,failure,mfee,i1,i2,mixp1]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.high,gate.short63,u0,ri,fee,mn,fine,jn,lm,gn,gm,failure,mfee,i0,mixp0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[b.n3,b.p9,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.hb,b.r0,b.r6,fit65.low,u0,fee,jn,ln,lm,gm,failure,i0,i1,i2,i3,i4,mixploc2,coin250]
      ·left;linarith only[b.n3,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hm,b.ixn,b.r6,band.xx,fit65.low,u0,fee,jn,ln,lm,gm,failure,i0,i1,i2,i3,mixploc2,coin250]
      ·left;linarith only[b.n3,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,band.cc,band.xx,fit65.low,mv.core.plain53.r0,u0,fee,mn,jn,ln,lm,gm,failure,i0,i1,mixploc2,coin250]
      ·left;linarith only[b.n0,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.hb,b.r6,band.cc,band.xx,fit65.low,u0,fee,mn,jn,ln,gm,failure,i1,i2,mixploc2,coin250]
      ·left;linarith only[b.n0,b.n3,b.p9,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.hb,b.r6,band.cc,band.xx,fit65.low,fit65.range,u0,fee,jn,ln,gm,failure,i2,mixploc2,mixp0]
      ·left;linarith only[b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.p17,b.dn,b.sn,b.ht,b.ha,b.hb,b.r6,band.cc,band.xx,fit65.high,gate.cross15,u0,fee,mn,fine,jn,ln,gm,failure,i0,mixp0]
     ·rw[max_eq_right cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·left;linarith only[b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,fit65.low,u0,fee,jn,ln,gm,failure,cut,i0,i1,i2,i3,i4,mixploc2,coin250]
      ·left;linarith only[b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.xx,fit65.low,u0,fee,jn,ln,gm,failure,cut,i0,i1,i2,i3,mixploc2,coin250]
      ·left;linarith only[b.n0,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,band.cc,band.xx,fit65.low,u0,fee,mn,jn,ln,gn,gm,failure,cut,i0,i1,mixploc2,coin250]
      ·left;linarith only[b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.low,u0,fee,mn,jn,ln,lm,gn,gm,failure,cut,i1,i2,mixploc2,coin250]
      ·left;linarith only[b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.low,u0,fee,mn,jn,ln,lm,gn,gm,failure,cut,i0,i2,mixploc2,coin250]
      ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.high,gate.cross15,u0,fee,mn,fine,jn,ln,gm,failure,cut,i0,mixp0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,fit65.low,fit65.area,fit65.range,fee,mn,jn,ln,lm,coin287,coin207,coin209]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r4,band.cap,band.cc,band.xx,fit65.low,fit65.area,fit65.range,fee,mn,jn,ln,lm,cut,coin287,coin207,coin209]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofG12863

section Batch68PriceProofF12863
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short67:1000*x 1+1274*(2*x 4+x 5)≤312583000+1186*x 6) (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279222000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin145:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 (by omega)⟩
  have coin309:=prices ⟨32703153,1351701,-29139949,6711650,7858924,-4773312,-2588584,0,2485638,50,0,5000000000,-5634475,20,372970,0,138088⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stF128range0x64 (by omega)⟩
  norm_num[Line53.total,Line53.offset] at coin145 coin309
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee


  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1


  have fresh1:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p17,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,pp,mn,band.cap,band.cc,p1,short67,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p14,b.p15,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,pp,mn,band.cap,band.cc,p1,short67,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,gate.short41b,band.mn,fee,pp,p1,coin145,fresh2]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,gate.short41b,band.mn,fee,pp,cut,p1,fresh1,fresh2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have coin97:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
     norm_num[Line53.total,Line53.offset] at coin97
     have fine:=band.fine (by omega)


     have locpi1:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·left;linarith only[b.n0,b.p8,b.p9,b.p14,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.r0,u0,fit65.range,pp,p1,jn,ln,gm,failure,fee,locpi1,i0,i1,i3,i4]
     ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r4,band.xx,mv.core.plain53.r0,u0,fee,jn,ln,gn,gm,failure,i0,i1,i3,coin97,locpi1,p1,hpp]
     ·left;linarith only[b.p8,b.p9,b.p15,b.p16,b.op1,b.un,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,lm,gm,failure,fee,locpi1,i0,i1]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p8,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,lm,gm,failure,locpi1,i1,i2,aff68_0]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p8,b.p10,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gm,failure,locpi1,i0,i2,aff68_0]
     ·have aff68_0:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,band.xx,u0,fee,pp,p1,jn,ln,lm,gn,failure,fine,i0,aff68_0,aff68_1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have coin98:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
     norm_num[Line53.total,Line53.offset] at coin98
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,mv.core.plain53.r0,u0,fee,jn,ln,gm,failure,i0,i1,i3,i4,coin98,p1,locpi0,hpp]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,band.xx,mv.core.plain53.r0,u0,fee,jn,ln,gm,failure,i0,i1,i3,coin98,p1,locpi0,hpp]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,hpp,i0,i1,aff68_0]
     ·left;linarith only[b.n1,b.p10,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,band.mn,u0,fee,jn,ln,lm,gn,gm,failure,hpp,i0,i2,coin98,p1,locpi1]
     ·left;linarith only[b.n1,b.p10,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,band.mn,u0,fee,jn,ln,lm,gn,gm,failure,hpp,i0,i2,coin98,p1,locpi1]
     ·left;linarith only[b.n1,b.p10,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,band.mn,u0,fee,jn,ln,lm,gn,gm,failure,hpp,i0,i2,coin98,p1,locpi1]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,band.cc,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi1,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fee,p1,jn,lm,gn,failure,hpp,i0,i1,i3,i4,gate.cross15,aff68_0]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,band.xx,p1,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i1,i2,i3]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p17,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,hpp,fine256,i0,gate.cross15,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have aff68_0:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cap,band.cc,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,aff68_0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)


     left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p17,b.sn,b.ha,b.r0,band.cc,band.xx,fit65.range,band.mn,u0,fee,jn,ln,gn,gm,failure,hpp,fine2048,p1,coin145]
   ·rw[max_eq_right cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi1:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·left;linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,u0,fit65.range,pp,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1,i3,i4]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,u0,fit65.range,pp,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1,i3]
     ·left;linarith only[b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,lm,gm,failure,cut,locpi1,i1,i2,aff68_0]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n3,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,u0,fee,pp,p1,jn,lm,gm,failure,cut,locpi1,i0,i2,aff68_0]
     ·have aff68_0:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,failure,cut,fine,i0,aff68_0,aff68_1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have coin98:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
     norm_num[Line53.total,Line53.offset] at coin98
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1


     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.sn,b.hb,b.ixn,b.r0,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i3,i4,coin98,p1,locpi0,hpp]
     ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.sn,b.hb,b.ixn,b.r0,band.xx,u0,fee,jn,ln,gn,gm,failure,cut,i0,i1,i3,coin98,p1,locpi0,hpp]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,i0,i1,aff68_0]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi1,i0,i2,aff68_0]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi1,i0,i2,aff68_0]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,ri,fee,p1,jn,lm,gm,failure,hpp,locpi1,i0,i2,aff68_0]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      left;linarith only[b.n0,b.n1,b.n3,b.p15,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,ri,fee,p1,jn,lm,gm,failure,hpp,fine256,locpi1,i0,aff68_0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p14,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,i0,i1,i3,i4,gate.cross15,aff68_0]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,fit65.range,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,hpp,locpi0,i0,i1,i2,i3]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n1,b.p8,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,band.mn,u0,fee,p1,jn,ln,lm,gn,failure,cut,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n1,b.p8,b.p14,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,ln,lm,gn,failure,cut,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,fine256,i0,gate.cross15,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have aff68_0:=prices ⟨336678728,3000,-539874901,96724126,340065584,-141366857,-29303976,0,60122042,5000,10865626,16229704,-230282616,100,21381814,11623815,3662997⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p09980c0cdd⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     have aff68_1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at aff68_1
     right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,locpi0,aff68_0,aff68_1]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)


     left;linarith only[b.n0,b.n3,b.p8,b.p14,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fit65.range,band.mn,u0,fee,jn,ln,gn,gm,failure,cut,hpp,fine2048,p1,fresh1]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,fit65.low,fit65.range,band.mn,fee,pp,jt,ln,lm,gn,failure,p1,coin145,fresh2,coin309]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,band.cap,band.cc,band.xx,fit65.low,fit65.range,band.mn,fee,pp,jt,ln,lm,gn,failure,cut,p1,coin145,fresh2,coin309]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end Batch68PriceProofF12863
