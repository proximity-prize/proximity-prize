import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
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
  refine ⟨?_,?_,?_⟩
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
      ·linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.sn,b.ha,b.r6,u0,fit65.den,mn,band.cap,band.cc,band.xx,p4,p6,jn,lm,gn,gm,failure,fee,mixploc1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.ha,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp0,layer]
      ·linarith only[mfee,b.n0,b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p4,p7,jn,lm,gn,gm,failure,fee,mixp0,mixploc2,layer]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc0:=duo ⟨17547086,17848850,-16765892,4423612,9428956,-11835856,-3257110,0,945316,25687974,252019,1449180,-5217718,0,619825,0,238578⟩ 98545 ⟨by decide,by decide,by decide,cLocalG32At32x65_0⟩
      norm_num[Line53.total,Line53.offset] at mixploc0
      have mixploc2:=duo ⟨1777330381,1777330381,-1669426983,468958113,910373409,-1379324503,-346223573,0,70055065,1539643146,25094585,136446642,-470869166,10000,41794282,0,13223695⟩ 30781130 ⟨by decide,by decide,by decide,cLocalG32At32x65_2⟩
      norm_num[Line53.total,Line53.offset] at mixploc2
      rcases band.layer32 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p4,p6,jn,lm,gm,failure,fee,mixploc0,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp0,layer]
      ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.bn,b.sn,b.hm,b.ixn,u0,mn,band.cc,band.xx,p4,p7,jn,lm,gn,gm,failure,fee,cut,mixp0,mixploc2,layer]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp1:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.p17,b.op1,b.sn,b.hb,b.hm,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,ln,lm,gn,gm,failure,fee,mixp1,mixp2,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cc,band.xx,p4,jn,lm,gn,gm,failure,fee,cut,mixp1,mixp2,layer]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.sn,b.ha,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,p6,crs3,jn,ln,gn,gm,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.un,b.sn,b.ha,b.r0,b.r6,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,ln,gm,failure,fee,mixp0,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p11,b.p15,b.p16,b.op1,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,fit65.variation,mn,band.cc,band.xx,p4,jn,ln,gn,gm,failure,fee,mixp0,mixp1,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer32 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,p6,crs3,jn,ln,gn,gm,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ha,b.hm,b.ixn,u0,fit65.variation,mn,band.cap,band.cc,band.xx,p4,jn,ln,gn,gm,failure,fee,cut,mixp0,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.hm,b.ixn,u0,fit65.variation,mn,band.cc,band.xx,p4,jn,ln,gn,gm,failure,fee,cut,mixp0,mixp1,layer]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p4,p7,crs3,jn,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p4,p6,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,mn,band.cap,band.cc,band.xx,p4,p6,jt,jo,ln,lm,gn,failure,fee,cut]
