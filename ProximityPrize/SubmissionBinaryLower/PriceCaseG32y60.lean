import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276920000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p3:=prices ⟨747513707,747513706,-814291861,211247985,448826942,-642398383,-165139559,0,41620833,1051545455,12001360,1500000000960,-232678371,2120,24582625,3485640,13765898⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p3⟩
  norm_num[Line53.total,Line53.offset] at p3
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
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r6,mn,band.cap,band.cc,band.xx,p4,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,mn,band.cap,band.cc,band.xx,p4,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p4,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p4,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p4,p6,crs3,fee,i2]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p4,p6,p7,crs3,fee,i0,i2]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p4,p6,p7,fee,i0,i2]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p4,p7,fee,i0,i2]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p4,p7,fee,i0,i2]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p4,p5,fee,i0]
   ·rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,ri,mn,band.cap,band.cc,band.xx,p4,p6,fee,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,ri,mn,band.cc,band.xx,p3,p4,p7,crs3,dt0,fee,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,mn,band.cc,band.xx,p3,p4,p7,dt0,fee,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cc,band.xx,p4,p7,fee,cut,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cc,band.xx,p4,p7,fee,cut,i0,i2]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p4,p5,fee,cut,i0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17857958,17745171,-16667808,4762390,9009465,-13771255,-3403341,0,797032,19377129,250551,1440742,-4843148,20,465586,0,137265⟩ 290911 ⟨by decide,by decide,by decide,mixG32_psi_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17547086,17848850,-16765892,4423612,9428956,-9199832,-3257110,0,945316,23051950,252019,1449180,-5217718,20,619825,0,238578⟩ 98545 ⟨by decide,by decide,by decide,mixG32_psi_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.dn,b.sn,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,p6,crs3,jn,lm,gn,failure,fee,mixp1,mixp2,i2]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,p6,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·rcases band.rev32 rfl i0 with rev|rev
       ·linarith only[mfee,b.n1,b.p8,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,rev]
       ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,rev]
     ·rw[max_eq_right cut] at fee mfee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,p6,jn,lm,gn,failure,fee,mixp1,mixp2,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.un,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,p6,jn,ln,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·rcases band.rev32 rfl i0 with rev|rev
       ·linarith only[mfee,b.n1,b.p10,b.p15,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp0,rev]
       ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,rev]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17457017,17878889,-16794310,5945271,7930681,-13875353,-933556,0,2787955,50,252444,1782311,-7018438,1552860,406379,112890,130245⟩ 258807 ⟨by decide,by decide,by decide,mixG32_aux_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     have mixp2:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.ht,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i1,i2,i3]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,mixp1,i2]
      ·linarith only[mfee,b.n1,b.p8,b.p11,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i1,i2,i3]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,mixp1,mixp2,i2]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,mixp2,i0]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i2]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i2,i3]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r6,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,mixp0,i0]
     ·rw[max_eq_right cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i2,i3]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp1,i0,i2]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p4,jn,lm,gn,failure,fee,cut,mixp0,i0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p4,p7,low,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,band.cc,band.xx,p4,p7,low,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r6,mn,band.cap,band.cc,band.xx,p4,p6,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,band.cc,band.xx,p4,p6,jt,jo,ln,lm,gn,failure,fee,cut]
