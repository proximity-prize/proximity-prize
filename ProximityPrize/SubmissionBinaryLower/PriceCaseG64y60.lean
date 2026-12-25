import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278300000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,sw,band,fee,prices,mfee,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p0:=prices ⟨2133898588,1896033670,-1780097976,430051462,1040536425,-467910251,-341509687,0,65698524,1166934870,26737958,349516270,-531931207,2120,49939122,25246297,28493106⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1964314735,1952593300,-1833603898,479111778,1035505669,-1514613207,-368557484,0,59736077,1323532917,27538495,183776488,-519254166,2120,42289243,24505361,30731471⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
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
  ·linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.ixn,b.r6,fit65.low,ri]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p0,p3,fee,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.range,mn,band.cc,band.xx,p0,p1,p3,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,band.xx,p0,p3,fee,cut,layer]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,fit65.range,mn,band.cc,band.xx,p0,p1,p3,fee,cut,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     have mixp2:=duo ⟨18158463,17644949,-16572994,4170276,9523559,-13693234,-3174463,0,297784,50,249133,2077499,-4724355,20,377374,0,171865⟩ 278021 ⟨by decide,by decide,by decide,mixG64_psi_2_63⟩
     norm_num[Line53.total,Line53.offset] at mixp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc0:=duo ⟨17262774,17943671,-16855596,4005504,9920880,6729994,-3190586,0,668629,50,253361,1477427,-5111687,0,459481,0,168007⟩ 293625 ⟨by decide,by decide,by decide,cLocalG64At64x65_0⟩
      norm_num[Line53.total,Line53.offset] at mixploc0
      have mixploc1:=duo ⟨1725581112,1794589299,-1685754554,404936034,987831305,-1392760320,-316883044,0,62423058,1810318387,25338872,146107243,-510848014,10000,45014103,0,16058330⟩ 31045773 ⟨by decide,by decide,by decide,cLocalG64At64x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixploc0,layer]
      ·linarith only[mfee,b.hz,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp2,layer]
      ·rcases band.sharp64 rfl with big|big|big
       ·linarith only[mfee,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ha,b.ixn,b.r6,u0,mn,band.cc,band.xx,p3,jn,jt,lm,gn,failure,fee,mixploc1,layer,big]
       ·linarith only[mfee,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp2,layer,big]
       ·linarith only[mfee,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ha,b.ixn,b.r6,u0,mn,band.cc,band.xx,p3,jn,jt,lm,gn,failure,fee,mixp2,mixploc1,big]
     ·rw[max_eq_right cut] at fee mfee
      have mixploc0:=duo ⟨17262774,17943671,-16855596,4005504,9920880,6729994,-3190586,0,668629,50,253361,1477427,-5111687,0,459481,0,168007⟩ 293625 ⟨by decide,by decide,by decide,cLocalG64At64x65_0⟩
      norm_num[Line53.total,Line53.offset] at mixploc0
      have mixploc1:=duo ⟨1725581112,1794589299,-1685754554,404936034,987831305,-1392760320,-316883044,0,62423058,1810318387,25338872,146107243,-510848014,10000,45014103,0,16058330⟩ 31045773 ⟨by decide,by decide,by decide,cLocalG64At64x65_1⟩
      norm_num[Line53.total,Line53.offset] at mixploc1
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixploc0,layer]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp2,layer]
      ·rcases band.sharp64 rfl with big|big|big
       ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.un,b.sn,b.ha,b.hm,u0,mn,band.cc,band.xx,p3,jn,jt,lm,gn,failure,fee,cut,mixploc1,layer,big]
       ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.hm,b.ixn,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp2,layer,big]
       ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.tn,b.sn,b.ha,b.hm,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp2,mixploc1,big]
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
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp2,layer]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp0,mixp2,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp2,layer]
      ·linarith only[mfee,b.n1,b.p9,b.p10,b.p15,b.op1,b.tn,b.un,b.ht,b.ixn,b.r4,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp0,mixp1,mixp2,layer]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp0,layer]
      ·linarith only[mfee,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,mixp0,mixp1,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.ht,b.r4,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp0,layer]
      ·linarith only[mfee,b.n1,b.p8,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n1,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,mn,band.cc,band.xx,p3,jn,lm,gn,failure,fee,cut,mixp0,mixp1,layer]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,jn,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,b.r6,mn,band.cap,band.cc,band.xx,p2,p3,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,mn,band.cap,band.cc,band.xx,p2,p3,jt,jo,ln,lm,gn,failure,fee,cut]
