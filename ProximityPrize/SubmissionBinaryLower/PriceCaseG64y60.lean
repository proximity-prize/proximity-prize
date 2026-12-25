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
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    have locpi6:=prices ⟨1302730273,1275457545,-1224315182,267814527,732201473,-1000000000,-216963382,0,45661829,1424326000,18182318,1257621046,-380973942,100,34847257,5135726,25131526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_6⟩
    norm_num[Line53.total,Line53.offset] at locpi6
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.high,mn,band.cap,band.cc,band.xx,p3,fee,locpi6,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cc,band.xx,p2,p3,fee,locpi6,layer]
   ·rw[max_eq_right cut] at fee
    have locpi6:=prices ⟨1302730273,1275457545,-1224315182,267814527,732201473,-1000000000,-216963382,0,45661829,1424326000,18182318,1257621046,-380973942,100,34847257,5135726,25131526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_6⟩
    norm_num[Line53.total,Line53.offset] at locpi6
    have locpi7:=prices ⟨1302730273,1275457545,-1224315182,295765405,704250595,-1000000000,-221537162,0,40975421,1391801342,18182318,15000006000,-372715727,100,35355455,21715679,18461430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG64At64x65_7⟩
    norm_num[Line53.total,Line53.offset] at locpi7
    rcases band.layer64 rfl with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,mn,band.cap,band.cc,band.xx,p3,dt0,fee,locpi6,locpi7,layer]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.variation,mn,band.cap,band.cc,band.xx,p2,p3,fee,layer]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,mn,band.cc,band.xx,p2,p3,dt0,fee,locpi6,locpi7,layer]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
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
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixploc4,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp2,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,mn,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp2,mixploc2,layer]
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
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixploc4,mixploc5,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp2,layer]
      ·linarith only[mfee,b.n1,b.p15,b.op1,b.bn,b.tn,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp2,mixploc2,mixploc3,layer]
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
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp2,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp0,mixp2,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,cut,mixp2,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cc,band.xx,p3,jn,lm,gn,gm,failure,fee,mixp0,mixp1,mixp2,layer]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_0_63⟩
     norm_num[Line53.total,Line53.offset] at mixp0
     have mixp1:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
     norm_num[Line53.total,Line53.offset] at mixp1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp0,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,mn,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,mixp0,mixp1,layer]
     ·rw[max_eq_right cut] at fee
      rcases band.layer64 rfl with layer|layer|layer
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp0,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cap,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp1,layer]
      ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,mn,band.cc,band.xx,p3,jn,ln,gn,gm,failure,fee,cut,mixp0,mixp1,layer]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,crs3,jn,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,mn,band.cap,band.cc,band.xx,p2,p3,crs3,jn,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,b.r6,fit65.variation,mn,band.cap,band.cc,band.xx,p3,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,fit65.variation,mn,band.cap,band.cc,band.xx,p3,jt,jo,ln,lm,gn,failure,fee,cut]
