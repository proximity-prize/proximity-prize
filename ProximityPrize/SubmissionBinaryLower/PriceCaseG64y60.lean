import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,sw,band,fee,prices,alt,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2133898588,1896033670,-1780097976,430051462,1040536425,-467910251,-341509687,0,65698524,1166934870,26737958,349516270,-531931207,2120,49939122,25246297,28493106⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1964314735,1952593300,-1833603898,479111778,1035505669,-1514613207,-368557484,0,59736077,1323532917,27538495,183776488,-519254166,2120,42289243,24505361,30731471⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
  norm_num[Line53.total,Line53.offset] at p3
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.r4,p3,b.r7,b.p9,b.sn,b.n3,b.n1,b.p15,b.p16,b.p10,b.op1,band.cc,band.cap,b.r0,b.un,b.ht,fee,mn,b.dn,b.n0,band.xx,b.s,b.p13,b.ha]
    rw[max_eq_right cut] at fee
    linarith only[b.un,b.p15,b.op1,b.n3,band.xx,b.p13,b.n1,b.ht,mn,b.p16,b.dn,b.p11,b.tn,b.s,band.cap,band.cc,b.p10,p3,b.r4,b.p9,fee,b.r7,b.n0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p9,p3,b.dn,mn,b.n3,b.tn,b.p10,b.s,band.cap,b.r6,band.xx,b.p11,b.p8,b.p16,band.cc,b.ixn,b.op2,b.p15,b.un,b.hz,fee]
    rw[max_eq_right cut] at fee
    linarith only[mn,b.n3,b.tn,b.p16,fee,b.p10,b.p8,band.cc,b.ixn,b.op1,b.un,b.p11,b.n1,b.cor,b.r6,band.cap,band.xx,b.dn,p3,b.p15,b.hz,b.p9]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.xx,b.op3,b.n1,mn,b.tn,b.r6,b.p16,b.p9,b.r4,b.p15,fee,b.ixn,b.n0,b.p11,band.cap,p2,p1,b.un,b.bn,b.p10,p3,db0,band.cc]
    rw[max_eq_right cut] at fee
    linarith only[p3,b.op3,band.cc,b.p9,b.p11,mn,p2,b.n0,p1,b.p10,band.xx,b.dn,b.p16,b.bn,b.ixn,b.p8,b.p15,b.n1,b.tn,b.un,fee,band.cap,b.r6]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · cases sel with
    | psi =>
     simp only[MixFee62] at alt
     have q0:=duo ⟨60139801,60139801,-50326798,13279680,33695492,-46975171,-11091432,0,2086890,41323820,1000000,6594220,-16643778,0,1290651,0,648282⟩ 941106 ⟨by decide,by decide,by decide,rG64Mixpsi0⟩
     norm_num[Line53.total,Line53.offset] at q0
     have q1:=duo ⟨70134710,64528098,-62702984,15972540,37076017,-53048556,-12555558,0,1413026,0,1000001,7600906,-17974790,0,1464390,0,713178⟩ 1031535 ⟨by decide,by decide,by decide,rG64Mixpsi1⟩
     norm_num[Line53.total,Line53.offset] at q1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     · rw[max_eq_left cut] at fee alt
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[band.cap,u0,b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.s,b.op1,b.dn,b.tn,b.ixn,b.r6,p0,i0,i1,i2,i3,fee,jn,ln,gn,failure]
       · linarith only[band.xx,b.p16,b.r6,b.p15,i0,p0,b.hz,b.ixn,jn,b.n3,b.p9,b.tn,b.p8,b.dn,b.op1,i2,i1,failure,gn,b.p11,ln,b.s,b.p10,band.cap,u0,fee]
       · linarith only[b.p16,b.p15,i1,band.xx,fee,b.p11,ln,b.p8,b.p9,b.s,b.n3,b.dn,b.tn,b.p10,jn,b.ixn,i2,gn,failure,p0,band.cc,u0,band.cap,b.hz,b.r6,b.op1]
       · linarith only[b.p16,b.dn,i2,band.cc,b.tn,b.p9,b.p10,b.n1,b.p11,b.r6,jn,b.n3,gn,b.sn,b.p8,p3,band.xx,fee,mn,b.p15,crs3,b.ha,u0,lm,b.n0,failure,alt,q0]
       · linarith only[b.op1,b.p9,b.dn,b.n1,b.p16,i0,q0,band.xx,b.r6,p3,b.p11,b.ha,b.n0,fee,b.p15,band.cc,b.p10,b.p8,b.sn,failure,i2,lm,b.n3,gn,jn,u0,alt,mn]
       · linarith only[band.cc,b.p10,band.xx,b.p15,b.dn,band.cap,b.op1,b.tn,jn,fee,b.p16,lm,b.sn,gn,failure,i0,alt,b.r6,mn,u0,b.n1,p3,q1,b.ha,b.n3,b.p11,b.p8,b.p9]
     · rw[max_eq_right cut] at fee alt
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[jn,b.n1,i0,i3,u0,failure,band.cap,p0,b.cor,b.s,b.dn,b.p8,b.tn,fee,b.p11,gn,b.p15,b.p17,b.short39,i1,b.p10,b.p9,i2,ln]
       · linarith only[ln,p0,b.p10,b.p8,b.hz,failure,jn,band.xx,i0,b.dn,b.tn,band.cap,b.un,i1,i2,b.p15,b.p11,b.n3,b.op1,cut,gn,b.n1,b.p9,p3,fee]
       · linarith only[b.p15,jn,b.p10,band.cap,b.ha,b.n3,p0,b.p9,b.p8,failure,u0,ln,b.s,b.tn,b.bn,gn,b.p11,fee,b.sn,b.dn,b.p17,band.cc,band.xx,i1,i2]
       · linarith only[p3,b.dn,b.r4,b.sn,b.p15,i1,b.n0,alt,q0,ri,b.n3,u0,b.n1,band.xx,band.cc,failure,b.ixn,b.hb,crs3,i2,fee,mn,lm,gn,b.ha,jn]
       · linarith only[b.hb,b.n0,p3,b.p15,b.ha,i0,alt,u0,lm,ri,q0,failure,band.cc,b.op3,jn,b.n3,mn,b.r4,i2,band.xx,b.ixn,b.dn,b.n1,b.sn,fee,gn]
       · linarith only[b.dn,b.ha,alt,b.n3,band.cap,b.hb,b.tn,mn,b.op1,b.n1,b.p10,b.p8,band.xx,band.cc,q1,b.p11,p3,u0,jn,i0,failure,b.sn,lm,ri,fee,b.p15,gn]
    | aux =>
     simp only[MixFee62] at alt
     have q0:=duo ⟨50804993,50804993,-37890232,13738394,27127242,-40865635,-7032966,0,3572514,36688320,1000000,6480916,-17249327,1452092,1170156,1025575,651306⟩ 242015 ⟨by decide,by decide,by decide,rG64Mixaux0⟩
     norm_num[Line53.total,Line53.offset] at q0
     have q1:=duo ⟨59812996,59812996,-46211549,15716092,29238724,-44954814,-7875889,0,3478744,0,1000001,6325197,-18181913,1520376,1266993,1108760,703055⟩ 253396 ⟨by decide,by decide,by decide,rG64Mixaux1⟩
     norm_num[Line53.total,Line53.offset] at q1
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     · rw[max_eq_left cut] at fee
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[b.n3,b.hz,i0,p0,b.r6,b.p9,b.p15,ln,i2,b.p11,i3,b.op1,b.dn,i1,b.s,band.cap,b.ixn,b.p16,b.p8,b.tn,gn,jn,b.p10,u0,failure,fee]
       · linarith only[u0,i1,band.xx,fee,b.op1,b.ixn,b.hz,b.tn,b.r6,b.p8,b.s,b.p10,band.cap,i0,b.p15,i2,jn,gn,b.dn,b.n3,b.p16,b.p9,ln,b.p11,p0,failure]
       · linarith only[failure,i2,b.p9,b.p10,jn,band.xx,b.p8,b.tn,gn,b.p16,band.cap,b.p11,b.n3,b.hz,i1,fee,ln,u0,band.cc,b.s,b.ixn,b.dn,b.p15,p0,b.r6,b.op1]
       · linarith only[b.p10,gn,b.dn,b.n1,b.n3,b.ha,lm,b.p9,b.p15,alt,b.p8,band.cc,p0,b.p11,crs3,i2,b.r6,band.xx,fee,mn,q0,failure,p3,b.sn,b.n0,b.p16,u0,jn]
       · linarith only[jn,fee,b.p16,alt,b.p8,band.xx,i0,mn,b.p9,b.un,b.p11,gn,failure,band.cc,b.n3,b.p10,b.n0,lm,b.sn,p3,b.op1,b.n1,b.ha,b.dn,b.p15,i2,b.r6,q0]
       · linarith only[b.ha,b.p10,b.p8,mn,crs3,b.r6,b.p11,lm,b.sn,fee,failure,band.cap,b.dn,b.p9,q1,b.n0,b.p16,gn,i0,band.xx,b.p15,jn,b.n1,u0,b.n3,band.cc,p3,alt]
     · rw[max_eq_right cut] at fee
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[b.s,p0,u0,b.p10,fee,i3,b.p17,b.p15,i2,failure,jn,b.cor,b.p9,b.p8,i1,b.p11,b.n1,b.tn,band.cap,ln,b.short39,i0,b.dn,gn]
       · linarith only[b.op1,fee,b.n3,failure,b.tn,b.n1,jn,i2,b.p10,i1,ln,b.hz,b.p8,b.p11,b.p15,b.un,i0,band.xx,gn,cut,p0,p3,b.dn,band.cap,b.p9]
       · linarith only[b.sn,b.p8,fee,failure,jn,b.ha,b.tn,b.p11,i1,i2,band.xx,ln,b.p9,b.dn,b.bn,band.cap,b.p15,b.s,p0,band.cc,gn,b.p17,b.n3,u0,b.p10]
       · linarith only[b.p8,failure,u0,p3,band.xx,b.p10,b.sn,gn,b.n0,jn,fee,band.cc,b.n1,b.hb,b.op1,i2,mn,b.dn,b.p15,ri,alt,crs3,q0,b.ha,lm,b.p11,i1]
       · linarith only[cut,i2,b.n1,b.un,b.sn,b.ha,band.cc,b.p10,alt,b.op1,b.tn,b.dn,b.p11,b.p8,failure,i0,b.p15,jn,p3,b.n3,b.n0,mn,fee,q0,gn,lm,band.xx]
       · linarith only[i0,jn,b.p11,b.dn,lm,alt,b.n0,band.xx,b.hb,b.n1,mn,b.p8,crs3,b.p15,b.s,b.cor,gn,band.cc,fee,band.cap,p3,b.p10,u0,b.ha,b.sn,failure,q1]
    | skip =>
     simp only[MixFee62] at alt
     have q0:=duo ⟨57036991,45346920,-35284019,8812308,30795471,-28453851,-11624685,0,3525114,3263144,1000001,6405735,-11896451,0,70321,753310,1039471⟩ 0 ⟨by decide,by decide,by decide,rG64Mixskip0⟩
     norm_num[Line53.total,Line53.offset] at q0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     · rw[max_eq_left cut] at fee
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[b.hz,band.cap,b.n1,b.n3,fee,u0,b.p11,i2,failure,b.op1,i0,b.tn,ln,b.p9,b.p10,b.p17,jn,i1,b.p15,b.r6,gn,b.s,p0,gm,b.p16,i3]
       · linarith only[b.n3,b.p16,i2,band.xx,b.p15,p0,b.s,jn,gn,i1,b.p10,b.r6,b.p9,ln,band.cap,b.hz,u0,b.p11,b.ixn,failure,b.p8,fee,b.tn,gm,i0,b.op1]
       · linarith only[i1,b.dn,b.tn,b.p16,b.p10,jn,fee,band.xx,b.p8,b.s,u0,b.p9,b.p11,b.n3,failure,b.hz,gn,band.cc,b.p15,band.cap,b.r6,i2,p0,ln,b.ixn,b.op1]
       · linarith only[b.p9,b.n1,fee,crs3,b.r6,b.p15,b.p11,b.dn,p3,b.tn,b.p10,q0,u0,lm,b.sn,b.ha,failure,i2,band.xx,b.n3,gn,b.p8,b.p16,jn,band.cc,p0,mn]
       · linarith only[b.un,fee,b.tn,ln,jn,b.dn,mn,b.r6,b.p16,b.n3,b.p10,i2,p3,b.op1,q0,b.n0,b.n1,i0,b.p9,band.cc,failure,gn,b.p15,b.p8,band.xx,b.p11]
       · linarith only[b.p15,b.sn,crs3,b.tn,b.p8,jn,q0,b.n3,failure,i0,b.p9,b.r6,mn,fee,b.p11,band.xx,band.cc,b.p16,p3,b.n1,band.cap,b.p10,gn,b.ha,b.dn,u0,lm]
     · rw[max_eq_right cut] at fee
       rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       · linarith only[i3,b.p10,b.p17,p0,band.cap,b.cor,fee,i0,b.p9,b.s,failure,b.p8,b.dn,b.p11,ln,b.p15,b.n1,i2,i1,jn,b.tn,gn,b.short39,u0]
       · linarith only[b.n3,p3,b.op1,gn,cut,b.dn,fee,p0,band.xx,b.tn,b.p10,i2,b.p9,failure,b.p11,ln,b.un,i1,b.hz,b.p8,b.n1,b.p15,i0,jn,band.cap]
       · linarith only[b.p11,b.ha,failure,b.dn,i1,b.p15,fee,band.cap,b.p8,band.xx,i2,b.tn,p0,u0,b.p10,band.cc,b.bn,b.p17,b.sn,b.s,b.n3,jn,ln,gn,b.p9]
       · linarith only[b.p15,b.op1,b.n1,b.ixn,band.xx,u0,b.sn,jn,p0,mn,b.ha,lm,p3,failure,gn,b.hb,b.r4,ri,i2,q0,crs3,fee,band.cc,b.tn,b.dn]
       · linarith only[crs3,b.p15,mn,b.bn,b.dn,q0,b.n1,band.xx,fee,b.p8,i2,gn,b.tn,jn,band.cc,i0,p3,b.p9,b.n3,b.p10,b.sn,b.ha,u0,b.n0,b.p11,failure]
       · linarith only[u0,b.p11,q0,b.ha,fee,gn,mn,lm,jn,band.cc,b.s,crs3,band.xx,b.n1,failure,b.hb,b.sn,b.dn,i0,b.p15,b.p10,band.cap,b.tn,b.p8,b.cor,p3]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,p2,p3,b.p16,b.sn,b.p15,gn,band.cc,b.bn,band.xx,band.cap,b.r6,lm,jn,b.n0,b.p11,jt,low,failure,fee,b.ha,b.ht,mn,b.p8,b.op1,b.dn,b.un]
    rw[max_eq_right cut] at fee
    linarith only[b.ht,failure,b.un,band.cap,mn,b.ixn,b.p11,lm,b.r6,band.xx,b.ha,fee,b.dn,low,b.p15,p3,p2,b.bn,b.n0,gn,b.hb,b.tn,b.sn,band.cc,b.op1,b.p16,b.p8]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[failure,b.ht,b.ixn,b.n0,b.ha,b.bn,p3,b.op1,b.un,gn,lm,b.tn,b.sn,b.p15,b.r7,b.p10,b.r4,band.xx,b.p13,mn,fee,b.dn,b.r0,b.n1,b.p16,b.cor,band.cap,band.cc]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.op1,b.tn,b.ha,b.dn,b.p8,b.ixn,b.p15,b.p16,jn,band.xx,p2,b.bn,b.hz,b.sn,p3,mn,band.cap,b.hb,band.cc,b.un,b.r6,b.n1,b.p11,fee]
