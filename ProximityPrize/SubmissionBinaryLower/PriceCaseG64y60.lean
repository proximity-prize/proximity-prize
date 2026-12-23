import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
      linarith only[b.r6,b.ht,b.op1,band.cap,b.sn,b.dn,p3,b.un,b.ha,band.xx,fee,band.cc,mn,b.cor,b.p16,b.p15,b.p11,b.p10,b.p9,b.p8,b.n3,b.n1,b.n0]
    rw[max_eq_right cut] at fee
    linarith only[b.ha,b.cor,b.dn,p3,b.p9,b.p15,b.hm,band.cap,mn,b.n0,b.hb,fee,b.n3,b.op1,b.ht,b.n1,b.un,band.cc,band.xx,b.sn,b.p17]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p9,p3,b.dn,mn,b.n3,b.tn,b.p10,b.s,band.cap,b.r6,band.xx,b.p11,b.p8,b.p16,band.cc,b.ixn,b.op2,b.p15,b.un,b.hz,fee]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.tn,b.dn,b.un,band.cc,b.p11,fee,b.n3,band.xx,b.p9,b.p15,mn,b.s,b.n1,cut,b.p8,b.op2,p3,band.cap,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,b.p16,mn,b.ixn,fee,b.un,b.p11,band.cap,b.op3,p2,p1,b.tn,b.bn,b.dn,band.xx,b.n0,b.r6,band.cc,b.p17,p3,b.s,b.p9,b.p15]
    rw[max_eq_right cut] at fee
    linarith only[b.bn,b.p10,b.un,p2,b.p9,fee,b.p11,p0,mn,cut,b.tn,p1,b.p8,b.p15,band.cc,b.s,band.cap,b.dn,band.xx,b.n0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[failure,fee,b.p11,b.n1,b.p10,b.p17,b.n3,gn,b.dn,b.r6,u0,jn,b.sn,b.p9,i2,b.s,b.ha,i0,mn,b.n0,b.p15,b.bn,p0,i3,band.cap,b.p16]
      · linarith only[b.p9,p0,failure,i2,b.n3,i1,fee,ln,p3,b.r6,band.cap,band.xx,b.n1,b.p17,i0,jn,b.tn,b.un,b.p11,b.p10,b.ixn,b.p16,b.p15,b.op1,b.dn,b.hz]
      · linarith only[b.n0,b.p16,mn,u0,b.p9,b.p10,b.tn,b.r6,b.dn,b.op2,b.sn,b.p17,b.s,jn,fee,p0,band.cap,b.ha,band.cc,failure,b.p11,i1,b.n3,gn,band.xx,b.p15,b.hz]
      · linarith only[b.op2,u0,b.dn,b.n0,b.p17,band.xx,mn,b.p10,b.p15,fee,gn,b.tn,b.ha,b.p14,b.s,b.n3,b.p16,b.p9,b.sn,i2,p1,jn,b.r6,band.cc,failure,b.hz,b.p11]
      · linarith only[b.ha,b.n0,i0,b.p9,b.dn,b.op1,b.p10,b.p15,fee,gn,mn,p1,b.n3,failure,b.sn,b.p8,band.cc,b.p16,jn,band.xx,b.p11,b.tn,i2,b.n1,p3,b.r6,b.hz]
      · linarith only[b.sn,b.n3,b.n0,band.cc,b.p15,b.bn,band.xx,b.p9,b.dn,mn,i0,jn,b.r6,b.p16,u0,b.p11,fee,failure,b.tn,b.n1,b.ha,gn,p2,b.p17,b.p10]
    rw[max_eq_right cut] at fee
    rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[b.n1,b.p15,mn,fee,gn,b.sn,b.p10,b.ha,b.dn,i2,b.n3,i3,b.p17,jn,b.p9,band.cap,lm,p0,b.s,b.op1,i0,p3,b.p8,b.p11,b.hz,failure]
    · linarith only[b.dn,p0,gn,b.s,b.n0,b.p10,failure,i0,b.p15,fee,b.cor,u0,b.p8,i2,b.sn,band.xx,i1,ri,b.ha,b.p17,b.p9,b.p11,b.bn,band.cap,jn]
    · linarith only[b.p10,i1,b.p9,b.sn,jn,b.n0,b.p17,gn,b.bn,u0,b.p15,b.n3,failure,band.cc,b.p8,i2,b.ha,b.s,p0,band.xx,band.cap,b.dn,b.p11,fee,ri]
    · linarith only[b.dn,b.p14,gn,b.cor,jn,band.xx,mn,b.p10,fee,b.sn,b.s,b.tn,u0,b.n0,band.cc,b.p15,b.p8,b.p11,i2,b.ha,p1,failure,b.p9,b.p17,b.op2,b.hz]
    · linarith only[b.n0,b.tn,b.ha,b.p10,b.p15,fee,b.sn,b.p17,i0,b.s,b.p9,gn,b.op2,u0,mn,failure,i2,b.p8,b.p11,band.xx,p1,jn,b.cor,b.dn,band.cc,b.hz]
    · linarith only[b.n1,b.p8,b.n0,b.p11,b.op1,b.p9,jn,band.xx,b.dn,failure,b.p10,b.tn,b.s,b.p15,b.ha,i0,b.n3,mn,p2,u0,b.sn,gn,b.hz,fee,band.cc]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[jt,band.cc,b.p15,b.op1,fee,b.n3,band.xx,b.p11,b.sn,b.p8,mn,b.s,b.ha,b.p16,b.n0,b.dn,b.p17,failure,b.r6,band.cap,p3,b.un,b.p10,b.bn,lm,gn,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p17,b.n0,fee,jt,b.op1,b.sn,b.dn,band.cc,b.bn,gn,b.p11,b.ha,b.p8,b.p15,lm,mn,band.cap,p3,p2,b.un,b.tn,b.n3,b.hb,failure,band.xx,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.n0,p3,b.bn,band.xx,b.p16,b.op1,b.s,band.cc,mn,b.r6,b.p15,fee,b.n3,b.p17,b.p11,jn,band.cap,b.tn,b.p9,b.dn,b.un,b.p10,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.un,mn,band.cc,b.op1,b.p11,b.n0,b.ha,p2,b.p15,b.dn,band.cap,b.p17,b.bn,fee,jt,b.n1,b.tn,gn,b.sn,b.hb,band.xx,failure,b.p8,p3,lm,b.hz]
