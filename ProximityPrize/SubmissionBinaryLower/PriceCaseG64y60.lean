import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 49000000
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
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,mn,band.cap,b.r6,p3,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,cut,band.cap,p3,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p3,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.cor,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p3,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,p2,p3,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,mn,cut,band.cap,p1,p2,p3,band.cc,fee,band.xx]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p2,p3,band.cc,fee,band.xx,i0]
    rw[max_eq_right cut] at fee
    rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[b.n0,b.n3,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,ri,band.cap,u0,jn,lm,gn,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n3,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,ri,band.cap,u0,jn,lm,gn,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n3,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,ri,band.cap,u0,jn,lm,gn,failure,p0,p3,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p2,band.cc,fee,band.xx,i0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,band.cap,jt,jo,lm,gn,b.r6,failure,p2,p3,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,mn,cut,band.cap,jt,jo,lm,gn,failure,p2,p3,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p2,p3,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p2,p3,band.cc,fee,band.xx]
