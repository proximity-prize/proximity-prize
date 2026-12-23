import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2225605669,1845867475,-1732636355,469236943,962295187,-996085208,-343522239,0,85506384,1885775058,26027853,442178947,-520425897,2120,56085348,12789345,28635400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2246073185,1858624936,-1744705424,480418231,961045431,-1441459423,-359733951,0,87128207,2163084700,26208426,399681003,-505741458,2120,50679355,11048340,29986794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨2006819387,1938418591,-1820193125,506776497,996805341,-1503577598,-346038777,0,23980795,0,27337848,213206749,-502812070,2120,45046115,21007659,28845196⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨747513707,747513706,-814291861,211247985,448826942,-642398383,-165139559,0,41620833,1051545455,12001360,1500000000960,-232678371,2120,24582625,3485640,13765898⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p3⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
  norm_num[Line53.total,Line53.offset] at p4
  have p5:=prices ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y61⟩
  norm_num[Line53.total,Line53.offset] at p5
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[fee,p4,band.xx,band.cc,band.cap,mn,b.r6,b.ha,b.ht,b.sn,b.un,b.dn,b.op1,b.p16,b.p15,b.p14,b.p11,b.p10,b.p9,b.p8,b.n3,b.n1,b.n0]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,fee,band.xx,b.n0,p4,b.sn,b.un,b.op1,b.ha,b.ht,b.n1,b.hm,b.hb,b.n3,b.p8,b.p14,b.p15,b.dn,b.p11,b.p17,mn,band.cap]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.op2,b.p10,band.xx,mn,b.p16,fee,p4,b.p9,b.p15,b.p11,b.p8,b.p14,b.r6,b.n1,b.ixn,band.cap,b.n3,band.cc,b.un,b.tn,b.hz,b.dn]
    rw[max_eq_right cut] at fee
    linarith only[mn,b.p11,fee,band.cc,p4,b.p10,b.op2,cut,band.cap,b.n1,b.dn,b.n3,b.tn,b.un,b.p14,b.p8,band.xx,b.p15,b.p9,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[i2,fee,b.p9,p3,b.short39,band.xx,mn,b.p16,dt0,band.cc,band.cap,b.n3,b.n0,b.un,b.p11,b.dn,b.p15,b.p10,b.p17,b.r6,b.ixn,b.n1]
      · linarith only[b.short39,b.un,b.p17,b.dn,b.n3,b.p10,b.r6,fee,b.ixn,dt0,i0,mn,b.n1,band.xx,p3,b.p11,i2,band.cc,b.p15,b.n0,b.p9,b.p16]
      · linarith only[b.dn,b.p17,i0,b.op3,b.short39,p4,b.n1,b.n3,p1,b.p9,band.xx,b.p16,b.r6,b.p11,b.p15,fee,b.un,b.tn,i2,mn,b.p10,b.ixn,band.cc]
      · linarith only[b.tn,b.ixn,b.p10,band.cc,b.op3,b.n3,b.short39,band.xx,b.p9,b.r6,i2,p1,p4,b.p15,b.n1,b.dn,b.un,b.p17,mn,i0,fee,b.p16,b.p11]
      · linarith only[b.short39,b.p10,b.p16,p4,b.p15,p1,b.p11,b.dn,b.r6,b.ixn,b.p17,band.xx,b.tn,i2,fee,i0,b.n3,band.cc,b.p9,b.op3,b.un,mn,b.n1]
      · linarith only[b.un,i0,fee,p2,b.p15,b.r6,b.s,b.short39,b.p10,b.p9,b.dn,mn,band.cc,b.n3,b.p16,b.tn,b.ixn,band.xx,b.n0,b.p17,b.p11]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.dn,b.p14,band.cc,mn,b.p9,band.xx,b.p15,b.bn,b.p8,b.un,b.n3,fee,b.n0,b.n1,b.p10,b.s,i2,dt0,p3,b.p11]
    · linarith only[fee,b.s,i2,b.n0,b.p15,b.dn,p3,b.un,b.n1,b.p9,b.n3,mn,b.p10,b.p8,band.cc,b.p11,b.op1,dt0,band.xx,b.hz,i0]
    · linarith only[b.p9,b.op1,mn,b.p8,b.p10,b.n3,p3,dt0,b.s,b.p11,b.n0,fee,i2,b.un,i0,b.dn,b.n1,band.xx,band.cc,b.p15,b.hz]
    · linarith only[b.cor,p3,i2,b.p17,band.xx,b.dn,b.n0,dt0,b.p10,b.p11,b.p9,band.cc,b.p15,b.un,b.n1,b.op1,mn,b.s,b.p8,fee,b.hz]
    · linarith only[i2,band.cc,b.dn,fee,b.un,b.n3,b.p9,b.p17,band.xx,p3,b.p15,b.p8,b.n1,b.s,dt0,b.p10,b.n0,b.p11,b.op1,b.hz,mn]
    · linarith only[b.un,band.cc,fee,band.cap,p4,b.tn,band.xx,b.p9,b.p17,b.p10,b.n0,b.p15,b.p8,p2,b.p11,i0,b.op1,b.hz,b.dn,b.n3,mn]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[i2,b.op3,p4,b.ha,b.n0,b.p15,b.n1,p0,b.r6,b.p9,b.dn,mn,band.xx,b.p16,b.p8,failure,b.n3,b.p11,band.cap,jn,b.sn,fee,gn,band.cc,u0,b.hz,b.p10]
      · linarith only[b.s,u0,gn,b.n0,b.p10,i0,failure,b.p16,b.p9,b.n3,b.p17,p1,i2,b.p15,b.ha,b.r6,b.n1,mn,b.bn,fee,band.cc,band.xx,b.dn,b.p11,jn,b.sn]
      · linarith only[b.n3,b.p15,b.p16,b.s,p3,failure,jn,b.ha,i2,b.ht,b.r6,b.p10,mn,gn,band.cc,b.p9,ln,b.dn,band.xx,b.op1,p1,b.sn,b.p17,u0,i0,b.p11,fee]
      · linarith only[i0,b.n0,mn,b.sn,b.p15,band.xx,b.dn,b.p17,b.ha,b.r6,jn,fee,b.tn,gn,b.p9,b.op2,b.p10,p1,b.s,u0,i2,b.p11,b.cor,b.p16,band.cc,b.hz,failure]
      · linarith only[b.p10,band.xx,failure,b.n0,mn,gn,b.cor,b.sn,b.dn,u0,b.r6,b.tn,i0,b.p16,i2,b.s,jn,b.ha,b.op2,band.cc,b.p15,b.p8,b.p11,p1,fee,b.hz,b.p9]
      · linarith only[b.p9,band.cc,b.n0,band.xx,failure,p5,b.p16,b.p11,b.r6,u0,fee,b.n1,b.sn,b.p10,gn,b.ha,b.s,mn,b.p15,b.p17,lm,i0,b.dn,jn,b.n3]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[mn,p0,band.xx,b.n1,gn,b.op2,b.p9,b.p17,b.ha,u0,b.p10,b.p15,jn,fee,band.cc,b.sn,b.p8,band.cap,b.dn,b.p11,failure,b.n3,p4,i2,b.n0,b.hz]
    · linarith only[b.sn,b.n0,i2,b.tn,b.dn,u0,b.p17,b.short39,b.p10,b.s,b.p8,b.n3,band.cc,jn,b.p15,b.ha,fee,i0,gn,failure,mn,b.p9,band.xx,p1,b.p11]
    · linarith only[failure,b.p17,i2,b.short39,band.xx,b.sn,b.p11,fee,u0,p1,b.n3,b.p15,b.tn,b.ha,b.p9,i0,b.n0,band.cc,b.dn,mn,b.p8,gn,b.p10,b.s,jn]
    · linarith only[b.p8,gn,b.n0,failure,band.xx,b.p9,b.p17,band.cc,i2,p1,b.p11,b.s,b.ha,b.sn,fee,ri,b.p15,b.p10,b.n3,u0,b.dn,b.bn,jn,mn,i0]
    · linarith only[b.n0,b.s,mn,band.cc,gn,band.xx,b.sn,u0,i2,b.tn,b.p15,b.p11,b.p8,jn,b.bn,b.p17,b.p9,b.ha,i0,failure,b.dn,b.cor,b.p10,p1,fee]
    · linarith only[b.n0,p5,jn,b.p8,lm,b.sn,gn,band.cc,b.p17,b.p11,b.ha,b.s,b.hb,b.n1,fee,i0,b.p15,mn,u0,b.dn,b.p10,band.xx,failure,b.cor]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[lm,b.un,b.ha,b.p10,mn,b.p9,p4,band.cap,b.p11,band.cc,b.p17,b.p15,b.sn,band.xx,b.p16,b.dn,b.r6,b.n3,b.tn,failure,b.n0,b.p14,b.op1,gn,b.bn,fee,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,b.n0,b.bn,b.n3,b.dn,lm,b.p9,mn,b.sn,failure,fee,b.un,b.op1,band.cap,b.hb,b.p14,band.xx,b.p17,b.p11,gn,b.p15,b.ha,b.p8,b.tn,p4,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.un,b.p11,b.dn,p0,b.tn,p4,band.xx,band.cc,b.op1,b.p17,b.p15,jn,fee,mn,b.bn,b.n1,b.p16,b.r6,b.ha,b.p9,band.cap,b.sn,b.p10,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.op1,fee,b.p17,b.p11,b.un,b.p8,b.n0,band.cc,b.sn,b.bn,b.p15,b.hb,b.p9,band.cap,b.p10,jn,p4,b.tn,b.n1,mn,b.hz,p0,b.dn,band.xx]
