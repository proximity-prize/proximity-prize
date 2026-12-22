import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 49000000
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
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,mn,band.cap,b.r6,p4,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,mn,cut,band.cap,p4,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p4,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p4,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,mn,band.cap,b.r6,dt0,p0,p3,p4,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.un,b.ixn,mn,b.r6,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,mn,b.r6,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,mn,b.r6,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.un,b.ixn,mn,b.r6,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.hz,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p2,p4,band.cc,fee,band.xx,i0]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.un,ri,mn,band.cap,dt0,p0,p3,p4,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.un,ri,mn,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.un,ri,mn,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.un,ri,mn,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.un,ri,mn,dt0,p1,p3,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,mn,cut,band.cap,p2,p4,band.cc,fee,band.xx,i0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,mn,band.cap,u0,jn,ln,gn,b.r6,failure,p0,p4,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.ht,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,u0,jn,lm,gn,b.r6,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p2,p4,band.cc,fee,band.xx,i0]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,band.cap,u0,jn,ln,gn,failure,p0,p4,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p1,p4,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n3,b.p15,b.cor,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,ri,mn,u0,jn,lm,gn,failure,p2,band.cc,fee,band.xx,i0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,band.cap,jt,jo,lm,gn,b.r6,failure,p0,p3,p4,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,mn,cut,band.cap,jt,jo,lm,gn,failure,p0,p3,p4,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p0,p4,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p4,band.cc,fee,band.xx]
