import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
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
      linarith only[b.p15,band.cc,band.zn,b.ht,b.n0,b.r0,b.r4,mn,b.n1,band.xx,b.ha,b.sn,fee,band.cap,b.p16,b.p9,b.op1,p4,b.dn,b.p10,b.n3,b.r6,b.un]
    rw[max_eq_right cut] at fee
    linarith only[b.r6,b.ht,b.n3,b.p10,p4,b.p16,band.xx,b.p9,b.r4,b.ixn,fee,band.cc,b.dn,b.n1,b.n0,band.zn,b.op1,band.cap,mn,b.un,b.p15,b.p11]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.op2,b.p10,band.xx,mn,b.p16,fee,p4,b.p9,b.p15,b.p11,b.p8,b.p14,b.r6,b.n1,b.ixn,band.cap,b.n3,band.cc,b.un,b.tn,b.hz,b.dn]
    rw[max_eq_right cut] at fee
    linarith only[b.p16,fee,b.ixn,b.op1,b.dn,b.p9,band.cc,b.p10,b.p8,p4,b.tn,band.xx,b.un,b.p14,b.hz,b.p15,b.n1,b.n3,band.cap,b.r6,mn,b.p11]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[band.cc,p4,band.xx,b.p11,b.tn,b.n3,b.ixn,b.r6,p0,i2,b.un,b.r4,b.p9,b.op1,band.cap,b.p15,b.p16,b.p10,fee,b.ht,db0,mn,b.n1]
      · linarith only[b.p11,b.n3,band.cc,i2,mn,b.ht,db0,p4,b.p10,b.tn,b.p15,p1,b.p9,b.r4,b.n1,i0,b.p16,band.xx,b.un,b.op3,b.r6,fee,b.ixn]
      · linarith only[b.n3,b.tn,b.n1,b.p10,b.p11,db0,i0,b.ht,i2,b.p9,b.r4,b.un,fee,b.op3,band.cc,b.p15,p1,band.xx,mn,b.ixn,p4,b.p16,b.r6]
      · linarith only[band.cc,b.tn,i0,i3,db0,b.n0,b.p15,b.op1,b.n3,b.p9,i2,fee,b.p10,b.p16,p5,b.r4,b.un,b.ixn,p4,band.xx,b.bn,b.r6,b.p11]
      · linarith only[db0,b.bn,i0,b.p16,band.xx,b.op1,b.p10,fee,b.tn,b.n0,b.ixn,b.n3,b.p11,b.r4,b.r6,b.p15,band.cc,b.p9,p4,p5,b.un,i3,i2]
      · linarith only[b.p15,b.un,b.p11,b.tn,b.ixn,band.xx,p5,b.r4,b.p9,b.n0,band.cap,b.p10,db0,b.op1,b.n3,i0,mn,fee,p4,b.p16,b.r6,band.cc,b.bn]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.tn,b.r4,b.p10,band.cap,p4,p0,b.n3,b.p11,band.cc,band.xx,b.r6,b.n1,db0,i2,b.p15,b.p9,b.ht,mn,b.p16,b.ixn,b.un,b.op1,fee]
    · linarith only[b.p16,mn,i2,b.ht,b.r6,b.p10,b.n3,b.p11,b.un,b.p9,band.xx,p4,b.tn,b.p15,b.r4,b.n1,db0,i0,b.ixn,band.cc,fee,p1,b.op3]
    · linarith only[p1,b.ht,db0,b.ixn,b.tn,b.op3,b.p11,i0,band.xx,b.p16,b.un,b.p15,b.n3,b.p10,band.cc,mn,b.r6,p4,b.p9,i2,b.n1,fee,b.r4]
    · linarith only[b.p8,b.p11,b.ixn,b.dn,i2,b.n1,b.bn,b.p16,b.s,b.p9,p3,b.p10,band.xx,mn,b.un,band.cc,dt0,fee,b.p15,b.r6,b.n0,b.cor]
    · linarith only[b.p16,mn,b.p11,b.un,b.p15,b.p10,b.dn,band.xx,band.cc,b.p8,b.n0,b.bn,fee,p3,dt0,b.n3,b.r6,b.p9,b.s,i2,b.n1,b.ixn]
    · linarith only[band.xx,b.p16,p4,b.p15,b.p10,fee,b.un,b.r6,b.p8,i0,b.p9,b.hz,mn,b.p11,b.ixn,band.cc,b.tn,p2,b.dn,b.bn,band.cap,b.n3,b.op1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have p6:=prices ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p6⟩
    have p7:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
    norm_num[Line53.total,Line53.offset] at p6 p7
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[mn,band.cc,band.xx,u0,band.zn,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.un,b.r0,b.r7,p3,p4,crs3,i2,fee,jn,ln,gn,failure,p6]
      · linarith only[b.r6,band.xx,b.ha,b.sn,b.p16,b.un,b.tn,fee,mn,u0,b.p10,band.cc,b.p17,i2,jn,b.n1,b.n3,b.p15,b.s,b.p9,p7,failure,gn,b.n0,i0,b.p11]
      · linarith only[failure,p1,u0,b.s,b.r6,b.p9,b.hz,jn,b.un,b.p11,i2,b.p8,mn,band.cc,b.p10,b.op1,gn,b.p16,b.p15,band.xx,fee,b.sn,i0,b.n0,b.tn,b.n3,b.ha]
      · linarith only[band.cc,b.r6,b.ha,b.un,b.sn,b.p9,b.p8,i2,i0,b.p15,lm,p4,gn,failure,jn,b.p16,b.n3,band.xx,b.p10,b.n1,p7,b.p11,fee,mn,u0,b.op1,b.n0]
      · linarith only[b.ha,u0,i2,b.p15,b.p16,crs3,jn,b.p9,band.cc,lm,gn,b.r6,b.p11,b.n1,mn,p4,failure,band.xx,fee,b.sn,i0,b.un,b.n0,b.n3,b.p8,b.p10,p7]
      · cases sel with
        | psi =>
          simp only[MixFee62] at mfee
          rw[max_eq_left cut] at mfee
          have pm:=duo ⟨6843629,6843629,-5918524,1646988,3492160,-5139148,-1169003,0,56884,0,100000,450000,-1743557,0,152354,0,59105⟩ 100366 ⟨by decide,by decide,by decide,rG32Mix62Psi⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[b.p10,b.tn,i0,b.sn,b.un,b.p8,failure,gn,p4,jn,b.n1,b.r6,lm,mn,b.p9,b.p11,mfee,b.p16,band.cap,band.cc,b.p15,pm,b.ha,crs3,fee,u0,band.xx,b.op1]
        | aux =>
          simp only[MixFee62] at mfee
          have pm:=duo ⟨5499148,5499148,-3666064,1527468,2434020,-3961485,-496353,0,259265,0,100000,450000,-1780109,216972,124160,92684,51443⟩ 36162 ⟨by decide,by decide,by decide,rG32Mix62Aux⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[band.cc,mn,mfee,fee,jn,b.tn,b.un,b.n3,p4,crs3,b.p9,failure,band.xx,b.sn,b.p11,i0,pm,b.p17,lm,b.p8,gn,b.p15,u0,b.n1,b.hb,b.ha,band.cap]
        | skip =>
          simp only[MixFee62] at mfee
          have pm:=duo ⟨5794492,5794492,-4400491,1144635,3253456,-4398091,-1339780,36,270947,97,100000,587267,-1193686,0,0,50635,115754⟩ 0 ⟨by decide,by decide,by decide,rG32Mix62Skip⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[b.p10,b.p8,lm,u0,pm,i0,band.xx,mn,b.n3,b.ha,crs3,b.n1,gn,band.cc,b.p16,fee,b.n0,b.r6,band.cap,b.p11,b.p9,b.p15,failure,b.un,b.sn,p4,jn]
    · rw[max_eq_right cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.n0,b.p8,jn,crs3,b.p10,i2,p4,band.cc,b.p11,band.xx,b.p15,b.ha,failure,b.op1,b.p9,gn,mn,p6,p0,b.sn,fee,u0,ri,lm,b.n1,b.un]
      · linarith only[p1,b.op2,b.ha,b.sn,b.hz,b.p11,b.un,gn,failure,b.tn,b.p8,b.p15,b.n0,b.cor,band.xx,band.cc,fee,b.p9,jn,i0,b.s,u0,mn,b.p17,i2,b.p10]
      · linarith only[b.n3,gn,lm,band.xx,b.hz,b.n0,b.p10,b.sn,failure,b.ha,b.s,p1,b.op1,u0,b.un,jn,fee,b.p11,b.p9,b.p15,band.cc,mn,i0,i2,b.p8,b.p17]
      · linarith only[p7,lm,b.p11,b.n0,b.sn,b.p8,b.hb,b.p15,u0,i0,fee,b.ha,gn,b.n1,b.n3,band.xx,band.cc,b.un,failure,b.op1,jn,p4,i2,mn,ri,b.p10]
      · linarith only[b.cor,p4,i0,fee,lm,b.p9,b.sn,band.cc,b.hb,b.op3,mn,b.un,band.xx,b.p11,b.n1,failure,b.p8,b.ha,p7,jn,i2,gn,b.n0,b.p15,u0,b.hz]
      · cases sel with
        | psi =>
          simp only[MixFee62] at mfee
          rw[max_eq_right cut] at mfee
          have pm:=duo ⟨6843629,6843629,-5918524,1646988,3492160,-5139148,-1169003,0,56884,0,100000,450000,-1743557,0,152354,0,59105⟩ 100366 ⟨by decide,by decide,by decide,rG32Mix62Psi⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[b.sn,b.n1,b.hb,b.n3,b.op1,mn,b.tn,i0,pm,b.un,u0,band.cc,band.cap,lm,fee,gn,failure,mfee,p4,b.p17,b.ha,jn,band.xx,b.p8,b.p11,b.p10,b.p15]
        | aux =>
          simp only[MixFee62] at mfee
          have pm:=duo ⟨5499148,5499148,-3666064,1527468,2434020,-3961485,-496353,0,259265,0,100000,450000,-1780109,216972,124160,92684,51443⟩ 36162 ⟨by decide,by decide,by decide,rG32Mix62Aux⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[i0,fee,b.ha,b.un,b.p11,band.xx,lm,p4,b.sn,b.p15,b.n1,mfee,b.tn,failure,b.hb,gn,crs3,band.cc,mn,u0,jn,ri,pm,b.p8,band.cap,b.op1,b.p10]
        | skip =>
          simp only[MixFee62] at mfee
          have pm:=duo ⟨5794492,5794492,-4400491,1144635,3253456,-4398091,-1339780,36,270947,97,100000,587267,-1193686,0,0,50635,115754⟩ 0 ⟨by decide,by decide,by decide,rG32Mix62Skip⟩
          norm_num[Line53.total,Line53.offset] at pm
          linarith only[mn,p4,b.n0,i0,failure,b.sn,crs3,u0,lm,ri,band.cc,b.n1,b.p15,gn,b.ha,band.cap,b.un,b.hb,b.p10,b.p8,pm,band.xx,jn,b.p11,fee,b.op1]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.op1,jn,b.p10,b.p8,band.cc,mn,band.cap,b.dn,b.p15,p4,b.r6,b.p16,b.bn,b.n0,b.ixn,b.p14,b.p11,b.sn,b.n3,b.ha,b.tn,b.hz,b.un,band.xx,fee]
    rw[max_eq_right cut] at fee
    linarith only[b.tn,p4,b.n3,band.cc,b.p16,b.bn,b.sn,b.p8,b.un,b.dn,b.p14,b.ixn,b.p11,band.xx,band.cap,b.op1,b.p9,b.r6,fee,b.n0,jn,b.hb,b.hz,b.p15,mn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[p0,b.bn,b.p8,b.p16,b.tn,b.p11,band.xx,band.cc,fee,mn,b.dn,b.r6,p4,b.op1,b.ixn,b.ha,band.cap,b.sn,b.n0,b.un,jn,b.p10,b.p15,b.hz,b.n1]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.bn,band.cap,b.n0,jn,b.un,b.dn,b.ixn,b.r6,fee,b.sn,band.xx,b.p16,b.p8,band.zn,b.op1,b.hb,b.tn,p4,b.p15,b.hz,band.cc,b.n1,mn,b.p11]
