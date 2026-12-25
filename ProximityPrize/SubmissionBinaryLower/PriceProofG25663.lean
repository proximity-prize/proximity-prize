import ProximityPrize.SubmissionBinaryLower.LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At512x65
import ProximityPrize.SubmissionBinaryLower.PointG25663
import ProximityPrize.SubmissionBinaryLower.PointGOver51263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,q0,crs3,fee,fine256,locpi0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨17496592,17865690,-16781823,4002486,9863192,-13865078,-2811703,0,424846,50,252257,1844428,-5306785,0,527271,362991,234309⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,p1,q0,fee,hpp,locpi0,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,p1,q0,fee,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,fee,hpp,locpi0,i0,i1]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,p1,q0,fee,hpp,locpi1,locpi2,i0,i1]
     ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,fee,hpp,fine256,locpi2,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,crs3,fee,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,band.mn,p1,q0,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,q0,crs3,fee,cut,fine256,locpi0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨17496592,17865690,-16781823,4002486,9863192,-13865078,-2811703,0,424846,50,252257,1844428,-5306785,0,527271,362991,234309⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,p1,q0,fee,cut,hpp,locpi0,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.xx,p1,q0,fee,cut,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,locpi0,i0,i1]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,p1,q0,fee,cut,hpp,locpi1,i0,i1,i2]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,fine256,locpi2,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,band.mn,p1,q0,fee,cut,hpp,fine2048,locpi0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp0:=prices ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_0_63⟩
       norm_num[Line53.total,Line53.offset] at exactp0
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc7:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       have mixploc8:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,p1,jn,lm,gn,gm,failure,fee,exactp0,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,band.xx,p1,jn,lm,gn,gm,failure,fee,mixploc8,i0,i1,i3]
       ·linarith only[mfee,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,band.cc,band.xx,p1,jn,ln,lm,gn,gm,failure,fee,mixploc8,i0,i1]
       ·linarith only[mfee,b.n0,b.n1,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,pp,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,mixploc8,i0,i2]
       ·linarith only[mfee,b.n0,b.n1,b.p15,b.p16,b.p17,b.op1,b.bn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,pp,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,exactp2,mixploc7,i0,i2]
       ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,exactp2,i0,i2]
       ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
       norm_num[Line53.total,Line53.offset] at larger0
       have mixploc8:=duo ⟨1768152009,1780391464,-1672322880,374013507,1007701024,-1381707511,-277161092,0,30648866,272700282,25137912,213482628,-535472328,10000,51649531,0,9651048⟩ 40337128 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       have mixploc11:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at mixploc11
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,band.xx,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1,i2,i3]
       ·linarith only[mfee,b.n1,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1]
       ·linarith only[mfee,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,jn,ln,lm,gn,gm,failure,fee,hpp,mixploc11,i0,i1]
       ·linarith only[mfee,b.n0,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,b.r6,u0,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,hpp,fine256,larger0,mixploc8,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have locpi1:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
       norm_num[Line53.total,Line53.offset] at locpi1
       have mixploc3:=duo ⟨1771003996,1779440297,-2115392752,370174275,1010799786,-1380967041,-276342096,0,15000000020,2115422762,25124449,217959104,-538048530,15000010000,51980458,0,9375383⟩ 40959376 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc6:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
       ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,jn,lm,gn,gm,failure,fee,hpp,locpi1,mixploc3,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,hpp,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc1:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n1,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,fine2048,mixploc1]
     ·rw[max_eq_right cut] at fee mfee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp0:=prices ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_0_63⟩
       norm_num[Line53.total,Line53.offset] at exactp0
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc7:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       have mixploc8:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,pp,p1,jn,lm,gn,gm,failure,fee,exactp0,mixploc8,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,pp,band.xx,p1,jn,lm,gn,gm,failure,fee,cut,mixploc8,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,cut,mixploc8,i0,i1]
       ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,cut,mixploc8,i0,i2]
       ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.bn,b.sn,b.ha,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,cut,mixploc7,i0,i2]
       ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,exactp2,mixploc7,i0,i2]
       ·linarith only[mfee,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,mixploc7,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have mixploc8:=duo ⟨1768152009,1780391464,-1672322880,374013507,1007701024,-1381707511,-277161092,0,30648866,272700282,25137912,213482628,-535472328,10000,51649531,0,9651048⟩ 40337128 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       have mixploc11:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at mixploc11
       have mixploc12:=duo ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_12⟩
       norm_num[Line53.total,Line53.offset] at mixploc12
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n1,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,mixploc12,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.xx,p1,jn,lm,gn,gm,failure,fee,hpp,mixploc11,mixploc12,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.n1,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,failure,fee,hpp,mixploc11,mixploc12,i0,i1]
       ·linarith only[mfee,b.n0,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,hpp,mixploc8,mixploc11,mixploc12,i0,i1]
       ·linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hb,b.r0,u0,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,mixploc8,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have locpi1:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
       norm_num[Line53.total,Line53.offset] at locpi1
       have mixploc3:=duo ⟨1771003996,1779440297,-2115392752,370174275,1010799786,-1380967041,-276342096,0,15000000020,2115422762,25124449,217959104,-538048530,15000010000,51980458,0,9375383⟩ 40959376 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc6:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       have mixploc9:=duo ⟨1771487005,1855349239,-1743283100,380208232,1059895330,-1440087563,-280925635,0,32641154,2219054258,26199718,39216022,-568946921,564,56066134,0,8522229⟩ 44664720 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
       ·linarith only[mfee,b.n0,b.n1,b.p9,b.p15,b.ixn,b.r3,b.r4,u0,fit65.gap,p1,jn,lm,gn,gm,failure,fee,hpp,locpi1,mixploc3,mixploc9,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc1:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc1]
   | aux =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have mixploc1:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       have mixploc6:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.ixn,b.r0,b.r4,b.r6,u0,pp,p1,q0,crs3,jn,lm,gn,gm,failure,fee,mixploc1,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n3,b.p9,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,pp,band.xx,p1,q0,crs3,jn,lm,gn,gm,failure,fee,mixploc1,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.ht,b.ixn,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i1]
       ·linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have mixploc5:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_5⟩
       norm_num[Line53.total,Line53.offset] at mixploc5
       have mixploc10:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_10⟩
       norm_num[Line53.total,Line53.offset] at mixploc10
       linarith only[mfee,b.n0,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,mixploc5,mixploc10]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc7:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.hb,b.r0,b.r4,b.r6,u0,fit65.gap,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,hpp,fine256,mixploc7]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n1,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,ln,lm,gn,gm,failure,fee,hpp,fine2048,mixploc3]
     ·rw[max_eq_right cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have mixploc1:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
       norm_num[Line53.total,Line53.offset] at mixploc1
       have mixploc6:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
       norm_num[Line53.total,Line53.offset] at mixploc6
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,pp,p1,q0,crs3,jn,lm,gn,gm,failure,fee,cut,mixploc1,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n3,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,pp,band.xx,p1,q0,crs3,jn,lm,gn,gm,failure,fee,cut,mixploc1,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i1]
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,mixploc6,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.r4,u0,pp,mn,band.cc,band.xx,p1,q0,jn,lm,gn,gm,failure,fee,cut,fine256,mixploc6,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have mixploc5:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_5⟩
       norm_num[Line53.total,Line53.offset] at mixploc5
       have mixploc10:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_10⟩
       norm_num[Line53.total,Line53.offset] at mixploc10
       linarith only[mfee,b.n0,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,band.cap,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,hpp,mixploc5,mixploc10]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc7:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
       norm_num[Line53.total,Line53.offset] at mixploc7
       linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.sn,b.hm,b.r4,u0,fit65.gap,band.cc,band.xx,band.mn,p1,q0,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,mixploc7]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc3]
   | skip =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc3:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,15000000020,2751133676,25026263,166320062,-392746786,15000010000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc4:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       norm_num[Line53.total,Line53.offset] at mixploc4
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,p1,q0,jn,ln,gn,gm,failure,fee,mixploc3,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc3,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i1]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,mixploc4,i0,i2]
       ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1790044105,1773050284,-1665436117,345977566,1030038372,-1376015833,-430725405,0,15000000020,2752031716,25034378,167221836,-388491912,15000000000,1170533,52536119,25133492⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc9:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n3,b.p10,b.p15,b.p16,b.sn,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,p1,q0,crs3,jn,ln,gn,gm,failure,fee,hpp,mixploc3,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n3,b.p9,b.p15,b.p16,b.sn,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,band.xx,p1,q0,crs3,jn,ln,gn,gm,failure,fee,hpp,mixploc3,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,mixploc9,i0,i1]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,hpp,mixploc9,i0,i1]
       ·linarith only[mfee,b.n0,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,fine256,mixploc9,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc8:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       linarith only[mfee,b.n0,b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,hpp,fine256,mixploc8]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
       norm_num[Line53.total,Line53.offset] at mixploc2
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,hpp,fine2048,mixploc2]
     ·rw[max_eq_right cut] at fee
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
       norm_num[Line53.total,Line53.offset] at exactp2
       have mixploc3:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,15000000020,2751133676,25026263,166320062,-392746786,15000010000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc4:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
       norm_num[Line53.total,Line53.offset] at mixploc4
       rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,pp,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc3,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,pp,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc3,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i1]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,mixploc4,i0,i2]
       ·linarith only[mfee,b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,gm,failure,fee,fine256,exactp2,mixploc4,i0]
      ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have big:512≤P:=by omega
       have mixploc3:=duo ⟨1790044105,1773050284,-1665436117,345977566,1030038372,-1376015833,-430725405,0,15000000020,2752031716,25034378,167221836,-388491912,15000000000,1170533,52536119,25133492⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_3⟩
       norm_num[Line53.total,Line53.offset] at mixploc3
       have mixploc9:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at mixploc9
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·linarith only[mfee,b.n0,b.n3,b.p9,b.p10,b.p15,b.ixn,b.r4,u0,p1,q0,crs3,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc3,i0,i1,i2,i3,i4]
       ·linarith only[mfee,b.n0,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,u0,band.xx,p1,q0,crs3,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc3,i0,i1,i2,i3]
       ·linarith only[mfee,b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc9,i0,i1]
       ·linarith only[mfee,b.n0,b.p9,b.p10,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,mixploc9,i0,i1,i2]
       ·linarith only[mfee,b.n0,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,mixploc9,i0]
      ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc8:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
       norm_num[Line53.total,Line53.offset] at mixploc8
       linarith only[mfee,b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,q0,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,mixploc8]
      ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
       have fine:=band.fine (by omega)
       have fine256:=band.fine256 (by omega)
       have fine2048:=band.fine2048 (by omega)
       have sup:1024≤P:=by omega
       have big:512≤P:=by omega
       have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
       norm_num[Line53.total,Line53.offset] at mixploc2
       linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc2]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,jt,jo,ln,lm,gn,failure,fee,cut]
