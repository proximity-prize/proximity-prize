import ProximityPrize.SubmissionBinaryLower.FreshG102464
import ProximityPrize.SubmissionBinaryLower.PointG25663
import ProximityPrize.SubmissionBinaryLower.PointG51263
import ProximityPrize.SubmissionBinaryLower.PointGOver51263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277380000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p0:=prices ⟨1379528681,1379528681,-1331708218,322538383,777461857,-637134172,-227833198,0,34394842,171948838,20000000,135916846,-416367200,2120,40790127,27310403,19030846⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨6484184,6495140,-6630655,1600477,3872598,-5472954,-1137902,0,188723,4594379,100000,676540,-2070099,109721,201757,134869,95385⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p1 hp⟩
  norm_num[Line53.total,Line53.offset] at q1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.op1,b.dn,b.un,b.ht,b.r0,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p0,p1,q0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,pp,ri,mn,band.cap,band.cc,band.xx,p0,p1,q1,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
     norm_num[Line53.total,Line53.offset] at exactp2
     linarith only[b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.ixn,b.r4,b.r6,u0,pp,mn,band.cap,band.cc,band.xx,p1,jn,lm,gn,failure,fee,exactp2]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have big:512≤P:=by omega
     have exactp0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,150000050,27732771,252280,1836973,-5336112,150000020,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG512_0_63⟩
     norm_num[Line53.total,Line53.offset] at exactp0
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,p1,jn,lm,gn,failure,fee,hpp,exactp0,i0,i1,i2,i3,i4]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.xx,p1,jn,lm,gn,failure,fee,hpp,exactp0,i0,i1,i2,i3]
     ·linarith only[b.n1,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,jt,lm,gn,failure,fee,hpp,larger0,i0,i1]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,p1,jn,jt,lm,gn,failure,fee,hpp,larger0,i0,i1,i2]
     ·linarith only[b.n1,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,jt,lm,gn,failure,fee,hpp,fine,larger0,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have sup:1024≤P:=by omega
     have big:512≤P:=by omega
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p1,jn,jt,lm,gn,failure,fee,hpp,larger0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have sup:1024≤P:=by omega
     have big:512≤P:=by omega
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     linarith only[b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,failure,fee,hpp,fine,larger0]
   ·rw[max_eq_right cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have exactp0:=prices ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_0_63⟩
     norm_num[Line53.total,Line53.offset] at exactp0
     have exactp1:=prices ⟨17362280,17910485,-16824201,4130575,9769975,-13899950,-2902990,0,150000050,27800049,252891,1633612,-5277808,150000020,509679,353967,241916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_1_63⟩
     norm_num[Line53.total,Line53.offset] at exactp1
     have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
     norm_num[Line53.total,Line53.offset] at exactp2
     have exactp3:=prices ⟨17755215,17779437,-16700224,4001361,9797170,-13797931,-2857967,0,443158,50,251036,2016585,-5223715,20,518724,335132,238164⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_3_63⟩
     norm_num[Line53.total,Line53.offset] at exactp3
     have exactp4:=prices ⟨17391835,17900628,-16814876,4061671,9831205,-13892276,-2923621,0,468509,18272143,252752,1680001,-5250657,20,508097,341868,243635⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_4_63⟩
     norm_num[Line53.total,Line53.offset] at exactp4
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.ht,b.ixn,b.r4,u0,pp,p1,jn,lm,gn,failure,fee,exactp0,exactp1,i0,i1,i2,i3,i4]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,pp,band.xx,p1,jn,lm,gn,failure,fee,exactp0,exactp1,i0,i1,i2,i3]
     ·linarith only[b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,jt,lm,gn,failure,fee,exactp2,exactp4,i0,i1]
     ·linarith only[b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,failure,fee,exactp2,exactp4,i0,i2]
     ·linarith only[b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,failure,fee,exactp2,exactp4,i0,i2]
     ·linarith only[b.n1,b.p9,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,failure,fee,exactp2,exactp3,i0,i2]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.r4,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,failure,fee,fine,exactp2,exactp3,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have big:512≤P:=by omega
     have exactp0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,150000050,27732771,252280,1836973,-5336112,150000020,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG512_0_63⟩
     norm_num[Line53.total,Line53.offset] at exactp0
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     have larger1:=prices ⟨1742962582,1788752893,-1680291050,406208947,982031467,-1388239815,-286055168,0,42396174,50,25256637,173991782,-524896339,20,51491535,34796292,23837931⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_1_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger1
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n1,b.p9,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,p1,jn,lm,gn,failure,fee,cut,hpp,exactp0,i0,i1,i2,i3,i4]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,band.xx,p1,jn,lm,gn,failure,fee,cut,hpp,exactp0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,u0,ri,le,band.cc,band.xx,band.mn,band.cap,p0,p1,q0,q1,jn,jt,jo,ln,lm,gn,gm,failure,fee,cut,hpp,fine,exactp0,larger0,larger1,i0,i1]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,u0,ri,le,band.cc,band.xx,band.mn,band.cap,p0,p1,q0,q1,jn,jt,jo,ln,lm,gn,gm,failure,fee,cut,hpp,fine,exactp0,larger0,larger1,i0,i1,i2]
     ·linarith only[b.n1,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,jt,lm,gn,failure,fee,hpp,fine,larger0,larger1,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have sup:1024≤P:=by omega
     have big:512≤P:=by omega
     have fresh0:=prices ⟨175236129,178562283,-167732601,39741740,98838880,-138580020,-27950396,0,1500000050,102810772,2521233,18873853,-53361966,1500000020,5321536,3704350,2329200⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshG1024_0_64 sup⟩
     norm_num[Line53.total,Line53.offset] at fresh0
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     have larger1:=prices ⟨1742962582,1788752893,-1680291050,406208947,982031467,-1388239815,-286055168,0,42396174,50,25256637,173991782,-524896339,20,51491535,34796292,23837931⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_1_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger1
     rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.ht,b.ixn,b.r4,u0,p1,jn,lm,gn,failure,fee,hpp,fresh0,larger0,i0,i1,i2,i3,i4]
     ·linarith only[b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.ha,b.r4,u0,band.cap,band.cc,band.xx,band.mn,p1,jn,lm,gn,failure,fee,hpp,larger0,larger1,i0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have sup:1024≤P:=by omega
     have big:512≤P:=by omega
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     have larger1:=prices ⟨1742962582,1788752893,-1680291050,406208947,982031467,-1388239815,-286055168,0,42396174,50,25256637,173991782,-524896339,20,51491535,34796292,23837931⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_1_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger1
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.ht,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,failure,fee,hpp,fine,larger0,larger1]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p9,b.p10,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p9,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,pp,mn,band.cap,band.cc,band.xx,p1,jt,jo,ln,lm,gn,failure,fee,cut]
