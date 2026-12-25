import ProximityPrize.SubmissionBinaryLower.Price65
import ProximityPrize.SubmissionBinaryLower.SharpG256r106
import ProximityPrize.SubmissionBinaryLower.SharpG512r121
import ProximityPrize.SubmissionBinaryLower.SharpG1024r137
import ProximityPrize.SubmissionBinaryLower.SharpG1024r138
import ProximityPrize.SubmissionBinaryLower.SharpG1024r80
import ProximityPrize.SubmissionBinaryLower.SharpG2048r147
import ProximityPrize.SubmissionBinaryLower.SharpG256r108
import ProximityPrize.SubmissionBinaryLower.SharpG256r60
import ProximityPrize.SubmissionBinaryLower.SharpG512r123
import ProximityPrize.SubmissionBinaryLower.SharpG512r124
import ProximityPrize.SubmissionBinaryLower.SharpG512r125
import ProximityPrize.SubmissionBinaryLower.SharpG512r69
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
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price65 (gap65 x) (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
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
  intro j l g jn jt jo ln lm gn gm failure alt65
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have exactp2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
     norm_num[Line53.total,Line53.offset] at exactp2
     have row65:=prices ⟨100000060,91386937,-86143910,18605667,52570776,-23311989,-14265374,4,2032723,25150223,1294980,9176835,-27818935,10,2683066,550439,1715050⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG256r60⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[hpp,band.cap,mn,b.tn,b.p9,jn,b.op1,b.p8,exactp2,b.bn,row65,b.dn,band.xx,b.p10,b.ha,failure,gn,b.n1,band.cc,b.p16,fee,b.p15,lm,b.p11,b.sn,p1,pp,u0,b.r6]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have big:512≤P:=by omega
     have exactp0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,150000050,27732771,252280,1836973,-5336112,150000020,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG512_0_63⟩
     norm_num[Line53.total,Line53.offset] at exactp0
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·have row65:=prices ⟨100000060,100000060,-289868243,56667552,159978054,-216645406,-43332508,4,1200000005,501298611,3941506,31292774,-84487462,10,7998641,1833747,5221307⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG512r69⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,row65,jn,b.p8,b.op1,b.n1,band.mn,b.ha,b.p16,b.n0,b.p10,b.p15,b.sn,b.n3,hpp,fee,failure,b.p14,i3,b.p11,gn,b.p9,u0,b.tn,b.bn,b.r6,b.dn,i1,i4]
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
     have row65:=prices ⟨100000060,100000060,-264896448,56779765,162081584,-218861149,-43220295,4,5863005,0,3981820,37165709,-85684060,10,8190421,1976142,5238348⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG1024r80⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[hpp,b.p9,band.mn,b.p10,b.p15,b.p16,b.ha,b.r6,b.n0,b.dn,b.op1,b.p14,failure,u0,b.n3,b.p17,hpp,b.tn,fee,jn,row65,band.xx,b.bn,band.cc,b.sn,gn,b.p11,b.n1]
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
     ·unfold gap65 at alt65
      linarith only[b.hz,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.s,b.op1,b.dn,b.sn,b.ha,b.hm,u0,fee,pp,mn,jn,lm,gn,failure,exactp0,i0,i1,i3,i4,alt65]
     ·unfold gap65 at alt65
      linarith only[b.n0,pp,i1,jn,fee,b.p11,b.p9,u0,band.xx,alt65,gn,lm,i3,b.hm,b.p8,b.p17,b.sn,b.tn,b.dn,b.n3,i0,b.n1,i2,b.p15,exactp0,b.short39]
     ·unfold gap65 at alt65
      have row65:=prices ⟨100000060,100000060,-113163361,24732126,68764415,-93496341,-19165140,4,2748511,129211810,1701011,14622368,-36105300,10,3391530,666885,2282069⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG256r106⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[i0,b.n1,b.hz,lm,fee,i1,u0,alt65,band.cc,b.p15,b.op3,band.xx,gn,b.n0,b.p11,b.r0,b.bn,b.p10,mn,b.p9,failure,jn,b.p8,pp,b.s,row65]
     ·linarith only[b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p1,jn,lm,gn,failure,fee,exactp2,exactp4,i0,i2]
     ·have row65:=prices ⟨100000060,100000060,-96760961,23271946,56671214,-79942960,-16584250,4,2649433,59886001,1454425,10028590,-30410032,10,3045558,1929909,1382019⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG256r108⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,b.p11,band.cc,b.n0,crs3,b.sn,fee,gn,jn,b.bn,b.ha,b.p8,mn,b.hb,b.p17,b.n1,pp,i0,failure,u0,b.p9,band.xx,i2,b.p15,lm,b.hz,b.s,row65]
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
     ·unfold gap65 at alt65
      have row65:=prices ⟨100000060,100000060,-335821624,56545806,160393718,-216939324,-43454254,4,1200000005,547539300,3946933,58469772,-84869527,10,8139738,1735695,5233732⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG512r121⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[row65,gn,b.p15,hpp,i0,b.hm,i4,i3,b.p10,b.p11,b.n1,b.hz,b.p8,b.n3,b.n0,u0,b.p9,alt65,b.dn,jn,lm,fee,b.op1,b.sn,i1,i2,b.tn]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.ht,b.ixn,b.r4,u0,band.xx,p1,jn,lm,gn,failure,fee,cut,hpp,exactp0,i0,i1,i2,i3]
     ·have row65:=prices ⟨100000060,100000060,-275777547,58587470,145054546,-203641817,-41412590,4,6593841,329662339,3704916,27172927,-78241241,10,7884710,5214358,3451047⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG512r123⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,band.cc,b.sn,hpp,b.tn,i1,b.p9,larger0,b.p11,band.mn,fee,jn,row65,u0,b.n0,b.bn,failure,b.ha,b.dn,b.n3,b.p8,gn,band.xx,b.p15,b.n1,b.p10,b.op3,i0]
     ·have row65:=prices ⟨100000060,100000060,-99269765,23705789,58310465,-82016054,-16686768,4,2618871,42806712,1492142,10166764,-31389438,10,3114902,2142735,1390562⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG512r124⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,row65,i0,jn,b.p17,b.n1,gn,b.ha,fee,b.dn,b.p15,b.p10,hpp,b.bn,i1,b.n0,failure,b.op3,b.tn,b.p8,lm,i2,band.cc,b.p11,u0,b.n3,b.sn,band.xx]
     ·have row65:=prices ⟨100000060,100000060,-98466049,25195633,57487985,-82683418,-17120969,4,1416958,-1200000000,1392794,9467359,-28756574,10,3148319,2359531,1280524⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG512r125⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,b.n1,b.p15,b.tn,i0,jn,band.mn,b.p8,b.n0,gn,b.dn,b.hz,b.op1,fee,u0,q1,failure,b.p17,band.cc,hpp,row65,b.p11,b.p9,b.p10,band.xx,b.r4,lm]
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
     ·have row65:=prices ⟨100000060,111763422,-397297400,58550769,146057021,-204607590,-41449291,4,1200000005,511577853,3722487,27807039,-78738033,10,7837268,5434035,3454106⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG1024r137⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,b.p15,i1,b.hb,failure,jn,b.p11,b.s,b.p8,b.n3,u0,b.bn,b.op3,b.p10,gn,i3,b.n0,row65,b.ha,i0,b.sn,i2,b.n1,b.p17,hpp,fee,i4,lm]
     ·have row65:=prices ⟨100000060,100000060,-101899237,25819938,59699993,-85519731,-17511970,4,2098020,-1200000000,1444395,9850199,-31272948,10,3301029,2490866,1313107⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpG1024r138⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[hpp,b.tn,fee,gn,b.op1,hpp,failure,band.cc,b.p15,row65,b.p11,band.xx,b.p10,i0,q1,jn,larger0,b.bn,lm,b.n1,p1,b.p8,band.mn,b.n0,b.sn,b.ha,u0,b.hb]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have sup:1024≤P:=by omega
     have big:512≤P:=by omega
     have larger0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger0
     have larger1:=prices ⟨1742962582,1788752893,-1680291050,406208947,982031467,-1388239815,-286055168,0,42396174,50,25256637,173991782,-524896339,20,51491535,34796292,23837931⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_1_63 big⟩
     norm_num[Line53.total,Line53.offset] at larger1
     have row65:=prices ⟨100000060,100000060,-243403486,59146363,143284103,-202430266,-40853697,4,6028500,-1200000000,3571384,26287928,-77069914,10,7839550,5681697,3258251⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpG2048r147 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[hpp,b.tn,b.dn,gn,row65,jn,b.n0,b.n1,b.n3,q1,fee,b.p10,band.mn,b.bn,b.ha,band.cc,b.p17,b.p15,b.sn,b.p8,b.p14,hpp,b.p9,b.p11,band.xx,u0,b.op3,failure]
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
