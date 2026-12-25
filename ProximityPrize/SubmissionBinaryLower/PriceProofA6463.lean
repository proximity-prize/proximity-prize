import ProximityPrize.SubmissionBinaryLower.FreshA6464
import ProximityPrize.SubmissionBinaryLower.LocalA64At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalA64At128x65
import ProximityPrize.SubmissionBinaryLower.LocalA64At2048x65
import ProximityPrize.SubmissionBinaryLower.LocalA64At256x65
import ProximityPrize.SubmissionBinaryLower.LocalA64At512x65
import ProximityPrize.SubmissionBinaryLower.LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 hp⟩
  norm_num[Line53.total,Line53.offset] at p3
  have new0:=prices ⟨1854763867,1751466007,-1645016283,509656009,849557105,-726790410,0,0,502011540,50,24728868,349475005,-799087488,243344373,40247795,9911825,40557392⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA64_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at new0
  have fresh0:=prices ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨18568269,17508275,-16443695,5063789,8523645,-7329507,0,0,5088514,3612093,247198,3526531,-8030294,2462300,406732,82571,410380⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,fit65.high,fit65.variation,pp,mn,band.cc,p1,fee]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0
   linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p2,p3,crs3,new0,fresh2,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have locpi0:=prices ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    have locpi2:=prices ⟨1725229676,1794706506,-1685865437,608532641,784325943,-1392851564,-112748181,0,337606866,1602696667,25340531,146111763,-712422213,172419405,37982553,43158829,28734901⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_2⟩
    norm_num[Line53.total,Line53.offset] at locpi2
    rcases band.layer64 heq with layer|layer|layer
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.hm,b.r6,u0,pp,mn,band.cap,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,locpi0,layer]
    ·linarith only[b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,layer]
    ·rcases band.sharp64 heq with big|big|big
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,pp,mn,band.cc,p2,jn,lm,gn,gm,failure,fee,locpi1,layer,big]
     ·linarith only[b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,mn,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,hpp,layer,big]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r4,b.r6,u0,fit65.range,pp,mn,band.cc,band.xx,p2,fresh0,fresh1,jn,lm,gn,gm,failure,fee,locpi2,big]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have locpi0:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At128x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At128x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1,i3,i4]
    ·linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1,i3]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
    ·linarith only[b.n0,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.hm,b.ixn,b.r6,u0,fit65.low,fit65.range,band.cc,band.xx,band.mn,p2,crs3,jn,ln,gn,gm,failure,fee,hpp,fine,locpi0,i0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.n0,b.n3,b.p9,b.p15,b.p16,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,fit65.den,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,locpi1,i0,i1,i2,i3,i4]
    ·linarith only[b.n0,b.n3,b.p9,b.p15,b.p16,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.xx,p1,jn,ln,gn,gm,failure,fee,hpp,locpi0,locpi1,i0,i1,i2,i3]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.cc,band.xx,band.mn,jn,ln,gn,gm,failure,fee,hpp,locpi0,locpi1,i0,i1]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i2]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi0,i0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨1862931600,1748791500,-1642443400,496408000,860750500,-1357098500,0,0,454013300,5000,24691005,362235100,-803183250,222827600,46243500,20390300,37136300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At512x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    linarith only[b.n0,b.p8,b.p9,b.p11,b.p15,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,band.zn,jn,jo,ln,gm,failure,fee,hpp,locpi0]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At1024x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have locpi0:=prices ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At2048x65_0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.sn,b.ha,u0,fit65.low,fit65.range,band.cc,band.xx,band.mn,p2,crs3,fresh1,jn,ln,gn,gm,failure,fee,hpp,fine2048,locpi0]
  ·linarith only[b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p2,crs3,new0,fresh0,jt,ln,lm,gn,failure,fee]
  ·linarith only[b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r6,fit65.high,fit65.variation,pp,mn,band.cap,band.cc,p2,jt,jo,ln,lm,gn,failure,fee]
