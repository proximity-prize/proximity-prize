




import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofA6463x265


import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofA6463x183
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60

import ProximityPrize.SubmissionBinaryLower.PriceLiveA64x62q0N70

import ProximityPrize.SubmissionBinaryLower.PriceLiveA1024x142q3N70

import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofA6463N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshA6464
import ProximityPrize.SubmissionBinaryLower.LocalA64At2048x65
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.LocalA64At64x65
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  ·have pmin72:64≤(P:ℚ):=by exact_mod_cast (show (64:ℤ)≤P by omega)
   linarith only[gate.wr72,gate.cross15,fit65.high,fit65.variation,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p1,pmin72]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0; left
   by_cases heq:P=64
   ·rcases band.layer64 heq with mid|mid|mid
    ·have sale690:=prices ⟨1000003000,979067899,-939808584,282412467,485223910,-209214983,0,0,261340871,5000,13957234,20000006000,-454210866,127772589,26418689,9703629,21295415⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68p81a1510153⟩
     norm_num[Line53.total,Line53.offset] at sale690
     have sale691:=prices ⟨291864385,186452201,-289107809,85726490,151202451,-236912941,471332,0,75120652,172711449,4926981,14187282,-140864409,37053641,8947800,4148452,6175590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pbe0077f64c⟩
     norm_num[Line53.total,Line53.offset] at sale691
     have extra71x0:=prices ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalA64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalA64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     linarith only[b.tn,gate.short41b,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.cc,band.xx,fee,pp,mn,p2,dt0,du0,mid,sale691,extra71x0,extra71x1]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fit65.variation,band.mn,fee,pp,fresh0,mid]
    ·have priceA64x62q0:=prices ⟨325684818,318866636,-306076545,91834520,158181480,-250000000,0,0,86501948,232919401,4545955,20000006000,-148037307,42261808,8282343,3086555,7043618⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A64x62q0⟩
     norm_num[Line53.total,Line53.offset] at priceA64x62q0
     have pcast71:(P:ℚ)=64:=by exact_mod_cast heq
     have extra71x0:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalA64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1197589063,1008973608,-1202757534,342029668,634894335,-976908003,2984285,0,278904382,714577672,23202853,59152591,-585074977,140218744,38806904,26435584,23369774⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cost70A64x89q3⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     have extra71x3:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
     norm_num[Line53.total,Line53.offset] at extra71x3
     have pcast72:(P:ℚ)=64:=by exact_mod_cast heq
     have extra72a77x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
     norm_num[Line53.total,Line53.offset] at extra72a77x0
     have extra72a77x1:=prices ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x151tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a77x1
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,mn,fresh0,db0,mid,extra71x3,pcast72,extra72a77x0,extra72a77x1]
   have high:128≤P:=by unfold Levels53 at lev;omega
   have fine:=band.fine high
   rcases band.over128 lev high with smallJ|bigY
   ·have lev70:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases lev70 with heq70|heq70|heq70|heq70|heq70
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq70
     have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     have extra71x0:=prices ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cLocalA64At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,priceA128x108q3,band.mn,extra71x0,extra71x1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq70
     have s70_cLocalA64At256x65_0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cLocalA64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at s70_cLocalA64At256x65_0
     have extra71x0:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,s70_cLocalA64At256x65_0,band.mn,extra71x0,extra71x1]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq70
     have s70_cLocalA64At512x65_0:=prices ⟨1862931600,1748791500,-1642443400,496408000,860750500,-1357098500,0,0,454013300,5000,24691005,362235100,-803183250,222827600,46243500,20390300,37136300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cLocalA64At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at s70_cLocalA64At512x65_0
     have extra72a102x0:=prices ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA512x68p9fc0872810⟩
     norm_num[Line53.total,Line53.offset] at extra72a102x0
     have extra72a102x1:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a102x1
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.tn,band.cc,band.xx,fee,p1,db0,du0,smallJ,hpp,s70_cLocalA64At512x65_0,band.mn,extra72a102x0,extra72a102x1]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq70
     have priceA1024x142q3:=prices ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cost70A1024x142q3⟩
     norm_num[Line53.total,Line53.offset] at priceA1024x142q3
     have qfine512:=band.fine512 (by omega)
     have qfine512:=band.fine512 (by omega)
     have extra72a107x0:=prices ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x119gen71br14 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a107x0
     linarith only[fit65.size,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.tn,band.cc,band.xx,fee,p2,db0,du0,hpp,priceA1024x142q3,qfine512,band.mn,extra72a107x0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq70
     have over70:=band.fine2048 (by omega)
     linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,b.p17,b.n0,b.r0,b.r4,b.ht,b.ha,b.hb,b.sn,band.cap,mn,db0,dt0,du0,ix0]
   ·by_cases heq70:P=128
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq70
     have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     have extra72a115x0:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA128x68p7fe7469eb5⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x0
     have extra72a115x1:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cLocalA64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x1
     have extra72a115x2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x2
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,fine,bigY,hpp,band.mn,extra72a115x0,extra72a115x1,extra72a115x2]
    have ph70:256≤P:=by unfold Levels53 at lev;omega
    have hpp:(256:ℚ)≤P:=by exact_mod_cast ph70
    have over70:=band.fine256 ph70
    have extra72a119x0:=prices ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x119gen71br14 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a119x0
    have extra72a119x1:=prices ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x266gen71br14 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a119x1
    linarith only[gate.crossFour68,fit65.size,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,band.cc,band.xx,fee,mn,p2,db0,dt0,du0,bigY,hpp,over70,extra72a119x0,extra72a119x1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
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
    ·have extra72a132x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
     norm_num[Line53.total,Line53.offset] at extra72a132x0
     right;right;right
     linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cap,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,locpi0,layer,extra72a132x0]
    ·left;linarith only[b.tn,b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,layer]
    ·rcases band.sharp64 heq with big|big|big
     ·have sale690:=prices ⟨291864385,186452201,-289107809,85726490,151202451,-236912941,471332,0,75120652,172711449,4926981,14187282,-140864409,37053641,8947800,4148452,6175590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pbe0077f64c⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have priceA64x89q3:=prices ⟨1197589063,1008973608,-1202757534,342029668,634894335,-976908003,2984285,0,278904382,714577672,23202853,59152591,-585074977,140218744,38806904,26435584,23369774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A64x89q3⟩
      norm_num[Line53.total,Line53.offset] at priceA64x89q3
      rcases band.price64 heq with step710|step710|⟨step710,_,step711,step712⟩
      ·left
       linarith only[b.tn,gate.cross15,fit65.range,fit65.variation,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p2,jn,lm,gm,failure,hpp,locpi1,layer,step710]
      ·linarith only[big,step710]
      ·by_contra! nope71
       obtain ⟨no0,no1,no2,no3⟩:=nope71
       have extra72a145x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
       norm_num[Line53.total,Line53.offset] at extra72a145x0
       linarith only[fit65.den,u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,fresh0,jn,lm,gn,failure,hpp,locpi1,big,step712,extra72a145x0,no3]
     ·left;linarith only[b.tn,b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,mn,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,hpp,layer,big]
     ·have aff68_0:=prices ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pc3cb81c612⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have priceA64x89q3:=prices ⟨1197589063,1008973608,-1202757534,342029668,634894335,-976908003,2984285,0,278904382,714577672,23202853,59152591,-585074977,140218744,38806904,26435584,23369774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A64x89q3⟩
      norm_num[Line53.total,Line53.offset] at priceA64x89q3
      have extra72a151x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
      norm_num[Line53.total,Line53.offset] at extra72a151x0
      have extra72a151x1:=prices ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x151tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a151x1
      right;right;right
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,big,priceA64x89q3,extra72a151x0,extra72a151x1]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have locpi0:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At128x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At128x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;left
     linarith only[b.tn,gate.crossFour68,fit65.high,u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,p2,jn,lm,gn,failure,hpp,i0,i1,i3,i4,extra71x0]
    ·have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0

     have extra72a170x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a170x0
     right;right;right
     linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,i0,i1,i3,extra71x0,extra72a170x0]
    ·have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;left
     linarith only[b.tn,gate.crossFour68,fit65.high,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,i0,i1,band.mn,extra71x0]
    ·have sale690:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at sale690
     have extra72a179x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a179x0
     right;right;right
     linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i1,i2,sale690,band.mn,extra72a179x0]
    ·have sale690:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at sale690
     have extra71x0:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     by_contra! nope71
     obtain ⟨no0,no1,no2,no3⟩:=nope71
     have extra72a186x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a186x0
     linarith only[fit65.size,u0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,i2,sale690,extra71x0,extra72a186x0,no3]
    ·have aff68_0:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68p7fe7469eb5⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     rcases band.middle128 heq with step710|step710|⟨step710,step711⟩
     ·right;right;right
      linarith only[b.dn,b.tn,b.un,b.r0,p1,failure,i0,step710]

     ·right;right;right
      linarith only[b.tn,gate.cross15,fit65.variation,u0,b.n0,b.n1,b.p9,b.p15,b.p17,b.dn,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,fine,priceA128x108q3,step710,band.mn]
     ·right;left
      linarith only[b.tn,gate.cross15,u0,b.n0,b.p9,b.p11,b.p15,b.p16,b.dn,b.ht,b.ixn,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,aff68_0,priceA128x108q3,band.mn,step710,step711]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have s70_cashA256x68p95f3ae9b55:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at s70_cashA256x68p95f3ae9b55
     right;right;right;linarith only[b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.ha,b.r4,fee,jn,lm,gn,failure,hpp,locpi1,i0,i1,i3,i4,gate.short41b,s70_cashA256x68p95f3ae9b55,b.p9,b.p16,b.p17,b.n0,b.n3,b.r0,b.r6,b.ht,b.hb,b.ixn,band.cc,band.cap,band.xx,band.mn,mn,jt,jo,ln,gm]
    ·have extra71x0:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     by_contra! nope71
     obtain ⟨no0,no1,no2,no3⟩:=nope71
     linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,locpi1,i0,i1,i3,extra71x0,no1,no3]
    ·have aff68_0:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,locpi1,i0,i1,aff68_0,band.mn]
    ·have sale690:=prices ⟨331860259,259658113,-357899620,102561443,191191208,-293736650,0,0,88673316,512590971,5960751,8877868,-175504765,44216482,11076231,6888295,7369397⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68pb8f338b50f⟩
     norm_num[Line53.total,Line53.offset] at sale690
     right;left
     linarith only[b.tn,gate.crossFour68,fit65.high,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,i0,i2,sale690,band.mn]
    ·have s70_cashA256x68p95f3ae9b55:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at s70_cashA256x68p95f3ae9b55
     right;left
     linarith only[b.tn,gate.cross15,fit65.high,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,i0,i2,s70_cashA256x68p95f3ae9b55,band.mn]
    ·have s70_cashA256x68p95f3ae9b55:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at s70_cashA256x68p95f3ae9b55
     right;left
     linarith only[b.tn,gate.cross15,fit65.high,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,i0,i2,s70_cashA256x68p95f3ae9b55,band.mn]
    ·have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨30000003000,10182116803,-29999997000,8000,20091064901,-20091056901,0,883298192,2048360083,5000,1715912579,740547820,-12875021252,1518340946,679118502,2248206590,227595565⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofA6463x175⟩
     norm_num[Line53.total,Line53.offset] at extra71x0

     by_contra! nope72
     obtain ⟨no0,no1,no2,no3⟩:=nope72
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,hpp,fine256,locpi0,i0,extra71x0,band.mn,no0,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨1862931600,1748791500,-1642443400,496408000,860750500,-1357098500,0,0,454013300,5000,24691005,362235100,-803183250,222827600,46243500,20390300,37136300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At512x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have aff68_0:=prices ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA512x68p9fc0872810⟩
    norm_num[Line53.total,Line53.offset] at aff68_0
    have extra71x0:=prices ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofA6463x183⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    right;right;right
    rcases band.p512 heq with ⟨y72,joint72,z72,cr72,xr72⟩|rest72
    ·have feeA72:=prices ⟨31020188877,28671698368,-32674994521,9252307227,17420862983,-26673169809,0,0,7098620893,40000000120,589436765,1624199126,-15963209875,11146319472,1091229008,855541381,602111327⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x292tA5r1⟩
     norm_num[Line53.total,Line53.offset] at feeA72
     linarith only[u0,ri,b.n1,b.n3,b.p8,b.p10,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r0,fee,jn,jt,lm,gn,failure,hpp,extra71x0,feeA72,joint72,cr72,xr72,z72,y72]
    ·have higher:2048≤x 15-2*x 19:=by rcases rest72 with ⟨a,_,_⟩|⟨a,_⟩|⟨a,_,_⟩|a <;> linarith only[a]
     have qfine512:=band.fine512 (by omega)
     linarith only[gate.cross3,u0,ri,b.n1,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fee,p2,jn,ln,lm,gn,gm,failure,hpp,aff68_0,extra71x0,band.mn,qfine512,higher]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18639843,17484404,-16421113,4946886,8621966,-13568252,0,0,4505203,50,246860,3638874,-8037976,2213976,464825,214595,368996⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At1024x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    rcases band.p1024 heq with ⟨lowY,lowJ,lowZ,lowC,lowX⟩|bigY
    ·have priceA1024x142q3:=prices ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A1024x142q3⟩
     norm_num[Line53.total,Line53.offset] at priceA1024x142q3
     right;right;right;linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ht,b.hb,b.r4,b.r6,u0,fee,p2,jn,lm,gn,failure,hpp,lowY,lowJ,lowC,lowX,gate.cross15,priceA1024x142q3,b.p10,b.p17,b.n3,b.r0,b.tn,b.un,b.ha,b.ixn,band.cc,band.cap,band.xx,band.mn,mn,jt,jo,ln,gm]
    ·have qfine512:=band.fine512 (by omega)
     have extra71x0:=prices ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cost70A1024x142q3⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     by_contra! nope71
     obtain ⟨no0,no1,no2,no3⟩:=nope71
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,bigY,band.mn,qfine512,extra71x0,no0,no1,no3]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have locpi0:=prices ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalA64At2048x65_0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have extra72a265x0:=prices ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x265 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a265x0
    right;right;right
    linarith only[b.tn,fit65.size,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,hpp,fine2048,locpi0,band.mn,extra72a265x0]
  ·have extra72a266x0:=prices ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x266gen71br14 (by omega)⟩
   norm_num[Line53.total,Line53.offset] at extra72a266x0
   linarith only[gate.crossFour68,fit65.range,b.n0,b.n3,b.p8,b.p9,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,pp,mn,fresh0,lm,gn,failure,extra72a266x0]
