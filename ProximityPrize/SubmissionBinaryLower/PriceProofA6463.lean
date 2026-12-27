import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.JoinPrices73more4d135bd0
import ProximityPrize.SubmissionBinaryLower.LocalWide71PriceCaseG64y60x300r2
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofA6463x179



import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofA6463x266gen71br14



import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.PriceLiveA1024x142q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofA6463N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68

import ProximityPrize.SubmissionBinaryLower.LocalA64At2048x65
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01

import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (w:WitnessB72 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,_,pricesB,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have fresh0:=prices ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  constructor
  ·have pmin72:64≤(P:ℚ):=by exact_mod_cast (show (64:ℤ)≤P by omega)
   linarith only[gate.wr72,gate.cross15,fit65.high,fit65.variation,b.n0,b.n1,b.p9,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p1,pmin72,mv.sn,mv.ha]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0
   by_contra unit73
   have miss73:= (not_or.mp unit73).1
   apply miss73
   by_cases heq:P=64
   ·rcases band.layer64 heq with mid|mid|mid
    ·have sale691:=prices ⟨291864385,186452201,-289107809,85726490,151202451,-236912941,471332,0,75120652,172711449,4926981,14187282,-140864409,37053641,8947800,4148452,6175590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA64x68pbe0077f64c⟩
     norm_num[Line53.total,Line53.offset] at sale691
     have extra71x0:=prices ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalA64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalA64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     linarith only[b.tn,gate.short41b,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.cc,band.xx,fee,pp,mn,p2,dt0,du0,mid,sale691,extra71x0,extra71x1]
    ·linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,fit65.variation,band.mn,fee,pp,fresh0,mid]
    ·have pcast71:(P:ℚ)=64:=by exact_mod_cast heq
     have extra71x3:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
     norm_num[Line53.total,Line53.offset] at extra71x3
     have pcast72:(P:ℚ)=64:=by exact_mod_cast heq
     have extra72a77x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
     norm_num[Line53.total,Line53.offset] at extra72a77x0
     have extra72a77x1:=prices ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x151tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a77x1
     rcases band.sharp64 heq with extra73_0a0|extra73_0a1|extra73_0a2
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,mn,fresh0,db0,mid,extra71x3,pcast72,extra72a77x0,extra73_0a0]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,mn,fresh0,db0,mid,extra71x3,pcast72,extra72a77x0,extra72a77x1,extra73_0a1]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,mn,fresh0,db0,extra71x3,pcast72,extra72a77x0,extra72a77x1,extra73_0a2]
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
     have freshOffer73x10:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA128x68p7fe7469eb5⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x10
     have freshOffer73x11:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cLocalA64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x11
     have freshOffer73x13:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x13
     rcases band.price128 heq70 with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a1c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a2c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a3c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a4c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a5c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,smallJ,hpp,band.mn,extra71x0,extra71x1,u0,freshOffer73x13,extra73_0a6c0]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p2,hpp,priceA128x108q3,band.mn,extra71x1,u0,fresh0,freshOffer73x13,extra73_0a7c1]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p2,hpp,band.mn,extra71x1,u0,fresh0,fine,freshOffer73x10,freshOffer73x11,extra73_0a8]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq70
     have s70_cLocalA64At256x65_0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cLocalA64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at s70_cLocalA64At256x65_0
     have extra71x0:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     rcases band.p256 heq70 with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|extra73_0a6
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,band.mn,extra71x0,extra71x1,extra73_0a0c0]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,band.mn,extra71x0,extra71x1,extra73_0a1c1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,band.mn,extra71x0,extra71x1,extra73_0a2c1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,hpp,band.mn,extra71x0,extra71x1,extra73_0a3c0,extra73_0a3c2]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,s70_cLocalA64At256x65_0,band.mn,extra71x0,extra71x1,extra73_0a4c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,s70_cLocalA64At256x65_0,band.mn,extra71x0,extra71x1,extra73_0a5c0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,band.xx,fee,p1,p2,db0,smallJ,hpp,s70_cLocalA64At256x65_0,band.mn,extra71x0,extra71x1,extra73_0a6]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq70
     have extra72a102x0:=prices ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA512x68p9fc0872810⟩
     norm_num[Line53.total,Line53.offset] at extra72a102x0
     have special73:=prices ⟨1203194054513563335680,1203194054513563335680,-1654216438005960383104,490566397618663838720,857115552793981281280,-1347681950412645120000,0,0,435796180071011865165,2089857558546158740480,22987988932093532160,81113957492979421696,-800024953445284044350,214311452190166377060,50032562754714894860,21372023983669507420,35718575365027729510⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact A512New73⟩
     norm_num[Line53.total,Line53.offset] at special73
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,band.cc,band.xx,fee,db0,du0,smallJ,hpp,band.mn,extra72a102x0,b.n0,special73]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq70
     have priceA1024x142q3:=prices ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq70];exact cost70A1024x142q3⟩
     norm_num[Line53.total,Line53.offset] at priceA1024x142q3
     have qfine512:=band.fine512 (by omega)
     have qfine512:=band.fine512 (by omega)
     have extra72a107x0:=prices ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x119gen71br14 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a107x0
     rcases band.p1024 heq70 with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|extra73_0a1
     ·linarith only[fit65.size,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.tn,band.cc,band.xx,fee,p2,db0,du0,hpp,priceA1024x142q3,band.mn,p1,extra73_0a0c1]
     ·linarith only[fit65.size,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,band.cc,band.xx,fee,p2,db0,du0,hpp,priceA1024x142q3,qfine512,band.mn,extra72a107x0,extra73_0a1]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq70
     have over70:=band.fine2048 (by omega)
     exfalso
     apply (not_or.mp unit73).2
     refine ⟨?_,?_,?_⟩
     ·rcases band.mass2048x69 heq70 with extra73_0a0|extra73_0a1
      ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,miss73,extra73_0a0]
      ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,fit65.low,miss73,extra73_0a1]
     ·rcases band.mass2048x69 heq70 with extra73_0a0|extra73_0a1
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,extra73_0a0]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,extra73_0a1]
     ·rcases band.mass2048x69 heq70 with extra73_0a0|extra73_0a1
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,extra73_0a0]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p2,fresh1,band.mn,gate.cross15,gate.short41b,hpp,over70,extra73_0a1]
   ·by_cases heq70:P=128
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq70
     have extra72a115x0:=prices ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cashA128x68p7fe7469eb5⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x0
     have extra72a115x1:=prices ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩ ⟨by decide,by decide,by decide,by rw[heq70];rw[ite_eq_right (by decide)];exact cLocalA64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x1
     have extra72a115x2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a115x2
     rcases (band.envelope128 heq70).2.2 with extra73_0a0|extra73_0a1|extra73_0a2
     ·linarith only[bigY,extra73_0a0]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,bigY,hpp,band.mn,extra72a115x0,extra72a115x2,b.n0,extra73_0a1]
     ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,du0,fine,hpp,band.mn,extra72a115x0,extra72a115x1,extra72a115x2,b.n3,extra73_0a2]
    have ph70:256≤P:=by unfold Levels53 at lev;omega
    have hpp:(256:ℚ)≤P:=by exact_mod_cast ph70
    have over70:=band.fine256 ph70
    have extra72a119x0:=prices ⟨10000003000,9790651988,-9398112841,2791596085,4884608083,-7676203768,0,0,2374760707,120,139567346,10118507910,-4537440441,1176158931,285905269,151140755,196026487⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x119gen71br14 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a119x0
    have extra72a119x1:=prices ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x266gen71br14 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a119x1
    linarith only[gate.crossFour68,fit65.size,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,band.cc,band.xx,fee,mn,p2,db0,dt0,du0,bigY,hpp,over70,extra72a119x0,extra72a119x1]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·by_contra! contraA73
   obtain ⟨deny73_0,deny73_1,deny73_2,deny73_3,deny73_4,deny73_5,deny73_6,deny73_7⟩:=contraA73
   suffices (1387204070649856-4398279200*(x 1)-80038240*back-3046649318*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨     1286300809476992-4080424400*(x 1)-87101680*back-2577184851*(x 4)-2789394400*(x 5)+4978354149*(x 6)-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨     1387205366649856-4398279200*(x 1)-80038240*back-5478925358*(x 4)-5673928600*(x 5)+5315231162*(x 6)-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨     1202808589236608-3807119600*(x 1)-93175120*back-2173094689*(x 4)-3814346440*(x 5)+4687838271*(x 6)-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0) by
    rcases this with h|h|h|h
    ·exact (not_lt.mpr deny73_0) h
    ·exact (not_lt.mpr deny73_1) h
    ·exact (not_lt.mpr deny73_2) h
    ·exact (not_lt.mpr deny73_3) h
   have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    have locpi0:=prices ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At64x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    rcases band.layer64 heq with layer|layer|layer
    ·have extra72a132x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
     norm_num[Line53.total,Line53.offset] at extra72a132x0
     right;right;right
     linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cap,band.cc,band.xx,fee,pp,mn,jn,lm,gn,failure,locpi0,layer,extra72a132x0]
    ·left;linarith only[b.tn,b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,layer]
    ·rcases band.sharp64 heq with big|big|big
     ·rcases band.price64 heq with step710|step710|⟨step710,_,step711,step712⟩
      ·left
       linarith only[b.tn,gate.cross15,fit65.range,fit65.variation,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p2,jn,lm,gm,failure,hpp,locpi1,layer,step710]
      ·linarith only[big,step710]
      ·by_contra! nope71
       obtain ⟨no0,no1,no2,no3⟩:=nope71
       have extra72a145x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
       norm_num[Line53.total,Line53.offset] at extra72a145x0
       linarith only[fit65.den,u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,fresh0,jn,lm,gn,failure,hpp,locpi1,big,step712,extra72a145x0,no3]
     ·left;linarith only[b.tn,b.n0,b.p8,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,fit65.variation,mn,band.cc,band.xx,p1,fresh0,jt,jo,lm,gn,failure,fee,hpp,layer,big]
     ·have extra72a151x0:=prices ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x145tr9⟩
      norm_num[Line53.total,Line53.offset] at extra72a151x0
      have extra72a151x1:=prices ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x151tr1⟩
      norm_num[Line53.total,Line53.offset] at extra72a151x1
      right;right;right
      rcases band.envelope64 heq with cutHalf73x0|⟨cutHalf73x1c0,cutHalf73x1c1⟩|⟨cutHalf73x2c0,cutHalf73x2c1⟩|cutHalf73x3
      ·linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,failure,big,extra72a151x0,fit65.den,mv.un,b.p8,fresh0,cutHalf73x0]
      ·linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,failure,big,extra72a151x0,fit65.den,mv.un,b.p8,fresh0,cutHalf73x1c0]
      ·obtain ⟨cc73,xx73⟩:=band.cut64x73 heq
       have money73:=pricesB ⟨40979578859255115057885590436105856099673444048,40979578859255115057885590436105856099673444048,-139176617972496722615916846064710466135790816368,14475311248316126989739443914574776823595390812,55112997737932234318218979117780456244300017372,-69588308986248361307958423032355233067895408184,10449016039606792839542697059673502049384938364,0,34069780344872097864226705194637363602111960800,0,2492884960094763968894242762886529631730939160,-9598037432841473892321288880344024592583487852,-52387415310342466489080842702209467156131060508,16353494565538606974828818493425934529013741184,2875919724123987263002199117161157708399176887,0,2725582427589767829138136415570989088168956864⟩ ⟨by decide,by decide,by decide,by rw[heq];exact A64Trim73x0u14208b1n1c1p8⟩
       norm_num[Line53.total,Line53.offset] at money73
       linarith only[u0,b.n0,b.n3,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,fee,pp,jn,failure,extra72a151x0,extra72a151x1,b.p8,ln,gm,hpp,boost0,cutHalf73x2c1,deny73_6,deny73_7,cc73,money73,hpp]
      ·have money73:=prices ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact A64Other73x195c3b4m1⟩
       norm_num[Line53.total,Line53.offset] at money73
       linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,jn,lm,gn,failure,big,extra72a151x1,mv.un,cutHalf73x3,money73,hpp]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have freshOffer73x14:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x14
     by_contra! contra73
     obtain ⟨no0,no1,no2,no3⟩:=contra73
     linarith only[b.tn,gate.crossFour68,u0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,fee,jn,lm,gn,failure,hpp,i0,i1,i3,i4,extra71x0,mv.ht,freshOffer73x14,no3]
    ·have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0

     have extra72a170x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a170x0
     right;right;right
     have extra73_0:=(band.envelope128 heq).1 i0
     linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.tn,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,i0,i3,extra71x0,extra72a170x0,mv.un,extra73_0]
    ·have extra71x0:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have freshOffer73x14:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x14
     by_contra! contra73
     obtain ⟨no0,no1,no2,no3⟩:=contra73
     linarith only[b.tn,gate.crossFour68,u0,b.n1,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i0,i1,band.mn,extra71x0,mv.un,mv.ht,freshOffer73x14,no3]
    ·have sale690:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at sale690
     have extra72a179x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a179x0
     right;right;right
     rcases (band.envelope128 heq).2.1 with extra73_0a0|extra73_0a1|extra73_0a2|⟨extra73_0a3c0,extra73_0a3c1⟩
     ·linarith only[i0,extra73_0a0]
     ·linarith only[i1,extra73_0a1]
     ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,band.mn,extra72a179x0,extra73_0a2]
     ·rcases band.price128 heq with extra73_1a0|⟨extra73_1a1c0,extra73_1a1c1,extra73_1a1c2⟩|⟨extra73_1a2c0,extra73_1a2c1,extra73_1a2c2⟩|⟨extra73_1a3c0,extra73_1a3c1,extra73_1a3c2⟩|⟨extra73_1a4c0,extra73_1a4c1,extra73_1a4c2⟩|⟨extra73_1a5c0,extra73_1a5c1,extra73_1a5c2⟩|⟨extra73_1a6c0,extra73_1a6c1,extra73_1a6c2,extra73_1a6c3⟩|⟨extra73_1a7c0,extra73_1a7c1,extra73_1a7c2⟩|extra73_1a8
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,extra72a179x0,extra73_0a3c0,extra73_1a0]
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,extra72a179x0,extra73_0a3c0,extra73_1a1c0]
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,extra72a179x0,extra73_0a3c0,extra73_1a2c2]
      ·linarith only[extra73_0a3c0,extra73_1a3c1]
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,extra72a179x0,extra73_0a3c0,extra73_1a4c2]
      ·linarith only[extra73_0a3c0,extra73_1a5c1]
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,sale690,extra72a179x0,extra73_0a3c0,extra73_1a6c0,extra73_1a6c2]
      ·linarith only[u0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i1,sale690,extra72a179x0,extra73_0a3c0,extra73_1a7c1]
      ·linarith only[i1,extra73_1a8]
    ·have sale690:=prices ⟨343962956,255621738,-354081061,103463816,187146575,-290594391,0,0,87258919,354089061,5903619,17539234,-173526086,43413406,11471502,6370938,7235551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA128x68pdd6a721d8c⟩
     norm_num[Line53.total,Line53.offset] at sale690
     have extra71x0:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     by_contra! nope71
     obtain ⟨no0,no1,no2,no3⟩:=nope71
     have extra72a186x0:=prices ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofA6463x179⟩
     norm_num[Line53.total,Line53.offset] at extra72a186x0
     rcases band.price128 heq with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8
     ·linarith only[i0,extra73_0a0]
     ·linarith only[i0,extra73_0a1c0]
     ·linarith only[i0,extra73_0a2c0]
     ·linarith only[i0,extra73_0a3c0]
     ·linarith only[i0,extra73_0a4c0]
     ·linarith only[i0,extra73_0a5c0]
     ·linarith only[i0,extra73_0a6c0]
     ·linarith only[fit65.size,u0,b.n1,b.p8,b.p9,b.p15,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,i2,sale690,extra71x0,extra72a186x0,no3,mv.un,mv.ht,extra73_0a7c1]
     ·linarith only[i1,extra73_0a8]
    ·have priceA128x108q3:=prices ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cost70A128x108q3⟩
     norm_num[Line53.total,Line53.offset] at priceA128x108q3
     rcases band.middle128 heq with step710|step710|⟨step710,step711⟩
     ·right;right;right
      linarith only[b.dn,b.tn,b.un,b.r0,p1,failure,i0,step710]

     ·right;right;right
      rcases (band.envelope128 heq).2.2 with extra73_0a0|extra73_0a1|extra73_0a2
      ·linarith only[step710,extra73_0a0]
      ·linarith only[gate.cross15,fit65.variation,u0,b.n0,b.n1,b.p9,b.p15,b.p17,b.dn,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,priceA128x108q3,step710,band.mn,extra73_0a1]
      ·linarith only[gate.cross15,fit65.variation,u0,b.n0,b.n1,b.p9,b.p15,b.p17,b.dn,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,fine,priceA128x108q3,band.mn,extra73_0a2]
     ·by_contra! contra73
      obtain ⟨no0,no1,no2,no3⟩:=contra73
      linarith only[b.tn,gate.cross15,u0,b.n0,b.p9,b.p15,b.dn,b.ht,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,priceA128x108q3,band.mn,step710,step711,b.p17,no3]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have locpi0:=prices ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_0⟩
    norm_num[Line53.total,Line53.offset] at locpi0
    have locpi1:=prices ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalA64At256x65_1⟩
    norm_num[Line53.total,Line53.offset] at locpi1
    have ticket73x0:=prices ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact A256Other73x289c6b4m0⟩
    norm_num[Line53.total,Line53.offset] at ticket73x0
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have s70_cashA256x68p95f3ae9b55:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at s70_cashA256x68p95f3ae9b55
     right;right;right;linarith only[b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.sn,b.ha,fee,jn,lm,gn,failure,hpp,i0,i1,i3,i4,s70_cashA256x68p95f3ae9b55,b.n0,b.n3,u0,ticket73x0]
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
     by_contra! contra73
     obtain ⟨no0,no1,no2,no3⟩:=contra73
     linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,i0,i2,s70_cashA256x68p95f3ae9b55,band.mn,b.n3,ticket73x0,no3,no1]
    ·have s70_cashA256x68p95f3ae9b55:=prices ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashA256x68p95f3ae9b55⟩
     norm_num[Line53.total,Line53.offset] at s70_cashA256x68p95f3ae9b55
     by_contra! contra73
     obtain ⟨no0,no1,no2,no3⟩:=contra73
     linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,i0,i2,s70_cashA256x68p95f3ae9b55,band.mn,b.n3,ticket73x0,no3,no1]
    ·have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨30000003000,10182116803,-29999997000,8000,20091064901,-20091056901,0,883298192,2048360083,5000,1715912579,740547820,-12875021252,1518340946,679118502,2248206590,227595565⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofA6463x175⟩
     norm_num[Line53.total,Line53.offset] at extra71x0

     by_contra! nope72
     obtain ⟨no0,no1,no2,no3⟩:=nope72
     linarith only[b.tn,gate.crossFour68,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.r0,b.r3,band.cc,band.xx,fee,jn,gm,failure,hpp,locpi0,i0,extra71x0,band.mn,no3,mv.un,b.n3,ticket73x0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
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
     have special73:=prices ⟨1203194054513563335680,1203194054513563335680,-1654216438005960383104,490566397618663838720,857115552793981281280,-1347681950412645120000,0,0,435796180071011865165,2089857558546158740480,22987988932093532160,81113957492979421696,-800024953445284044350,214311452190166377060,50032562754714894860,21372023983669507420,35718575365027729510⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact A512New73⟩
     norm_num[Line53.total,Line53.offset] at special73
     rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4
     ·linarith only[higher,extra73_0a0c0]
     ·linarith only[u0,ri,b.n1,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fee,jn,ln,lm,gn,failure,hpp,extra71x0,band.mn,higher,mv.un,b.n3,special73,extra73_0a1c1]
     ·linarith only[gate.cross3,u0,ri,b.n1,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fee,p2,jn,lm,gn,failure,hpp,aff68_0,extra71x0,band.mn,qfine512,mv.un,mv.ht,extra73_0a2c0]
     ·linarith only[gate.cross3,u0,ri,b.n1,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fee,p2,jn,ln,lm,gn,failure,hpp,aff68_0,extra71x0,band.mn,qfine512,mv.un,extra73_0a3c0]
     ·linarith only[gate.cross3,u0,ri,b.n1,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,fee,p2,jn,ln,lm,gn,failure,hpp,aff68_0,extra71x0,band.mn,qfine512,mv.un,extra73_0a4]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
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
