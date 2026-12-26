import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofE6463x88y0r5
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x169y0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x239
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.PayF128L70N3
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofP6463N0
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N4
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 27000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short67:1000*x 1+1268*(2*x 4+x 5)≤314308000+1186*x 6) (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<280606000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p0:=prices ⟨1435187905,1418135201,-1331614180,328356080,771644160,-498200764,-103206010,0,229413410,0,20000000,262491137,-544513445,2120,34649176,6146917,12915938⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have fresh0:=prices ⟨186878661,174679378,-164059230,38677442,96880393,-69617485,-9998628,0,31514509,32775786,2466274,37147963,-70269260,4741,4436303,0,1750803⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[gate.short41b,gate.cross15,gate.crossFour68,b.n0,b.n1,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,pp,mn,p1,qfine128,extra71x0]
   ·rw[max_eq_right cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[gate.short41b,gate.cross15,gate.crossFour68,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cc,fee,pp,mn,p1,qfine128,extra71x0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have cost70:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine128:=band.fine (by omega)
     have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,-1147651343,22252393467,-21104726124,-1147659343,0,1864944459,5000,1601268140,13942260869,-12037470168,100,702463411,1641301515,143457266⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x170⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨10000003000,9790651988,-9398112841,2111823569,5564380600,-3751021171,-435316256,0,1805253344,120,139567346,10240736040,-4113875264,10,276279973,0,100291852⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x66y0r11⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fee,pp,mn,p1,cost70,qfine128,extra71x0,extra71x1,extra71x2]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p17,b.dn,band.cc,band.xx,fee,fresh1,dt0,du0,hpp,cost70,band.mn,qfine256,extra71x0,extra71x1]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
     norm_num[Line53.total,Line53.offset] at cost70
     have qfine512:=band.fine512 (by omega)
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at cost70
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,fee,p1,band.mn,cost70,hpp,fine2,band.xx]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine3:=band.fine2048 (by omega)
     linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,band.cc,band.xx,fee,p1,fresh1,band.mn,hpp,fine3]
   ·rw[max_eq_right cut] at fee
    rcases band.over128 lev hp with smallJ|bigY
    ·have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases levels with heq|heq|heq|heq|heq
     ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
      have cost70:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
      norm_num[Line53.total,Line53.offset] at cost70
      linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,fit65.range,band.cc,band.xx,pp,fee,mn,p1,fresh2,cut,smallJ,cost70,hpp,band.mn]
     ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
      have cost70:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have extra71x0:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      linarith only[ri,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,band.xx,fee,p1,smallJ,hpp,cost70,band.mn,extra71x0]
     ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
      have cost70:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at cost70
      have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x100⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.tn,b.un,band.cc,band.xx,fee,db0,cut,smallJ,hpp,band.mn,qfine512,extra71x0,extra71x1,extra71x2]
     ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
      have cost70:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
      norm_num[Line53.total,Line53.offset] at cost70
      linarith only[b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,gate.short41b,band.cc,band.xx,fee,p1,cut,smallJ,band.mn,cost70,hpp]
     ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
      have fine3:=band.fine2048 (by omega)
      linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.short41b,band.cc,band.xx,fee,p1,fresh1,cut,band.mn,hpp,fine3]
    ·linarith only[gate.short41b,band.cap,band.cc,band.xx,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.mn,fee,pp,p1,fresh2,cut,bigY]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine hp
    have paid70x0:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨20314805,30000,-71014182,2570308,50143562,-52706849,-3378860,0,6101705,161207508,2921775,19141498,-29212719,10000,1886313,3001562,422359⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128L70x1389x0⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    have paid70x2:=prices ⟨89762354,30000,-106792184,13265585,79443206,-92701770,-6206020,0,12101100,70289379,3917246,24099855,-49948094,10000,3877195,3724916,775752⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128L70x1430x0⟩
    norm_num[Line53.total,Line53.offset] at paid70x2
    have paid70x3:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
    norm_num[Line53.total,Line53.offset] at paid70x3
    have paid70x4:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
    norm_num[Line53.total,Line53.offset] at paid70x4
    have paid70x5:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
    norm_num[Line53.total,Line53.offset] at paid70x5
    have paid70x6:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
    norm_num[Line53.total,Line53.offset] at paid70x6
    have lowF:x 15-2*x 19≤512 → ((x 15-2*x 19=256 ∧ joint≤1 ∧ (x 18-x 19)/2=0 ∧ cr≤0 ∧ xr≤0) ∨ (x 15-2*x 19=512 ∧ joint≤128 ∧ (x 18-x 19)/2=0 ∧ cr≤0)):=by
     intro hy
     rcases band.p128 heq with a|⟨e,t,cz,cc⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|e
     ·exact .inl a
     ·exact .inr ⟨e,(band.envelope128 heq).1 e,cz,cc⟩
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e3,e4,band.cc,band.xx,band.mn,hpp]
      ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e3,band.cc,band.mn,hpp]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,paid70x1,e0,e1,e2,band.mn,hpp,b.p14]
     ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,band.cc,band.xx,u0,fee,jn,lm,gn,failure,paid70x4,paid70x1,e0,e2,e3,band.mn,hpp,b.p14,gm]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·right;right;right;linarith only[jo,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,paid70x4,paid70x1,e1,e2,band.mn,hpp,b.p14]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,gm,failure,paid70x4,paid70x1,paid70x2,bHigh,band.mn,hpp,b.n3,b.p14]
     ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,gm,failure,fine,paid70x4,paid70x2,e0,band.mn,hpp,b.n3,b.p14]
    ·rw[max_eq_right cut] at fee
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       right;right;right
       linarith only[u0,ri,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,fee,mn,jn,lm,gn,failure,hpp,e0,e1,e3,e4,extra71x0,extra71x1]
      ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       right;right;right
       linarith only[u0,ri,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,e0,e1,e2,e3,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,ri,b.n0,b.n3,b.p9,b.p10,b.p13,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gn,failure,hpp,paid70x0,e0,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,ri,b.n0,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,e0,e1,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gn,failure,hpp,paid70x0,e0,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,paid70x0,paid70x4,paid70x6,e0,e1,e2,extra71x0]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gm,failure,hpp,paid70x0,paid70x4,paid70x6,e0,e2,extra71x0]
     ·have extra71x0:=prices ⟨18165849290,17343362987,-19999997000,4159282992,12175283068,-11700626022,-1336941810,0,2866255865,20000000120,358006478,548839047,-8417002416,20000000010,638072894,283726417,167117726⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x158p0r5⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      right;right;right
      linarith only[u0,b.n0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,paid70x0,paid70x4,paid70x6,e0,e3,extra71x0,extra71x1,extra71x2]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       right;right;right
       linarith only[u0,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gm,failure,hpp,paid70x0,paid70x4,paid70x5,e2,e1,extra71x0,extra71x1]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       right;right;right
       linarith only[u0,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.r0,b.r3,band.cc,band.xx,fee,mn,jn,lm,gm,failure,hpp,paid70x0,paid70x3,paid70x4,paid70x5,bHigh,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,ri,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,lm,gn,failure,hpp,fine,paid70x3,e0,extra71x0,extra71x1]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256L70x1480x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,extra71x0,extra71x1]
     ·right;left;linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p17,b.dn,b.sn,b.ha,b.hb,b.hm,fit65.high,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,hpp,paid70x1,e0,e1,band.mn,b.n3,gm]
     ·right;left;linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p14,b.p15,b.p17,b.sn,b.ha,b.r4,fit65.high,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,paid70x1,e0,e2,band.mn,b.n3]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,e0,e2,extra71x0,extra71x1]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,fine256,paid70x0,e0,extra71x0,extra71x1,no3]
    ·rw[max_eq_right cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      right;right;right
      linarith only[u0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x1,extra71x2]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      right;right;right
      linarith only[u0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,extra71x0,extra71x1,extra71x2]
     ·right;left;linarith only[b.n0,b.n1,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.high,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,cut,band.mn,hpp,paid70x1,e0,e1,b.n3,b.p14]
     ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.sn,b.ha,b.r4,fit65.high,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,cut,band.mn,hpp,paid70x1,e0,e2,b.n3,b.p14]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      right;right;right
      linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e2,band.mn,extra71x0,extra71x1,extra71x2]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      right;right;right
      linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e2,band.mn,extra71x0,extra71x1,extra71x2]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x2
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,fine256,paid70x0,e0,band.mn,extra71x0,extra71x1,extra71x2,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p04c170f886⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    have paid70x2:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
    norm_num[Line53.total,Line53.offset] at paid70x2
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·right;right;right;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·right;right;right;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,paid70x2,e0,e1,band.xx,b.p14]
     ·right;right;right;linarith only[jo,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.bn,b.tn,b.un,b.sn,b.ha,b.hm,b.r0,b.r6,fit65.range,band.cc,fee,jn,lm,gn,gm,failure,paid70x2,e0,e1,band.xx,band.mn,hpp,b.n0]
     ·have qfine512:=band.fine512 (by omega)
      right;left
      linarith only[fit65.high,u0,b.n0,b.n1,b.p9,b.p13,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,p1,jn,lm,gn,failure,hpp,paid70x2,e0,band.mn,qfine512]
    ·rw[max_eq_right cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·right;left;linarith only[b.n0,b.n1,b.p14,b.p15,b.bn,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,paid70x2,paid70x0,e0,e1,e3,e4,band.cc,band.xx,band.mn,b.n3]
     ·right;left;linarith only[b.n0,b.n1,b.p15,b.bn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,paid70x2,paid70x0,e0,e1,e2,e3,band.cc,band.mn,b.n3,b.p14]
     ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.sn,b.ha,b.hm,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,paid70x2,paid70x0,e0,e1,b.n3,b.p14]
     ·have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,e0,e1,qfine512,extra71x0,extra71x1]
     ·have qfine512:=band.fine512 (by omega)
      right;left
      linarith only[gate.cross15,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.ht,b.r3,b.r4,band.cc,band.xx,fee,p1,jn,lm,gn,failure,hpp,paid70x1,paid70x2,e0,band.mn,qfine512]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024L70x1521x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    have paid70x1:=prices ⟨1482516838,986937068,-1382657717,307496525,827198958,-1134688463,-98966257,0,2000000020,2000000010,23109089,154114030,-574647185,9919,39495863,15182756,12370782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024t69⟩
    norm_num[Line53.total,Line53.offset] at paid70x1
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x0:=prices ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x239⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gm,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x1]
     ·right;left;linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.tn,b.sn,b.ha,fit65.range,fit65.variation,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,paid70x0,e0,band.mn,b.n0,b.n3]
    ·rw[max_eq_right cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x0:=prices ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x239⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x1
      right;right;right
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,fee,jn,lm,gm,failure,hpp,paid70x1,cut,e0,e1,e3,e4,extra71x0,extra71x1]
     ·right;left;linarith only[b.p9,b.p10,b.p15,b.bn,b.tn,b.sn,b.ha,b.hm,fit65.range,fit65.variation,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,fine256,paid70x0,e0,b.n0,b.n3,b.p14]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have paid70x0:=prices ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF2048L70x1529x1⟩
    norm_num[Line53.total,Line53.offset] at paid70x0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3⟩:=badF70
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.sn,b.ha,b.hm,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,band.mn,hpp,fine2048,paid70x0,e0,no0,no1,band.cc,b.n3]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p15,b.p17,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
    ·rw[max_eq_right cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3⟩:=badF70
      linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.sn,b.hb,b.hm,b.ixn,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,cut,band.mn,hpp,fine2048,paid70x0,e0,no0,no1,band.cc,b.n3]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.sn,b.hb,b.hm,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,cut,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
