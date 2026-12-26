import ProximityPrize.SubmissionBinaryLower.ReceiptF69N4
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N3
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N2
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N2
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short67:1000*x 1+1272*(2*x 4+x 5)≤313157000+1186*x 6) (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<279683000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p17,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,pp,mn,band.cap,band.cc,p1,short67,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p14,b.p15,b.op1,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,pp,mn,band.cap,band.cc,p1,short67,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,fee]
   ·rw[max_eq_right cut] at fee
    rcases band.over128 lev hp with smallJ|bigY
    ·linarith only[gate.short41b,band.cap,band.cc,band.xx,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.mn,fee,pp,p1,fresh0,fresh1,smallJ]
    ·linarith only[gate.short41b,band.cap,band.cc,band.xx,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.mn,fee,pp,p1,fresh2,cut,bigY]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi0:=prices ⟨18423541,17556543,-16489359,4055440,9569572,-6589298,-1244738,0,150000050,9454395,247882,3299367,-6845768,0,462746,109022,155592⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·have sale690:=prices ⟨336506045,258108695,-356433814,75215861,217330590,-292530451,-13745105,0,71488573,8910635594,5938820,19176084,-161181607,20000000100,10415253,98863,3974334⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p529e84ea79⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,pp,p1,jn,lm,gn,gm,failure,i0,i1,i2,i3,i4,sale690]
     ·have sale690:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,u0,fee,pp,p1,jn,lm,gn,gm,failure,i0,i1,i2,i3,sale690]
     ·have sale690:=prices ⟨328308425,260842686,-359020270,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,96822400,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pce4c7db4ce⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[band.cc,band.xx,b.n0,b.n1,b.p10,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r4,band.mn,u0,fee,pp,p1,jn,lm,gn,failure,i0,i1,sale690,sale691]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have termF97x0:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
      norm_num[Line53.total,Line53.offset] at termF97x0
      right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,gate.cross15,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,failure,i1,i2,termF97x0,b.n3,hpp,b.ixn,gm]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have termF100x0:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
      norm_num[Line53.total,Line53.offset] at termF100x0
      have termF100x2:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
      norm_num[Line53.total,Line53.offset] at termF100x2
      right;left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,band.xx,pp,u0,fee,p1,jn,lm,gn,failure,i0,i2,termF100x0,termF100x2,b.n3,hpp,b.ixn,gm]
     ·have aff68_0:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r0,b.r6,band.cc,band.xx,u0,fee,pp,p1,jn,ln,lm,gn,failure,fine,i0,aff68_0,aff68_1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1845412394,1726505715,-2498390439,399731729,961923459,-1361648168,-125251364,0,275827199,1950586824,24773197,334750477,-681106284,405157071,43872834,11976778,15656420⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,i3,sale690]
     ·have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,i3,sale690]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[band.cc,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,sale690]
     ·have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[band.cc,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i2,sale690]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p17,b.sn,b.hb,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p17,b.sn,b.hb,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·left;linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,band.cc,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi1,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have termF141x0:=prices ⟨1513345517,1249319094,-1713596999,339655786,1066780424,-1406420210,-56830027,0,340824955,2812845420,28506355,42640484,-786333421,331906247,54574457,0,18934720⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p5bc46d4972⟩
      norm_num[Line53.total,Line53.offset] at termF141x0
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r4,mv.core.plain53.r0,u0,fee,p1,jn,lm,gn,failure,hpp,i0,i1,i3,termF141x0,band.cc,band.xx,b.ixn,gm]
     ·have sale690:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
      norm_num[Line53.total,Line53.offset] at sale690
      left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,i3,sale690]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p17,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,failure,hpp,fine256,i0,gate.cross15,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have aff68_0:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     right;left;linarith only[gate.cross15,band.cc,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.sn,b.ht,b.ha,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,aff68_0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1879395631,1743290564,-1637224063,378150079,974681939,-1352824999,-91327260,0,311835695,988365557,24612776,388090543,-708007152,2794503183,46113589,0,17538693⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     left;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.cc,band.mn,p1,jn,ln,gm,failure,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi1:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·have sale690:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[b.n0,b.p9,b.p14,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,ri,fee,pp,p1,jn,lm,gn,gm,failure,locpi1,i0,i1,i3,i4,sale690,sale691]
     ·have sale690:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[band.xx,b.n0,b.p9,b.p14,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,ri,fee,pp,p1,jn,lm,gn,gm,failure,locpi1,i0,i1,i3,sale690,sale691]
     ·have sale690:=prices ⟨328308425,260842686,-359020270,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,96822400,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pce4c7db4ce⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[band.cc,band.xx,b.n1,b.p9,b.p15,b.tn,b.sn,b.hb,b.hm,b.ixn,band.mn,u0,fee,pp,p1,jn,lm,gn,gm,failure,locpi1,i0,i1,sale690,sale691]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      rcases band.envelope128 heq with ⟨_,midF,bigF⟩
      have hsmall : 512*joint≤28735+148*((x 15-2*x 19)) ∨
        ((x 18-x 19)/2=0 ∧ ((1536≤x 15-2*x 19∧joint≤532) ∨
         (2048≤x 15-2*x 19∧joint≤834) ∨ (3072≤x 15-2*x 19∧joint≤1048))) := by
       rcases midF with leF|geF|mF|⟨zF,⟨yF,jF⟩|⟨yF,jF⟩|⟨yF,jF⟩|⟨yF,jF⟩|⟨yF,jF⟩⟩
       ·linarith only[leF,i0]
       ·linarith only[geF,i1]
       ·exact Or.inl mF
       ·exact .inr ⟨zF,.inl ⟨yF.ge,jF⟩⟩
       ·exact .inr ⟨zF,.inr (.inl ⟨yF.ge,jF⟩)⟩
       ·exact .inr ⟨zF,.inr (.inl ⟨by linarith only[yF],by linarith only[jF]⟩)⟩
       ·exact .inr ⟨zF,.inr (.inr ⟨yF.ge,jF⟩)⟩
       ·exact .inr ⟨zF,.inr (.inr ⟨by linarith only[yF],by linarith only[jF]⟩)⟩
      rcases hsmall with gridF|⟨zeroF,⟨loF,gridF⟩|⟨loF,gridF⟩|⟨loF,gridF⟩⟩
      ·have bonusF0:=prices ⟨328308425,260842686,-359020270,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,96822400,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pce4c7db4ce⟩
       norm_num[Line53.total,Line53.offset] at bonusF0
       have bonusF2:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
       norm_num[Line53.total,Line53.offset] at bonusF2
       right;left;linarith only[b.n1,b.p9,b.p15,b.dn,b.sn,b.hb,b.hm,b.ixn,band.cc,band.xx,pp,u0,fee,mn,p1,jn,jt,lm,gm,failure,locpi1,i0,bonusF0,bonusF2,gridF,b.n0,b.n3,hpp,gn]
      ·have bonusF0:=prices ⟨328308425,260842686,-587968687,73794968,220879856,-294658823,-15345444,0,71013443,483885425,5977518,12914082,-160674289,20000000100,10484759,100780,3947946⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pc79c2b0839⟩
       norm_num[Line53.total,Line53.offset] at bonusF0
       have bonusF2:=prices ⟨150812399,3000,-113902045,22433125,69771079,-92188204,-7712379,0,16460954,244014011,2294062,5752358,-47338985,30175061,3267607,1784321,964047⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68pe90c10bfa9⟩
       norm_num[Line53.total,Line53.offset] at bonusF2
       right;left;linarith only[b.n0,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,pp,u0,ri,fee,p1,jn,lm,gn,gm,failure,locpi1,bonusF0,bonusF2,zeroF,loF,gridF,b.n3,hpp]
      ·have bonusF0:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
       norm_num[Line53.total,Line53.offset] at bonusF0
       right;left;linarith only[b.n0,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,pp,u0,fee,p1,jn,lm,gn,gm,failure,locpi1,aff68_0,bonusF0,zeroF,loF,gridF,hpp]
      ·have bonusF0:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
       norm_num[Line53.total,Line53.offset] at bonusF0
       right;left;linarith only[b.n0,b.n3,b.p8,b.p15,b.sn,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,pp,u0,fee,p1,jn,lm,gn,gm,failure,locpi1,aff68_0,bonusF0,zeroF,loF,gridF,hpp]
     ·have aff68_0:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      rcases band.envelope128 heq with ⟨_,midF,bigF⟩
      have gridF:5*joint≤2*(x 15-2*x 19)+400:=by
       rcases bigF with smallF|mid|highF
       ·linarith only[smallF,i0]
       ·exact mid
       ·linarith only[highF,i1]
      right;left;linarith only[b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,pp,u0,fee,p1,jn,lm,gm,failure,cut,locpi1,i0,i2,aff68_0,gridF,hpp,gn]
     ·have aff68_0:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have aff68_1:=prices ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p86cb2384ee⟩
      norm_num[Line53.total,Line53.offset] at aff68_1
      right;left;linarith only[b.n1,b.p15,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,pp,p1,jn,ln,lm,gn,failure,cut,fine,i0,aff68_0,aff68_1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1845412394,1726505715,-2498390439,399731729,961923459,-1361648168,-125251364,0,275827199,1950586824,24773197,334750477,-681106284,405157071,43872834,11976778,15656420⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At256x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·have sale690:=prices ⟨330729668,260035177,-358256336,76664160,217382029,-294030189,-24362954,0,52549315,474002386,5966088,8793770,-150603254,53157537,11411046,4534664,3045369⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p451415d0f4⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[gate.cross15,b.n0,b.p9,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi2,i0,i1,i2,i3,i4,sale690,sale691]
     ·have sale690:=prices ⟨330729668,260035177,-358256336,76664160,217382029,-294030189,-24362954,0,52549315,474002386,5966088,8793770,-150603254,53157537,11411046,4534664,3045369⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p451415d0f4⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale691
      right;left;linarith only[gate.cross15,band.xx,b.n0,b.p9,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi2,i0,i1,i2,i3,sale690,sale691]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[gate.cross15,band.cc,band.xx,b.n0,b.p9,b.p10,b.p15,b.sn,b.ht,b.ha,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi2,i0,i1,aff68_0,sale690]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[gate.cross15,band.cc,band.xx,b.p10,b.p15,b.sn,b.ht,b.ha,b.hm,b.ixn,band.mn,u0,fee,p1,jn,ln,lm,gn,gm,failure,hpp,locpi2,i0,i2,aff68_0,sale690]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[gate.cross15,band.cc,band.xx,b.n0,b.p9,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi2,i0,i2,aff68_0,sale690]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[gate.cross15,band.cc,band.xx,b.n0,b.p9,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,locpi2,i0,i2,aff68_0,sale690]
     ·have aff68_0:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have sale690:=prices ⟨334018689,258938254,-357218607,73205473,219986778,-293176251,-11694736,0,71756656,586357501,5950562,19333644,-164113491,68444049,11131266,0,3986481⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p23adf574da⟩
      norm_num[Line53.total,Line53.offset] at sale690
      right;left;linarith only[gate.cross15,band.cc,band.xx,b.n0,b.p9,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,locpi2,i0,aff68_0,sale690]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      have termF256x0:=prices ⟨1513345517,1249319094,-1713596999,339655786,1066780424,-1406420210,-56830027,0,340824955,2812845420,28506355,42640484,-786333421,331906247,54574457,0,18934720⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p5bc46d4972⟩
      norm_num[Line53.total,Line53.offset] at termF256x0
      have termF256x2:=prices ⟨1564450392,1232275089,-1697472743,360693022,1032474678,-1393151700,-113471786,0,243840096,2786308399,28265109,42279667,-715735436,261854392,55348425,22942847,14183973⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68pd9c815ba77⟩
      norm_num[Line53.total,Line53.offset] at termF256x2
      right;left;linarith only[b.n1,b.p8,b.p15,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,gate.cross15,u0,fee,p1,jn,ln,lm,gn,gm,failure,hpp,i0,i1,i2,i3,i4,termF256x0,termF256x2,band.cc,band.xx,b.n0,b.n3]
     ·have sale690:=prices ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p04c170f886⟩
      norm_num[Line53.total,Line53.offset] at sale690
      have sale691:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
      norm_num[Line53.total,Line53.offset] at sale691
      left;linarith only[band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,ri,fee,p1,jn,lm,gm,failure,hpp,i0,i1,i2,i3,sale690,sale691]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n1,b.p8,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,band.mn,u0,fee,p1,jn,ln,lm,gn,failure,cut,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n1,b.p8,b.p14,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,band.cc,band.xx,u0,fee,p1,jn,ln,lm,gn,failure,cut,hpp,i0,i1,gate.cross15,aff68_0]
     ·have aff68_0:=prices ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p8c293fa64f⟩
      norm_num[Line53.total,Line53.offset] at aff68_0
      right;left;linarith only[b.n0,b.n1,b.p15,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,band.cc,band.xx,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,fine256,i0,gate.cross15,aff68_0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have aff68_0:=prices ⟨336678728,3000,-539874901,96724126,340065584,-141366857,-29303976,0,60122042,5000,10865626,16229704,-230282616,100,21381814,11623815,3662997⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p09980c0cdd⟩
     norm_num[Line53.total,Line53.offset] at aff68_0
     have aff68_1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     norm_num[Line53.total,Line53.offset] at aff68_1
     rcases band.p1024 heq with ⟨lowY,lowJ,lowZ,lowC,lowX⟩|bigY
     ·have termF281x0:=prices ⟨1482516838,986937068,-1382657717,307496525,827198958,-1134688463,-98966257,0,2000000020,2000000010,23109089,154114030,-574647185,9919,39495863,15182756,12370782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024t69⟩
      norm_num[Line53.total,Line53.offset] at termF281x0
      right;left;linarith only[b.n1,b.p8,b.p14,b.p15,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,gate.short63,u0,fee,p1,jn,lm,gn,gm,failure,hpp,aff68_1,lowY,lowJ,lowC,lowX,termF281x0,band.cc,band.xx,b.n0,b.n3]
     ·left;linarith only[gate.short63,band.cc,band.xx,b.n1,b.p9,b.p10,b.p15,b.tn,b.sn,b.hb,b.hm,band.mn,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,locpi0,aff68_1,bigY]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1879395631,1743290564,-1637224063,378150079,974681939,-1352824999,-91327260,0,311835695,988365557,24612776,388090543,-708007152,2794503183,46113589,0,17538693⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.mass2048x69 heq with smallC|bigY
     ·left;linarith only[band.xx,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.ixn,b.r4,fit65.range,band.mn,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,hpp,fine2048,locpi0,smallC]
     ·left;linarith only[gate.cross15,band.cc,band.xx,b.n0,b.n3,b.p15,b.dn,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,band.mn,u0,fee,p1,fresh1,jn,ln,gm,failure,cut,hpp,fine2048,bigY]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
