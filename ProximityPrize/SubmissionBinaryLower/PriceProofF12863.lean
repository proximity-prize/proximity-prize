import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At128x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At2048x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At256x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short67:1000*x 1+1276*(2*x 4+x 5)≤312004000+1186*x 6) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p0,p1,fresh0,fresh1,fresh2,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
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
     ·linarith only[b.n0,b.p8,b.p9,b.p14,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.r0,u0,fit65.range,pp,p1,jn,ln,gm,failure,fee,locpi1,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p8,b.p9,b.p14,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.r0,u0,pp,band.xx,p1,jn,ln,gm,failure,fee,locpi0,locpi1,i0,i1,i3]
     ·linarith only[b.p8,b.p9,b.p15,b.p16,b.op1,b.un,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,lm,gm,failure,fee,locpi1,i0,i1]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,locpi1,i1,i2]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,fit65.range,pp,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,locpi1,i1,i2]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,pp,band.cc,band.xx,p1,fresh2,jn,ln,gn,gm,failure,fee,fine,i0]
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
     ·linarith only[b.n0,b.p10,b.p14,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r4,u0,fit65.range,p1,jn,ln,gm,failure,fee,hpp,locpi0,locpi2,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p10,b.p14,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r4,u0,fit65.range,band.xx,p1,jn,ln,gm,failure,fee,hpp,locpi0,locpi2,i0,i1,i3]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i1]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.p17,b.sn,b.hb,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p17,b.sn,b.hb,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p17,b.sn,b.hb,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,band.cc,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi1,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,p1,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,fit65.range,band.xx,p1,jn,ln,gn,gm,failure,fee,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.r4,b.r6,u0,fit65.range,band.cc,band.xx,band.mn,p1,fresh1,jn,ln,gn,gm,failure,fee,hpp,i0,i1]
     ·linarith only[b.n0,b.n3,b.p8,b.p11,b.p14,b.p15,b.p17,b.sn,b.ha,b.hb,b.ixn,u0,fit65.range,band.cc,band.xx,p1,fresh1,jn,ln,gn,gm,failure,fee,hpp,i0,i1]
     ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.p17,b.sn,b.ha,b.hb,u0,fit65.range,band.cc,band.xx,band.mn,p1,fresh1,jn,ln,gn,gm,failure,fee,hpp,fine256,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.p14,b.p15,b.p17,b.bn,b.dn,b.tn,b.sn,b.ha,b.hb,b.hm,b.ixn,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,lm,gm,failure,fee,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1879395631,1743290564,-1637224063,378150079,974681939,-1352824999,-91327260,0,311835695,988365557,24612776,388090543,-708007152,2794503183,46113589,0,17538693⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.p17,b.op1,b.sn,b.ht,b.hb,b.r4,u0,band.cc,band.mn,p1,jn,ln,gm,failure,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi1:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,u0,fit65.range,pp,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,u0,fit65.range,pp,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1,i3]
     ·linarith only[b.n0,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i0,i1]
     ·linarith only[b.n0,b.p8,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,u0,fit65.range,pp,mn,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i1,i2]
     ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,u0,fit65.range,pp,band.cc,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,locpi1,i1,i2]
     ·linarith only[b.n0,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,fit65.range,pp,mn,band.cc,band.xx,p1,fresh2,jn,ln,gn,gm,failure,fee,cut,fine,i0]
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
     ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.un,b.sn,b.hb,b.hm,u0,fit65.range,p1,jn,ln,gm,failure,fee,cut,hpp,locpi0,locpi2,i0,i1,i3,i4]
     ·linarith only[b.n0,b.p9,b.p10,b.p14,b.p15,b.un,b.sn,b.hb,b.hm,u0,fit65.range,band.xx,p1,jn,ln,gm,failure,fee,cut,hpp,locpi0,locpi2,i0,i1,i3]
     ·linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i1]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,ri,band.cc,band.xx,band.mn,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.n3,b.p9,b.p15,b.sn,b.hb,b.hm,b.ixn,u0,ri,band.cc,band.xx,band.mn,fresh1,jn,ln,gn,gm,failure,fee,hpp,locpi1,locpi2,i0,i2]
     ·linarith only[b.n0,b.n3,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,ri,band.cc,band.mn,p1,jn,ln,gn,gm,failure,fee,hpp,fine256,locpi1,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1849328743,1753318182,-1646710559,395734900,964903474,-1360631354,-122851512,0,15000000020,2202681346,24754709,340897575,-682519479,15000010000,46047552,12548033,15356439⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,fit65.range,p1,jn,ln,gn,gm,failure,fee,cut,hpp,locpi0,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,fit65.range,band.xx,p1,jn,ln,gn,gm,failure,fee,cut,hpp,locpi0,i0,i1,i2,i3]
     ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.ixn,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,fresh1,jn,ln,gm,failure,fee,cut,hpp,i0,i1]
     ·linarith only[b.n0,b.n3,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,u0,fit65.range,band.cc,band.xx,p1,fresh1,jn,ln,gm,failure,fee,cut,hpp,i0,i1]
     ·linarith only[b.n0,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,fit65.range,band.cc,band.xx,band.mn,p1,fresh1,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,i0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.p10,b.p14,b.p15,b.bn,b.tn,b.sn,b.ha,b.ixn,b.r4,u0,fit65.range,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1879395631,1743290564,-1637224063,378150079,974681939,-1352824999,-91327260,0,311835695,988365557,24612776,388090543,-708007152,2794503183,46113589,0,17538693⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalF128At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.sn,b.hb,b.hm,u0,fit65.range,band.cc,band.xx,band.mn,p1,fresh1,jn,ln,gn,gm,failure,fee,hpp,fine2048,locpi0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.high,pp,mn,band.cap,band.cc,p1,short67,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p14,b.p15,b.bn,b.dn,b.un,b.sn,b.hb,b.ixn,b.r4,pp,mn,band.cap,band.cc,p1,short67,jt,jo,ln,lm,gn,failure,fee,cut]
