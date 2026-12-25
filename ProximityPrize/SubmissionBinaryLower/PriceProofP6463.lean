import ProximityPrize.SubmissionBinaryLower.SharpP1024r74
import ProximityPrize.SubmissionBinaryLower.SharpP1024r97
import ProximityPrize.SubmissionBinaryLower.SharpP128r65
import ProximityPrize.SubmissionBinaryLower.SharpP128r88
import ProximityPrize.SubmissionBinaryLower.SharpP2048r100
import ProximityPrize.SubmissionBinaryLower.SharpP2048r77
import ProximityPrize.SubmissionBinaryLower.SharpP256r68
import ProximityPrize.SubmissionBinaryLower.SharpP256r91
import ProximityPrize.SubmissionBinaryLower.SharpP512r71
import ProximityPrize.SubmissionBinaryLower.SharpP512r94
import ProximityPrize.SubmissionBinaryLower.SharpP64r60
import ProximityPrize.SubmissionBinaryLower.SharpP64r62
import ProximityPrize.SubmissionBinaryLower.SharpP64r83
import ProximityPrize.SubmissionBinaryLower.SharpP64r85
import ProximityPrize.SubmissionBinaryLower.FreshP6464
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q2:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 hp⟩
  norm_num[Line53.total,Line53.offset] at q2
  have new0:=prices ⟨1821348635,1762610333,-1655559226,438615244,929273566,-520108643,-388549361,0,96334953,50,24886608,165561189,-416849892,75574461,12359761,24562174,48954062⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointP64_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at new0
  have fresh0:=prices ⟨18195709,17632527,-16561243,4368116,9316048,-6240970,-3935572,0,991440,1858805,248957,1626068,-4128498,693025,115579,230695,495691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshP64_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨18177735,17638522,-16566914,4365265,9323565,-5221132,-3910248,0,984647,843738,249042,1626622,-4159674,717368,120735,241005,492294⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshP64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.s,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.s,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.s,b.op3,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.s,b.op3,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,band.cap,band.cc,band.xx,p1,p2,q2,low,new0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,p2,low,new0,fresh1,fee,cut]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     rcases band.layer64 heq with layer|layer|layer
     ·have row65:=prices ⟨100000060,95526216,-94038089,25129797,52575671,30410656,-22164955,4,6662216,0,1413748,15205398,-24225028,3982106,963474,1620865,2584773⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP64r60⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[band.xx,b.tn,b.r6,b.n3,layer,b.p10,jn,fee,b.n0,b.p15,band.cc,b.p16,u0,b.sn,b.ha,failure,b.op1,mn,b.dn,b.hz,pp,gn,b.p9,b.p11,b.p8,b.n1,row65]
     ·linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,pp,band.cap,band.cc,band.xx,p1,p2,q2,crs3,jn,lm,gn,failure,fee,layer]
     ·have row65:=prices ⟨100000060,88728420,-101581048,24806039,51775230,-76581068,-23612913,4,6590259,86924601,1393292,13253900,-21754277,181766,467580,1144341,2741839⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP64r62⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[lm,band.mn,band.zn,b.ixn,band.xx,fee,b.dn,b.p8,b.p10,band.cc,jn,b.n0,row65,b.n3,u0,b.ha,b.p14,b.r6,b.sn,b.p15,b.p9,b.n1,b.short39,b.p16,pp,b.tn,layer,b.op3,failure,b.s,b.p11,gn]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,99752956,-95315254,24517711,54236205,-30371651,-21728593,4,6243327,0,1432804,10623212,-24799923,4190325,812611,1854030,2664582⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP128r65⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[row65,b.p15,jn,b.p9,b.n3,b.cor,b.dn,fee,b.op1,b.sn,b.p8,b.bn,b.n0,u0,band.xx,b.ha,hpp,mn,b.p11,b.n1,gn,band.cc,b.r6,b.p10,b.tn,b.p16,failure]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-96772829,23954866,55969595,-30212003,-21120894,4,6456246,-1397112,1530452,10394617,-26299627,4887731,966589,2056779,2710552⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP256r68⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[fee,b.p14,b.p15,b.p16,row65,b.sn,lm,b.s,band.xx,b.hz,b.n0,crs3,b.p9,failure,p1,p2,b.n1,b.p11,hpp,b.p10,band.cap,b.r6,b.ha,jn,gn,b.p8,band.cc,b.dn]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-214964681,53794661,123771265,-155899059,-46205399,4,13964511,-1881131,3333333,22514284,-58803528,362800746,2297560,4595120,6005181⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP512r71⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[band.cap,fee,jn,b.tn,band.xx,b.dn,p1,hpp,b.p11,b.n1,row65,b.p8,failure,ln,band.mn,b.n3,b.p16,b.s,b.p15,b.op1,b.hz,band.cc,b.p10,b.n0,gn,b.p9,b.r6]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-215693133,53940749,124231375,-178171924,-46059311,4,14183255,-1679350,3333333,22507209,-59526141,76350,2379048,4758095,5976486⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP1024r74⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[b.p11,band.mn,b.r6,row65,u0,fee,band.xx,p1,ln,b.op3,jn,b.p8,band.cc,failure,b.p14,b.bn,b.dn,b.ixn,hpp,b.tn,b.n1,b.n0,b.p10,b.n3,b.p9,b.p15,b.p16]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-232801296,51407253,140611751,-192018804,-48592807,4,15990297,-14240613,4271767,28839087,-66090082,249811,2444587,4889175,6952747⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP2048r77 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[row65,b.p9,b.dn,fee,b.n0,b.bn,b.op3,gm,b.p14,ln,jn,band.cc,b.p11,band.xx,b.p17,p1,b.n3,b.n1,b.p16,b.p15,u0,b.ixn,band.mn,hpp,b.r6,b.p10,b.tn]
   ·rw[max_eq_right cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     rcases band.layer64 heq with layer|layer|layer
     ·have row65:=prices ⟨100000060,95860952,-94038089,25129797,52575671,30410656,-22164955,4,6662216,0,1413748,15205398,-24225028,10,963474,1620865,2584773⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP64r83⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[pp,cut,b.p8,b.n3,b.p9,mn,u0,ln,b.tn,failure,gn,jn,row65,b.ixn,b.n1,b.hz,fee,band.cc,layer,b.p11,b.p15,b.p10,b.op1,band.xx,b.dn]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,p1,p2,q2,crs3,jn,lm,gn,failure,fee,cut,layer]
     ·have row65:=prices ⟨100000060,88138187,-101574536,24817906,51756850,-76574556,-23607558,4,6601889,87800165,1393175,13584678,-21765516,10,471933,1146945,2739508⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP64r85⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[lm,band.mn,band.zn,gn,band.cc,b.dn,ln,layer,b.p8,mn,band.xx,jn,b.p11,b.op1,failure,b.p15,b.n3,b.hz,b.ixn,cut,b.n1,fee,u0,pp,b.tn,q2,row65,b.p10,b.p9]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,99750748,-95309593,24518324,54230923,-29322283,-21732649,4,6247274,0,1432719,10625546,-24799539,10,812622,1853986,2664533⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP128r88⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[b.ha,failure,b.p10,gn,fee,b.p15,b.n3,b.p8,band.cc,b.sn,b.tn,mn,b.p11,band.xx,b.hz,b.n0,b.n1,crs3,b.cor,b.dn,row65,cut,b.p9,pp,jn,u0]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-96817751,23920905,56038712,-28951337,-21119697,4,6466586,-1482406,1535753,10430023,-26331243,10,967427,2058668,2714272⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP256r91⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[band.cap,fee,b.p15,b.s,band.cc,band.xx,b.ha,b.op3,row65,p1,mn,b.n0,b.dn,b.p10,b.p8,b.p11,gn,pp,failure,b.sn,b.hz,jn,b.p9,b.n1,b.n3,b.tn,cut]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-214964681,53794661,123771265,-155899059,-46205399,4,13964511,-1881131,3333333,22514284,-58803528,354973,2297560,4595120,6005181⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP512r94⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[b.sn,band.mn,b.n0,fee,b.p8,b.p15,b.p17,failure,p2,band.cc,ri,b.tn,row65,b.ha,b.p14,jn,b.un,hpp,band.xx,gn,lm,b.dn,b.p11,crs3,b.p10,b.n3,b.n1]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-232002094,51355537,140005202,-191360539,-48644523,4,15813528,-14159956,4255383,28733017,-65482270,512882164,2390640,4781280,6953272⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpP1024r97⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[cut,b.p9,b.hz,b.dn,b.p11,b.p15,fee,row65,band.xx,b.n0,b.p10,b.cor,gn,band.cc,p1,mn,jn,pp,failure,b.tn,b.r0,b.n3,b.op1,b.n1,band.cap,b.p8]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have row65:=prices ⟨100000060,100000060,-232939313,51407253,140611754,-192018807,-48592807,4,15928571,-350666070,4271767,28913087,-65925815,1200000010,2444587,4889175,6952747⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP2048r100 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at row65
     linarith only[b.p15,band.cc,b.sn,band.xx,fee,fresh0,u0,b.tn,b.ha,b.n1,row65,jn,ri,hpp,b.p14,b.p11,cut,b.p9,b.op1,b.p10,b.p8,b.n3,b.dn,gn,b.n0,failure,band.mn]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r6,pp,band.cap,band.cc,band.xx,p2,q2,low,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r4,pp,mn,band.cap,band.cc,band.xx,p2,low,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r0,b.r6,pp,band.cap,band.cc,band.xx,p2,q2,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r4,pp,mn,band.cap,band.cc,band.xx,p2,jt,jo,ln,lm,gn,failure,fee,cut]
