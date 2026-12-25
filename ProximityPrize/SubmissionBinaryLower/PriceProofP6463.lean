import ProximityPrize.SubmissionBinaryLower.FreshP6464
import ProximityPrize.SubmissionBinaryLower.LocalP64At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At128x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At2048x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At256x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.LocalP64At64x65
import ProximityPrize.SubmissionBinaryLower.PointP6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  have fresh1:=prices ⟨18177735,17638522,-16566914,4365265,9323565,-5221132,-3910248,0,984647,843738,249042,1626622,-4159674,717368,120735,241005,492294⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshP64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,fit65.high,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,fit65.high,fit65.variation,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.low,pp,band.cap,band.cc,band.xx,p1,p2,q2,new0,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.low,pp,mn,band.cap,band.cc,band.xx,p1,p2,new0,fresh1,fee,cut]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi0:=prices ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.layer64 heq with layer|layer|layer
     ·linarith only[b.n0,b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r6,u0,pp,mn,band.cap,band.cc,band.xx,jn,ln,gm,failure,fee,locpi0,locpi1,layer]
     ·linarith only[b.n0,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p2,crs3,jn,ln,gm,failure,fee,locpi2,layer]
     ·linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.p16,b.p17,b.sn,b.ha,b.ixn,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,q2,jn,ln,gn,gm,failure,fee,locpi1,locpi2,layer]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi0:=prices ⟨18672444,17473531,-16410827,4325788,9234599,-13559788,-3637656,0,814894,50,246707,2155140,-4324166,1057194,161487,243097,491496⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨18574273,17506272,-16441801,4249050,9336826,-13585276,-3914811,0,1093076,16760541,247170,1981016,-4156834,610238,119114,291223,467793⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,p2,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i3,i4]
     ·linarith only[b.n0,b.n1,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,u0,band.xx,p2,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i3]
     ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.ht,b.r0,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i0,i1]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.ht,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi1,i1,i2]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0,locpi1,i2]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,fine,locpi0,i0]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨1804296850,1768336785,-1660918710,422333818,949996320,-1372323118,-378379284,0,15000000020,1975028977,24967287,165928115,-436857381,15000010000,14414262,33294267,46554255⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
     ·linarith only[b.n0,b.p9,b.p15,b.p16,b.p17,b.un,b.sn,b.hb,b.r0,b.r4,b.r6,u0,fit65.gap,fit65.range,p2,crs3,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.p16,b.un,b.sn,b.ha,b.ixn,b.r6,u0,fit65.gap,fit65.range,band.xx,p2,crs3,jn,ln,gm,failure,fee,hpp,locpi1,i0,i1,i2,i3]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i1]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,locpi0,i0,i2]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,jn,ln,gm,failure,fee,hpp,fine256,locpi0,i0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.r0,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.p9,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.sn,b.ht,b.ha,b.hb,b.r6,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,hpp,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r6,u0,fit65.range,band.cc,band.xx,band.mn,p1,q2,jn,ln,lm,gm,failure,fee,hpp,fine2048,locpi0]
   ·rw[max_eq_right cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     have locpi0:=prices ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At64x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     rcases band.layer64 heq with layer|layer|layer
     ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,jn,ln,gn,gm,failure,fee,cut,locpi0,locpi1,layer]
     ·linarith only[b.n0,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ha,b.r4,u0,fit65.volume,pp,mn,band.cap,band.cc,band.xx,p2,crs3,jn,ln,gn,gm,failure,fee,cut,locpi2,layer]
     ·linarith only[b.n0,b.n1,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,q2,jn,ln,gn,gm,failure,fee,cut,locpi1,locpi2,layer]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have locpi0:=prices ⟨18672444,17473531,-16410827,4325788,9234599,-13559788,-3637656,0,814894,50,246707,2155140,-4324166,1057194,161487,243097,491496⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨18574273,17506272,-16441801,4249050,9336826,-13585276,-3914811,0,1093076,16760541,247170,1981016,-4156834,610238,119114,291223,467793⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At128x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
     ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1,i2,i3,i4]
     ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1,i2,i3]
     ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i1]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i1,i2]
     ·linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.op1,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,band.cc,band.xx,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi1,i0,i2]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.ha,b.r0,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,fine,locpi0,i0]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.bn,b.sn,b.hm,b.ixn,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17961176,17710747,-16635241,4261056,9484000,-13744456,-3583826,0,886355,50,250064,1678883,-4550753,1114547,181469,345476,464750⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cap,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,locpi0]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalP64At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,jn,ln,gn,gm,failure,fee,cut,hpp,fine256,locpi0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalP64At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     linarith only[b.n0,b.n3,b.p8,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r0,u0,fit65.range,band.cc,band.xx,band.mn,p1,q2,jn,ln,gn,gm,failure,fee,cut,hpp,fine2048,locpi0]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.gap,fit65.range,pp,band.cap,band.cc,band.xx,p2,q2,new0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.gap,fit65.range,pp,mn,band.cap,band.cc,band.xx,p2,new0,fresh1,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,pp,band.cap,band.cc,band.xx,p2,q2,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,pp,mn,band.cap,band.cc,band.xx,p2,jt,jo,ln,lm,gn,failure,fee,cut]
