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
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277380000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
     ·linarith only[b.n1,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,pp,band.cap,band.cc,band.xx,p2,fresh1,jn,lm,gn,failure,fee,layer]
     ·linarith only[b.n0,b.n1,b.p8,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,pp,band.cap,band.cc,band.xx,p1,p2,q2,crs3,jn,lm,gn,failure,fee,layer]
     ·linarith only[b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.ha,b.hb,b.r0,b.r6,u0,pp,mn,band.cc,band.xx,p2,q2,fresh0,jn,lm,gn,failure,fee,layer]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,hpp,fine]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,hpp,fine]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,hpp,fine]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,hpp,fine]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,hpp,fine]
   ·rw[max_eq_right cut] at fee
    have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
     rcases band.layer64 heq with layer|layer|layer
     ·linarith only[b.n1,b.p9,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,p2,fresh1,jn,lm,gn,failure,fee,cut,layer]
     ·linarith only[b.n0,b.n1,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,p1,p2,q2,crs3,jn,lm,gn,failure,fee,cut,layer]
     ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hm,b.ixn,u0,pp,mn,band.cc,band.xx,p2,q2,fresh0,jn,lm,gn,failure,fee,cut,layer]
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,cut,hpp,fine]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,cut,hpp,fine]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,cut,hpp,fine]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,cut,hpp,fine]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.ixn,u0,band.cc,band.xx,band.mn,p2,fresh0,fresh1,jn,lm,gn,failure,fee,cut,hpp,fine]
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
