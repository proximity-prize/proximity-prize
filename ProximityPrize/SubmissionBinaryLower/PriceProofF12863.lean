import ProximityPrize.SubmissionBinaryLower.SharpF128r54
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p0,p1,fresh0,fresh1,fresh2,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.p9,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,u0,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jn,jt,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    have fn65:=band.fine hp
    by_cases heq:P=128
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     rcases band.p128 heq with ⟨l0,l1,l2,l3,l4⟩|⟨l0,l1,l2,l3⟩|⟨l0,l1⟩|⟨l0,l1,l2⟩|⟨l0,l1,l2,l3⟩|l0
     ·have row65:=prices ⟨100000060,100000060,-325990484,74604368,176002397,-11398629,-25395692,4,1200000005,280551429,4559468,75303392,-122830477,10,7657281,1510528,2922329⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[heq];exact sharpF128r54⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[jn,fee,u0,pp,b.p15,failure,b.p9,b.n1,b.ha,b.p10,b.n3,b.p8,b.p11,b.sn,b.p17,b.op1,b.dn,fresh1,gn,b.tn,b.n0,b.p14,b.hz,l1,l3,l4,row65]
     ·linarith only[b.s,lm,b.p10,b.n0,band.xx,gn,b.op1,fee,b.p14,fresh1,l3,b.p17,b.p11,b.p15,u0,b.bn,l0,jn,pp,b.p8,b.sn,b.p9,failure,l1,b.n1,b.ha,b.hz]
     ·linarith only[b.p9,pp,b.n0,l0,b.ha,b.bn,b.n3,mn,jn,b.dn,band.xx,b.n1,b.p11,b.p15,b.p10,failure,band.cc,l1,b.tn,gn,u0,fee,b.sn,b.s,b.p8,fresh1]
     ·linarith only[fee,b.n0,band.xx,b.p9,b.p8,b.bn,b.p10,b.p15,failure,l2,lm,gn,b.s,b.n1,l0,fresh1,band.cc,b.ha,jn,u0,b.sn,b.p17,b.p11,b.short39,mn,pp]
     ·linarith only[band.cap,b.p9,b.n0,l0,fee,p1,band.xx,mn,b.tn,b.sn,u0,fresh2,band.cc,b.n1,b.p10,failure,pp,b.bn,fresh0,b.ha,b.p15,b.p11,b.p8,jn,gn,lm]
     ·linarith only[b.p9,jn,b.tn,b.p17,pp,band.xx,failure,b.p11,ln,u0,l0,band.cc,b.n1,b.op1,fee,b.n3,gn,fresh2,b.p15,mn,b.p10,b.p8,b.ixn,band.cap,b.dn,b.hz]
    have ne128:P≠128:=heq
    by_cases heq:P=256
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     rcases band.p256 heq with ⟨l0,l1,l2,l3,l4⟩|⟨l0,l1,l2,l3⟩|⟨l0,l1⟩|⟨l0,l1,l2⟩|⟨l0,l1,l2⟩|⟨l0,l1,l2⟩|l0
     ·linarith only[b.p9,b.p14,fresh1,b.ha,b.p10,b.sn,l1,jn,failure,b.n0,b.p17,pp,b.n1,b.p11,b.tn,mn,lm,gn,l4,b.p15,b.p8,b.bn,fee,u0,l3,ri]
     ·linarith only[mn,b.n0,b.p15,b.p9,b.p8,b.p11,u0,failure,b.n1,jn,fee,b.p10,lm,b.p17,b.p14,ri,fresh1,l3,band.xx,b.tn,b.ha,l1,pp,b.bn,gn,b.sn]
     ·linarith only[band.cc,gn,b.n0,jn,b.p9,b.ha,band.mn,ri,b.p15,b.p8,band.xx,failure,l1,b.sn,fee,b.ht,hpp,b.n1,fresh1,b.p14,u0,lm,b.p10,b.op1,b.p11,b.p17,b.hz]
     ·linarith only[b.p11,band.xx,b.n1,gn,fresh1,failure,ln,b.n3,b.bn,b.p9,l0,fee,l2,ri,b.p15,b.dn,mn,band.cc,jn,u0,pp,b.ixn,b.tn,b.p10,b.p8]
     ·linarith only[b.dn,b.n0,l2,mn,b.p8,b.ha,fee,b.tn,b.p15,band.cc,b.n1,fresh1,band.xx,l0,b.p10,pp,failure,u0,b.s,gn,b.p11,b.n3,b.p9,b.op3,b.sn,jn,b.hz]
     ·linarith only[b.s,b.ha,u0,b.dn,b.n0,fee,b.n3,b.p15,band.xx,l0,pp,b.sn,b.p11,b.p10,failure,b.tn,b.short39,fresh1,band.cc,gn,b.p9,b.n1,b.p8,mn,l2,jn]
     ·linarith only[p1,band.cc,fee,b.p8,band.cap,mn,cut,b.sn,b.ha,b.dn,fresh2,band.xx,b.n1,failure,gn,b.n3,b.s,l0,b.p15,b.p9,b.op1,lm,b.p10,b.p11,jn,pp,b.hz]
    have ne256:P≠256:=heq
    by_cases heq:P=512
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     rcases band.p512 heq with ⟨l0,l1,l2,l3,l4⟩|⟨l0,l1,l2,l3⟩|⟨l0,l1⟩|⟨l0,l1,l2⟩|l0
     ·linarith only[b.p10,fresh1,l1,fee,l3,b.ha,l4,b.tn,failure,lm,b.p15,b.p8,b.p9,mn,b.p11,b.n1,b.p17,jn,b.bn,b.sn,gn,u0,ri,b.p14,pp,b.n0]
     ·linarith only[b.n0,b.ha,l3,mn,pp,b.p8,failure,b.p15,ri,b.p10,b.tn,l1,b.sn,jn,gn,u0,fresh1,band.xx,b.p14,b.p9,b.bn,fee,b.n1,lm,b.p11,b.p17]
     ·linarith only[b.dn,b.n0,jn,b.sn,band.cc,l0,b.tn,failure,b.n1,fresh1,u0,band.xx,b.p9,gn,b.ha,fee,l1,b.p8,b.op1,b.p15,mn,pp,b.p11,b.p10,b.n3,b.hz,b.s]
     ·linarith only[b.p15,band.cc,b.n0,band.xx,p1,b.p10,failure,b.p11,lm,gn,b.sn,b.p9,jn,fresh2,u0,fresh0,b.p8,b.ha,b.n1,pp,fee,l2,b.bn,band.cap,l0,b.tn]
     ·linarith only[b.dn,band.cap,pp,band.xx,b.p8,cut,b.s,b.n3,b.p10,p1,l0,failure,jn,b.p11,mn,b.n1,band.cc,fresh2,gn,b.p9,b.p15,b.sn,lm,b.op1,fee,b.hz,b.ha]
    have ne512:P≠512:=heq
    by_cases heq:P=1024
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     rcases band.p1024 heq with ⟨l0,l1,l2,l3,l4⟩|l0
     ·linarith only[b.bn,b.p15,b.p8,u0,gn,b.op1,b.sn,fresh1,fee,b.p14,l3,ri,b.p11,b.hz,failure,b.p10,b.ha,l4,b.n1,jn,l1,b.p17,mn,pp,b.p9,lm,b.n0]
     ·linarith only[b.n0,band.cc,b.p10,fee,fresh0,b.ha,mn,jn,b.s,l0,b.bn,failure,fresh2,u0,b.sn,lm,pp,b.p11,b.n1,b.p9,gn,b.tn,b.p8,band.xx,band.cap,b.p15]
    have ne1024:P≠1024:=heq
    have large65:2048≤(P:ℚ):=by exact_mod_cast (show 2048≤P by unfold Levels53 at lev;omega)
    linarith only[b.p8,b.bn,b.n0,jn,b.ha,fresh2,u0,b.p9,b.n1,band.xx,b.p14,b.op1,fee,b.p17,b.p10,b.sn,band.mn,lm,b.p11,large65,b.s,failure,band.cc,b.p15,gn,b.hz,band.cap]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,low,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,pp,mn,band.cap,band.cc,band.xx,p1,low,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,jo,ln,lm,gn,failure,fee,cut]
