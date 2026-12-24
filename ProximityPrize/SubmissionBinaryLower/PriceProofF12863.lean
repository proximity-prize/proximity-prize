import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277380000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.hm,u0,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh1,fresh2,jn,lm,gn,failure,fee]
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
