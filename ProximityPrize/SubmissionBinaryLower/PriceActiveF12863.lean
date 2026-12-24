import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeF128y60 {P:ℤ} (hp:128≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1435187905,1418135201,-1331614180,328356080,771644160,-498200764,-103206010,0,229413410,0,20000000,262491137,-544513445,2120,34649176,6146917,12915938⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.p8,b.n3,b.n1,b.p9,b.n0,band.cc,b.p16,b.p14,b.p15,mn,band.cap,b.op1,b.ht,b.sn,b.un,p1,b.r0,b.r6,b.hb,b.ha,fee,b.hz,pp]
    · linarith only[band.cc,band.cap,b.n1,b.p15,b.p8,b.p10,b.p11,p1,mn,b.p9,b.un,fee,b.op3,b.dn,b.p14,b.p17,b.hz,b.tn,b.n3,pp]
    · intro db0 dt0 du0 ix0
      linarith only[b.s,p1,b.p15,band.xx,b.n3,b.dn,fee,mn,b.p11,b.tn,b.p9,b.p17,b.p8,p0,b.bn,band.cap,b.p10,b.un,band.cc,b.n0,pp]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · linarith only[p0,fee,band.cap,b.n3,jn,failure,b.p10,b.p17,b.n0,b.ht,gn,b.p8,b.p15,b.p11,b.dn,b.op1,lm,p1,mn,b.s,b.p9,band.cc,b.n1,b.sn,band.xx,b.ha,pp]
    · linarith only[b.n0,b.bn,b.p15,gn,b.p17,failure,b.n3,lm,p1,b.p14,b.sn,endcross,band.cc,b.un,mn,b.p8,b.p10,fee,b.p9,b.hz,b.dn,b.tn,b.ha,band.cap,b.p11,pp]
    · linarith only[b.op1,b.p8,b.un,b.n0,b.p15,b.p10,fee,band.cap,b.p17,b.cor,b.tn,b.dn,p1,jt,p0,b.n1,b.p11,failure,gn,band.xx,b.ha,lm,band.cc,mn,b.hz,b.sn,pp]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.un,b.n0,fee,b.ht,b.p15,b.ha,b.p14,b.p9,band.cap,b.p8,mn,b.op1,b.n3,b.p17,b.n1,b.hb,band.cc,b.sn,p1,b.p11,b.hz,pp]
  · linarith only[b.p9,b.p11,b.tn,b.n3,b.dn,b.op3,b.un,p1,b.p17,b.p8,b.p14,b.p15,b.n1,band.cap,mn,band.cc,b.p10,fee,b.hz,pp]
  · intro db0 dt0 du0 ix0
    linarith only[b.p11,fee,b.p10,b.n3,b.bn,band.cap,mn,p1,b.p9,b.n0,band.cc,b.un,band.xx,b.dn,b.tn,b.p8,p0,b.s,b.p15,cut,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · linarith only[jn,fee,band.cc,gn,p0,mn,b.ha,b.p17,b.p11,b.sn,b.p8,lm,u0,b.n0,b.p10,b.s,b.op3,b.p15,b.cor,failure,b.p9,b.ht,band.xx,b.p14,b.hz,pp]
  · linarith only[b.n0,b.p8,b.bn,failure,gn,b.sn,band.cap,p1,b.p10,b.n3,cut,b.ha,b.p9,b.short39,band.cc,mn,b.p15,lm,b.tn,fee,b.p14,b.un,b.dn,b.p11,pp]
  · linarith only[b.p8,jn,b.un,fee,b.p9,b.n1,b.sn,b.p15,b.p14,band.cap,b.p10,b.n0,b.dn,short41b,b.tn,band.cc,b.bn,b.p17,mn,b.p11,b.ha,p1,pp]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
