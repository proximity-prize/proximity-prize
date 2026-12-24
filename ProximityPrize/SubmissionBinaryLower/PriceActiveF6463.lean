import ProximityPrize.SubmissionBinaryLower.MoveDebitF64w002x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitF64w003x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitF64w005x63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF64y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨1461612126,1418115826,-1331634534,342144218,757856022,-510587919,-115133494,0,251161218,0,20000000,235094868,-530314195,2120,27928572,0,13953401⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have debitF64w002x:=prices ⟨901237139105,723808774258,-696557852077,179594321306,396034988911,-82808860800,-60561290105,0,125055548856,168261077939,10472983803,124304600532,-280303623401,0,17969427213,0,6947530492⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitF64w002x⟩
  norm_num[Line53.total,Line53.offset] at debitF64w002x
  have debitF64w003x:=prices ⟨769137603554,676517228482,-729185737386,184260774351,418217740160,-602478513409,-69217345801,0,130581199725,514538680236,10961151154,89923286087,-285188380588,0,16888261981,0,7254511096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitF64w003x⟩
  norm_num[Line53.total,Line53.offset] at debitF64w003x
  have debitF64w005x:=prices ⟨799477995705,711200826762,-728664191828,181739316789,420310022399,-602049338086,-69038900418,0,126436990135,0,10953347966,87626783755,-278035033793,0,16524281559,530892718,7098583424⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitF64w005x⟩
  norm_num[Line53.total,Line53.offset] at debitF64w005x
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,mn,band.cap,band.cc,p1,fee]
    · linarith only[mn,band.cc,b.p11,band.cap,b.p10,b.p17,b.p9,b.p8,b.p15,b.n3,b.un,b.tn,b.dn,b.p14,p1,b.n1,fee,b.op3,b.hz]
    · intro db0 dt0 du0 ix0
      linarith only[b.n1,b.p15,b.n3,band.cap,b.un,b.tn,p0,b.p8,b.bn,b.dn,b.s,b.p9,p1,b.p17,b.p10,mn,band.cc,b.p11,fee]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[b.n1,u0,jn,band.cap,b.p8,b.p10,b.p15,b.p14,b.ha,b.n0,b.p11,b.dn,b.n3,b.tn,failure,b.p9,b.sn,gn,b.p17,debitF64w003x,fee,b.short39,i0,i2]
      · linarith only[gn,b.p10,b.n0,b.p9,debitF64w002x,b.p11,b.p8,u0,b.p17,jn,b.n1,fee,b.p15,b.dn,band.cap,i0,b.ha,b.s,i2,b.op3,b.tn,failure,b.sn,b.hz,b.p14]
      · linarith only[b.p17,u0,b.p8,b.p15,b.p10,b.n1,i2,b.bn,fee,band.cap,b.ha,b.dn,b.tn,jn,gn,debitF64w002x,b.n3,b.s,b.sn,b.p11,i1,band.cc,failure,b.p9]
      · linarith only[b.ha,jn,failure,i2,b.p8,mn,band.cc,b.tn,b.p15,b.p9,b.p11,lm,u0,debitF64w003x,gn,b.n1,b.p17,endcross,b.sn,fee,b.n0,b.p14,b.p10,b.s,b.hz]
      · linarith only[fee,b.n0,jn,endcross,gn,b.p10,i0,b.p17,u0,b.s,b.p9,b.ha,failure,b.sn,b.p8,b.tn,b.p11,band.cc,i2,b.p15,mn,b.n1,debitF64w003x,lm,b.hz]
      · linarith only[fee,failure,b.p11,b.p15,b.n3,b.p9,b.s,b.sn,gn,b.ha,u0,jn,b.p10,b.tn,band.cc,b.n1,debitF64w005x,i0,mn,short41b,lm,b.p8,b.p17,band.xx]
    · linarith only[lm,p1,mn,band.cc,b.p14,b.un,b.p15,b.op1,b.sn,b.p17,b.dn,fee,short41b,b.ha,gn,low,b.p11,failure,band.cap,b.tn,b.n0,b.p8,b.p10,b.bn,b.hz]
    · linarith only[b.n0,b.n1,band.cap,b.ha,b.dn,mn,gn,b.un,b.sn,failure,fee,p1,b.bn,b.p14,b.p8,b.p11,b.p15,b.p9,b.p17,b.tn,band.cc,lm,short41b,b.p10]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.n0,band.cc,b.un,b.p15,b.p14,p1,b.n1,b.p11,b.sn,b.p9,b.p17,b.n3,b.ha,band.cap,b.op1,b.hb,b.dn,b.p8,b.ht,mn,fee]
  · linarith only[b.n3,b.p15,fee,b.op3,b.p8,b.p14,band.cc,b.p9,b.un,b.p11,b.p10,mn,band.cap,b.dn,b.tn,p1,b.p17,b.n1,b.hz]
  · intro db0 dt0 du0 ix0
    linarith only[b.p11,cut,band.cc,b.p15,p1,b.p9,b.n1,b.n3,p0,b.bn,b.p10,fee,b.tn,b.un,b.s,b.p8,mn,b.dn,band.cap]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[b.p9,gn,b.tn,b.p15,b.dn,b.n0,b.hz,b.p10,u0,fee,b.ha,b.p11,b.n1,cut,failure,band.zn,jn,b.p8,i0,debitF64w002x,band.cap,endcross,b.sn,b.s,i2]
    · linarith only[debitF64w002x,endcross,b.n0,i0,band.cap,failure,fee,cut,u0,b.ha,b.sn,b.s,b.p8,b.p11,b.p9,jn,b.p15,b.n1,gn,b.p10,b.dn,i2,b.tn,band.zn,b.hz]
    · linarith only[b.tn,b.p11,band.cap,i1,b.p9,lm,b.p10,b.sn,jn,b.dn,band.cc,b.ha,u0,i2,fee,debitF64w002x,b.n1,b.s,gn,b.p15,b.p8,failure,b.op3,cut,b.hz]
    · linarith only[cut,endcross,b.n0,b.p10,b.p9,band.cc,failure,b.tn,i2,b.p11,jn,gn,b.n1,b.sn,u0,mn,b.p14,debitF64w003x,b.ha,fee,b.p15,b.s,lm,b.hz,b.p8]
    · linarith only[b.n0,debitF64w003x,b.sn,b.ha,b.p11,band.cc,b.p9,b.p8,b.n1,i2,u0,fee,mn,b.p10,lm,i0,cut,b.p15,endcross,jn,failure,b.tn,gn,b.s,b.hz]
    · linarith only[b.s,b.p9,band.xx,debitF64w005x,b.p11,jn,b.sn,mn,b.n3,b.p10,cut,u0,gn,i0,b.p15,b.tn,b.p8,b.op1,b.ha,lm,fee,band.cc,b.n1,failure,b.hz]
  · linarith only[b.n0,b.p15,b.tn,b.p9,b.un,jn,b.p10,b.bn,cut,b.p8,mn,fee,band.cap,b.p11,b.sn,short41b,band.cc,low,b.ha,b.dn,b.p14,p1]
  · linarith only[b.p14,b.tn,cut,b.p15,b.sn,b.p8,mn,b.bn,b.n1,short41b,fee,b.dn,band.cap,b.ha,jn,b.p11,b.un,band.cc,b.p10,b.p9,p1,b.n0]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
