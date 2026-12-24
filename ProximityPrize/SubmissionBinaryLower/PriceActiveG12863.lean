import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w000x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w004x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w005x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w012x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w013x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG128w015x63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨1430718002,1418070731,-1331662267,336617318,763382922,-456230674,-225754711,0,33392610,0,20000000,161645718,-418381178,2120,41122699,28120528,18836770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q2:=prices ⟨634280,623101,-585272,150000,333603,-471823,-102074,0,14679,136363,8807,70150,-180039,5,17170,11595,8526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p2⟩
  norm_num[Line53.total,Line53.offset] at q2
  have debitG128w000x:=prices ⟨771135351110,741505229904,-737606666641,167739006984,441669017293,-242169947396,-129332029150,0,5000000000005,109568674782,11087142240,81910295315,-229281515038,0,20785513085,3452696671,15086819210⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w000x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w000x
  have debitG128w005x:=prices ⟨771455144765,741163301478,-737505767563,168277456245,441047539054,-609324994198,-128271252140,0,30342383886,0,11085632623,84144443165,-227214756148,0,20801315483,3521412402,14998864637⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w005x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w005x
  have debitG128w004x:=prices ⟨770688347347,741983173386,-737747702170,168443152976,441080928217,-609524080092,-129357986668,0,32011306788,428059036385,11089252366,81909390976,-229236492980,0,20842822912,3382158237,15079858537⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w004x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w004x
  have debitG128w012x:=prices ⟨481658074787,432032236898,-699163448401,170112461669,407660971200,-577773431768,-127549884388,0,35253361090,996825793358,10511967851,175087155376,-212473889525,0,20382776872,11760123038,10629157015⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w012x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w012x
  have debitG128w015x:=prices ⟨853294315200,757828439264,-711684439639,178038941495,410037906645,-588076847038,-125108328116,0,32587231810,0,10699302674,142464789314,-216643586071,0,20692474052,13396220525,10425693992⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w015x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w015x
  have debitG128w013x:=prices ⟨773038463869,745656069349,-714588366842,177595855609,412870609081,-590466463588,-129098046465,0,36278125230,714588366863,10742750248,133761585088,-218514481304,0,20908416307,12685760532,10758170521⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG128w013x⟩
  norm_num[Line53.total,Line53.offset] at debitG128w013x
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n0,b.p15,b.p10,b.sn,b.p11,b.p16,b.dn,b.n1,b.p17,b.un,b.n3,b.cor,b.ht,b.ha,b.hb,endcross,mn,band.cap,band.cc,band.xx,p1,fee,still.r0]
    · linarith only[b.p15,band.xx,b.hz,band.cap,endcross,b.cor,b.si,p1,fee,b.r6,band.cc,mn,b.p9,b.sn,short41b,b.dn,b.p16,b.n1,b.p10,b.un,b.tn,b.p8,b.p11]
    · intro db0 dt0 du0 ix0
      linarith only[b.p15,endcross,b.p10,band.cc,b.p16,debitG128w005x,band.cap,band.xx,b.bn,b.n1,b.r6,b.p8,fee,b.p9,b.n0,mn,p2,b.p11,debitG128w004x,db0,dt0,du0,ix0]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[fee,p2,band.cap,debitG128w012x,b.sn,debitG128w013x,b.r0,b.n1,debitG128w000x,short41b,b.p10,b.p9,b.p15,u0,b.p16,b.r6,endcross,b.hb,b.r4,jn,lm,gn,failure,i0,i2,i3,i4]
      · linarith only[i1,failure,u0,b.dn,p2,debitG128w004x,i3,i2,b.p17,b.ht,fee,gn,lm,b.hb,jn,band.xx,b.p9,i0,b.n1,b.sn,endcross,b.r4,debitG128w013x,b.p16,b.r0,b.r6,b.p15]
      · linarith only[jn,lm,b.p15,gn,b.dn,b.n1,debitG128w004x,endcross,b.p16,b.ht,b.ha,b.sn,b.p11,i1,i0,failure,still.r0,b.p10,u0,fee,debitG128w013x,band.cc,b.p8,p2,b.si,band.xx,mn]
      · linarith only[band.cc,mn,failure,b.p11,still.r0,b.n1,endcross,gn,short41b,b.si,lm,b.ha,debitG128w013x,b.p10,i2,jn,b.p16,debitG128w012x,b.p8,debitG128w004x,u0,p2,band.xx,i0,b.sn,b.p15,fee]
      · linarith only[b.p14,b.p8,b.p11,b.sn,b.dn,b.p15,b.ha,b.bn,b.n1,b.tn,band.cc,b.n0,band.xx,b.p16,b.p9,u0,b.r6,b.p10,mn,fee,debitG128w004x,jn,lm,gn,failure,i2]
      · linarith only[gn,b.p11,b.r6,b.p8,b.n0,b.n1,b.n3,lm,band.xx,u0,mn,band.cc,b.ht,debitG128w005x,jn,b.p15,b.p16,b.p9,b.s,fee,b.ha,b.op3,failure,b.sn,i0,b.p10]
    · linarith only[band.cap,short41b,band.xx,b.hb,fee,b.r4,b.sn,b.ha,b.un,b.n0,jt,b.op1,band.cc,b.r0,lm,b.n3,b.p16,debitG128w012x,gn,b.p15,failure,debitG128w005x,b.dn,mn,b.r6,p2,b.p9]
    · linarith only[endcross,b.p15,band.cap,b.ha,band.xx,mn,b.r0,b.p9,b.p16,jo,b.r4,p2,b.hb,debitG128w005x,failure,gn,lm,b.dn,band.cc,b.ht,fee,b.r6,b.un,b.n0,jt,b.sn,b.bn]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.sn,b.ha,band.xx,b.n3,fee,endcross,b.n1,b.un,b.ht,b.dn,b.cor,p1,b.hm,mn,cut,band.cc,b.p9,b.p15,b.p10,band.cap,b.n0]
  · linarith only[band.cap,fee,b.p10,b.p15,b.hz,b.p9,b.tn,short41b,b.un,endcross,b.cor,b.p8,band.xx,b.n1,p1,b.dn,b.p11,cut,band.cc,mn]
  · intro db0 dt0 du0 ix0
    linarith only[b.n0,du0,mn,p0,band.cap,dt0,fee,band.cc,db0,b.p11,b.p10,endcross,ri,b.p9,p2,b.p15,b.p8,q0,band.xx,debitG128w015x,b.bn]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.p15,gn,b.s,band.cap,b.n1,failure,b.p9,b.p11,i4,b.p8,b.dn,endcross,b.p17,lm,i3,i1,jn,b.hz,b.ha,fee,b.p10,u0,mn,b.n0,debitG128w013x,b.sn]
    · linarith only[b.bn,b.p8,i0,b.n0,failure,b.ha,b.p9,i1,b.p11,b.p17,b.p15,jn,gn,lm,band.xx,i3,debitG128w013x,mn,u0,b.dn,b.s,b.n1,b.p10,fee,b.sn]
    · linarith only[lm,u0,b.s,i1,b.n0,b.p11,jn,b.dn,failure,b.p10,b.hz,b.ha,gn,i0,b.n1,b.sn,b.p8,b.p15,band.cc,band.xx,b.p9,b.p17,b.op1,debitG128w013x,mn,fee]
    · linarith only[i2,debitG128w013x,band.xx,band.cc,mn,fee,u0,b.sn,b.n1,b.ha,q2,failure,gn,b.s,b.p10,b.p15,b.dn,b.tn,jn,b.n0,b.bn,b.p9,b.p11,b.p8,b.n3]
    · linarith only[p2,failure,band.cc,b.p15,b.ht,b.p11,b.n0,b.n1,b.p14,debitG128w004x,b.p8,i2,debitG128w013x,b.dn,u0,jn,lm,gn,i0,b.hm,fee,b.p10,b.p9,band.xx,endcross,b.sn]
    · linarith only[fee,b.ha,mn,b.p8,b.dn,band.cc,endcross,jn,b.p9,b.hz,b.p15,debitG128w005x,failure,b.p11,gn,b.n1,b.p10,u0,lm,band.xx,b.sn,b.n0,debitG128w015x,b.s,i0]
  · linarith only[band.cap,ri,b.p15,failure,debitG128w015x,gn,p2,b.un,lm,b.hm,b.dn,band.xx,b.p9,b.n0,b.op1,short41b,fee,b.n3,b.sn,b.p11,debitG128w012x,b.hb,band.cc,b.p8,jt,mn]
  · linarith only[b.bn,b.ha,b.sn,b.ht,failure,band.xx,jt,gn,b.p15,b.r4,b.p14,b.un,endcross,mn,lm,b.dn,p2,b.p9,jo,ri,fee,b.n0,band.cc,band.cap,b.hb]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
