import ProximityPrize.SubmissionBinaryLower.Base53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

structure Faces53 (x:ℕ→ℚ) (db dt du ix back:ℚ):Prop where
  f0:171369*x 1+2446*back+1000000*x 4+534950*x 5+91509*x 9+107925*x 10+13311*x 12≤144918004145+575706*x 6+674716*db+894474*dt+155486*du
  f1:17408*x 1+253*back+85261*x 4+63471*x 5+8420*x 9+11959*x 10+1498*x 12≤15055731896+59822*x 6+69854*db+100000*dt+16156*du
  f2:1668834*x 1+24593*back+9718584*x 4+5193409*x 5+592954*x 8+443565*x 9+931111*x 10+303037*x 12≤1381961687610+5493297*x 6+7133065*db+10000000*dt+1561425*du
  f3:17087*x 1+239*back+86617*x 4+57745*x 5+4838*x 8+4998*x 9+9185*x 10+2821*x 12≤13707001050+54470*x 6+68023*db+100000*dt+15202*du
  f4:161595*x 1+2473*back+987865*x 4+553818*x 5+82773*x 8+16234*x 9+103212*x 10+38022*x 12≤141320086819+561660*x 6+706652*db+1000000*dt+157132*du
  f5:2351*back+902582*x 4+447311*x 5+21751*x 8+139849*x 10+72568*x 11+72570*x 12+43297*x 17+13283*x 18≤126232375381+501920*x 6+57561*x 13+30014*x 16+708728*db+1000000*dt+149086*du+44914*ix
  f6:741456*x 1+25165*back+9681427*x 4+4157745*x 5+59*x 8+741515*x 9+1499303*x 10≤1355698667205+5390238*x 6+7474491*db+10000000*dt+1585429*du
  f7:1800815*x 1+26396*back+7296235*x 4+4918498*x 5+611225*x 8+519956*x 9+993248*x 10+315347*x 12≤1488159951451+5915103*x 6+7913700*db+10000000*dt+1675106*du
  f8:22170*x 1+2419*back+1000000*x 4+556395*x 5+4419*x 8+132766*x 10+124332*x 11+12853*x 12+65009*x 17+22721*x 18≤145737570235+578971*x 6+103188*x 13+42288*x 16+672655*db+873767*dt+153872*du
  f9:1140*x 1+23*back+10000*x 4+6269*x 5+443*x 8+1615*x 10+93*x 11+1476*x 12≤1485897568+5898*x 6+93*x 13+5786*db+8066*dt+1465*du
  f10:1373007*x 1+22887*back+9003217*x 4+5379918*x 5+311429*x 8+814227*x 9+860993*x 10+145035*x 12≤1277031894039+5075941*x 6+6522773*db+10000000*dt+1440677*du
  f11:160753*x 1+2574*back+994979*x 4+418296*x 5+80022*x 8+19379*x 9+100833*x 10+36899*x 12≤139707136082+555447*x 6+776610*db+1000000*dt+163207*du
  f12:645150*x 1+23895*back+10000000*x 4+6143957*x 5+118079*x 8+1299054*x 10+958467*x 11+391066*x 12+525277*x 17+178049*x 18≤1466887484816+5826122*x 6+784853*x 13+347228*x 16+6372592*db+8847154*dt+1522354*du
  f13:15566*x 1+254*back+100000*x 4+48140*x 5+3330*x 8+9204*x 9+9420*x 10+1615*x 12≤14208558844+56452*x 6+72137*db+98446*dt+15915*du
  f14:1587740*x 1+25773*back+10000000*x 4+4284539*x 5+702399*x 8+541950*x 9+909777*x 10+291365*x 12≤1407209844393+5594633*x 6+7634845*db+9972986*dt+1631745*du
  f15:16569*x 1+249*back+97701*x 4+48850*x 5+6671*x 8+2442*x 9+10026*x 10+3466*x 12≤13836354683+55004*x 6+72937*db+100000*dt+15806*du
  f16:154958*x 1+2574*back+994168*x 4+417308*x 5+72236*x 8+55453*x 9+89336*x 10+28623*x 12≤139570637722+554836*x 6+753436*db+1000000*dt+161406*du
  f17:39531*x 1+2351*back+934796*x 4+562043*x 5+118169*x 8+101891*x 9+90636*x 10+9301*x 12≤133409994108+530196*x 6+659342*db+1000000*dt+147438*du
  f18:14867181*x 1+246321*back+95199007*x 4+44386317*x 5+6901863*x 8+5371354*x 9+8522877*x 10+2732948*x 12≤13367284943225+53143387*x 6+72066649*db+100000000*dt+15448718*du

theorem main53 (b:Base53 x z ee db dt du ix sl back) (bad:Miss53 x db dt du ix back):Faces53 x db dt du ix back:=by
 cases bad with
 | full jn jt jo ln lm gate lost=>
  unfold Move48.limitCold51 at gate
  constructor
  · linarith only [b.n0,b.n1,b.p14,b.p15,b.p17,b.odd,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.hm,b.r0,b.r4,jo,ln,gate,lost,b.n3,b.bn,b.tn,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.n3,b.bn,b.dn,b.un,b.sn,b.hb,b.hm,b.r0,b.r4,jt,jo,ln,gate,lost,b.n1,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n3,b.p14,b.p16,b.p17,b.odd,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,b.r6,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r7,jt,jo,ln,gate,lost,b.n3,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n3,b.p10,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,jt,jo,ln,gate,lost,b.n0,b.n1,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,jt,jo,ln,gate,lost,b.n1,b.n3,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.p8,b.p14,b.p15,b.p17,b.odd,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,jt,jo,ln,gate,lost,b.n1,b.n3,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.n3,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,lost,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.odd,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,jo,ln,gate,lost,b.tn,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.p13,b.p14,b.p16,b.p17,b.s,b.cor,b.bn,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jt,jo,ln,gate,lost,b.n1,b.n3,b.tn,jn,lm]
  · linarith only [b.n0,b.n3,b.short39,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,jt,ln,gate,lost,b.n1,b.tn,jn,jo,lm]
  · linarith only [b.n3,b.p10,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,lost,b.n0,b.n1,b.tn,b.ixn,jn,lm]
  · linarith only [b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.odd,b.cor,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r7,jt,jo,ln,gate,lost,b.n0,b.n1,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r7,jt,jo,ln,gate,lost,b.n3,b.bn,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.p10,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,jo,ln,gate,lost,b.n3,b.bn,b.tn,b.ixn,jn,jt,lm]
  · linarith only [b.n3,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,b.r4,jt,jo,ln,gate,lost,b.n0,b.n1,b.tn,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.p10,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,jo,ln,gate,lost,b.n3,b.bn,b.tn,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.p14,b.p15,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,jt,jo,ln,gate,lost,b.n1,b.n3,b.bn,b.tn,jn,lm]
  · linarith only [b.n0,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,b.r7,jt,jo,ln,gate,lost,b.n1,b.n3,b.bn,b.tn,b.ixn,jn,lm]
 | fold jn jt jo ln lm gn ge gate lost=>
  unfold Move48.limit51 at gate
  constructor
  · linarith only [b.n0,b.n1,b.n3,b.bn,b.un,b.sn,b.hb,b.hm,b.r0,b.r4,jn,jt,ln,gate,gn,lost,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.tight42,b.bn,b.un,b.sn,b.hb,b.hm,b.r0,b.r4,jn,jt,ln,gate,gn,lost,b.n3,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.n3,b.bn,b.un,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,jn,jt,ln,gate,gn,lost,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.p11,b.tight42,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jn,jt,ln,gate,gn,lost,b.n3,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.n3,b.p10,b.p11,b.bn,b.un,b.sn,b.ha,b.hm,b.r0,jn,jt,ln,gate,gn,lost,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.p13,b.p16,b.p17,b.tight42,b.bn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jt,jo,ln,gate,gn,lost,b.n3,b.dn,b.tn,jn,lm,ge]
  · linarith only [b.n0,b.n1,b.n3,b.p8,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,gn,lost,b.dn,b.tn,b.ixn,jn,lm,ge]
  · linarith only [b.n0,b.n1,b.p9,b.short39,b.tight42,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jo,ln,gate,gn,ge,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p16,b.p17,b.odd,b.tight42,b.bn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jn,ln,gate,gn,ge,lost,b.n3,b.dn,b.tn,jt,jo,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.s,b.cor,b.bn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jn,jt,ln,gate,gn,lost,b.n3,b.dn,b.tn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.p14,b.p15,b.p17,b.odd,b.s,b.cor,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,jn,jt,ln,gate,gn,lost,b.n3,b.bn,b.dn,b.tn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.n3,b.bn,b.un,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,jt,jo,ln,gate,gn,lost,b.dn,b.tn,b.ixn,jn,lm,ge]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.odd,b.tight42,b.cor,b.bn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r7,jn,jt,ln,gate,gn,lost,b.n3,b.dn,b.tn,jo,lm,ge]
  · linarith only [b.n0,b.n1,b.p9,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,jn,jt,ln,gate,gn,lost,b.n3,b.bn,b.dn,b.tn,b.ixn,jo,lm,ge]
  · linarith only [b.n1,b.n3,b.p11,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,lm,gate,gn,lost,b.n0,b.dn,b.tn,b.ixn,jn,ge]
  · linarith only [b.n0,b.n1,b.n3,b.bn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,jt,jo,ln,gate,gn,lost,b.dn,b.tn,jn,lm,ge]
  · linarith only [b.n1,b.n3,b.p11,b.bn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,lm,gate,gn,lost,b.n0,b.dn,b.tn,b.ixn,jn,ge]
  · linarith only [b.n1,b.p14,b.p16,b.p17,b.odd,b.s,b.cor,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r6,jn,jt,ln,lm,gate,gn,lost,b.n0,b.n3,b.bn,b.dn,b.tn,jo,ge]
  · linarith only [b.n0,b.n1,b.n3,b.bn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,jt,jo,ln,gate,gn,lost,b.dn,b.tn,jn,lm,ge]
 | trim jn jt jo ln lm sm gate lost=>
  unfold Move48.limit51 at gate
  constructor
  · linarith only [b.n0,b.n1,b.p10,b.short39,b.tight42,b.bn,b.sn,b.hb,b.r0,b.r4,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.n3,b.short39,b.bn,b.sn,b.hb,b.hm,b.r0,b.r4,jn,jt,ln,gate,sm,lost,b.n1,b.dn,b.tn,b.un,b.ixn,jo,lm]
  · linarith only [b.n0,b.n1,b.n3,b.p10,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,sm,lost,b.dn,b.tn,b.un,b.ixn,jn,lm]
  · linarith only [b.n0,b.n3,b.short39,b.bn,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,jn,jt,ln,gate,sm,lost,b.n1,b.dn,b.tn,b.un,b.ixn,jo,lm]
  · linarith only [b.n0,b.n1,b.p10,b.short39,b.bn,b.sn,b.ha,b.hm,b.ixn,b.r0,jn,jt,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,jo,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p16,b.p17,b.short39,b.bn,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jt,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,jn,lm]
  · linarith only [b.n0,b.n1,b.p8,b.short39,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,lm]
  · linarith only [b.n0,b.n1,b.short39,b.tight42,b.bn,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,jt,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p16,b.p17,b.odd,b.tight42,b.bn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jn,ln,gate,sm,lost,b.n3,b.dn,b.tn,jt,jo,lm]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.short39,b.tight42,b.cor,b.bn,b.sn,b.ha,b.ixn,b.r0,b.r6,b.r7,jn,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,jt,jo,lm]
  · linarith only [b.n0,b.n3,b.short39,b.bn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,jt,ln,gate,sm,lost,b.n1,b.dn,b.tn,jn,jo,lm]
  · linarith only [b.n1,b.short39,b.tight42,b.bn,b.sn,b.ha,b.hb,b.hm,b.r0,b.r4,jo,ln,lm,gate,sm,lost,b.n0,b.n3,b.dn,b.tn,b.un,b.ixn,jn,jt]
  · linarith only [b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.odd,b.short39,b.cor,b.bn,b.sn,b.ha,b.ixn,b.r0,b.r7,jn,jt,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,jo,lm]
  · linarith only [b.n1,b.p9,b.short39,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,lm,gate,sm,lost,b.n0,b.n3,b.dn,b.tn,b.un,b.ixn,jn]
  · linarith only [b.n0,b.n1,b.p10,b.short39,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,lm]
  · linarith only [b.n1,b.n3,b.p9,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,lm,gate,sm,lost,b.n0,b.dn,b.tn,b.un,b.ixn,jn]
  · linarith only [b.n0,b.n1,b.p10,b.short39,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,b.ixn,jn,lm]
  · linarith only [b.n0,b.n3,b.short39,b.bn,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,jn,jt,ln,gate,sm,lost,b.n1,b.dn,b.tn,b.un,jo,lm]
  · linarith only [b.n0,b.n1,b.n3,b.p8,b.bn,b.sn,b.ha,b.hb,b.r0,b.r4,jt,jo,ln,gate,sm,lost,b.dn,b.tn,b.un,b.ixn,jn,lm]
