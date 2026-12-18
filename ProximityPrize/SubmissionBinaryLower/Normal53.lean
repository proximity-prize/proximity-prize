import ProximityPrize.SubmissionBinaryLower.Faces53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 8000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem regular53 (m:Move48 x z ee db dt du ix sl back) (b:Base53 x z ee db dt du ix sl back) (bad:Miss53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x):Regular53 x db dt du ix back:=by
 have disj:=m.roof.cut m.core.row
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 cases bad with
 | full jn jt jo ln lm gate lost=>
  obtain ⟨_,f1,f2⟩:=facesFull53 b jn jt jo ln lm gate lost
  unfold Move48.limitCold51 at gate
  refine ⟨?_,?_,?_,.inl f1,.inr f2⟩
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n0,b.n3,b.p13,b.p14,b.p15,b.p16,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,cc,ri,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,jn,lm]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,jn,lm]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n0,b.n3,b.p8,b.p13,b.p14,b.p15,b.p16,b.odd,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,cc,ri,jn,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,b.ixn,lm]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,jn,lm]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n0,b.n3,b.p8,b.p13,b.p14,b.p15,b.p16,b.cor,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,cc,ri,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,b.ixn,jn,lm]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,lost,b.n1,b.bn,b.tn,jn,lm]
 | fold jn jt jo ln lm gn ge gate lost=>
  obtain ⟨_,f1,f2⟩:=facesFold53 b jn jt jo ln lm gn ge gate lost
  unfold Move48.limit51 at gate
  refine ⟨?_,?_,?_,.inr ⟨f2,?_⟩,.inl f1⟩
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.n3,b.p8,b.p13,b.p14,b.p15,b.p16,b.odd,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,cc,ri,jt,jo,ln,lm,gate,gn,lost,b.n0,b.bn,b.dn,b.tn,jn,ge]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,gn,lost,b.bn,b.dn,b.tn,jn,lm,ge]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.n3,b.p8,b.p13,b.p15,b.p16,b.odd,b.bn,b.un,b.sn,b.ha,b.hb,b.ixn,cc,jt,jo,ln,lm,gate,gn,lost,b.n0,b.dn,b.tn,jn,ge]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p15,b.bn,b.un,b.sn,b.ha,b.hb,b.ixn,c1,c2,c3,jt,jo,ln,gate,gn,lost,b.dn,b.tn,jn,lm,ge]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.n3,b.p8,b.p13,b.p14,b.p15,b.p16,b.odd,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,cc,ri,jt,jo,ln,lm,gate,gn,lost,b.n0,b.bn,b.dn,b.tn,jn,ge]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,gn,lost,b.bn,b.dn,b.tn,jn,lm,ge]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p13,b.p14,b.p15,b.p16,b.cor,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,cc,ri,jt,jo,ln,gate,gn,lost,b.bn,b.dn,b.tn,jn,lm,ge]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,gn,lost,b.bn,b.dn,b.tn,jn,lm,ge]
 | trim jn jt jo ln lm sm gate lost=>
  obtain ⟨_,f1,f2⟩:=facesTrim53 b jn jt jo ln lm sm gate lost
  unfold Move48.limit51 at gate
  refine ⟨?_,?_,?_,.inr ⟨f1,?_⟩,.inr f2⟩
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.n3,b.p8,b.p13,b.p15,b.p16,b.odd,b.bn,b.sn,b.ha,b.hb,b.ixn,cc,jt,jo,ln,lm,gate,sm,lost,b.n0,b.dn,b.tn,b.un,jn]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p15,b.bn,b.sn,b.ha,b.hb,b.ixn,c1,c2,c3,jt,jo,ln,gate,sm,lost,b.dn,b.tn,b.un,jn,lm]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.p8,b.p13,b.p15,b.p16,b.odd,b.short39,b.bn,b.sn,b.ha,b.hb,b.ixn,cc,jt,jo,ln,lm,gate,sm,lost,b.n0,b.n3,b.dn,b.tn,b.un,jn]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.p12,b.p13,b.p15,b.short39,b.bn,b.sn,b.ha,b.hb,b.ixn,c1,c2,c3,jt,jo,ln,gate,sm,lost,b.n3,b.dn,b.tn,b.un,jn,lm]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n1,b.n3,b.p8,b.p13,b.p15,b.p16,b.odd,b.bn,b.sn,b.ha,b.hb,b.ixn,cc,jt,jo,ln,lm,gate,sm,lost,b.n0,b.dn,b.tn,b.un,jn]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.n1,b.n3,b.p12,b.p13,b.p15,b.bn,b.sn,b.ha,b.hb,b.ixn,c1,c2,c3,jt,jo,ln,gate,sm,lost,b.dn,b.tn,b.un,jn,lm]
  ·rcases disj with cc|⟨c1,c2,c3⟩
   ·linarith only [b.n0,b.p13,b.p14,b.p15,b.p16,b.odd,b.s,b.un,b.sn,b.ha,b.hb,b.r4,cc,ri,jn,jt,jo,ln,gate,sm,lost,b.n1,b.n3,b.bn,b.dn,b.tn,b.ixn,lm]
   unfold terminalSmall.Predicate33 at c1
   unfold terminalSmall.Predicate35 at c2
   linarith only [b.n0,b.p12,b.p13,b.p14,b.p15,b.p16,b.s,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,c1,c2,c3,ri,jt,jo,ln,gate,sm,lost,b.n1,b.n3,b.bn,b.dn,b.tn,jn,lm]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
