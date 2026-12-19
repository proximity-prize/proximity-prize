import ProximityPrize.SubmissionBinaryLower.Choose53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem localCoverPE53 (b:Base53 x z ee db dt du ix sl back)
    (r:Primary53 x z ee db dt du ix sl back) (alts:Other53 x z ee db dt du ix sl back)
    (ri:wall1RowI x) (le:lossE x) (ar:PERows49 db (2*dt+du) back (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  cases ar with
  | ec32m0 b0 b1 sign guard52=>
    linarith only [b.n0,b.n1,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,guard52,r.q0,r.q1,r.q6]
  | ec32m1 b0 b1 sign guard52=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,sign,guard52,r.q0,r.q2,b.r6]
  | ec33m0 b0 b1 sign guard52=>
    linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b1,guard52,r.q0]
  | ec33m1 b0 b1 sign guard52=>
    linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,sign,guard52,r.q0,b.r6]
  | pep0m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q1,r.q2,r.q4,r.q5]
  | pep0m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,row0,r.q2,r.q4,r.q6,b.r6]
  | pep1m0 b0 b1 sign row0 row1 row2 row3 moreQ guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row2,h.q3,h.q4,r.q6]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row1,row2,h.q0]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b1,row1,row3,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b1,row1,row2,row3,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b1,row1,row2,row3,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,row0,row1,row3,guard52,need,spent,lost]
  | pep1m1 b0 b1 sign row0 row1 row2 row3 moreQ guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.tn,b.un,b0,b1,row0,row2,h.q1,h.q3,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,row1,row2,h.q0,b.r6]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,row1,row3,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,row1,row2,row3,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,row1,row2,row3,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,row0,row1,row3,guard52,need,spent,lost]
  | pep2m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,b1,row0,r.q1,r.q2,r.q4,r.q5]
  | pep2m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,b1,row0,r.q2,r.q4,r.q6,b.r6]
  | pep3m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q4]
  | pep3m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q4,b.r6]
  | pep4m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row2,h.q3]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b0,b1,row0,h.q0,h.q1,r.q1,r.q4,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.un,b1,row0,row1,guard51,h.q2,h.q3,r.q0,r.q6,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.r0,b.r6,b0,row0,row2,guard52,need,spent,lost]
  | pep4m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b0,b1,row0,row2,h.q3,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b0,b1,row0,h.q0,h.q1,r.q1,r.q4,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.dn,b.un,b0,b1,row0,row1,guard51,h.q2,h.q3,r.q0,r.q6,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.r0,b.r6,b0,row0,row2,guard52,need,spent,lost]
  | pep5m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,row2,h.q3]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row2,h.q0]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,row0,row1,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,row0,row1,row2,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,row0,row1,row2,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,row0,row1,guard52,need,spent,lost]
  | pep5m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.tn,b.un,b0,b1,row0,row1,row2,h.q3,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.dn,b.tn,b.un,b0,b1,sign,row0,row2,h.q0,b.r6]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,row0,row1,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,sign,row0,row1,row2,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,sign,row0,row1,row2,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,row0,row1,guard52,need,spent,lost]
  | pep6m0 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.hz,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r3,b1,sign,row0,r.q1,r.q4,r.q5,r.q6,b.r6]
  | pep6m1 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,row0,r.q1,r.q2,r.q4,r.q5,b.r6]
  | pep7m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,row0,r.q3,r.q4,r.q5]
  | pep7m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pep8m0 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,b2,row0,r.q2,r.q3,r.q6,b.r6]
  | pep8m1 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pep9m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q3,r.q4,r.q5]
  | pep9m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pep10m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,r.q3,r.q4,r.q5]
  | pep10m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q3,r.q4,r.q5,b.r6]
  | pep11m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.r0,b1,row0,r.q1,r.q4,r.q5,r.q6,b.r6]
  | pep11m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q1,r.q4,r.q5,r.q6,b.r6]
  | pep12m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,r.q4,r.q6]
  | pep12m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q2,r.q4,r.q5,b.r6]
  | pep13m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,row0,r.q2,r.q3,r.q4,r.q5]
  | pep13m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pep14m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,r.q1,r.q2,r.q3,r.q6]
  | pep14m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q0,r.q1,r.q2,b.r6]
  | pep15m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,r.q3,r.q4,r.q5,r.q6]
  | pep15m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee0m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,b0,row0,r.q3,r.q4,r.q5,r.q6]
  | pee0m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,sign,row0,r.q4,r.q6,b.r6]
  | pee1m0 b0 b1 sign row0 moreQ guard52=>
    linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q1,r.q4,r.q5]
  | pee1m1 b0 b1 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q4,r.q6,b.r6]
  | pee2m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,r.q3,r.q4,r.q5]
  | pee2m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q3,r.q4,r.q5,b.r6]
  | pee3m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q0,r.q2,r.q4]
  | pee3m1 b0 b1 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q4,r.q6,b.r6]
  | pee4m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,row2,h.q0,h.q3,h.q4]
    | toll h which=>
      rcases which with lost|lost
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,lost,r.q4,h.q0]
      · linarith only [b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,lost]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b.ixn,b.r6,b0,b1,row0,row2,jt,jo,lost,h.q0]
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,row2,jt,lost]
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,row2,jt,lost]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,b1,row0,row2,guard52,need,spent,lost]
  | pee4m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,row1,row2,h.q0,h.q4]
    | toll h which=>
      rcases which with lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,row0,lost,r.q4,h.q0,b.r6]
      · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,row0,row1,lost,b.r6]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,row0,row2,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,sign,row0,row1,row2,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,sign,row0,row1,row2,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,b0,b1,row0,row2,guard52,need,spent,lost]
  | pee5m0 b0 b1 sign row0 row1 row2 moreQ guard52=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,b.r6,b1,row0,row1,h.q2,h.q3,h.q4,r.q5]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,row1,h.q0,r.q1]
    | meter h need jn jt jo which=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row1,row2,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,b1,row0,row1,guard52,need,spent,lost]
  | pee5m1 b0 b1 sign row0 row1 row2 moreQ guard52=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.r6,b0,b1,sign,row0,row1,h.q0,h.q2,h.q4,r.q5]
    | toll h which=>linarith only [b.p9,b.p10,b.p15,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,sign,row0,row1,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b0,b1,row1,row2,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,b0,b1,row0,row1,guard52,need,spent,lost]
  | pee6m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5,r.q6]
  | pee6m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q3,r.q4,r.q5,b.r6]
  | pee7m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5,r.q6]
  | pee7m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pee8m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ixn,b.r6,b1,b2,row0,h.q1,h.q3,r.q4,r.q5]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,h.q0,h.q1,r.q4]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,row0,guard51,h.q0,h.q1,r.q6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r3,b.r4,b.r6,b1,b2,row0,guard52,need,spent,lost]
  | pee8m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,r.q3,r.q4,r.q5,b.r6]
  | pee9m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q3,r.q4,r.q5]
  | pee9m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee10m0 b0 b1 b2 sign row0 row1 moreQ guard51 guard52=>
    linarith only [b.hz,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,row0,row1,r.q0,r.q3,r.q5,r.q6]
  | pee10m1 b0 b1 b2 sign row0 row1 moreQ guard51 guard52=>
    linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,sign,row0,row1,r.q0,r.q2,r.q5,b.r6]
  | pee11m0 b0 b1 sign row0 moreQ guard52=>
    linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5]
  | pee11m1 b0 b1 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee12m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5,r.q6]
  | pee12m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee13m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5]
  | pee13m1 b0 b1 b2 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pee14m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ht,b.ixn,b.r6,b1,row0,h.q3,r.q4,r.q5]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,h.q0,r.q4]
    | meter h need jn jt jo which=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,row0,guard51,h.q0,h.q1,h.q2,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r4,b.r6,b1,row0,guard52,need,spent,lost]
  | pee14m1 b0 b1 b2 sign row0 moreQ guard51=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q1,r.q2,r.q3,b.r6]
  | pee15m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5]
  | pee15m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee16m0 b0 b1 row0 guard51 guard52=>
    linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r6,b0,row0,guard51,guard52,r.q0,r.q1,r.q2,r.q5]
  | pee17m0 b0 b1 row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee18m0 b0 b1 row0 guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q4,r.q6,b.r6]
  | pee19m0 b0 b1 row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b0,b1,row0,r.q2,r.q4,r.q6,b.r6]
  | pee20m0 b0 b1 row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b0,b1,row1,h.q1,h.q3,r.q2,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.un,b0,b1,row0,h.q0,h.q1,r.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,row0,row2,h.q3,r.q0,r.q5,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.tail,b.dn,b.un,b.r0,b.r3,b.r4,b.r6,b0,row0,row1,guard52,need,spent,lost]
  | pee21m0 b0 b1 row0 row1 row2 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b0,b1,row0,row2,h.q3,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b0,b1,row0,h.q0,h.q1,r.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,row0,row1,h.q3,r.q0,r.q5,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,row0,guard52,need,spent,lost]
  | pee22m0 b0 b1 b2 row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee23m0 b0 b1 b2 row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,b2,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee24m0 b0 b1 b2 row0 guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q4,r.q6,b.r6]
  | pee25m0 b0 b1 row0 guard51 guard52=>
    linarith only [b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,row0,r.q1,r.q2,r.q4,r.q5,b.r6]
  | pee26m0 b0 b1 b2 row0 moreQ guard51 guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee27m0 b0 b1 row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b0,b1,row0,r.q2,r.q4,r.q6,b.r6]
  | pee28m0 b0 b1 b2 row0 moreQ guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee29m0 b0 b1 b2 row0 moreQ guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,b2,row0,r.q1,r.q2,r.q4,r.q6,b.r6]
  | pee30m0 b0 b1 b2 row0 moreQ guard52=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,row0,r.q1,r.q2,r.q3,r.q6,b.r6]
  | pee31m0 b0 b1 row0 guard51 guard52=>
    linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.tail,b.dn,b.tn,b.un,b.r0,b0,b1,row0,r.q0,r.q2,r.q5,r.q6,b.r6]
  | pee34m0 b0 b1 sign row0 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q4]
  | pee34m1 b0 b1 sign row0 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,b0,sign,row0,r.q2,r.q4,b.r6]
  | pee35m0 b0 b1 sign row0 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q4]
  | pee35m1 b0 b1 sign row0=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q4,b.r6]
  | pee36m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q4,r.q5]
  | pee36m1 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b0,sign,row0,r.q3,r.q4,r.q5,b.r6]
  | pee37m0 b0 b1 sign row0 moreQ guard51 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q4]
  | pee37m1 b0 b1 sign row0 moreQ guard51=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee38m0 b0 b1 b2 sign row0 guard51=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,row0,r.q2,r.q3,r.q4,r.q6,b.r6]
  | pee38m1 b0 b1 b2 sign row0 guard51=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.dn,b.tn,b.un,b1,sign,row0,r.q2,r.q4,r.q6,b.r6]
  | pee39m0 b0 b1 b2 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q3,r.q5,r.q6]
  | pee39m1 b0 b1 b2 sign row0 moreQ guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pee40m0 b0 b1 b2 sign row0 guard52=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,row0,r.q1,r.q4,r.q6]
  | pee40m1 b0 b1 b2 sign row0 guard52=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pee41m0 b0 b1 sign row0 guard51=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,row0,r.q1,r.q2,r.q4,r.q6,b.r6]
  | pee41m1 b0 b1 sign row0 guard51=>
    linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.tail,b.dn,b.tn,b.un,b.r0,b1,row0,r.q0,r.q1,r.q2,r.q5,b.r6]
  | pee42m0 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,b2,row0,r.q1,r.q6,b.r6]
  | pee42m1 b0 b1 b2 sign row0 guard51 guard52=>
    linarith only [b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.tail,b.dn,b.tn,b.un,b.r0,b1,b2,row0,r.q1,r.q5,r.q6,b.r6]
  | pee43m0 b0 b1 sign row0 guard51=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q4,r.q6]
  | pee43m1 b0 b1 sign row0 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,b1,sign,row0,r.q2,r.q4,b.r6]
  | pee44m0 b0 b1 b2 sign row0 guard51=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,row0,r.q2,r.q3,r.q4,r.q6,b.r6]
  | pee44m1 b0 b1 b2 sign row0 guard51=>
    linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,row0,r.q1,r.q2,r.q4,r.q6,b.r6]
  | pee45m0 b0 b1 b2 sign row0 guard51=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,r.q2,r.q4,r.q6]
  | pee45m1 b0 b1 b2 sign row0 guard52=>
    linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,b1,b2,sign,row0,r.q2,r.q4,b.r6]
  | pee46m0 b0 b1 b2 sign row0 guard51=>
    linarith only [b.n1,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,b1,row0,r.q0,r.q2,r.q6]
  | pee46m1 b0 b1 b2 sign row0 guard52=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.dn,b.tn,b.un,b0,b1,sign,row0,r.q0,r.q2,b.r6]
  | pee47m0 b0 b1 sign row0 moreQ guard51 guard52=>
    cases alts with
    | bound h=>linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.tail,b.un,b.r6,b1,row0,h.q3,h.q4,r.q2,r.q4,r.q5,r.q6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,h.q0,r.q6]
    | meter h need jn jt jo which=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b1,row0,guard51,h.q2,h.q3,r.q0]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.tail,b.dn,b.tn,b.un,b.r0,b.r3,b.r4,b.r6,b1,row0,guard52,need,spent,lost]
  | pee47m1 b0 b1 sign row0 moreQ guard51=>
    linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.tail,b.dn,b.tn,b.un,b.r0,b1,sign,row0,r.q0,r.q1,r.q2,r.q5,b.r6]
