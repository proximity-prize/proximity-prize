import ProximityPrize.SubmissionBinaryLower.Choose53
import ProximityPrize.SubmissionBinaryLower.CoverPE53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 28000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem localCoverG53 (b:Base53 x z ee db dt du ix sl back)
    (r:Primary53 x z ee db dt du ix sl back) (alts:Other53 x z ee db dt du ix sl back)
    (ri:wall1RowI x) (le:lossE x) (ar:GrowsMove49 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
  have pe:=localCoverPE53 b r alts ri le
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  cases ar with
  | pe row=>exact pe row
  | c0m0 b0 b1 p0=>
    linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.s,b.short39,b.tight42,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,b0,p0]
  | c0m1 b0 b1 p0=>
    linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.s,b.short39,b.tight42,b.cor,b.dn,b.tn,b.un,b0,p0,b.r6]
  | c1m0 b0 b1 b2 p0 p1 p2 p3 p4 p5 sphere=>
    cases alts with
    | bound h=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,p3,h.q0,h.q3]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p1,p3,h.q0,h.q1,r.q6]
    | meter h need jn jt jo which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p1,p2,p3,h.q0]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p2,p3,sphere,need,spent,lost]
  | c1m1 b0 b1 b2 p0 p1 p2 p3 p4 p5 sphere=>
    cases alts with
    | bound h=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.tn,b.un,b0,b1,p0,p2,p3,h.q0,h.q3,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.un,b0,b1,p1,p3,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.dn,b.tn,b.un,b0,b1,p1,p2,p3,h.q0,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p2,p3,sphere,need,spent,lost]
  | c2m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n0,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,p2,h.q1,h.q3,r.q6]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p2,h.q0,r.q6]
    | meter h need jn jt jo which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q0]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c2m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.r0,b0,b1,p2,h.q0,h.q2,h.q3,h.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,p0,p2,h.q0,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.dn,b.tn,b.un,b0,b1,p0,p1,p2,h.q0,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c3m0 b0 b1 b2 p0 p1 p2 p3 p4 p5 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b.r7,b0,b1,p0,p2,h.q0,h.q1,r.q6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c3m1 b0 b1 b2 p0 p1 p2 p3 p4 p5 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.r0,b0,b1,p1,h.q0,h.q2,h.q3,h.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p8,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c4m0 b0 b1 b2 p0 p1 p2 p3 sphere _=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b1,p1,h.q1,h.q3,r.q2]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.dn,b.tn,b.un,b.ixn,b.r6,b1,p0,p1,h.q0]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b1,p0,p1,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p14,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b1,p0,p1,sphere,need,spent,lost]
  | c4m1 b0 b1 b2 p0 p1 p2 p3 sphere _=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.r0,b0,b1,p1,h.q0,h.q2,h.q3,h.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,b0,b1,p0,p1,h.q0,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p10,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,sphere,need,spent,lost]
  | c5m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p1,p2,h.q2,h.q3]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p2,h.q0,r.q1]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b.ixn,b.r6,b0,b1,p1,p2,jt,jo,lost,h.q0]
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,jt,lost]
      · linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.r0,b.r6,b0,b1,p0,p1,sphere,need,jt,lost]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c5m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.r0,b0,b1,p1,p2,h.q0,h.q2,h.q3,h.q4,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,p0,p2,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,p1,p2,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,p0,p1,p2,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.r0,b0,b1,p0,p1,sphere,need,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c6m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,p1,p2,h.q1,h.q3]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p2,h.q0,r.q1]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b.ixn,b.r6,b0,b1,p1,p2,jt,jo,lost,h.q0]
      · linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,jt,lost]
      · linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.r0,b.r6,b0,b1,p0,p1,need,jt,lost]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p1,p2,sphere,need,spent,lost]
  | c6m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.n0,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.r0,b0,b1,p1,p2,h.q0,h.q2,h.q3,h.q4,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,p0,p2,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>
      unfold Move48.needs52 at need
      rcases which with lost|lost|lost
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.en,b.dn,b.un,b.ht,b0,b1,p1,p2,jt,jo,lost,h.q0,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.en,b.dn,b.tn,b.un,b0,b1,p0,p1,p2,jt,lost,b.r6]
      · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.bn,b.en,b.dn,b.tn,b.un,b.r0,b0,b1,p0,p1,need,jt,lost,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.hz,b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b2,p1,p2,sphere,need,spent,lost,b.r6]
  | c7m0 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p2,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c7m1 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.r0,b0,b1,p1,h.q0,h.q3,h.q4,r.q2,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p1,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b3,p0,p1,p2,sphere,need,spent,lost,b.r6]
  | c8m0 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b1,b2,p0,p1,h.q1,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p1,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b1,b2,p0,p1,sphere,need,spent,lost]
  | c8m1 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.un,b.r0,b1,b2,p0,p1,h.q1,h.q2,r.q2,r.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p1,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b1,b2,b3,p0,p1,sphere,need,spent,lost,b.r6]
  | c9m0 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p2,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c9m1 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.tn,b.un,b.r0,b0,b1,p0,p1,p2,h.q0,h.q3,h.q4,r.q2,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p1,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b3,p0,p1,p2,sphere,need,spent,lost,b.r6]
  | c10m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p2,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c10m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.r0,b0,b1,p1,p2,h.q0,h.q3,h.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p1,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b2,p0,p1,p2,sphere,need,spent,lost,b.r6]
  | c11m0 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q0,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,h.q0,r.q6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c11m1 b0 b1 b2 b3 p0 p1 p2 p3 p4 sphere=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.r0,b0,b1,p1,h.q0,h.q3,h.q4,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b.tail,b.dn,b.un,b0,b1,b3,p0,p2,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b3,p0,p1,p2,sphere,need,spent,lost,b.r6]
  | c12m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p2,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c12m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b0,b1,p0,p1,p2,h.q0,h.q3,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p2,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r3,b.r4,b0,b1,b2,p0,p1,p2,sphere,need,spent,lost,b.r6]
  | c13m0 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,h.q1,r.q4]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r7,b0,b1,p0,p1,h.q0,h.q1,r.q6,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p1,sphere,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,sphere,need,spent,lost]
  | c13m1 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.un,b.r0,b0,b1,p0,p1,h.q1,h.q2,r.q2,r.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.dn,b.un,b.ht,b0,b1,p0,p1,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b3,p0,p1,sphere,need,spent,lost,b.r6]
  | c14m0 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b1,b2,p0,p1,h.q1,r.q2,r.q4,r.q5]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b1,b2,p0,p1,h.q0,r.q1]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b1,b2,p0,p1,sphere,need,spent,lost]
  | c14m1 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n0,b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.un,b.r0,b1,b2,p0,p1,h.q1,h.q2,r.q2,r.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b1,b2,b3,p0,p1,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b1,b2,b3,p0,p1,sphere,need,spent,lost,b.r6]
  | c15m0 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.tail,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,h.q1,r.q4,r.q5]
    | toll h which=>linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p0,p1,h.q0,r.q1]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,sphere,need,spent,lost]
  | c15m1 b0 b1 b2 b3 p0 p1 p2 p3 sphere=>
    cases alts with
    | bound h=>linarith only [b.n0,b.n3,b.p8,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.tail,b.un,b.r0,b0,b1,p0,p1,h.q1,h.q2,r.q2,r.q4,r.q5,b.r6]
    | toll h which=>linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b.tail,b.dn,b.tn,b.un,b0,b1,b3,p0,p1,h.q0,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b0,b1,p0,p1,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b3,p0,p1,sphere,need,spent,lost,b.r6]
  | c16m0 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b0,b1,p1,p2,h.q0,h.q3,r.q5]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p2,h.q0,h.q1,r.q6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ixn,b.r6,b0,b1,p0,p1,p2,sphere,h.q1,h.q3]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p9,b.p15,b.p16,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,b0,b1,p0,p1,p2,sphere,need,spent,lost]
  | c16m1 b0 b1 b2 p0 p1 p2 p3 p4 sphere _=>
    cases alts with
    | bound h=>linarith only [b.hz,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.r0,b0,b1,p1,h.q0,h.q3,h.q4,r.q2,b.r6]
    | toll h which=>linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b.tail,b.dn,b.un,b0,b1,p0,p2,h.q0,h.q1,r.q1,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b0,b1,p0,p2,p4,sphere,h.q0,h.q1,h.q3,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n1,b.p8,b.p9,b.p10,b.p15,b.tail,b.dn,b.un,b.ht,b.r0,b.r4,b0,b1,b2,p0,p1,p2,sphere,need,spent,lost,b.r6]
