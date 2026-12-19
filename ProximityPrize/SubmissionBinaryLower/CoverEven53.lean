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

theorem localCoverEven53 (b:Base53 x z ee db dt du ix sl back)
    (r:Primary53 x z ee db dt du ix sl back) (alts:Other53 x z ee db dt du ix sl back)
    (ri:wall1RowIII x) (le:lossEven72 x) (ar:EvenRows49 x z db (2*dt+du)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  cases ar with
  | s32Tiny h0 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 pay basic help ym
    cases alts with
    | bound h=>linarith only [b.n0,b.n1,b.n3,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ht,b.r0,ri,b.r7,h0,basic,h.q4,r.q2,b.r6]
    | toll h which=>
      rcases which with lost|lost
      · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,b.r7,h0,basic,lost,r.q4,r.q6,b.r6]
      · linarith only [b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.dn,b.un,b.ht,b.ixn,b.r6,b.r7,h0,pay,basic,help,ym,lost]
    | meter h need jn jt jo which=>linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,le,b.r7,h0,pay,basic,help,ym,h.q3,r.q6,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.bn,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,h0,basic,need,spent,lost,r.q6]
  | s64Tiny h0 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 pay basic help ym
    cases alts with
    | bound h=>linarith only [b.n0,b.n1,b.n3,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.dn,b.un,b.ht,b.r0,ri,b.r7,h0,basic,h.q4,r.q2,b.r6]
    | toll h which=>linarith only [b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r7,h0,pay,basic,help,ym,h.q0,h.q1,r.q5,b.r6]
    | meter h need jn jt jo which=>linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r7,h0,pay,basic,help,ym,h.q3,r.q6,b.r6]
    | wide need bp spent lost=>
      unfold Move48.needs52 at need
      linarith only [b.n0,b.n3,b.p9,b.p13,b.p16,b.p17,b.bn,b.tail,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,h0,basic,need,spent,lost,r.q6]
  | s128Lower h0 h1 h2 pay basic help more=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h0,h1,h2,pay,basic,more,r.q5,r.q6,b.r6]
  | s128Upper h0 h1 h2 pay basic help more=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
    linarith only [b.n0,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r7,h0,h2,pay,basic,help,more,r.q2,r.q5,r.q6,b.r6]
  | s128Mid h0 h1 h2 pay basic help more=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
    linarith only [b.n0,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ht,b.ixn,b.r7,h0,h1,h2,basic,help,more,r.q2,r.q5,r.q6,b.r6]
  | s128Big h0 h1 pay basic help more ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help more ym
    linarith only [b.n0,b.p8,b.p9,b.p13,b.p15,b.p16,b.p17,b.tail,b.dn,b.un,b.ixn,b.r6,b.r7,h0,h1,basic,help,more,ym,r.q0,r.q5,r.q6]
  | s256One h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h0,h1,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s256Two h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h1,h2,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s256Three h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h0,h1,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s256Four h0 h1 h2 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r7,h0,h1,h2,pay,basic,help,r.q5,r.q6,b.r6]
  | s256Five h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.op3,ri,le,b.n3,b.p9,b.p13,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,h0,h1,h3,pay,basic,help,r.q5,r.q6]
  | s256Big h0 h1 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
    linarith only [b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.op1,b.op3,ri,le,b.n3,b.p9,b.p13,b.p16,b.p17,b.tail,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,h0,h1,pay,basic,help,ym,r.q5,r.q6]
  | s512One h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h0,h1,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s512Two h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h1,h2,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s512Big h0 h1 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r7,h0,h1,pay,basic,help,ym,r.q5,r.q6,b.r6]
  | s1024One h0 h1 h2 h3 pay basic help=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.un,b.ixn,ri,b.r7,h0,h1,h3,pay,basic,help,r.q5,r.q6,b.r6]
  | s1024Big h0 h1 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
    linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.tail,b.dn,b.tn,b.un,b.ixn,b.r7,h0,h1,pay,basic,help,ym,r.q5,r.q6,b.r6]
  | s2048Big h0 pay basic help ym=>
    simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 pay basic help ym
    linarith only [b.hz,b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.tail,b.dn,b.un,b.ht,b.ixn,b.r6,b.r7,h0,pay,basic,help,ym,r.q5,r.q6]
