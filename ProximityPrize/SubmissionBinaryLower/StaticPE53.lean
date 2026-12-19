import ProximityPrize.SubmissionBinaryLower.Static53
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem closeStaticPE53 {x:ℕ→ℚ} {z:ℚ} (b:Plain53 x z)
  (alpha:Exposure53 x z) (ri:wall1RowI x) (le:lossE x) {back:ℚ} (ar:PERows49 0 0 back (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 cases ar with
 | ec32m0 b0 b1 sign guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.r0,b1,guard52,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,guard52,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,guard52,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.r0,b1,guard52,lost]
 | ec32m1 b0 b1 sign guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.short39,b.r0,b0,guard52,beta.q0]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,guard52,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,guard52,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b1,sign,guard52,lost]
 | ec33m0 b0 b1 sign guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b.r0,b1,guard52,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,guard52,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,guard52,lost]
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.r0,b1,guard52,lost]
 | ec33m1 b0 b1 sign guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.r0,b1,sign,guard52,beta.q0]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,guard52,lost]
   ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b0,b1,sign,guard52,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b1,sign,guard52,lost]
 | pep0m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row0,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b1,row0,lost]
 | pep0m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,row0,alpha.q1,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b1,sign,row0,lost]
 | pep1m0 b0 b1 sign row0 row1 row2 row3 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row2,row3,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b1,row3,beta.q0,phi.q0,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b1,row2,row3,lost]
   ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,b1,row0,row1,row2,row3,psi.q0]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,row2,row3,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row2,row3,lost]
   ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,b.tight42,b1,row3,lost]
 | pep1m1 b0 b1 sign row0 row1 row2 row3 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row2,row3,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row3,beta.q0,phi.q0,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row2,row3,lost]
   ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,row0,row1,row2,row3,psi.q0]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,row2,row3,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row2,row3,lost]
   ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,row3,lost]
 | pep2m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pep2m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,gamma.q0]
 | pep3m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pep3m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,gamma.q0]
 | pep4m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,row2,beta.q0,beta.q1]
  ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,row1,gamma.q0]
 | pep4m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,row2,beta.q0,beta.q1]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,row1,gamma.q0]
 | pep5m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row1,row2,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b0,b1,row1,alpha.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row1,row2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row2,beta.q0,beta.q1,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,row1,row2,psi.q0,lost]
  ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,row1,row2,gamma.q0]
 | pep5m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row1,row2,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b0,b1,row1,alpha.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b0,b1,sign,row1,row2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row2,beta.q0,beta.q1,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row1,row2,psi.q0,lost]
  ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,row1,row2,gamma.q0]
 | pep6m0 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,alpha.q1,alpha.q2]
 | pep6m1 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pep7m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,sign,row0,alpha.q0,alpha.q1]
 | pep7m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pep8m0 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,sign,row0,alpha.q0,alpha.q1]
 | pep8m1 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pep9m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b0,b1,sign,row0,alpha.q0,alpha.q1,alpha.q2]
 | pep9m1 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pep10m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.tight42,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pep10m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row0,alpha.q0]
 | pep11m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,alpha.q2]
 | pep11m1 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,alpha.q2]
 | pep12m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,sign,row0,alpha.q0,alpha.q1]
 | pep12m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pep13m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pep13m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b1,b2,sign,row0,alpha.q0]
 | pep14m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pep14m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,alpha.q0]
 | pep15m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pep15m1 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row0,alpha.q0]
 | pee0m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,row0,alpha.q1,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,b.r3,b0,b1,row0,lost]
   ·linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,row0,lost]
 | pee0m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,row0,alpha.q1,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.op1,b.r0,b0,b1,sign,row0,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p16,b.p17,b.short39,b.r0,b0,b1,sign,row0,lost]
   ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,row0,lost]
 | pee1m0 b0 b1 sign row0 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row0,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row0,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.r0,b1,row0,lost]
 | pee1m1 b0 b1 sign row0 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p16,b.p17,b.op1,b.r0,b0,b1,sign,row0,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,sign,row0,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row0,lost]
 | pee2m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row0,gamma.q0]
 | pee2m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pee3m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row0,gamma.q0]
 | pee3m1 b0 b1 sign row0 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pee4m0 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row1,row2,lost]
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row2,beta.q0,phi.q0,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row1,row2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row1,beta.q0,beta.q1,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row1,row2,lost]
  ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row0,row1,row2,gamma.q0]
 | pee4m1 b0 b1 sign row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row1,row2,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row2,beta.q0,phi.q0,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b0,b1,sign,row1,row2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row1,beta.q0,beta.q1,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row1,row2,psi.q0,lost]
  ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,row1,row2,gamma.q0]
 | pee5m0 b0 b1 sign row0 row1 row2 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.r0,b1,row1,row2,beta.q0,phi.q0]
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row1,row2,psi.q0]
  ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row1,row2,gamma.q0]
 | pee5m1 b0 b1 sign row0 row1 row2 moreQ guard52=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row1,row2,beta.q0,phi.q0]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row1,row2,psi.q0]
  ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row1,row2,gamma.q0]
 | pee6m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee6m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee7m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.r0,b.r3,b1,b2,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee7m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee8m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee8m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,sign,row0,alpha.q0,alpha.q1]
 | pee9m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee9m1 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee10m0 b0 b1 b2 sign row0 row1 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b1,b2,row0,row1,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.tight42,b.op1,b.r0,b.r3,b0,b1,row0,gamma.q0]
 | pee10m1 b0 b1 b2 sign row0 row1 moreQ guard51 guard52=>
  linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,sign,row0,row1,alpha.q0,alpha.q2]
 | pee11m0 b0 b1 sign row0 moreQ guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee11m1 b0 b1 sign row0 moreQ guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee12m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee12m1 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee13m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b1,b2,row0,alpha.q0,alpha.q1]
 | pee13m1 b0 b1 b2 sign row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b1,b2,sign,row0,alpha.q0]
 | pee14m0 b0 b1 b2 sign row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee14m1 b0 b1 b2 sign row0 moreQ guard51=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,alpha.q0]
 | pee15m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,row0,alpha.q1,alpha.q2]
 | pee15m1 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,sign,row0,alpha.q0,alpha.q1]
 | pee16m0 b0 b1 row0 guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,row0,guard51,guard52,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,guard51,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,guard52,gamma.q0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,guard51,lost]
 | pee17m0 b0 b1 row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·rcases gamma.more with lost|lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,row0,lost]
   ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,row0,lost]
 | pee18m0 b0 b1 row0 guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,gamma.q0]
 | pee19m0 b0 b1 row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,gamma.q0]
 | pee20m0 b0 b1 row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,row1,beta.q0,beta.q1]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,row2,gamma.q0]
 | pee21m0 b0 b1 row0 row1 row2 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,row2,beta.q0,beta.q1]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,row1,gamma.q0]
 | pee22m0 b0 b1 b2 row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee23m0 b0 b1 b2 row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pee24m0 b0 b1 b2 row0 guard51 guard52=>
  linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee25m0 b0 b1 row0 guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,alpha.q2]
 | pee26m0 b0 b1 b2 row0 moreQ guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,row0,alpha.q2]
 | pee27m0 b0 b1 row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee28m0 b0 b1 b2 row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee29m0 b0 b1 b2 row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pee30m0 b0 b1 b2 row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee31m0 b0 b1 row0 guard51 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee34m0 b0 b1 sign row0 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,alpha.q1,alpha.q2]
 | pee34m1 b0 b1 sign row0 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee35m0 b0 b1 sign row0 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row0,alpha.q1,alpha.q2]
 | pee35m1 b0 b1 sign row0=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.op1,b0,b1,row0,alpha.q1,alpha.q2]
 | pee36m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pee36m1 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,row0,alpha.q1,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,row0,gamma.q0]
 | pee37m0 b0 b1 sign row0 moreQ guard51 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,row0,alpha.q1,alpha.q2]
 | pee37m1 b0 b1 sign row0 moreQ guard51=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee38m0 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b1,sign,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee38m1 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee39m0 b0 b1 b2 sign row0 moreQ guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.op1,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee39m1 b0 b1 b2 sign row0 moreQ guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pee40m0 b0 b1 b2 sign row0 guard52=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,sign,row0,alpha.q1,alpha.q2]
 | pee40m1 b0 b1 b2 sign row0 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee41m0 b0 b1 sign row0 guard51=>
  linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b1,row0,alpha.q2]
 | pee41m1 b0 b1 sign row0 guard51=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b1,sign,row0,alpha.q2]
 | pee42m0 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b1,b2,row0,alpha.q2]
 | pee42m1 b0 b1 b2 sign row0 guard51 guard52=>
  linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,alpha.q2]
 | pee43m0 b0 b1 sign row0 guard51=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.op1,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee43m1 b0 b1 sign row0 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee44m0 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b1,row0,alpha.q1,alpha.q2]
 | pee44m1 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee45m0 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.op1,b1,row0,alpha.q0,alpha.q1,alpha.q2]
 | pee45m1 b0 b1 b2 sign row0 guard52=>
  linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b1,b2,row0,alpha.q0,alpha.q1]
 | pee46m0 b0 b1 b2 sign row0 guard51=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b1,row0,alpha.q0,alpha.q1]
 | pee46m1 b0 b1 b2 sign row0 guard52=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.op1,b0,b1,row0,alpha.q0,alpha.q1]
 | pee47m0 b0 b1 sign row0 moreQ guard51 guard52=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b1,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b1,row0,gamma.q0]
 | pee47m1 b0 b1 sign row0 moreQ guard51=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.op1,b1,sign,row0,beta.q0,beta.q1]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.op1,b0,b1,sign,row0,gamma.q0]
