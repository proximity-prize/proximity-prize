import ProximityPrize.SubmissionBinaryLower.StaticPE53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 39000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem closeStaticG53 {x:ℕ→ℚ} {z:ℚ} (b:Plain53 x z)
  (alpha:Exposure53 x z) (ri:wall1RowI x) (le:lossE x) (ar:GrowsMove48 0 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):False:=by
 have pe:∀{back:ℚ},PERows49 0 0 back (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)→ False:=fun w=>closeStaticPE53 b alpha ri le w
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 cases ar with
 | pe row=>exact pe row
 | c0m0 b0 b1 p0=>
  linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.s,b.short39,b.tight42,b.cor,b.r0,b0,p0]
 | c0m1 b0 b1 p0=>
  linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.s,b.short39,b.tight42,b.cor,b0,p0]
 | c1m0 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,p1,p2,lost]
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,p2,beta.q2,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p1,p2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,p3,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p1,p2,psi.q0,lost]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,p2,lost]
   ·linarith only [b.hz,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,p1,p2,p3,lost]
 | c1m1 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,p1,p2,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p2,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p1,p2,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,p3,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p1,p2,psi.q0,lost]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,p2,lost]
   ·linarith only [b.hz,b.n0,b.p11,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,b2,p1,p2,lost]
 | c2m0 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p2,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,psi.q0,lost]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,p2,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,p0,p2,alpha.q1,lost]
 | c2m1 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,p0,p1,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p0,p2,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,psi.q0,lost]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,p2,lost]
   ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,p0,p2,alpha.q1,lost]
 | c3m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c3m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b0,b1,p0,p2,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c4m0 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,p1,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p1,p2,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p2,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p2,gamma.q0]
 | c4m1 b0 b1 b2 p0 p1 p2 p3=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,p1,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p1,p2,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p2,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p2,gamma.q0]
 | c5m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,p0,beta.q1,lost]
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p2,beta.q1,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,psi.q0,lost]
  ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c5m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,p0,beta.q1,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p2,beta.q1,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,psi.q0,lost]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,p0,p1,gamma.q0]
 | c6m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.tight42,b.r0,b0,b1,p0,lost]
    ·linarith only [b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p2,beta.q1,lost]
    ·linarith only [b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,psi.q0,lost]
  ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c6m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.tight42,b0,b1,p0,lost]
    ·linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p1,beta.q1,beta.q2,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b0,b1,p0,p1,lost]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p2,beta.q1,lost]
    ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,psi.q0,lost]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.op1,b0,b1,p0,p1,gamma.q0]
 | c7m0 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b0,b1,p0,alpha.q0,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c7m1 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,alpha.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b3,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c8m0 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b1,b2,p0,p1,beta.q0,beta.q2]
  ·linarith only [b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,p2,gamma.q0]
 | c8m1 b0 b1 b2 b3 p0 p1 p2=>
  linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b1,b2,b3,p0,p1,alpha.q0,alpha.q1]
 | c9m0 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c9m1 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b3,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c10m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c10m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c11m0 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c11m1 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b3,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c12m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,p2,gamma.q0]
 | c12m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,p2,gamma.q0]
 | c13m0 b0 b1 b2 b3 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,beta.q0,beta.q2]
  ·linarith only [b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,p2,gamma.q0]
 | c13m1 b0 b1 b2 b3 p0 p1 p2=>
  linarith only [b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b3,p0,p1,alpha.q0,alpha.q1]
 | c14m0 b0 b1 b2 b3 p0 p1=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.op1,b.r0,b1,b2,p0,p1,beta.q0,beta.q1,beta.q2]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c14m1 b0 b1 b2 b3 p0 p1=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n1,b.p8,b.p10,b.p11,b.p15,b.op1,b1,b2,b3,p0,p1,beta.q0,beta.q1,beta.q2]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
 | c15m0 b0 b1 b2 b3 p0 p1=>
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.op1,b.r0,b0,b1,p0,p1,beta.q0,beta.q1,beta.q2]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c15m1 b0 b1 b2 b3 p0 p1=>
  linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b3,p0,p1,alpha.q0]
 | c16m0 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.r0,b0,b1,p0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,b0,b1,p0,p1,gamma.q0]
 | c16m1 b0 b1 b2 p0 p1 p2=>
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,ri,b0,b1,p0,beta.q0,beta.q2,phi.q0]
   ·rcases psi.more with lost|lost
    ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b0,b1,b2,p0,p1,lost]
    ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,lost]
  ·linarith only [b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b0,b1,p0,p1,gamma.q0]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
