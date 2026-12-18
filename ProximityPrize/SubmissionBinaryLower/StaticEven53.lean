import ProximityPrize.SubmissionBinaryLower.Static53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 39000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem closeStaticEven53 {x:ℕ→ℚ} {z:ℚ} (b:Plain53 x z)
  (alpha:Exposure53 x z) (ri:wall1RowIII x) (le:lossEven72 x) (ar:EvenRows49 x z 0 0):False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 cases ar with
 | s128Lower h0 h1 h2 pay basic help more=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h1,h2,basic,help,beta.q0,beta.q1]
  ·linarith only [b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,ri,h1,h2,pay,basic,more,gamma.q0]
 | s128Upper h0 h1 h2 pay basic help more=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h2,basic,help,more,beta.q1,phi.q0]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,h2,basic,help,more,psi.q0]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h2,basic,more,lost]
   ·linarith only [b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,h2,more,alpha.q1,lost]
 | s128Mid h0 h1 h2 pay basic help more=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help more
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,h2,basic,help,more,phi.q0]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,h2,basic,help,more,psi.q0]
  ·rcases gamma.more with lost|lost
   ·linarith only [b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h2,basic,more,lost]
   ·linarith only [b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,h2,more,alpha.q1,lost]
 | s128Big h0 h1 pay basic help more ym=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help more ym
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,basic,help,more,ym,beta.q1,phi.q0]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,basic,help,more,ym,psi.q0]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h1,pay,basic,more,gamma.q0]
 | s256One h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,ri,h1,h2,h3,basic,help,alpha.q0,alpha.q1]
 | s256Two h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,h3,basic,help,alpha.q0,alpha.q1]
 | s256Three h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,h3,basic,help,alpha.q0,alpha.q1]
 | s256Four h0 h1 h2 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 pay basic help
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h1,h2,basic,help,beta.q0,beta.q1]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,pay,basic,help,gamma.q0]
 | s256Five h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  rcases alpha.more with beta|gamma
  ·linarith only [b.n0,b.n3,b.p13,b.p16,b.p17,b.op1,b.r0,b.r2,b.r3,h1,h2,h3,basic,help,beta.q0,beta.q1]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,h3,pay,basic,help,gamma.q0]
 | s256Big h0 h1 pay basic help ym=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,help,ym,beta.q1,beta.q2,lost]
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.tight42,b.r0,b.r3,basic,beta.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,psi.q0]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h1,pay,basic,help,ym,gamma.q0]
 | s512One h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h0,h1,h3,basic,help,alpha.q0,alpha.q1]
 | s512Two h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,h3,basic,help,alpha.q0,alpha.q1]
 | s512Big h0 h1 pay basic help ym=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p11,b.p13,b.p15,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,help,ym,beta.q1,beta.q2,lost]
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.tight42,b.r0,b.r3,basic,beta.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,psi.q0]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h1,pay,basic,help,ym,gamma.q0]
 | s1024One h0 h1 h2 h3 pay basic help=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 h2 h3 pay basic help
  linarith only [b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.r1,b.r3,h1,h2,h3,basic,help,alpha.q0,alpha.q1]
 | s1024Big h0 h1 pay basic help ym=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 h1 pay basic help ym
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,help,ym,beta.q1,phi.q0,lost]
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.tight42,b.r0,b.r3,basic,beta.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,lost]
   ·linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,psi.q0]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h1,pay,basic,help,ym,gamma.q0]
 | s2048Big h0 pay basic help ym=>
  simp only [EvenRow49,qDegree,uDegree,yDegree] at h0 pay basic help ym
  rcases alpha.more with beta|gamma
  ·rcases beta.more with phi|psi
   ·rcases phi.more with lost|lost|lost
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,b.r3,h0,pay,help,ym,beta.q1,phi.q0,lost]
    ·linarith only [b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.tight42,b.r0,b.r3,basic,beta.q1,phi.q0,lost]
    ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.r0,b.r3,h0,pay,basic,help,ym,lost]
   ·linarith only [b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,h0,pay,basic,help,ym,psi.q0]
  ·linarith only [b.hz,b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r1,b.r3,h0,pay,basic,help,ym,gamma.q0]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
