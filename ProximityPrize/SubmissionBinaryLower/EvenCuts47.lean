import ProximityPrize.SubmissionBinaryLower.EvenGlobal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000
theorem even_cut47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤303665000+1195*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤305140000+1142*x 6)
  (cases:(wall1RowIII x∧lossEven72 x∧wall1Correction x∧EvenSmall51 x z) ∨
   (wall1Fourth x∧wall1Correction x∧tsA x∧FourthRow47 x z)):
  terminalPrices x z:=by
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only [s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold terminalPrices directObjective leadingObjective evenObjective47
 rcases cases with ⟨riii,le,mass,row⟩ | ⟨riii,mass,ta,row⟩
 ·unfold wall1RowIII qDegree uDegree yDegree at riii
  unfold wall1Correction qDegree uDegree yDegree at mass
  unfold lossEven72 qDegree uDegree yDegree at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases disj with cc | ⟨c,p,bb⟩
  ·rcases row with row|(row|⟨big,row⟩)|(row|⟨big,row⟩)
   ·unfold EvenRow47 qDegree uDegree yDegree at row;linarith
   ·unfold EvenJoint32 qDegree uDegree yDegree at row;linarith
   ·unfold yDegree at big;unfold EvenRow47 qDegree uDegree yDegree at row;linarith
   ·unfold EvenJoint64 qDegree uDegree yDegree at row;linarith
   ·unfold yDegree at big;unfold EvenRow47 qDegree uDegree yDegree at row;linarith
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate35 at p
   rcases row with row|(row|⟨big,row⟩)|(row|⟨big,row⟩)
   ·unfold EvenRow47 qDegree uDegree yDegree at row;linarith
   ·unfold EvenJoint32 qDegree uDegree yDegree at row;linarith
   ·unfold yDegree at big;unfold EvenRow47 qDegree uDegree yDegree at row;linarith
   ·unfold EvenJoint64 qDegree uDegree yDegree at row;linarith
   ·unfold yDegree at big;unfold EvenRow47 qDegree uDegree yDegree at row;linarith
 ·by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  unfold wall1Correction qDegree uDegree yDegree at mass
  unfold wall1Fourth qDegree uDegree yDegree at riii
  unfold tsA at ta
  unfold FourthRow47 EvenRow47 qDegree uDegree yDegree at row
  rcases disj with cc | ⟨c,p,bb⟩
  ·linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,mass,ta,hz,hzt,short39,tight42,row,objD,objL,objE]
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate35 at p
   linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,mass,ta,hz,hzt,short39,tight42,row,objD,objL,objE]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
