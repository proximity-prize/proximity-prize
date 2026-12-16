import ProximityPrize.SubmissionBinaryLower.G48Move

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

theorem Move48.Eff {x:ℕ→ℚ} {z ee db dt du ix sl:ℚ} (m:Move48 x z ee db dt du ix sl)
    {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5) :
    9176*1479061+312*(2097152-x 4-x 5-x 6-ee)+2556*x 6+10346*j-1+8288*dt+4200*x 4+
      6640*db+2072*(4194300+x 1) ≤ 23562000000 := by
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,ar⟩:=m
  have disj:=roof.cut base.row
  obtain ⟨ixn,r0,r1,r2,_,_,_⟩:=roof
  obtain ⟨row,hz,short39,tight42,ri,cor,le,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
