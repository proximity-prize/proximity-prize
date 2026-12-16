import ProximityPrize.SubmissionBinaryLower.G48Move

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

theorem Move48.Fold {x:ℕ→ℚ} {z ee db dt du ix sl:ℚ} (m:Move48 x z ee db dt du ix sl)
    {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
    {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) {gap:ℚ} (gn:0≤ gap) (ge:36≤ db)
    (gate:Move48.limit x dt j (4200*loss+6640*db-5312*gap) 1 db) :
    325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8451200000*80+
      8223387500*db+9665000000*dt+8580000000*ix+1086000000*(sl+du)+8451200000*loss+5551200000*j ≤ 5100000000000+12460000000*gap := by
  unfold Move48.limit at gate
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
