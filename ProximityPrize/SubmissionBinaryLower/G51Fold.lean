import ProximityPrize.SubmissionBinaryLower.G51Full
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8400

theorem Move48.Fold51 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
    (pr:Rates51 x z db (2*dt+du) back)
    {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
    {loss:ℚ} (ln:0≤ loss) (lm:loss≤ x 4) {gap:ℚ} (gn:0≤ gap) (ge:36≤ db)
    (gate:100000000*x 1+165490000*x 4+130230000*x 5+150200000*dt+241260000*j+165600000*ix +84298*(5224*loss+6640*db-5312*gap)≤
      30234100000000+120220000*x 6+5050000000+415600000*db):
    325223020740072-1085524375*x 1-3997480318*x 4-1214000000*x 5+
      1302626789*x 6+7000000*(x 4+x 5+x 6)+8451200000*320+
      8223387500*db+9665000000*dt+8578710000*ix+1086000000*du+8451200000*loss+5668200000*j+17766125*(du+9*dt)≤17766125*back+5160000000000+12460000000*gap:=by
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,_⟩:=m
  unfold Rates51 at pr
  have disj:=roof.cut base.row
  obtain ⟨ixn,r0,r1,r2,r3,_,_,r4,r5⟩:=roof
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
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
  unfold wall1Correction qDegree uDegree yDegree at cor
  rcases pr with ⟨ri,le,ar⟩|⟨ri,le,ar,new⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar <;> linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar <;> linarith
  unfold EvenExtra50 EvenRow50 qDegree uDegree yDegree at new
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,EvenRow50,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,EvenRow50,qDegree,uDegree,yDegree] at * <;> linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
