import ProximityPrize.SubmissionBinaryLower.G51Fold
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8400

theorem Move48.Wide51 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
    (pr:Rates51 x z db (2*dt+du) back)
    {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5)
    (bad:Move48.unpaid x db dt du ix back j)
    {B:ℚ} (bn0:0≤ B) (bc:B≤7624*x 4+6640*db)
    (need:30234100000000+120220000*x 6≤100000000*x 1+165490000*x 4+130230000*x 5+391460000*dt+165600000*ix+84298*B):
    312*(x 4+x 5+x 6+ee)≤312*92000+B:=by
  unfold Move48.unpaid at bad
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
