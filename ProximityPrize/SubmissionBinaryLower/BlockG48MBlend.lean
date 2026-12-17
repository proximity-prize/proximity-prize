import ProximityPrize.SubmissionBinaryLower.G48Move
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

section
theorem Move48.Few {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back):
    x 4+dt≤4300:=by
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,ar⟩:=m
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
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,_⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

end
section
theorem Move48.TollPass {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
    (need:Move48.needs52 x db dt du ix back):
    30293500000000+120076010*x 6+2783000000+415500000*db+1+84298*(8288*dt) ≤
      100000000*x 1+136891850*x 4+130236400*x 5+139079610*dt+84298*12448800:=by
  unfold Move48.needs52 at need
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,ar⟩:=m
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
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,_⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

end
section
theorem Move48.Mid {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
    (need:Move48.needs52 x db dt du ix back) {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5):
    9176*1478741+312*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
      6640*db+2072*(4194300+x 1) +5000*(x 4+x 5+x 6)≤23572000000+5000*13000:=by
  unfold Move48.needs52 at need
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,ar⟩:=m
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
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,_⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

end
section
theorem Move48.Blend {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ} (m:Move48 x z ee db dt du ix sl back)
    (need:Move48.needs52 x db dt du ix back) {j:ℚ} (jn:0≤ j) (jt:j≤ dt) (jo:j≤ x 5):
    9176*1478741+312*(2097152-x 4-x 5-x 6-ee)+2300*x 6+10346*j-1+8288*dt+6224*x 4+
      6640*db+2072*(4194300+x 1) +15392*(x 4+x 5+x 6)≤23615000000+15392*13000:=by
  unfold Move48.needs52 at need
  obtain ⟨base,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,ar⟩:=m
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
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar,_⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
