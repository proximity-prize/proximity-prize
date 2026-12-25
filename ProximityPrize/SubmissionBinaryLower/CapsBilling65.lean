import ProximityPrize.SubmissionBinaryLower.StableGuard63
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
section
theorem ec_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤312014000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤314300000+1145*x 6)
  (extra65:StableGuard63 x z)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:Erows45 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6) (x 8-z)):terminalPrices x z:=by
 by_contra paid
 unfold terminalPrices directObjective leadingObjective evenObjective47 at paid
 push Not at paid
 obtain ⟨di,le2,op⟩:=paid
 obtain ⟨guardA,guardB,c3,c13,c15,c18⟩:=extra65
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
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_right sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_right sign] at credit; linarith)
   | linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_right sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_right sign] at credit; linarith)
   | linarith
end
section
theorem pc_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤312014000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤314300000+1145*x 6)
  (extra65:StableGuard63 x z)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:Prows45 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6)):False:=by
 obtain ⟨guardA,guardB,c3,c13,c15,c18⟩:=extra65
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
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_right sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_right sign] at credit; linarith)
   | linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  cases ar <;>
   first
   | (rename_i b0 h credit; unfold ledgerA65 at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerF65 at credit; rw[max_eq_right sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_left sign] at credit; linarith)
   | (rename_i b0 sign h credit; unfold ledgerP65 at credit; rw[max_eq_right sign] at credit; linarith)
   | linarith
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
