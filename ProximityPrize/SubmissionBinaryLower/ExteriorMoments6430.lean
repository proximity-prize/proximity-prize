import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

namespace ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![22891616, 131048780450, 2863916960, 137414445435895260, 957396030430773492870, 30511548865518908635, 29098113541560, 3695170106360]

private theorem srcPrefix2581 :
    affineMoments 1048575 2580 8870 2581 = ![3332071, 5731162120, 0, 6009550454397940, 11629982516873613385, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix8871 :
    affineMoments 1048575 2580 8870 8871 = ![19563416, 98663729490, 0, 103456296350017690, 625675699173520538335, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2580 8870 2581 3145 0 2580 0 2581 0 0 (by decide) _ _ srcPrefix2581
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 2580 8870 11451 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 2580 8870 8871 1290 1 2579 2 2579 2 (-2) (by decide) _ _ srcPrefix8871
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![22872427, 130881747154, 2860588760, 137239298533727287, 955755023464272031814, 30462593009998534825, 29051425546800, 3689445600640]

private theorem cofPrefix2580 :
    affineMoments 1048575 2579 8866 2580 = ![3329490, 5724503140, 0, 6002568017773930, 11611967830383667585, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix8866 :
    affineMoments 1048575 2579 8866 8866 = ![19544227, 98513337194, 0, 103298598781096517, 624374186447449090169, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2579 8866 2580 3143 0 2579 0 2580 0 0 (by decide) _ _ cofPrefix2580
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix8867 :
    affineMoments 1048575 2579 8866 8867 = ![19546806, 98536202608, 0, 103322574879257236, 624586758533742024823, 0, 0, 0] := by
  rw [show (8867 : ℕ) = 8866 + 1 by decide, momentsNext, cofPrefix8866]
  decide +kernel

private theorem cofPrefix11445 :
    affineMoments 1048575 2579 8866 11445 = ![22872426, 130881735709, 2860586181, 137239286532788991, 955754886113533234094, 30462562059578669441, 29051396030145, 3689438949399] := by
  apply extendPairReceipt 1048575 2579 8866 8867 1289 1 2579 2 2577 2 (-2) (by decide) _ _ cofPrefix8867
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 2579 8866 11446 = cofactorMoments6430 := by
  rw [show (11446 : ℕ) = 11445 + 1 by decide, momentsNext, cofPrefix11445]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 357126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -2252126815556710509830 + 8691391286763138 * t + 18464208569790426 * n₀ + 9230233104690966 * n₁ - 9811171289051626 * v + 274870170280134 * E - 1264683618277240 * z + 1263003963930240 * r ∧
    0 < -2252705441680037378414 + 8691390463355766 * t + 18464455002478554 * n₀ + 9230480412185574 * n₁ - 9810321195575362 * v + 274881101110254 * E - 1264786599472600 * z + 1260838970790000 * r ∧
    0 < -2253067399827791918534 + 8691287482160406 * t + 18464703019942554 * n₀ + 9230728429649574 * n₁ - 9810321195575362 * v + 275094611796654 * E - 1264580517266680 * z + 1260529847574000 * r ∧
    0 < -4504253625187914717434 + 17382782550653849 * t + 36928417090990810 * n₀ + 18460466185092070 * n₁ - 19622342552283628 * v + 549740339837244 * E - 2529367233226280 * z + 2526007924534860 * r ∧
    0 < -4505410877434568454602 + 17382780903839105 * t + 36928909956367066 * n₀ + 18460960800081286 * n₁ - 19620642365331100 * v + 549762201497484 * E - 2529573195617000 * z + 2521677938254380 * r ∧
    0 < -4506134793730077534842 + 17382574941448385 * t + 36929405991295066 * n₀ + 18461456835009286 * n₁ - 19620642365331100 * v + 550189222870284 * E - 2529161031205160 * z + 2521059691822380 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
