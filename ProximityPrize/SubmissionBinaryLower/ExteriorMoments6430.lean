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
    0 < -2610319278175960957830 + 9965385470663138 * t + 21170673909190426 * n₀ + 10583178418090966 * n₁ - 11249324345851626 * v + 315142607080134 * E - 1450064358277240 * z + 1448240997930240 * r ∧
    0 < -2610900675888501978414 + 9965384647255766 * t + 21170920341878554 * n₀ + 10583425725585574 * n₁ - 11248474252375362 * v + 315153537910254 * E - 1450167339472600 * z + 1446076004790000 * r ∧
    0 < -2611262230738293318534 + 9965281666060406 * t + 21171168359342554 * n₀ + 10583673743049574 * n₁ - 11248474252375362 * v + 315367048596654 * E - 1449961257266680 * z + 1445766881574000 * r ∧
    0 < -5220638550361825439434 + 19930770918453849 * t + 42341347769790810 * n₀ + 21166356811892070 * n₁ - 22498648665883628 * v + 630285213437244 * E - 2900128713226280 * z + 2896481992534860 * r ∧
    0 < -5221801345786907480602 + 19930769271639105 * t + 42341840635167066 * n₀ + 21166851426881286 * n₁ - 22496948478931100 * v + 630307075097484 * E - 2900334675617000 * z + 2892152006254380 * r ∧
    0 < -5222524455486490160842 + 19930563309248385 * t + 42342336670095066 * n₀ + 21167347461809286 * n₁ - 22496948478931100 * v + 630734096470284 * E - 2899922511205160 * z + 2891533759822380 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
