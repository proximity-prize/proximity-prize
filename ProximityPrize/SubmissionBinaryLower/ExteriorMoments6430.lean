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
    0 < -2154045982310759536150 + 8233942746763138 * t + 17418123473404296 * n₀ + 8707295789947096 * n₁ - 9274838046745796 * v + 262487376916724 * E - 1198119618277240 * z + 1196491563930240 * r ∧
    0 < -2154662695956830704748 + 8233941900483339 * t + 17418382920137042 * n₀ + 8707556131968842 * n₁ - 9273944272916368 * v + 262505322180904 * E - 1198225460061360 * z + 1194266432091660 * r ∧
    0 < -2155043561614017342538 + 8233836058699219 * t + 17418643984145042 * n₀ + 8707817195976842 * n₁ - 9273944272916368 * v + 262730920889704 * E - 1198013653349720 * z + 1193948722119660 * r ∧
    0 < -4308091958639286067694 + 16467885470653849 * t + 34836246898424910 * n₀ + 17414591555707510 * n₁ - 18549676067727348 * v + 524974753104664 * E - 2396239233226280 * z + 2392983124534860 * r ∧
    0 < -4309325385931428404890 + 16467883778094251 * t + 34836765791890402 * n₀ + 17415112239751002 * n₁ - 18547888520068492 * v + 525010643633024 * E - 2396450916794520 * z + 2388532860857700 * r ∧
    0 < -4310087117245801680470 + 16467672094526011 * t + 34837287919906402 * n₀ + 17415634367767002 * n₁ - 18547888520068492 * v + 525461841050624 * E - 2396027303371240 * z + 2387897440913700 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
