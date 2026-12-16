import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

namespace ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![22943226, 131573667060, 2863916960, 137964828346412010, 963023594404599649870, 30571609500045548635, 29155391880760, 3695170106360]

private theorem srcPrefix2581 :
    affineMoments 1048575 2580 8890 2581 = ![3332071, 5731162120, 0, 6009550454397940, 11629982516873613385, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix8871 :
    affineMoments 1048575 2580 8890 8891 = ![19615026, 99122052100, 0, 103936881914234440, 629943541122495503935, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2580 8890 2581 3155 0 2580 0 2581 0 0 (by decide) _ _ srcPrefix2581
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 2580 8890 11471 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 2580 8890 8891 1290 1 2579 2 2579 2 (-2) (by decide) _ _ srcPrefix8871
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![22924017, 131406198204, 2860588760, 137789224726968627, 961375432941979250864, 30522583847178874825, 29108637322000, 3689445600640]

private theorem cofPrefix2580 :
    affineMoments 1048575 2579 8886 2580 = ![3329490, 5724503140, 0, 6002568017773930, 11611967830383667585, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix8866 :
    affineMoments 1048575 2579 8886 8886 = ![19595817, 98971224244, 0, 103778727628037857, 628635571873701553819, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2579 8886 2580 3153 0 2579 0 2580 0 0 (by decide) _ _ cofPrefix2580
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix8867 :
    affineMoments 1048575 2579 8886 8887 = ![19598396, 98994141238, 0, 103802757811697076, 628849104085697373853, 0, 0, 0] := by
  rw [show (8887 : ℕ) = 8886 + 1 by decide, momentsNext, cofPrefix8866]
  decide +kernel

private theorem cofPrefix11445 :
    affineMoments 1048575 2579 8886 11465 = ![22924016, 131406186739, 2860586181, 137789212705058831, 961375295110783439724, 30522552842673510941, 29108607753765, 3689438949399] := by
  apply extendPairReceipt 1048575 2579 8886 8887 1289 1 2579 2 2577 2 (-2) (by decide) _ _ cofPrefix8867
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 2579 8886 11466 = cofactorMoments6430 := by
  rw [show (11466 : ℕ) = 11465 + 1 by decide, momentsNext, cofPrefix11445]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 357126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -2160681121378844797440 + 8252514622105728 * t + 17418124396897496 * n₀ + 8707296713440296 * n₁ - 9259573499743396 * v + 264561768753604 * E - 1198119551713240 * z + 1196490440056440 * r ∧
    0 < -2161301706461877100408 + 8252513773917099 * t + 17418383844414642 * n₀ + 8707557056246442 * n₁ - 9258675678409968 * v + 264579668768264 * E - 1198225393497360 * z + 1194265307263260 * r ∧
    0 < -2161679930705448078198 + 8252407932132979 * t + 17418644908422642 * n₀ + 8707818120254442 * n₁ - 9258675678409968 * v + 264805267477064 * E - 1198013586785720 * z + 1193947597291260 * r ∧
    0 < -4321362236757030730134 + 16505029221287439 * t + 34836248745411310 * n₀ + 17414593402693910 * n₁ - 18519146973764948 * v + 529123536772664 * E - 2396239100098280 * z + 2392980876787260 * r ∧
    0 < -4322603406923095336070 + 16505027524910181 * t + 34836767640445602 * n₀ + 17415114088306202 * n₁ - 18517351331098092 * v + 529159336801984 * E - 2396450783666520 * z + 2388530611200900 * r ∧
    0 < -4323359855410237291650 + 16504815841341941 * t + 34837289768461602 * n₀ + 17415636216322202 * n₁ - 18517351331098092 * v + 529610534219584 * E - 2396027170243240 * z + 2387895191256900 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
