import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Simple
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![13072034, 53892729472, 1634536280, 56510554822292730, 280813141122973303810, 12299616282640923805, 11729841838560, 1749363312880]

private theorem srcPrefix2141 :
    affineMoments 1048575 2140 6106 2141 = ![2293011, 3271362360, 0, 3430267150955820, 5506436344071830055, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6107 :
    affineMoments 1048575 2140 6106 6107 = ![10782234, 38276674392, 0, 40135953133563420, 168530206928951213145, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2140 6106 2141 1983 0 2140 0 2141 0 0 (by decide) _ _ srcPrefix2141
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 2140 6106 8247 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 2140 6106 6107 1070 1 2139 2 2139 2 (-2) (by decide) _ _ srcPrefix6107
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![13057369, 53799625920, 1632246480, 56412928787470899, 280155349422361457300, 12274684018320610975, 11706064551080, 1746096530120]

private theorem cofPrefix2140 :
    affineMoments 1048575 2139 6102 2140 = ![2290870, 3266780620, 0, 3425462855226190, 5496155151210421855, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6102 :
    affineMoments 1048575 2139 6102 6102 = ![10767569, 38195019840, 0, 40050332231626789, 168036101220280087105, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2139 6102 2140 1981 0 2139 0 2140 0 0 (by decide) _ _ cofPrefix2140
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6103 :
    affineMoments 1048575 2139 6102 6103 = ![10769708, 38208072018, 0, 40064018416886548, 168119614322735136523, 0, 0, 0] := by
  rw [show (6103 : ℕ) = 6102 + 1 by decide, momentsNext, cofPrefix6102]
  decide +kernel

private theorem cofPrefix8241 :
    affineMoments 1048575 2139 6102 8241 = ![13057368, 53799617679, 1632244341, 56412920146166463, 280155278209371600224, 12274665534570422371, 11706046923581, 1746091954799] := by
  apply extendPairReceipt 1048575 2139 6102 6103 1069 1 2139 2 2137 2 (-2) (by decide) _ _ cofPrefix6103
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 2139 6102 8242 = cofactorMoments6430 := by
  rw [show (8242 : ℕ) = 8241 + 1 by decide, momentsNext, cofPrefix8241]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 268897) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (band : 20*(8*(t)+12*n₀+7*n₁-2097176)+160*n₀+7*n₁ ≤ 1080000 ∧ 2*n₁+2*E+16*v+4*B ≤ 23000+2*(8*(t)+12*n₀+7*n₁-2097176))
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -2111497496767475868784 + 8097212386114604 * t + 15443046063749482 * n₀ + 7711887045925006 * n₁ - 8452265271120900 * v + 406770031396392 * E - 1419958060234720 * z + 1418275749126680 * r ∧
    0 < -2111867101069537998136 + 8097211916049320 * t + 15443172252007666 * n₀ + 7712013682997062 * n₁ - 8451849578194044 * v + 406675018187664 * E - 1420016821108000 * z + 1417040176136840 * r ∧
    0 < -2112028877964262948096 + 8097153155176040 * t + 15443299198519666 * n₀ + 7712140629509062 * n₁ - 8451849578194044 * v + 406768661848464 * E - 1419899216928640 * z + 1416863769944840 * r ∧
    0 < -4222994990130323641132 + 16194424759171839 * t + 30886092102596068 * n₀ + 15423774079414168 * n₁ - 16904530528611774 * v + 813540062136890 * E - 2839916118179640 * z + 2836551495965700 * r ∧
    0 < -4223734198734447899836 + 16194423819041271 * t + 30886344479112436 * n₀ + 15424027353558280 * n₁ - 16903699142758062 * v + 813350035719434 * E - 2840033639926200 * z + 2834080349986020 * r ∧
    0 < -4224057752523897799756 + 16194306297294711 * t + 30886598372136436 * n₀ + 15424281246582280 * n₁ - 16903699142758062 * v + 813537323041034 * E - 2839798431567480 * z + 2833727537602020 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Simple
