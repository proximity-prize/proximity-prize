import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges

namespace ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![15261020, 70792057952, 1625389912, 74230765872062868, 418464844428962419836, 13993082273184896558, 13344858381000, 1736323629496]

private theorem srcPrefix2137 :
    affineMoments 1048575 2136 7142 2137 = ![2284453, 3253061072, 0, 3411076887041864, 5465397942262826594, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix7143 :
    affineMoments 1048575 2136 7142 7143 = ![12979772, 52873994824, 0, 55442336076117776, 270284796553137676214, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2136 7142 2137 2503 0 2136 0 2137 0 0 (by decide) _ _ srcPrefix2137
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 2136 7142 9279 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 2136 7142 7143 1068 1 2135 2 2135 2 (-2) (by decide) _ _ srcPrefix7143
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![15245335, 70681185820, 1623108664, 74114508150621295, 417582286989164050740, 13965784089175291130, 13318824774552, 1733075130920]

private theorem cofPrefix2136 :
    affineMoments 1048575 2135 7138 2136 = ![2282316, 3248496440, 0, 3406290530324780, 5455174284315135170, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix7138 :
    affineMoments 1048575 2135 7138 7138 = ![12964087, 52774528932, 0, 55338038650502955, 269590063608144048690, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2135 7138 2136 2501 0 2135 0 2136 0 0 (by decide) _ _ cofPrefix2136
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix7139 :
    affineMoments 1048575 2135 7138 7139 = ![12966222, 52789768562, 0, 55354018543252160, 269704128082587873980, 0, 0, 0] := by
  rw [show (7139 : ℕ) = 7138 + 1 by decide, momentsNext, cofPrefix7138]
  decide +kernel

private theorem cofPrefix9273 :
    affineMoments 1048575 2135 7138 9273 = ![15245334, 70681176547, 1623106529, 74114498427187455, 417582196823762052420, 13965763329644042730, 13318804976697, 1733070572695] := by
  apply extendPairReceipt 1048575 2135 7138 7139 1067 1 2135 2 2133 2 (-2) (by decide) _ _ cofPrefix7139
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 2135 7138 9274 = cofactorMoments6430 := by
  rw [show (9274 : ℕ) = 9273 + 1 by decide, momentsNext, cofPrefix9273]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 357126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -1793625740954486164912 + 6847219019732840 * t + 14031245732196158 * n₀ + 7013756747584114 * n₁ - 7500627695893110 * v + 266078137058662 * E - 1024581810938120 * z + 1023232890430320 * r ∧
    0 < -1793997206827378713400 + 6847218470900780 * t + 14031391400266670 * n₀ + 7013902978132522 * n₁ - 7500124346061318 * v + 266061867803950 * E - 1024640242850024 * z + 1022004191315472 * r ∧
    0 < -1794202666726837592776 + 6847160038988876 * t + 14031538075388078 * n₀ + 7014049653253930 * n₁ - 7500124346061318 * v + 266184890946094 * E - 1024523296901288 * z + 1021828772469264 * r ∧
    0 < -3587251477916055707790 + 13694438024220345 * t + 28062491433152086 * n₀ + 14027513479552384 * n₁ - 15001255375085886 * v + 532156273525052 * E - 2049163619594992 * z + 2046465778581528 * r ∧
    0 < -3587994409661840804766 + 13694436926556225 * t + 28062782769293110 * n₀ + 14027805940649200 * n₁ - 15000248675422302 * v + 532123735015628 * E - 2049280483418800 * z + 2044008380351832 * r ∧
    0 < -3588405329460758563518 + 13694320062732417 * t + 28063076119535926 * n₀ + 14028099290892016 * n₁ - 15000248675422302 * v + 532369781299916 * E - 2049046591521328 * z + 2043657542659416 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430ExteriorJetCap1
