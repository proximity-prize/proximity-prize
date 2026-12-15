import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![12269609, 51921919176, 1066433472, 54444015016843160, 280918277696552210640, 8427301313747883088, 8036909899712, 989917516736]

private theorem srcPrefix1857 :
    affineMoments 1048575 1856 6608 1857 = ![1725153, 2134589312, 0, 2238275920535744, 3116239650365889584, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6609 :
    affineMoments 1048575 1856 6608 6609 = ![10547241, 39474077960, 0, 41391522044919608, 186240102824333495936, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1856 6608 1857 2376 0 1856 0 1857 0 0 (by decide) _ _ srcPrefix1857
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 1856 6608 8465 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 1856 6608 6609 928 1 1855 2 1855 2 (-2) (by decide) _ _ srcPrefix6609
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![12255578, 51831904546, 1064711104, 54349627945335960, 280264624012429304670, 8408666674611286640, 8019138502976, 987786372160]

private theorem cofPrefix1856 :
    affineMoments 1048575 1855 6604 1856 = ![1723296, 2131142720, 0, 2234661912052640, 3109532050621248560, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6604 :
    affineMoments 1048575 1855 6604 6604 = ![10533210, 39392675170, 0, 41306165131818040, 185716928917345674350, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1855 6604 1856 2374 0 1855 0 1856 0 0 (by decide) _ _ cofPrefix1856
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6605 :
    affineMoments 1048575 1855 6604 6605 = ![10535065, 39404925590, 0, 41319010614249955, 185801760483326041010, 0, 0, 0] := by
  rw [show (6605 : ℕ) = 6604 + 1 by decide, momentsNext, cofPrefix6604]
  decide +kernel

private theorem cofPrefix8459 :
    affineMoments 1048575 1855 6604 8459 = ![12255577, 51831896087, 1064709249, 54349619075441890, 280264548981995366540, 8408650220957786790, 8019122811531, 987782931135] := by
  apply extendPairReceipt 1048575 1855 6604 6605 927 1 1855 2 1853 2 (-2) (by decide) _ _ cofPrefix6605
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 1855 6604 8460 = cofactorMoments6430 := by
  rw [show (8460 : ℕ) = 8459 + 1 by decide, momentsNext, cofPrefix8459]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 364126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (band : 3500000 ≤ 50*(8*(t)+12*n₀+7*n₁-2097176)+400*n₀+33*n₁)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -1551484408721992266866 + 5853702394993142 * t + 12256105332546084 * n₀ + 6126316601052860 * n₁ - 6426944880100150 * v + 370038727374918 * E - 822659405401152 * z + 821506318908352 * r ∧
    0 < -1551719981934741845930 + 5853701953792334 * t + 12256200857259516 * n₀ + 6126412587774668 * n₁ - 6426601461374710 * v + 369878408094678 * E - 822697735000896 * z + 820700154068416 * r ∧
    0 < -1551854425470292853546 + 5853663624192590 * t + 12256297213414908 * n₀ + 6126508943930060 * n₁ - 6426601461374710 * v + 369945249752022 * E - 822621013796160 * z + 820585072328128 * r ∧
    0 < -3102968814196123316516 + 11707404777730706 * t + 24512210639432458 * n₀ + 12252633189279576 * n₁ - 12853889746744438 * v + 740077453975146 * E - 1645318809079936 * z + 1643012636096192 * r ∧
    0 < -3103439960621622474644 + 11707403895329090 * t + 24512401688859322 * n₀ + 12252825162723192 * n₁ - 12853202909293558 * v + 739756815414666 * E - 1645395468279424 * z + 1641400306416320 * r ∧
    0 < -3103708847692724489876 + 11707327236129602 * t + 24512594401170106 * n₀ + 12253017875033976 * n₁ - 12853202909293558 * v + 739890498729354 * E - 1645242025869952 * z + 1641170142935744 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Outer
