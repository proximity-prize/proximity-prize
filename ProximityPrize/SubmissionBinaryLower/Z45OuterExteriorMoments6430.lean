import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![11391293, 46598933085, 937584739, 48862466135590976, 243867321511696106700, 7170197057589776238, 6838040490897, 833747822341]

private theorem srcPrefix1779 :
    affineMoments 1048575 1778 6404 1779 = ![1583310, 1876750120, 0, 1967912318703940, 2624703055071379975, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6405 :
    affineMoments 1048575 1778 6404 6405 = ![9810651, 35538916978, 0, 37265211619781398, 162428306534861792950, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1778 6404 1779 2313 0 1778 0 1779 0 0 (by decide) _ _ srcPrefix1779
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 1778 6404 8183 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 1778 6404 6405 889 1 1777 2 1777 2 (-2) (by decide) _ _ srcPrefix6405
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![11377778, 46515202153, 936004097, 48774667991269422, 243279578982328844270, 7153692451529911882, 6822300454305, 831874233505]

private theorem cofPrefix1778 :
    affineMoments 1048575 1777 6400 1778 = ![1581531, 1873587058, 0, 1964595612548821, 2618805951527578393, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6400 :
    affineMoments 1048575 1777 6400 6400 = ![9797136, 35463089256, 0, 37185700582304952, 161956495113426324388, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1777 6400 1778 2311 0 1777 0 1778 0 0 (by decide) _ _ cofPrefix1778
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6401 :
    affineMoments 1048575 1777 6400 6401 = ![9798913, 35474462056, 0, 37197625814486976, 162032816599391277988, 0, 0, 0] := by
  rw [show (6401 : ℕ) = 6400 + 1 by decide, momentsNext, cofPrefix6400]
  decide +kernel

private theorem cofPrefix8177 :
    affineMoments 1048575 1777 6400 8177 = ![11377777, 46515193976, 936002320, 48774659417073424, 243279508871128168624, 7153677215183623436, 6822285923776, 831871075776] := by
  apply extendPairReceipt 1048575 1777 6400 6401 888 1 1777 2 1775 2 (-2) (by decide) _ _ cofPrefix6401
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 1777 6400 8178 = cofactorMoments6430 := by
  rw [show (8178 : ℕ) = 8177 + 1 by decide, momentsNext, cofPrefix8177]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 370126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (band : 10485688+24*(E+16*v) ≤ 143*(8*(t)+12*n₀+7*n₁-2097176)+95*n₁+800*n₀)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -1459151219779803960995 + 5483473546386735 * t + 11535010199321892 * n₀ + 5765824292743854 * n₁ - 6034079704783130 * v + 348854024267746 * E - 761779353464535 * z + 760686193562848 * r ∧
    0 < -1459363207317458249907 + 5483473125408949 * t + 11535096893385122 * n₀ + 5765911429718322 * n₁ - 6033766300031304 * v + 348704737826882 * E - 761813985616124 * z + 759957743342840 * r ∧
    0 < -1459485720763265594044 + 5483438493257360 * t + 11535184385081106 * n₀ + 5765998921414306 * n₁ - 6033766300031304 * v + 348765326996026 * E - 761744662829192 * z + 759853759228228 * r ∧
    0 < -2918302436532336074870 + 10966947081395692 * t + 23070020374709746 * n₀ + 11531648573524244 * n₁ - 12068159397045914 * v + 697708047811682 * E - 1523558705348428 * z + 1521372385546832 * r ∧
    0 < -2918726411607644652694 + 10966946239440120 * t + 23070193762836206 * n₀ + 11531822847473180 * n₁ - 12067532587542262 * v + 697409474929954 * E - 1523627969651606 * z + 1519915485106816 * r ∧
    0 < -2918971438499259340968 + 10966876975136942 * t + 23070368746228174 * n₀ + 11531997830865148 * n₁ - 12067532587542262 * v + 697530653268242 * E - 1523489324077742 * z + 1519707516877592 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Outer
