import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

namespace ProximityPrize.SubmissionBinaryLower.B6445Outer
open B6407GradedShear B6407HomogeneousShear
open B6407TotalDegree (diagonalTop)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def sourceMoments6430 : Fin 8 → ℕ := ![11938738, 49817370262, 1025606728, 52237238089576054, 265755924741247114496, 7990680128535459330, 7620515020472, 939712794280]

private theorem srcPrefix1833 :
    affineMoments 1048575 1832 6514 1833 = ![1680861, 2052891568, 0, 2152609749469816, 2958223948208894638, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem srcPrefix6515 :
    affineMoments 1048575 1832 6514 6515 = ![10260626, 37860541966, 0, 39699608908632282, 176095128128043924358, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1832 6514 1833 2341 0 1832 0 1833 0 0 (by decide) _ _ srcPrefix1833
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem source6430_receipt :
    affineMoments 1048575 1832 6514 8347 = sourceMoments6430 := by
  apply extendPairReceipt 1048575 1832 6514 6515 916 1 1831 2 1831 2 (-2) (by decide) _ _ srcPrefix6515
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

def cofactorMoments6430 : Fin 8 → ℕ := ![11924897, 49729802986, 1023928616, 52145417251781699, 265128908347736076774, 7972774170635833174, 7603438549096, 937663258936]

private theorem cofPrefix1832 :
    affineMoments 1048575 1831 6510 1832 = ![1679028, 2049533512, 0, 2149088577578644, 2951773161304267534, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofPrefix6510 :
    affineMoments 1048575 1831 6510 6510 = ![10246785, 37781365250, 0, 39616586200611815, 175593444033984298760, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1831 6510 1832 2339 0 1831 0 1832 0 0 (by decide) _ _ cofPrefix1832
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofPrefix6511 :
    affineMoments 1048575 1831 6510 6511 = ![10248616, 37793285060, 0, 39629085013707200, 175674811307235255110, 0, 0, 0] := by
  rw [show (6511 : ℕ) = 6510 + 1 by decide, momentsNext, cofPrefix6510]
  decide +kernel

private theorem cofPrefix8341 :
    affineMoments 1048575 1831 6510 8341 = ![11924896, 49729794645, 1023926785, 52145408505619455, 265128835395996799570, 7972758156412764410, 7603423276725, 937659906375] := by
  apply extendPairReceipt 1048575 1831 6510 6511 915 1 1831 2 1829 2 (-2) (by decide) _ _ cofPrefix6511
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor6430_receipt :
    affineMoments 1048575 1831 6510 8342 = cofactorMoments6430 := by
  rw [show (8342 : ℕ) = 8341 + 1 by decide, momentsNext, cofPrefix8341]
  decide +kernel

/-- Each exterior corner uses the same number of discarded roots in both inequalities. -/
theorem exterior_corners6430 (t n₀ n₁ v E z r B : ℤ)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (hv : 0 ≤ v) (hE : 0 ≤ E) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (upper : t ≤ 367126) (hzt : z ≤ t) (supply : z ≤ r+n₀+v+E+n₁+B)
    (band : 14628000 ≤ 200*(8*(t)+12*n₀+7*n₁-2097176)+1600*n₀+133*n₁)
    (cost : 2097176+16*v+E+4*B ≤ 8*t+12*n₀+7*n₁) :
    0 < -1509794425845378483386 + 5687649095617426 * t + 11912633563997768 * n₀ + 5954604704509500 * n₁ - 6252069030180656 * v + 359877390338396 * E - 800380344369816 * z + 799250406526048 * r ∧
    0 < -1510027445189109544368 + 5687648654396237 * t + 11912728102721226 * n₀ + 5954699705427560 * n₁ - 6251729774392114 * v + 359717627228540 * E - 800418229728608 * z + 798453569341608 * r ∧
    0 < -1510160837912856129564 + 5687610769037445 * t + 11912823473182410 * n₀ + 5954795075888744 * n₁ - 6251729774392114 * v + 359783691141756 * E - 800342396920880 * z + 798339820197800 * r ∧
    0 < -3019588848525658459544 + 11375298179309955 * t + 23825267103019370 * n₀ + 11909209396534580 * n₁ - 12504138047252922 * v + 719754779922300 * E - 1600760687061520 * z + 1598500811375816 * r ∧
    0 < -3020054887213120581508 + 11375297296867577 * t + 23825456180466286 * n₀ + 11909399398370700 * n₁ - 12503459535675838 * v + 719435253702588 * E - 1600836457779104 * z + 1596907137006936 * r ∧
    0 < -3020321672660613751900 + 11375221526149993 * t + 23825646921388654 * n₀ + 11909590139293068 * n₁ - 12503459535675838 * v + 719567381529020 * E - 1600684792163648 * z + 1596679638719320 * r := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

end ProximityPrize.SubmissionBinaryLower.B6445Outer
