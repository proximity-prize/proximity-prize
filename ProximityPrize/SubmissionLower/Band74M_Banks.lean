import ProximityPrize.SubmissionLower.Z6969Pack0642_74
import ProximityPrize.SubmissionLower.Z6969PoleFast_74

namespace Band74M

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Koala6974.Band74M.Banks

theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

theorem bank_348_484_109 (u : ℕ) : P3_7_1.BankOK ⟨⟨348,484,109,u⟩,1318908067840,1576951631⟩ :=
  bank_ok 348 484 109 u 1318908067840 1576951631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bank_406_565_127 (u : ℕ) : P3_7_1.BankOK ⟨⟨406,565,127,u⟩,2088343961600,2916998392⟩ :=
  bank_ok 406 565 127 u 2088343961600 2916998392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bank_537_748_169 (u : ℕ) : P3_7_1.BankOK ⟨⟨537,748,169,u⟩,4840816640000,8964378445⟩ :=
  bank_ok 537 748 169 u 4840816640000 8964378445 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bank_992_1382_311 (u : ℕ) : P3_7_1.BankOK ⟨⟨992,1382,311,u⟩,30308045946880,103611952207⟩ :=
  bank_ok 992 1382 311 u 30308045946880 103611952207 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bank_2987_4164_936 (u : ℕ) : P3_7_1.BankOK ⟨⟨2987,4164,936,u⟩,824539466956800,8497793046840⟩ :=
  bank_ok 2987 4164 936 u 824539466956800 8497793046840 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bank_435_606_130 (u : ℕ) : P3_7_1.BankOK ⟨⟨435,606,130,u⟩,2479753789440,3719824310⟩ :=
  bank_ok 435 606 130 u 2479753789440 3719824310 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Koala6974.Band74M.Banks

end Band74M
