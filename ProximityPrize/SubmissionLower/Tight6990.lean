import ProximityPrize.SubmissionLower.Leaf6990
import ProximityPrize.SubmissionLower.Select6990
import ProximityPrize.SubmissionLower.Z6969PoleFast
/- Adapted from gunjoh001 8991a39f Mid80_OrdSources, Apache-2.0. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Research6966.Leaf6990
open _root_.Research6969
noncomputable section
private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩


def bank : P1_7.Bank := ⟨⟨2888,4010,900,491000⟩,742177286651904,7300558810812⟩
theorem rank : P3_7_1.BankOK bank :=
  bank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def broad : P1_7.Bank := ⟨⟨2920,4055,900,504000⟩,760728730992640,7567748144352⟩
theorem broad_rank : P3_7_1.BankOK broad :=
  bank_ok 2920 4055 900 504000 760728730992640 7567748144352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def entry (e a : ℕ) : Case := ⟨broad,e,a,27+a,0,0,252000,252000⟩
def Covers (e a c : ℕ) : Prop := ∀ n : ℕ, 27+a ≤ n → n+c < e+a →
  ∃ x y : ℕ, 2*a-1 < x ∧ x ≤ n ∧ y ≤ e-n ∧ Good (entry e a) x y 2390 2619
theorem cover_52_2 : Covers 52 2 21 := by
  intro n low high
  by_cases h29 : n ≤ 29
  · refine ⟨29,23,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 2) 29 23 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h30 : n ≤ 30
  · refine ⟨30,22,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 2) 30 22 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h31 : n ≤ 31
  · refine ⟨31,21,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 2) 31 21 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h32 : n ≤ 32
  · refine ⟨32,20,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 2) 32 20 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_3 : Covers 52 3 14 := by
  intro n low high
  by_cases h30 : n ≤ 33
  · refine ⟨30,19,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 3) 30 19 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h34 : n ≤ 37
  · refine ⟨34,15,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 3) 34 15 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h38 : n ≤ 39
  · refine ⟨38,13,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 3) 38 13 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h40 : n ≤ 40
  · refine ⟨40,12,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 3) 40 12 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_4 : Covers 52 4 11 := by
  intro n low high
  by_cases h31 : n ≤ 37
  · refine ⟨31,15,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 4) 31 15 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h38 : n ≤ 42
  · refine ⟨38,10,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 4) 38 10 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h43 : n ≤ 44
  · refine ⟨43,8,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 4) 43 8 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_5 : Covers 52 5 9 := by
  intro n low high
  by_cases h32 : n ≤ 40
  · refine ⟨32,12,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 5) 32 12 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h41 : n ≤ 46
  · refine ⟨41,6,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 5) 41 6 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h47 : n ≤ 47
  · refine ⟨47,5,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 5) 47 5 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_6 : Covers 52 6 7 := by
  intro n low high
  by_cases h33 : n ≤ 43
  · refine ⟨33,9,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 6) 33 9 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h44 : n ≤ 49
  · refine ⟨44,3,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 6) 44 3 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h50 : n ≤ 50
  · refine ⟨50,2,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 6) 50 2 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_7 : Covers 52 7 6 := by
  intro n low high
  by_cases h34 : n ≤ 46
  · refine ⟨34,6,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 34 6 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h47 : n ≤ 47
  · refine ⟨47,5,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 47 5 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h48 : n ≤ 48
  · refine ⟨48,4,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 48 4 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h49 : n ≤ 49
  · refine ⟨49,3,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 49 3 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h50 : n ≤ 50
  · refine ⟨50,2,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 50 2 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h51 : n ≤ 51
  · refine ⟨51,1,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 51 1 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h52 : n ≤ 52
  · refine ⟨52,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 7) 52 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_8 : Covers 52 8 7 := by
  intro n low high
  by_cases h35 : n ≤ 48
  · refine ⟨35,4,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 8) 35 4 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h49 : n ≤ 52
  · refine ⟨49,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 8) 49 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_52_9 : Covers 52 9 8 := by
  intro n low high
  by_cases h36 : n ≤ 50
  · refine ⟨36,2,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 9) 36 2 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h51 : n ≤ 52
  · refine ⟨51,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 52 9) 51 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_2 : Covers 53 2 19 := by
  intro n low high
  by_cases h29 : n ≤ 30
  · refine ⟨29,23,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 2) 29 23 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h31 : n ≤ 32
  · refine ⟨31,21,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 2) 31 21 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h33 : n ≤ 33
  · refine ⟨33,20,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 2) 33 20 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h34 : n ≤ 34
  · refine ⟨34,19,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 2) 34 19 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h35 : n ≤ 35
  · refine ⟨35,18,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 2) 35 18 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_3 : Covers 53 3 14 := by
  intro n low high
  by_cases h30 : n ≤ 34
  · refine ⟨30,19,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 3) 30 19 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h35 : n ≤ 38
  · refine ⟨35,15,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 3) 35 15 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h39 : n ≤ 40
  · refine ⟨39,13,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 3) 39 13 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h41 : n ≤ 41
  · refine ⟨41,12,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 3) 41 12 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_4 : Covers 53 4 11 := by
  intro n low high
  by_cases h31 : n ≤ 38
  · refine ⟨31,15,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 4) 31 15 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h39 : n ≤ 43
  · refine ⟨39,10,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 4) 39 10 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h44 : n ≤ 45
  · refine ⟨44,8,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 4) 44 8 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_5 : Covers 53 5 8 := by
  intro n low high
  by_cases h32 : n ≤ 41
  · refine ⟨32,12,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 5) 32 12 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h42 : n ≤ 47
  · refine ⟨42,6,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 5) 42 6 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h48 : n ≤ 48
  · refine ⟨48,5,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 5) 48 5 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h49 : n ≤ 49
  · refine ⟨49,4,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 5) 49 4 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_6 : Covers 53 6 7 := by
  intro n low high
  by_cases h33 : n ≤ 44
  · refine ⟨33,9,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 6) 33 9 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h45 : n ≤ 50
  · refine ⟨45,3,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 6) 45 3 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h51 : n ≤ 51
  · refine ⟨51,2,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 6) 51 2 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_7 : Covers 53 7 6 := by
  intro n low high
  by_cases h34 : n ≤ 47
  · refine ⟨34,6,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 7) 34 6 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h48 : n ≤ 53
  · refine ⟨48,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 7) 48 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_8 : Covers 53 8 7 := by
  intro n low high
  by_cases h35 : n ≤ 49
  · refine ⟨35,4,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 8) 35 4 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h50 : n ≤ 53
  · refine ⟨50,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 8) 50 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
theorem cover_53_9 : Covers 53 9 8 := by
  intro n low high
  by_cases h36 : n ≤ 51
  · refine ⟨36,2,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 9) 36 2 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  by_cases h52 : n ≤ 53
  · refine ⟨52,0,by decide,by omega,by omega,?_⟩
    have test : check (entry 53 9) 52 0 2390 2619 = true := by decide +kernel
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  omega
end
end Research6966.Leaf6990
