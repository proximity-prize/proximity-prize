import ProximityPrize.SubmissionLower.Left2276Bank12072Plateau0
import ProximityPrize.SubmissionLower.Left2276Bank12072Plateau1
import ProximityPrize.SubmissionLower.Left2276Bank12072Plateau2
import ProximityPrize.SubmissionLower.Left2276Bank12072Plateau3
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem0
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem1
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem2
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem3
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem4
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem5
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem6
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem7
import ProximityPrize.SubmissionLower.Left2276Bank12072Rem8
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

namespace Left2276Bank12072
open Finset
open scoped BigOperators

private theorem sum_range16_le (f : ℕ → ℤ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 B : ℤ)
    (h0 : f 0 ≤ c0) (h1 : f 1 ≤ c1) (h2 : f 2 ≤ c2) (h3 : f 3 ≤ c3)
    (h4 : f 4 ≤ c4) (h5 : f 5 ≤ c5) (h6 : f 6 ≤ c6) (h7 : f 7 ≤ c7)
    (h8 : f 8 ≤ c8) (h9 : f 9 ≤ c9) (h10 : f 10 ≤ c10) (h11 : f 11 ≤ c11)
    (h12 : f 12 ≤ c12) (h13 : f 13 ≤ c13) (h14 : f 14 ≤ c14) (h15 : f 15 ≤ c15)
    (hB : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15 ≤ B) :
    (∑ rf ∈ range 16, f rf) ≤ B := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  omega

private theorem le_of_mul36_le {n s : ℤ} (h1 : 36 * n = s)
    (h2 : s ≤ 2487687080557458864) : n ≤ 69102609688598290 := by
  omega

theorem plateau_bound_12072 : (∑ z : Column12, triangle12 z) ≤ 69102609688598290 :=
  le_of_mul36_le Plateau.sum_triangle12_36_eq
    (sum_range16_le (fun rf => ∑ rc ∈ range 8, Plateau.rootPrismSum rf rc)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Plateau.row_0_bound Plateau.row_1_bound Plateau.row_2_bound Plateau.row_3_bound
      Plateau.row_4_bound Plateau.row_5_bound Plateau.row_6_bound Plateau.row_7_bound
      Plateau.row_8_bound Plateau.row_9_bound Plateau.row_10_bound Plateau.row_11_bound
      Plateau.row_12_bound Plateau.row_13_bound Plateau.row_14_bound Plateau.row_15_bound
      (by decide))

theorem remainder_bound_12072 : TaperBudget.sumRange remainderRow12 12073 ≤ 58446554816944746 := by
  rw [← Rem.remainderChunk12_zero_lo]
  have h0p : Rem.remainderChunk12 0 10542 ≤ 57955038340783447 :=
    Rem.joinRemainder12 0 5179 5363 5179 10542 57955038340783447 0 57955038340783447 (by decide) (by decide) (by decide) Rem.remShard_0 (by simpa using Rem.remainderChunk12_plateau)
  have hj_1 : Rem.remainderChunk12 0 10658 ≤ 58051221580100471 :=
    Rem.joinRemainder12 0 10542 116 10542 10658 57955038340783447 96183239317024 58051221580100471 (by decide) (by decide) (by decide) h0p Rem.remShard_1
  have hj_2 : Rem.remainderChunk12 0 10765 ≤ 58128761692683827 :=
    Rem.joinRemainder12 0 10658 107 10658 10765 58051221580100471 77540112583356 58128761692683827 (by decide) (by decide) (by decide) hj_1 Rem.remShard_2
  have hj_3 : Rem.remainderChunk12 0 10878 ≤ 58199626056596494 :=
    Rem.joinRemainder12 0 10765 113 10765 10878 58128761692683827 70864363912667 58199626056596494 (by decide) (by decide) (by decide) hj_2 Rem.remShard_3
  have hj_4 : Rem.remainderChunk12 0 11003 ≤ 58265590162923746 :=
    Rem.joinRemainder12 0 10878 125 10878 11003 58199626056596494 65964106327252 58265590162923746 (by decide) (by decide) (by decide) hj_3 Rem.remShard_4
  have hj_5 : Rem.remainderChunk12 0 11145 ≤ 58325789438502577 :=
    Rem.joinRemainder12 0 11003 142 11003 11145 58265590162923746 60199275578831 58325789438502577 (by decide) (by decide) (by decide) hj_4 Rem.remShard_5
  have hj_6 : Rem.remainderChunk12 0 11314 ≤ 58378864154501619 :=
    Rem.joinRemainder12 0 11145 169 11145 11314 58325789438502577 53074715999042 58378864154501619 (by decide) (by decide) (by decide) hj_5 Rem.remShard_6
  have hj_7 : Rem.remainderChunk12 0 11535 ≤ 58421973251496873 :=
    Rem.joinRemainder12 0 11314 221 11314 11535 58378864154501619 43109096995254 58421973251496873 (by decide) (by decide) (by decide) hj_6 Rem.remShard_7
  have hj_8 : Rem.remainderChunk12 0 12073 ≤ 58446554816944746 :=
    Rem.joinRemainder12 0 11535 538 11535 12073 58421973251496873 24581565447873 58446554816944746 (by decide) (by decide) (by decide) hj_7 Rem.remShard_8
  exact hj_8

theorem rankCharge12_le : rankCharge12 ≤ 92997859661243891 := by
  rw [rankCharge12_eq]
  exact rank_budget_of_certificates12 plateau_bound_12072 remainder_bound_12072

private theorem sourceRank12_ge_of_charge (A D r0 target : ℕ)
    (hr : rankCharge12 ≤ r0)
    (h : target ≤ (8994 * A * 37092968269485 + 141330969248750753 - D * 264745866464143092) -
      262144 * r0) :
    target ≤ sourceRank12 A D :=
  h.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left 262144 hr) _)

theorem sourceRank12_2276_ge : 265704749020631690435 ≤ sourceRank12 179691 133347 :=
  sourceRank12_ge_of_charge 179691 133347 92997859661243891 265704749020631690435
    rankCharge12_le (by decide)

theorem primary_family_12072_2276 (w : P3.I → P3.K) :
    ∃ e : Fin 265704749020631690435 → K1_13.Row 4, LinearIndependent K1_13.Geom e ∧
      ∀ i, K1_13.InBox (K1_13.shape (e i)) primaryBox12 ∧
        ExpandedPrimary6970.TrueWeightLE 133347 (e i) (8994 * 179691 - 1) ∧
        JetsBounded12 (e i) ∧ Contact8994 w (e i) :=
  primary_family12 179691 133347 (by decide) (by decide) (by decide) w sourceRank12_2276_ge

end Left2276Bank12072
