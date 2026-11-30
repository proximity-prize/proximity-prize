import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case2_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_0 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb30 ++ (wb27 ++ (wb31))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb30q ++ (wb27q ++ (wb31q))))))))))))))))))))))))))))))
    7588434177693120 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb27 wb27_valid_common, wb31_valid_active2_0⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb30q_eq, wb27q_eq, wb31q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case2_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case2_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active2_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active2_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active2_1 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb30 ++ (wb27 ++ (wb32))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb30q ++ (wb27q ++ (wb32q))))))))))))))))))))))))))))))
    7588434177693120 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb27 wb27_valid_common, wb32_valid_active2_1⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb30q_eq, wb27q_eq, wb32q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case2_1

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case3_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_0 i = true → Holds x i
private def b27w : Weights := [(867,mw14),(868,mw97),(869,mw105),(874,mw14),(875,mw97),(876,mw105),(880,mw106),(881,mw107),(882,mw117),(883,mw118),(884,mw119),(887,mw120),(888,mw120),(889,mw130),(890,mw122),(892,mw9),(894,mw123),(895,mw121)]
private def b27wq : List (ℤ × Form) := [(mw14,RowTable.r867.form),(mw97,RowTable.r868.form),(mw105,RowTable.r869.form),(mw14,RowTable.r874.form),(mw97,RowTable.r875.form),(mw105,RowTable.r876.form),(mw106,RowTable.r880.form),(mw107,RowTable.r881.form),(mw117,RowTable.r882.form),(mw118,RowTable.r883.form),(mw119,RowTable.r884.form),(mw120,RowTable.r887.form),(mw120,RowTable.r888.form),(mw130,RowTable.r889.form),(mw122,RowTable.r890.form),(mw9,RowTable.r892.form),(mw123,RowTable.r894.form),(mw121,RowTable.r895.form)]
private theorem b27w_scan_active3_0 : scanOk active3_0 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active3_0 : valid rows active3_0 b27w = true := (scan_valid_pairs rows active3_0 b27w b27wq b27w_scan_active3_0).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active3_0 b27w b27wq b27w_scan_active3_0).2
private def b29w : Weights := [(1025,mw0),(1033,89808793920),(1039,mw131),(1040,mw47)]
private def b29wq : List (ℤ × Form) := [(mw0,RowTable.r1025.form),(89808793920,RowTable.r1033.form),(mw131,RowTable.r1039.form),(mw47,RowTable.r1040.form)]
private theorem b29w_scan_active3_0 : scanOk active3_0 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active3_0 : valid rows active3_0 b29w = true := (scan_valid_pairs rows active3_0 b29w b29wq b29w_scan_active3_0).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active3_0 b29w b29wq b29w_scan_active3_0).2
private theorem mono : ∀ i, common i = true → active3_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_0 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (b27w ++ (wb27 ++ (b29w))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (b27wq ++ (wb27q ++ (b29wq))))))))))))))))))))))))))))))
    7588434177693120 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, b27w_valid_active3_0, valid_mono rows mono wb27 wb27_valid_common, b29w_valid_active3_0⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, b27wq_eq, wb27q_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case3_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case3_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active3_1 i = true → Holds x i
private def b29w : Weights := [(1025,mw0),(1027,mw131),(1040,mw47)]
private def b29wq : List (ℤ × Form) := [(mw0,RowTable.r1025.form),(mw131,RowTable.r1027.form),(mw47,RowTable.r1040.form)]
private theorem b29w_scan_active3_1 : scanOk active3_1 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active3_1 : valid rows active3_1 b29w = true := (scan_valid_pairs rows active3_1 b29w b29wq b29w_scan_active3_1).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active3_1 b29w b29wq b29w_scan_active3_1).2
private theorem mono : ∀ i, common i = true → active3_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active3_1 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb30 ++ (wb27 ++ (b29w))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb30q ++ (wb27q ++ (b29wq))))))))))))))))))))))))))))))
    7588434177693120 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb27 wb27_valid_common, b29w_valid_active3_1⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb30q_eq, wb27q_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case3_1
