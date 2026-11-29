import ProximityPrize.SubmissionBinaryLower.BetaKernel_j2_P3_2_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case4_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_0 i = true → Holds x i
private def b0w : Weights := [(3,mw0),(4,mw245),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(13,mw53),(14,mw85),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
private def b0wq : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw245,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw53,RowTable.r13.form),(mw85,RowTable.r14.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
private theorem b0w_scan_active4_0 : scanOk active4_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active4_0 : valid rows active4_0 b0w = true := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active4_0 b0w b0wq b0w_scan_active4_0).2
private def b11w : Weights := [(353,mw29),(354,mw6),(356,mw121),(359,mw18),(362,mw38),(363,mw4),(365,mw17),(366,mw83),(369,mw6),(370,mw38),(373,mw121),(375,mw31),(376,mw14),(377,mw123),(379,mw13),(382,mw48),(383,mw124)]
private def b11wq : List (ℤ × Form) := [(mw29,RowTable.r353.form),(mw6,RowTable.r354.form),(mw121,RowTable.r356.form),(mw18,RowTable.r359.form),(mw38,RowTable.r362.form),(mw4,RowTable.r363.form),(mw17,RowTable.r365.form),(mw83,RowTable.r366.form),(mw6,RowTable.r369.form),(mw38,RowTable.r370.form),(mw121,RowTable.r373.form),(mw31,RowTable.r375.form),(mw14,RowTable.r376.form),(mw123,RowTable.r377.form),(mw13,RowTable.r379.form),(mw48,RowTable.r382.form),(mw124,RowTable.r383.form)]
private theorem b11w_scan_active4_0 : scanOk active4_0 rows.toList 0 b11w b11wq = true := by decide +kernel
private theorem b11w_valid_active4_0 : valid rows active4_0 b11w = true := (scan_valid_pairs rows active4_0 b11w b11wq b11w_scan_active4_0).1
private theorem b11wq_eq : pairs rows b11w = b11wq := (scan_valid_pairs rows active4_0 b11w b11wq b11w_scan_active4_0).2
private def b20w : Weights := [(642,mw193),(643,mw161),(647,mw194),(649,mw53),(655,mw164),(656,mw165),(657,mw92),(658,mw166),(662,mw193),(663,mw161),(666,mw194),(668,mw53),(671,mw195)]
private def b20wq : List (ℤ × Form) := [(mw193,RowTable.r642.form),(mw161,RowTable.r643.form),(mw194,RowTable.r647.form),(mw53,RowTable.r649.form),(mw164,RowTable.r655.form),(mw165,RowTable.r656.form),(mw92,RowTable.r657.form),(mw166,RowTable.r658.form),(mw193,RowTable.r662.form),(mw161,RowTable.r663.form),(mw194,RowTable.r666.form),(mw53,RowTable.r668.form),(mw195,RowTable.r4486.form)]
private theorem b20w_scan_active4_0 : scanOk active4_0 rows.toList 0 b20w b20wq = true := by decide +kernel
private theorem b20w_valid_active4_0 : valid rows active4_0 b20w = true := (scan_valid_pairs rows active4_0 b20w b20wq b20w_scan_active4_0).1
private theorem b20wq_eq : pairs rows b20w = b20wq := (scan_valid_pairs rows active4_0 b20w b20wq b20w_scan_active4_0).2
private theorem mono : ∀ i, common i = true → active4_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_0 (b0w ++ (wb1 ++ (wb2 ++ (wb28 ++ (wb4 ++ (wb39 ++ (wb53 ++ (wb41 ++ (wb7 ++ (wb8 ++ (wb54 ++ (b11w ++ (wb50 ++ (wb33 ++ (wb51 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (b20w ++ (wb52 ++ (wb37 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb44 ++ (wb25 ++ (wb55))))))))))))))))))))))))))))))
    (b0wq ++ (wb1q ++ (wb2q ++ (wb28q ++ (wb4q ++ (wb39q ++ (wb53q ++ (wb41q ++ (wb7q ++ (wb8q ++ (wb54q ++ (b11wq ++ (wb50q ++ (wb33q ++ (wb51q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (b20wq ++ (wb52q ++ (wb37q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb44q ++ (wb25q ++ (wb55q))))))))))))))))))))))))))))))
    22708566493150728960 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active4_0, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb53 wb53_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb54 wb54_valid_common, b11w_valid_active4_0, valid_mono rows mono wb50 wb50_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb51 wb51_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, b20w_valid_active4_0, valid_mono rows mono wb52 wb52_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb44 wb44_valid_common, valid_mono rows mono wb25 wb25_valid_common, wb55_valid_active4_0⟩)
    (by simp only [pairs_append, b0wq_eq, wb1q_eq, wb2q_eq, wb28q_eq, wb4q_eq, wb39q_eq, wb53q_eq, wb41q_eq, wb7q_eq, wb8q_eq, wb54q_eq, b11wq_eq, wb50q_eq, wb33q_eq, wb51q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, b20wq_eq, wb52q_eq, wb37q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb44q_eq, wb25q_eq, wb55q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case4_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case4_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active4_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active4_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active4_1 (wb46 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb39 ++ (wb53 ++ (wb41 ++ (wb7 ++ (wb8 ++ (wb56 ++ (wb9 ++ (wb50 ++ (wb33 ++ (wb51 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb57 ++ (wb58 ++ (wb37 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb44 ++ (wb25 ++ (wb55))))))))))))))))))))))))))))))
    (wb46q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb39q ++ (wb53q ++ (wb41q ++ (wb7q ++ (wb8q ++ (wb56q ++ (wb9q ++ (wb50q ++ (wb33q ++ (wb51q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb57q ++ (wb58q ++ (wb37q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb44q ++ (wb25q ++ (wb55q))))))))))))))))))))))))))))))
    22708566493150728960 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb46 wb46_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb53 wb53_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb56 wb56_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb50 wb50_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb51 wb51_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb57 wb57_valid_common, valid_mono rows mono wb58 wb58_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb44 wb44_valid_common, valid_mono rows mono wb25 wb25_valid_common, wb55_valid_active4_1⟩)
    (by simp only [pairs_append, wb46q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb39q_eq, wb53q_eq, wb41q_eq, wb7q_eq, wb8q_eq, wb56q_eq, wb9q_eq, wb50q_eq, wb33q_eq, wb51q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb57q_eq, wb58q_eq, wb37q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb44q_eq, wb25q_eq, wb55q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case4_1

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case5_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_0 i = true → Holds x i
private def b0w : Weights := [(3,mw0),(4,mw193),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(13,mw53),(14,mw85),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
private def b0wq : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw193,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw53,RowTable.r13.form),(mw85,RowTable.r14.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
private theorem b0w_scan_active5_0 : scanOk active5_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_0 : valid rows active5_0 b0w = true := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_0 b0w b0wq b0w_scan_active5_0).2
private def b20w : Weights := [(640,mw159),(642,mw160),(643,mw161),(647,mw163),(655,mw164),(656,mw165),(657,mw92),(658,mw166),(662,mw193),(663,mw161),(666,mw194),(668,mw53),(671,mw195)]
private def b20wq : List (ℤ × Form) := [(mw159,RowTable.r640.form),(mw160,RowTable.r642.form),(mw161,RowTable.r643.form),(mw163,RowTable.r647.form),(mw164,RowTable.r655.form),(mw165,RowTable.r656.form),(mw92,RowTable.r657.form),(mw166,RowTable.r658.form),(mw193,RowTable.r662.form),(mw161,RowTable.r663.form),(mw194,RowTable.r666.form),(mw53,RowTable.r668.form),(mw195,RowTable.r4486.form)]
private theorem b20w_scan_active5_0 : scanOk active5_0 rows.toList 0 b20w b20wq = true := by decide +kernel
private theorem b20w_valid_active5_0 : valid rows active5_0 b20w = true := (scan_valid_pairs rows active5_0 b20w b20wq b20w_scan_active5_0).1
private theorem b20wq_eq : pairs rows b20w = b20wq := (scan_valid_pairs rows active5_0 b20w b20wq b20w_scan_active5_0).2
private theorem mono : ∀ i, common i = true → active5_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_0 (b0w ++ (wb1 ++ (wb27 ++ (wb28 ++ (wb4 ++ (wb39 ++ (wb47 ++ (wb49 ++ (wb7 ++ (wb8 ++ (wb56 ++ (wb32 ++ (wb10 ++ (wb11 ++ (wb34 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb35 ++ (b20w ++ (wb36 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb59 ++ (wb25 ++ (wb60))))))))))))))))))))))))))))))
    (b0wq ++ (wb1q ++ (wb27q ++ (wb28q ++ (wb4q ++ (wb39q ++ (wb47q ++ (wb49q ++ (wb7q ++ (wb8q ++ (wb56q ++ (wb32q ++ (wb10q ++ (wb11q ++ (wb34q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb35q ++ (b20wq ++ (wb36q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb59q ++ (wb25q ++ (wb60q))))))))))))))))))))))))))))))
    22708566493150728960 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_0, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb49 wb49_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb56 wb56_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb35 wb35_valid_common, b20w_valid_active5_0, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb59 wb59_valid_common, valid_mono rows mono wb25 wb25_valid_common, wb60_valid_active5_0⟩)
    (by simp only [pairs_append, b0wq_eq, wb1q_eq, wb27q_eq, wb28q_eq, wb4q_eq, wb39q_eq, wb47q_eq, wb49q_eq, wb7q_eq, wb8q_eq, wb56q_eq, wb32q_eq, wb10q_eq, wb11q_eq, wb34q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb35q_eq, b20wq_eq, wb36q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb59q_eq, wb25q_eq, wb60q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case5_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case5_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active5_1 i = true → Holds x i
private def b0w : Weights := [(3,mw0),(4,mw193),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
private def b0wq : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw193,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
private theorem b0w_scan_active5_1 : scanOk active5_1 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active5_1 : valid rows active5_1 b0w = true := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active5_1 b0w b0wq b0w_scan_active5_1).2
private theorem mono : ∀ i, common i = true → active5_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active5_1 (b0w ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb39 ++ (wb53 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb56 ++ (wb9 ++ (wb50 ++ (wb11 ++ (wb51 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb57 ++ (wb58 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb59 ++ (wb25 ++ (wb60))))))))))))))))))))))))))))))
    (b0wq ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb39q ++ (wb53q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb56q ++ (wb9q ++ (wb50q ++ (wb11q ++ (wb51q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb57q ++ (wb58q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb59q ++ (wb25q ++ (wb60q))))))))))))))))))))))))))))))
    22708566493150728960 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active5_1, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb53 wb53_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb56 wb56_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb50 wb50_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb51 wb51_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb57 wb57_valid_common, valid_mono rows mono wb58 wb58_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb59 wb59_valid_common, valid_mono rows mono wb25 wb25_valid_common, wb60_valid_active5_1⟩)
    (by simp only [pairs_append, b0wq_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb39q_eq, wb53q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb56q_eq, wb9q_eq, wb50q_eq, wb11q_eq, wb51q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb57q_eq, wb58q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb59q_eq, wb25q_eq, wb60q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_P3.case5_1
