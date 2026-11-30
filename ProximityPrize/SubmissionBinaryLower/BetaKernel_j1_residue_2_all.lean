import ProximityPrize.SubmissionBinaryLower.BetaKernel_j1_residue_2_4_0
set_option Elab.async false

-- merged module BetaKernel_j1_residue_2_6_0
section Merged_BetaKernel_j1_residue_2_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42)))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q)))))))))))))))))))))))))))))))))))))))))))
    113025915299187452032695440327596100 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42)))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q)))))))))))))))))))))))))))))))))))))))))))
    113025915299187452032695440327596100 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2.case6_1

end Merged_BetaKernel_j1_residue_2_6_0

-- merged module BetaKernel_j1_residue_2_all
section Merged_BetaKernel_j1_residue_2_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2
theorem infeasible (branch : Fin 14) (x : ℕ → ℚ) (hx : x 0 = 1) (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0_0.infeasible x hx h
  · exact case0_1.infeasible x hx h
  · exact case1_0.infeasible x hx h
  · exact case1_1.infeasible x hx h
  · exact case2_0.infeasible x hx h
  · exact case2_1.infeasible x hx h
  · exact case3_0.infeasible x hx h
  · exact case3_1.infeasible x hx h
  · exact case4_0.infeasible x hx h
  · exact case4_1.infeasible x hx h
  · exact case5_0.infeasible x hx h
  · exact case5_1.infeasible x hx h
  · exact case6_0.infeasible x hx h
  · exact case6_1.infeasible x hx h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_2

end Merged_BetaKernel_j1_residue_2_all
