import ProximityPrize.SubmissionBinaryLower.BetaKernel_j1_residue_0_4_0
set_option Elab.async false

-- merged module BetaKernel_j1_residue_0_6_0
section Merged_BetaKernel_j1_residue_0_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42 ++ (wb43))))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q ++ (wb43q))))))))))))))))))))))))))))))))))))))))))))
    25078763757105964020076879947661016000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common, valid_mono rows mono wb43 wb43_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42 ++ (wb43))))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q ++ (wb43q))))))))))))))))))))))))))))))))))))))))))))
    25078763757105964020076879947661016000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common, valid_mono rows mono wb43 wb43_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq, wb43q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0.case6_1

end Merged_BetaKernel_j1_residue_0_6_0

-- merged module BetaKernel_j1_residue_0_all
section Merged_BetaKernel_j1_residue_0_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_0

end Merged_BetaKernel_j1_residue_0_all

-- merged module BetaKernel_j1_residue_1
section Merged_BetaKernel_j1_residue_1
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r2602 : Row := ⟨(n 36 (n 0 (n (-21) (n 0 (n (-306) (n 0 (n (-204) (n (-32) (n 0 (n (-588) z z) (n (-204) z z)) (n (-180) (n (-180) z z) z)) (n 0 (n (-180) (n (-384) z z) z) (n (-384) (n (-180) z z) z))) (n (-408) (n 0 (n (-96) (n (-588) z z) (n (-32) z z)) (n (-180) (n (-384) z z) z)) (n 0 (n (-180) (n (-486) z z) (n (-32) z z)) (n 0 (n (-204) z z) z)))) (n (-408) (n (-408) (n 0 (n (-32) (n (-384) z z) z) (n (-180) (n (-384) z z) (n (-32) z z))) (n 0 (n (-384) (n (-180) z z) z) (n (-282) (n (-384) z z) z))) (n (-204) (n (-32) (n (-282) (n (-180) z z) z) (n (-384) (n (-180) z z) (n (-64) z z))) (n 0 (n 0 (n (-282) z z) (n (-32) z z)) (n (-180) (n (-204) z z) z))))) (n (-306) (n (-120) (n (-408) (n 0 (n 0 (n (-180) z z) (n (-32) z z)) (n (-384) (n (-384) z z) (n (-32) z z))) (n 0 (n (-180) (n (-384) z z) z) (n 0 (n (-588) z z) (n (-64) z z)))) (n 0 (n 0 (n (-180) (n (-384) z z) z) (n (-384) (n (-384) z z) z)) (n 0 z (n (-384) z z)))) (n (-408) (n 0 (n (-32) (n (-120) (n (-180) z z) z) (n (-180) (n (-384) z z) z)) (n 0 (n 0 (n (-180) z z) (n (-32) z z)) (n (-180) (n (-120) z z) (n 64 z z)))) (n 0 (n 0 (n (-32) (n (-384) z z) (n (-32) z z)) (n (-384) (n (-384) z z) z)) (n 0 (n (-180) (n (-180) z z) (n (-32) z z)) (n (-180) (n (-120) z z) z)))))) (n 6 (n (-306) (n (-204) (n (-204) (n 0 (n 0 z (n (-204) z z)) (n (-384) (n (-180) z z) (n (-32) z z))) (n 0 (n (-180) (n (-588) z z) (n (-32) z z)) (n 0 (n (-180) z z) z))) (n (-408) (n (-32) (n (-180) (n (-384) z z) z) (n (-180) (n (-384) z z) (n (-64) z z))) (n 0 (n (-282) (n (-180) z z) (n (-32) z z)) (n (-384) (n (-306) z z) z)))) (n (-408) (n 0 (n 0 (n 0 (n (-180) z z) (n (-32) z z)) (n (-180) (n (-384) z z) (n (-32) z z))) (n 0 (n (-180) (n (-96) z z) (n (-32) z z)) (n (-384) (n (-384) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-282) (n (-384) z z) z) (n (-384) (n (-180) z z) z)) (n 0 (n (-180) (n (-384) z z) z) (n (-384) (n (-204) z z) z))))) (n (-306) (n (-306) (n (-408) (n (-32) (n 0 (n (-384) z z) z) (n (-588) (n (-180) z z) z)) (n 0 (n (-282) (n (-282) z z) z) (n (-96) (n (-180) z z) z))) (n (-204) (n 0 (n (-180) (n (-384) z z) (n (-32) z z)) (n (-180) (n (-180) z z) z)) (n 0 (n (-180) (n (-180) z z) (n (-32) z z)) (n 0 (n (-120) z z) z)))) (n (-204) (n (-408) (n 0 (n (-96) (n (-180) z z) z) (n (-180) z z)) (n 0 (n 0 (n (-282) z z) z) (n 0 (n (-120) z z) z))) (n 0 (n (-32) (n 0 (n (-180) z z) z) (n (-588) (n (-384) z z) (n (-64) z z))) (n 0 (n 0 (n (-384) z z) (n (-32) z z)) (n (-180) (n (-120) z z) z))))))) (n (-3) (n (-32) (n 0 (n (-204) (n (-204) (n 0 (n 0 (n (-180) z z) (n (-204) z z)) (n (-180) (n (-180) z z) (n (-32) z z))) (n (-32) (n (-180) (n (-180) z z) z) (n (-588) (n (-180) z z) (n (-64) z z)))) (n 0 (n 0 (n (-204) (n (-384) z z) z) (n (-180) (n (-384) z z) z)) (n 0 (n (-282) (n (-180) z z) z) (n (-180) (n (-306) z z) z)))) (n 0 (n (-204) (n (-32) (n 0 (n (-180) z z) z) (n (-180) (n (-180) z z) z)) (n 0 (n (-486) (n (-180) z z) (n (-32) z z)) (n (-282) (n (-384) z z) z))) (n (-408) (n 0 (n (-306) (n (-588) z z) (n (-32) z z)) (n (-384) (n (-180) z z) z)) (n (-32) (n (-180) (n (-282) z z) (n (-32) z z)) (n 0 (n (-204) z z) z))))) (n 0 (n (-204) (n 0 (n 0 (n (-32) (n (-384) z z) z) (n (-384) (n (-588) z z) (n (-32) z z))) (n 0 (n (-282) z (n (-32) z z)) (n 0 (n (-384) z z) z))) (n (-408) (n (-32) (n (-180) (n (-384) z z) z) (n (-180) (n (-384) z z) (n (-64) z z))) (n 0 (n (-384) z (n (-32) z z)) (n (-384) (n (-120) z z) z)))) (n (-204) (n (-204) (n 0 (n 0 (n (-180) z z) (n (-32) z z)) (n (-384) (n (-384) z z) (n (-32) z z))) (n (-32) (n 0 (n (-282) z z) (n (-32) z z)) (n (-180) (n (-120) z z) z))) (n (-32) (n 0 (n 64 (n (-384) z z) z) (n (-180) (n (-588) z z) z)) (n 0 (n (-384) z z) (n (-180) (n (-120) z z) z)))))) (n 0 (n 0 (n (-120) (n (-408) (n (-32) (n 0 (n (-384) z z) z) (n (-384) (n (-180) z z) z)) (n 0 (n (-180) (n (-384) z z) z) (n 0 (n (-384) z z) z))) (n (-204) (n 0 (n (-204) (n (-384) z z) (n (-32) z z)) (n (-180) (n (-384) z z) z)) (n (-32) (n (-384) z (n (-32) z z)) (n (-384) z z)))) (n 0 (n 0 (n 0 (n (-96) (n (-180) z z) z) (n (-180) (n (-384) z z) (n (-32) z z))) (n 0 (n (-180) (n (-96) z z) z) (n (-486) z (n (-32) z z)))) (n (-408) (n (-32) (n (-180) (n (-384) z z) z) (n (-588) (n (-180) z z) (n (-64) z z))) (n 0 (n (-180) (n (-486) z z) (n (-32) z z)) (n (-180) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-384) z z) (n (-32) z z)) (n (-180) z (n (-32) z z))) (n (-32) (n (-384) (n (-180) z z) z) (n (-180) (n (-588) z z) (n (-64) z z)))) (n 0 (n 0 (n (-306) (n (-180) z z) z) (n (-588) (n (-180) z z) z)) (n 0 (n 0 (n (-384) z z) z) (n (-384) (n (-204) z z) z)))) (n (-204) (n (-408) (n (-32) (n (-96) (n (-384) z z) z) (n (-180) (n (-384) z z) (n (-64) z z))) (n 0 (n (-180) (n (-384) z z) (n (-32) z z)) (n 0 (n (-204) z z) z))) (n 0 (n 0 (n (-282) (n (-588) z z) (n (-32) z z)) (n (-384) (n (-384) z z) z)) (n (-32) (n (-384) (n (-180) z z) (n (-32) z z)) (n (-384) (n (-204) z z) z)))))))) (n 21 (n (-24) (n (-64) (n 0 (n 0 (n (-204) (n 0 (n (-64) z (n (-204) z z)) (n (-384) (n (-180) z z) (n (-64) z z))) (n 0 (n 0 (n (-588) z z) (n (-64) z z)) (n (-384) (n (-384) z z) z))) (n (-408) (n (-64) (n (-120) (n (-180) z z) z) (n (-384) (n (-180) z z) (n (-32) z z))) (n 0 (n (-384) z z) (n (-180) (n (-204) z z) z)))) (n 0 (n 0 (n 0 (n 0 (n (-588) z z) (n (-64) z z)) (n (-384) (n (-180) z z) z)) (n (-64) (n (-384) z (n 64 z z)) (n (-282) (n (-180) z z) (n (-32) z z)))) (n (-204) (n 0 (n (-204) (n (-384) z z) z) (n (-180) (n (-384) z z) (n (-32) z z))) (n 0 (n (-180) (n (-384) z z) z) (n (-384) (n (-204) z z) z))))) (n 0 (n (-204) (n (-408) (n (-64) (n 0 (n (-180) z z) z) (n (-180) (n (-384) z z) z)) (n 0 (n (-180) (n (-588) z z) z) (n (-180) (n (-180) z z) (n (-32) z z)))) (n (-204) (n 0 (n (-204) (n (-180) z z) (n (-64) z z)) (n (-588) (n (-384) z z) z)) (n (-64) (n (-180) (n (-180) z z) (n (-64) z z)) (n (-384) (n (-120) z z) z)))) (n 0 (n (-204) (n 0 (n (-96) (n (-384) z z) z) (n (-384) (n (-384) z z) (n (-64) z z))) (n 0 (n (-180) (n (-180) z z) z) (n 0 (n (-120) z z) (n (-64) z z)))) (n 0 (n (-64) (n 0 (n (-384) z z) z) (n (-588) (n (-384) z z) (n (-32) z z))) (n 0 (n (-384) (n (-384) z z) z) (n (-384) (n (-120) z z) z)))))) (n 42 (n 0 (n 0 (n (-306) (n 0 (n 0 (n (-180) z z) (n (-306) z z)) (n (-180) (n (-384) z z) z)) (n (-64) (n (-96) (n (-180) z z) z) (n (-180) (n (-384) z z) (n (-32) z z)))) (n 0 (n 0 (n (-120) (n (-180) z z) z) (n (-384) (n (-180) z z) (n (-32) z z))) (n 0 (n (-384) (n (-384) z z) z) (n (-180) (n (-306) z z) z)))) (n 0 (n (-204) (n (-64) (n 0 (n (-384) z z) z) (n (-384) (n (-180) z z) z)) (n 0 (n 0 (n (-180) z z) z) (n (-384) (n (-588) z z) (n (-32) z z)))) (n (-204) (n 0 (n (-306) (n (-180) z z) (n (-64) z z)) (n (-384) (n (-384) z z) z)) (n (-64) (n (-384) (n (-384) z z) (n (-64) z z)) (n 0 (n (-306) z z) z))))) (n 0 (n (-306) (n 0 (n 0 (n (-64) (n (-180) z z) z) (n 0 (n (-384) z z) (n (-64) z z))) (n 0 (n (-282) z (n (-64) z z)) (n (-180) (n (-384) z z) z))) (n (-408) (n (-64) (n (-204) (n (-588) z z) z) (n (-384) (n (-384) z z) (n (-32) z z))) (n 0 (n (-384) (n (-180) z z) z) (n (-180) (n (-120) z z) z)))) (n 0 (n (-204) (n 0 (n (-120) (n (-384) z z) (n (-64) z z)) (n (-384) (n (-180) z z) (n 64 z z))) (n (-64) (n (-180) (n (-384) z z) (n (-64) z z)) (n (-180) (n (-204) z z) z))) (n (-64) (n 0 (n (-180) (n (-384) z z) z) (n (-180) (n (-180) z z) (n (-32) z z))) (n 0 (n (-180) z z) (n (-384) (n (-120) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n (-408) (n (-64) (n 0 (n (-384) z z) (n (-306) z z)) (n (-180) (n (-384) z z) z)) (n 32 (n 0 (n (-384) z z) z) (n (-282) (n (-384) z z) (n (-32) z z)))) (n (-204) (n 0 (n (-96) (n (-180) z z) (n (-64) z z)) (n (-384) (n (-180) z z) z)) (n 0 (n (-384) z (n (-64) z z)) (n (-180) (n (-204) z z) z)))) (n (-204) (n (-408) (n 0 (n (-64) (n (-384) z z) z) (n (-384) (n (-180) z z) (n (-64) z z))) (n 0 z (n (-384) (n (-384) z z) z))) (n (-204) (n (-64) (n (-180) (n (-180) z z) z) (n (-180) (n (-384) z z) (n (-32) z z))) (n 32 (n (-384) (n (-384) z z) z) (n (-180) (n (-306) z z) z))))) (n (-204) (n (-204) (n (-204) (n 0 (n 0 (n (-180) z z) (n (-64) z z)) (n (-384) z z)) (n 0 (n (-180) (n (-180) z z) z) (n (-180) (n (-588) z z) (n (-32) z z)))) (n 0 (n 0 (n (-204) (n (-384) z z) z) (n (-384) (n (-588) z z) (n (-32) z z))) (n 0 (n 0 (n (-180) z z) z) (n (-486) (n (-120) z z) z)))) (n 0 (n (-204) (n (-64) (n (-120) (n (-384) z z) z) (n (-588) (n (-588) z z) (n (-32) z z))) (n 32 (n (-180) (n (-282) z z) z) (n (-384) (n (-120) z z) z))) (n 0 (n 0 (n 0 (n (-588) z z) (n (-64) z z)) (n (-384) (n (-180) z z) z)) (n 0 (n (-588) (n (-180) z z) (n (-64) z z)) (n (-384) (n (-120) z z) z)))))) (n (-306) (n (-204) (n (-204) (n (-306) (n 0 (n 0 (n (-180) z z) z) (n (-180) (n (-384) z z) (n (-64) z z))) (n 0 (n (-96) (n (-384) z z) (n (-64) z z)) (n (-180) (n (-384) z z) z))) (n (-408) (n (-64) (n (-96) (n (-180) z z) z) (n (-384) (n (-180) z z) (n (-32) z z))) (n 32 (n (-486) (n (-180) z z) z) (n (-282) (n (-120) z z) z)))) (n (-204) (n (-204) (n 0 (n 0 (n (-384) z z) (n (-64) z z)) (n (-384) (n (-180) z z) z)) (n 0 (n (-384) (n (-180) z z) (n (-64) z z)) (n 0 (n (-120) z z) z))) (n (-408) (n 0 (n (-282) (n (-180) z z) z) (n (-180) (n (-384) z z) (n (-32) z z))) (n 0 (n (-384) z z) (n (-180) z z))))) (n (-204) (n (-204) (n (-204) (n (-64) (n 0 (n (-384) z z) z) (n (-384) (n (-180) z z) z)) (n 32 (n (-282) z (n (-32) z z)) (n (-180) (n (-180) z z) (n (-32) z z)))) (n (-204) (n 0 (n (-180) (n (-384) z z) (n (-64) z z)) (n (-180) (n (-384) z z) z)) (n 0 (n (-180) (n (-180) z z) (n (-64) z z)) (n 0 (n (-204) z z) z)))) (n 0 (n (-204) (n 0 (n (-120) (n (-384) z z) z) (n (-384) (n (-180) z z) (n (-32) z z))) (n 0 (n (-384) (n (-384) z z) z) (n (-180) (n (-204) z z) z))) (n 0 (n (-64) (n 0 (n (-180) z z) z) (n (-180) (n (-588) z z) (n (-32) z z))) (n 32 z (n (-384) (n (-204) z z) z))))))))), .le⟩
end RowTable
namespace j1_residue_1
open RowTable
def rows : Array Row := #[
  r107,r379,r303,r329,r240,r134,r420,r400,r1077,r31,r17,r148,r466,r69,r169,r1078,r355,r346,r481,r345,r397,r1079,r100,r171,r407,r365,r135,r311,r1080,r443,r369,r125,
  r467,r371,r1082,r231,r349,r164,r98,r452,r302,r1083,r249,r214,r425,r259,r377,r422,r1084,r188,r354,r261,r482,r471,r1085,r186,r307,r160,r203,r200,r37,r224,r454,r65,
  r401,r84,r82,r438,r7,r170,r268,r265,r142,r108,r77,r464,r25,r218,r167,r451,r194,r21,r272,r350,r262,r331,r313,r48,r215,r34,r210,r395,r10,r449,r476,r204,
  r45,r342,r117,r478,r480,r334,r225,r348,r66,r130,r299,r71,r137,r184,r341,r340,r306,r81,r177,r168,r68,r447,r61,r405,r320,r391,r295,r198,r257,r236,r133,r428,
  r78,r291,r269,r106,r165,r11,r381,r97,r1,r254,r386,r163,r52,r314,r101,r2,r172,r235,r343,r20,r5,r364,r457,r1088,r1089,r1090,r1091,r1092,r1093,r30,r1094,r1095,
  r1096,r1097,r1098,r1099,r1206,r1285,r1252,r1130,r105,r1165,r1832,r1207,r1286,r1253,r1131,r1166,r1833,r1208,r1287,r6,r1254,r1132,r1167,r1834,r1209,r1288,r1255,r1133,r1168,r1835,r408,r1202,
  r1281,r1248,r1126,r1161,r1836,r1203,r1282,r1249,r1127,r24,r1162,r1837,r1204,r1283,r1250,r1128,r1163,r1838,r1205,r1284,r176,r1251,r1129,r1164,r1839,r1210,r1289,r1256,r1134,r1169,r1840,r461,
  r287,r1211,r1290,r1257,r1135,r1170,r1841,r1212,r1291,r1258,r1136,r380,r1171,r1842,r1213,r1292,r1259,r1137,r1172,r1843,r1191,r1237,r179,r1115,r1109,r1218,r1297,r1264,r1142,r1177,r1844,r1219,
  r1298,r383,r1265,r1143,r1178,r1845,r1220,r1299,r1266,r1144,r1179,r1846,r378,r1221,r1300,r1267,r1145,r1180,r1847,r1214,r1293,r1260,r1138,r297,r1173,r1848,r1215,r1294,r1261,r1139,r1174,r1849,
  r1216,r1295,r22,r1262,r1140,r1175,r1850,r1217,r1296,r1263,r1141,r1176,r1851,r122,r1222,r1301,r1268,r1146,r1181,r1852,r1223,r1302,r1269,r1147,r368,r1182,r1853,r1224,r1303,r1270,r1148,r1183,
  r1854,r1225,r1304,r1065,r1271,r1149,r1184,r1855,r1192,r1238,r1116,r1110,r1107,r1196,r412,r440,r1275,r1242,r1120,r1155,r1856,r1197,r1276,r1243,r1121,r1156,r388,r1857,r1198,r1277,r1244,r1122,
  r1157,r1858,r1193,r1272,r1239,r483,r1117,r1152,r1859,r1194,r1273,r1240,r1118,r1153,r1860,r1195,r475,r1274,r1241,r1119,r1154,r1861,r1199,r1278,r1245,r1123,r1158,r263,r1862,r1200,r1279,r1246,
  r1124,r1159,r1863,r1201,r1280,r1247,r1066,r1125,r1160,r1864,r1190,r1236,r1114,r1108,r1106,r410,r317,r104,r207,r1063,r418,r1067,r437,r309,r301,r465,r361,r1068,r233,r390,r18,r62,
  r80,r374,r1069,r111,r38,r256,r212,r209,r1071,r255,r288,r245,r223,r363,r402,r1072,r367,r75,r131,r248,r29,r362,r1073,r153,r305,r178,r190,r462,r1074,r182,r292,r473,
  r159,r389,r64,r1075,r258,r285,r315,r445,r450,r1076,r1865,r1866,r1867,r1868,r1869,r243,r16,r310,r202,r237,r458,r434,r1231,r1043,r436,r319,r119,r208,r281,r351,r109,r278,
  r26,r1227,r57,r415,r205,r87,r252,r413,r49,r373,r94,r356,r477,r241,r316,r392,r85,r183,r335,r195,r323,r99,r333,r216,r102,r375,r76,r1228,r199,r274,r143,r271,
  r83,r330,r90,r201,r213,r40,r251,r336,r206,r229,r358,r419,r173,r35,r406,r1230,r280,r112,r44,r56,r385,r468,r1226,r96,r270,r232,r39,r174,r46,r1229,r157,r359,
  r33,r126,r91,r1150,r211,r474,r239,r55,r325,r27,r1185,r337,r417,r197,r253,r414,r1111,r433,r155,r50,r455,r58,r144,r1086,r456,r432,r192,r459,r86,r113,r4,r1870,
  r1871,r1872,r1873,r1874,r1875,r1876,r1877,r1878,r1879,r1880,r1881,r1882,r1883,r1314,r1321,r1327,r1334,r1233,r1112,r1330,r1355,r1340,r1347,r1884,r1885,r1886,r1887,r1888,r1889,r1890,r1891,r1892,
  r1893,r1894,r1895,r1896,r1897,r286,r430,r79,r435,r411,r145,r42,r421,r403,r289,r166,r234,r446,r180,r1044,r128,r1046,r1045,r1048,r1047,r1050,r1049,r1054,r1055,r1052,r1051,r54,
  r1898,r1899,r1900,r1901,r1902,r1903,r1904,r1905,r1906,r1907,r1315,r1322,r1328,r1335,r1232,r1305,r1341,r1309,r1342,r1348,r1908,r1909,r1910,r1911,r1912,r1913,r1914,r1915,r1916,r1917,r1918,r1919,
  r1920,r1921,r318,r3,r441,r217,r51,r370,r156,r47,r304,r93,r0,r110,r267,r431,r151,r387,r344,r219,r366,r427,r74,r308,r59,r357,r13,r394,r8,r1922,r1923,r1924,
  r1189,r1925,r1926,r1927,r1928,r1929,r1930,r1931,r1932,r1933,r1934,r1935,r1936,r1311,r1317,r1324,r1331,r1151,r1186,r1307,r1352,r1337,r1344,r1350,r1937,r1938,r1939,r1940,r1941,r1942,r1943,r1944,
  r1945,r1946,r1947,r1948,r1949,r1064,r1100,r1104,r1053,r1087,r1103,r1081,r1102,r88,r1070,r1101,r1105,r260,r416,r284,r247,r376,r294,r290,r279,r324,r196,r220,r193,r472,r275,r1062,
  r67,r326,r141,r372,r132,r282,r89,r1058,r95,r283,r150,r72,r149,r242,r1059,r121,r32,r63,r12,r154,r1060,r28,r347,r1056,r123,r152,r124,r1061,r60,r327,r442,r273,
  r277,r185,r227,r1057,r1950,r1951,r1952,r1953,r1954,r1955,r1956,r1957,r1958,r1959,r1960,r1961,r1962,r1963,r1964,r1965,r1313,r1320,r1326,r1333,r1234,r1188,r1319,r1354,r1339,r1346,r1966,r1967,
  r1968,r1969,r1970,r1971,r1972,r1973,r1974,r1975,r1976,r1977,r1978,r1979,r53,r312,r463,r293,r139,r138,r127,r429,r439,r399,r115,r191,r187,r226,r250,r360,r228,r396,r136,r338,
  r339,r14,r118,r264,r479,r161,r41,r19,r1980,r1981,r1982,r1983,r1984,r1985,r1986,r1987,r1988,r1312,r1318,r1325,r1332,r1235,r1187,r1308,r1353,r1338,r1345,r1989,r1990,r1991,r1992,r1993,
  r1994,r1995,r1996,r1997,r1998,r1999,r2000,r2001,r2002,r158,r352,r222,r296,r70,r423,r328,r426,r43,r73,r444,r353,r120,r140,r114,r384,r382,r36,r244,r189,r453,r221,r129,
  r424,r460,r116,r2003,r2004,r2005,r2006,r2007,r2008,r2009,r2010,r2011,r2012,r2013,r2014,r2015,r2016,r2017,r2018,r2019,r2020,r2021,r2022,r2023,r2024,r2025,r2026,r2027,r2028,r2029,r2030,r2031,
  r2032,r2033,r2034,r2035,r2036,r2037,r2038,r2039,r2040,r2041,r2042,r2043,r2044,r2045,r2046,r2047,r2048,r2049,r2050,r2051,r2052,r2053,r2054,r2055,r2056,r2057,r2058,r2059,r2060,r2061,r2062,r2063,
  r2064,r2065,r2066,r2067,r2068,r2069,r2070,r2071,r2072,r2073,r2074,r2075,r2076,r2077,r2078,r2079,r2080,r2081,r2082,r2083,r2084,r2085,r2086,r2087,r2088,r2089,r2090,r2091,r2092,r2093,r2094,r2095,
  r2096,r2097,r2098,r2099,r2100,r2101,r2102,r2103,r2104,r2105,r2106,r2107,r2108,r2109,r2110,r2111,r2112,r2113,r2114,r2115,r2116,r2117,r2118,r2119,r2120,r2121,r2122,r2123,r2124,r2125,r2126,r2127,
  r2128,r2129,r2130,r2131,r2132,r2133,r2134,r2135,r2136,r2137,r2138,r2139,r2140,r2141,r2142,r2143,r147,r2144,r2145,r2146,r2147,r2148,r2149,r266,r2150,r2151,r2152,r2153,r2154,r2155,r393,r2156,
  r2157,r2158,r2159,r2160,r2161,r2162,r175,r2163,r2164,r2165,r2166,r2167,r2168,r2169,r92,r2170,r2171,r2172,r2173,r2174,r2175,r2176,r322,r2177,r2178,r2179,r2180,r2181,r2182,r2183,r230,r2184,
  r2185,r2186,r2187,r2188,r2189,r2190,r162,r2191,r2192,r2193,r2194,r2195,r2196,r2197,r300,r2198,r2199,r2200,r2201,r2202,r2203,r2204,r238,r2205,r2206,r2207,r2208,r2209,r2210,r2211,r2212,r2213,
  r2214,r2215,r2216,r2217,r2218,r2219,r2220,r2221,r2222,r2223,r2224,r2225,r2226,r2227,r2228,r2229,r2230,r2231,r2232,r2233,r2234,r2235,r2236,r2237,r2238,r2239,r2240,r2241,r2242,r2243,r2244,r2245,
  r2246,r2247,r2248,r2249,r2250,r2251,r2252,r2253,r2254,r2255,r2256,r2257,r2258,r2259,r2260,r2261,r2262,r2263,r2264,r2265,r2266,r2267,r2268,r2269,r2270,r2271,r2272,r2273,r2274,r2275,r2276,r2277,
  r2278,r2279,r2280,r2281,r2282,r2283,r2284,r2285,r2286,r2287,r2288,r2289,r2290,r2291,r2292,r2293,r2294,r2295,r2296,r2297,r2298,r2299,r2300,r2301,r2302,r2303,r2304,r2305,r2306,r2307,r2308,r2309,
  r2310,r2311,r2312,r2313,r2314,r2315,r2316,r2317,r2318,r2319,r2320,r2321,r2322,r2323,r2324,r2325,r2326,r2327,r2328,r2329,r2330,r2331,r2332,r2333,r2334,r2335,r2336,r2337,r2338,r2339,r2340,r2341,
  r2342,r2343,r2344,r2345,r2346,r2347,r2348,r2349,r2350,r2351,r2352,r2353,r2354,r2355,r2356,r2357,r2358,r2359,r2360,r2361,r2362,r2363,r2364,r2365,r2366,r2367,r2368,r2369,r2370,r2371,r2372,r2373,
  r2374,r2375,r2376,r2377,r2378,r2379,r2380,r2381,r2382,r2383,r2384,r2385,r2386,r2387,r2388,r2389,r2390,r2391,r2392,r2393,r2394,r2395,r2396,r2397,r2398,r2399,r2400,r2401,r2402,r2403,r2404,r2405,
  r2406,r2407,r2408,r2409,r2410,r2411,r2412,r2413,r2414,r2415,r2416,r2417,r2418,r2419,r2420,r2421,r2422,r2423,r2424,r2425,r2426,r2427,r2428,r2429,r2430,r2431,r2432,r2433,r2434,r2435,r2436,r2437,
  r2438,r2439,r2440,r2441,r2442,r2443,r2444,r2445,r2446,r2447,r2448,r2449,r2450,r2451,r2452,r2453,r2454,r2455,r2456,r2457,r2458,r2459,r886,r887,r1581,r889,r2460,r2461,r2462,r2463,r2464,r2465,
  r2466,r2467,r1668,r2602,r2469,r2470,r2471,r2472,r2473,r2474,r2475,r905,r906,r2476,r2477,r2478,r2479,r2480,r2481,r2482,r2483,r2484,r2485,r2486,r2487,r2488,r2489,r2490,r2491,r2492,r2493,r2494,
  r2495,r2496,r2497,r2498,r2499,r2500,r2501,r2502,r2503,r2504,r2505,r2506,r2507,r2508,r2509,r2510,r2511,r2512,r2513,r2514,r2515,r2516,r2517,r2518,r2519,r2520,r2521,r2522,r2523,r2524,r2525,r2526,
  r2527,r2528,r2529,r2530,r2531,r2532,r2533,r2534,r2535,r2536,r2537,r2538,r2539,r2540,r2541,r2542,r2543,r2544,r2545,r2546,r2547,r2548,r2549,r2550,r2551,r2552,r2553,r2554,r2555,r2556,r2557,r2558,
  r2559,r2560,r2561,r2562,r2563,r2564,r2565,r2566,r2567,r2568,r2569,r2570,r2571,r2572,r2573,r2574,r2575,r2576,r2577,r2578,r2579,r2580,r2581,r2582,r2583,r2584,r2585,r2586,r2587,r2588,r2589,r2590,
  r2591,r2592,r2593,r2594,r2595,r2596,r2597,r2598,r1817,r1026,r1027,r1818,r2599,r2600,r2601,r1032,r1822,r1823,r1824,r1036,r1037,r1825,r1826,r1827,r1828,r1829
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 1546) || [1546,1547,1548,1549].contains i
def active0_1 (i : ℕ) : Bool := (i < 1546) || [1546,1547,1550].contains i
def active1_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1551,1552,1553,1554].contains i
def active1_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1551,1552,1553,1554].contains i
def active2_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1553,1554,1555,1556,1557].contains i
def active2_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1553,1554,1555,1556,1557].contains i
def active3_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1551,1552,1558,1559].contains i
def active3_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1551,1552,1558,1559].contains i
def active4_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1555,1556,1557,1558,1559].contains i
def active4_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1555,1556,1557,1558,1559].contains i
def active5_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1551,1552,1560,1561].contains i
def active5_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1551,1552,1560,1561].contains i
def active6_0 (i : ℕ) : Bool := (i < 1546) || [1548,1549,1555,1556,1557,1560,1561].contains i
def active6_1 (i : ℕ) : Bool := (i < 1546) || [1546,1550,1555,1556,1557,1560,1561].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 1546
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 9061145167425259208154178816800
def mw1 : ℤ := 7519105945319488231757483037600
def mw2 : ℤ := 427675089659593819796287365600
def mw3 : ℤ := 10505657273540366329352895765600
def mw4 : ℤ := 8426293495423864694377599794400
def mw5 : ℤ := 7714967056287198270286756032000
def mw6 : ℤ := 11085082322854984521526342555200
def mw7 : ℤ := 15134160412736850952694621671200
def mw8 : ℤ := 7605317589936061431504443205600
def mw9 : ℤ := 17792949240167970779843364432000
def mw10 : ℤ := 10264106417367181258653185966400
def mw11 : ℤ := 12233820729132546054846169111200
def mw12 : ℤ := 15603935995700332306085755634400
def mw13 : ℤ := 3723152389140916470498727968000
def mw14 : ℤ := 19434901051143577305589677609600
def mw15 : ℤ := 17355537273027075670614381638400
def mw16 : ℤ := 15955136318224654215567778260000
def mw17 : ℤ := 13875772540108152580592482288800
def mw18 : ℤ := 17245887806675938831832068812000
def mw19 : ℤ := 13164446100971486156501638526400
def mw20 : ℤ := 3086463917090713646945030126400
def mw21 : ℤ := 21404615362908942101782660754400
def mw22 : ℤ := 19325251584792440466807364783200
def mw23 : ℤ := 18613925145655774042716521020800
def mw24 : ℤ := 16534561367539272407741225049600
def mw25 : ℤ := 19904676634107058658980811572800
def mw26 : ℤ := 5056178228856078443138013271200
def mw27 : ℤ := 7168498571926992445225594668000
def mw28 : ℤ := 6270454950172091149088039083200
def mw29 : ℤ := 4728415728066320172691343304000
def mw30 : ℤ := 3479764732918923090021899349600
def mw31 : ℤ := 1937725510813152113625203570400
def mw32 : ℤ := 4016496339797827625650365285600
def mw33 : ℤ := 3907439822578516909818186715200
def mw34 : ℤ := 2658788827431119827148742760800
def mw35 : ℤ := 1116749605325348850752046981600
def mw36 : ℤ := 295773699837545587878890392800
def mw37 : ℤ := 6675285167228947452799108046400
def mw38 : ℤ := 3884594949975779393732968312800
def mw39 : ℤ := 11303788306425432076140833952000
def mw40 : ℤ := 7473416200114013199587046232800
def mw41 : ℤ := 14892609556563665881994911872000
def mw42 : ℤ := 13852927667505415064507263886400
def mw43 : ℤ := 11719933994856379035302921577600
def mw44 : ℤ := 10177894772750608058906225798400
def mw45 : ℤ := 8929243777603210976236781844000
def mw46 : ℤ := 7387204555497439999840086064800
def mw47 : ℤ := 10757319822065226251079672588000
def mw48 : ℤ := 5449479044684287886214882494400
def mw49 : ℤ := 8108267872115407713363625255200
def mw50 : ℤ := 10077982183880772509556608400000
def mw51 : ℤ := 10373755883718318097435498792800
def mw52 : ℤ := 8644999478994312248992091191200
def mw53 : ℤ := 8294392105601816462460202821600
def mw54 : ℤ := 14378722822287498862451664338400
def mw55 : ℤ := 12836683600181727886054968559200
def mw56 : ℤ := 10898958089368575772429764988800
def mw57 : ℤ := 9356918867262804796033069209600
def mw58 : ℤ := 12727034133830591047272655732800
def mw59 : ℤ := 13557746916799695599578507749600
def mw60 : ℤ := 6566228650009636736966929476000
def mw61 : ℤ := 9936343916577422988206515999200
def mw62 : ℤ := 18262724823131452133234498395200
def mw63 : ℤ := 16348437134052863658644647483200
def mw64 : ℤ := 14806397911947092682247951704000
def mw65 : ℤ := 6479424056261237414269835052000
def mw66 : ℤ := 19007225961483983485793390244000
def mw67 : ℤ := 12015707694693924623181811970400
def mw68 : ℤ := 17465186739378212509396694464800
def mw69 : ℤ := 15385822961261710874421398493600
def mw70 : ℤ := 8535942961775001533159912620800
def mw71 : ℤ := 11906058228342787784399499144000
def mw72 : ℤ := 5745252744521833474093772887200
def mw73 : ℤ := 9115368011089619725333359410400
def mw74 : ℤ := 11194138840074295237358521125600
def mw75 : ℤ := 13985422006459289419374795115200
def mw76 : ℤ := 11194731789206121360308655381600
def mw77 : ℤ := 16644210833890409246523537876000
def mw78 : ℤ := 14564847055773907611548241904800
def mw79 : ℤ := 17934962322341693862787828428000
def mw80 : ℤ := 15823234928402605983650381287200
def mw81 : ℤ := 8240169261937455945281022228000
def mw82 : ℤ := 22093689878574697132738420370400
def mw83 : ℤ := 20014326100458195497763124399200
def mw84 : ℤ := 6698130039831684968884326448800
def mw85 : ℤ := 21272713973086893869865263781600
def mw86 : ℤ := 13743871150286104348675085316000
def mw87 : ℤ := 17113986416853890599914671839200
def mw88 : ℤ := 10068245306399471220123912972000
def mw89 : ℤ := 9750219683091014239109938432800
def mw90 : ℤ := 8208180460985243262713242653600
def mw91 : ℤ := 1753438077375551674305744823200
def mw92 : ℤ := 7419193356449652682407865639200
def mw93 : ℤ := 9334073994660067279947850807200
def mw94 : ℤ := 4868393687049888452047434228000
def mw95 : ℤ := 3425718380983589640625836098400
def mw96 : ℤ := 1456004069218224844432852953600
def mw97 : ℤ := 2560806499027609156882198687200
def mw98 : ℤ := 591092187262244360689215542400
def mw99 : ℤ := 1695894617071628673138561276000
def mw100 : ℤ := 3489771562546768016543666625600
def mw101 : ℤ := 2853083090496565192989968784000
def mw102 : ℤ := 3957885520305949505439314517600
def mw103 : ℤ := 1988171208540584709246331372800
def mw104 : ℤ := 3092973638349969021695677106400
def mw105 : ℤ := 4886850583825108365100782456000
def mw106 : ℤ := 3847168694766857547613134470400
def mw107 : ℤ := 5991653013634492677550128189600
def mw108 : ℤ := 4951971124576241860062480204000
def mw109 : ℤ := 2982256812810877063869497059200
def mw110 : ℤ := 3763591257240504139598088494400
def mw111 : ℤ := 2320915951174205328176490364800
def mw112 : ℤ := 5557468202715643483003193844000
def mw113 : ℤ := 4114792896649344671581595714400
def mw114 : ℤ := 3249881014693364187837958303200
def mw115 : ℤ := 2384969132737383704094320892000
def mw116 : ℤ := 4646960035971704536395074133600
def mw117 : ℤ := 3782048154015724052651436722400
def mw118 : ℤ := 13689648306621743831495904722400
def mw119 : ℤ := 6680727529300247708505887805600
def mw120 : ℤ := 5641045640241996891018239820000
def mw121 : ℤ := 12147609084515972855099208943200
def mw122 : ℤ := 2790690217253168059066139733600
def mw123 : ℤ := 1248650995147397082669443954400
def mw124 : ℤ := 12868672401133940568622748133600
def mw125 : ℤ := 5877154134343881706011169860000
def mw126 : ℤ := 9247269400911667957250756383200
def mw127 : ℤ := 18318151445818228454837630628000
def mw128 : ℤ := 11326633179028169592226052354400
def mw129 : ℤ := 1064363561709796643349985207200
def mw130 : ℤ := 16776112223712457478440934848800
def mw131 : ℤ := 14696748445595955843465638877600
def mw132 : ℤ := 1503359823896637796196963856000
def mw133 : ℤ := 190914683626446261684692767200
def mw134 : ℤ := 11044519394388284746896514560000
def mw135 : ℤ := 12971687779120297983864276168000
def mw136 : ℤ := 10596930944066451244538197920000
def mw137 : ℤ := 11586722646403566451954788624000
def mw138 : ℤ := 9677542576420471053880378800000
def mw139 : ℤ := 19048461929886570693587875800000
def mw140 : ℤ := 11604710961152484290848140408000
def mw141 : ℤ := 8686382962799261554106336064000
def mw142 : ℤ := 11925970272120508844460043824000
def mw143 : ℤ := 10016790202137413446385634000000
def mw144 : ℤ := 9062200167145865747348429088000
def mw145 : ℤ := 6989528430047473476840633960000
def mw146 : ℤ := 8318567758101531076762479864000
def mw147 : ℤ := 6409387688118435678688070040000
def mw148 : ℤ := 4071200431694250740098829616000
def mw149 : ℤ := 5400239759748308340020675520000
def mw150 : ℤ := 3491059689765212941946265696000
def mw151 : ℤ := 15793622128384594149055720320000
def mw152 : ℤ := 1792837245729330572323111560000
def mw153 : ℤ := 5418228074497226178914027304000
def mw154 : ℤ := 4409080146127098840246632784000
def mw155 : ℤ := 3051496694127503147275477728000
def mw156 : ℤ := 2499900076144003442172222960000
def mw157 : ℤ := 4978665078859516384243239336000
def mw158 : ℤ := 4427068460876016679139984568000
def mw159 : ℤ := 1508740462522793942398180224000
def mw160 : ℤ := 8970479746005798184031267400000
def mw161 : ℤ := 8015889711014250484994062488000
def mw162 : ℤ := 17122661456438651748977566224000
def mw163 : ℤ := 5097561712661027748252258144000
def mw164 : ℤ := 20378869169224722585867173736000
def mw165 : ℤ := 18469689099241627187792763912000
def mw166 : ℤ := 16560509029258531789718354088000
def mw167 : ℤ := 16131501842817442249203523488000
def mw168 : ℤ := 17460541170871499849125369392000
def mw169 : ℤ := 15551361100888404451050959568000
def mw170 : ℤ := 13642181030905309052976549744000
def mw171 : ℤ := 12524099328798464481505959528000
def mw172 : ℤ := 13853138656852522081427805432000
def mw173 : ℤ := 18451700784492709348899412128000
def mw174 : ℤ := 11943958586869426683353395608000
def mw175 : ℤ := 15569349415637322289944311352000
def mw176 : ℤ := 7327408144480321576988437128000
def mw177 : ℤ := 11870819429610103081879719960000
def mw178 : ℤ := 10053359780767075247122471824000
def mw179 : ℤ := 12595870574773693790622183144000
def mw180 : ℤ := 10632132611412018752917583712000
def mw181 : ℤ := 12559300996144031989885345320000
def mw182 : ℤ := 22995112069622490853790694960000
def mw183 : ℤ := 13515258942419673981280002264000
def mw184 : ℤ := 21085931999639395455716285136000
def mw185 : ℤ := 19176751929656300057641875312000
def mw186 : ℤ := 22264201798246388890914764760000
def mw187 : ℤ := 19387709555603513086093131000000
def mw188 : ℤ := 17478529485620417688018721176000
def mw189 : ℤ := 10934810658499299344686001088000
def mw190 : ℤ := 9025630588516203946611591264000
def mw191 : ℤ := 12651021417284099553202507008000
def mw192 : ℤ := 12861979043231312581653762696000
def mw193 : ℤ := 14844298270473731581201848168000
def mw194 : ℤ := 9943651044878089844911958352000
def mw195 : ℤ := 12935118200490636183127438344000
def mw196 : ℤ := 24922280454354504090758456568000
def mw197 : ℤ := 23013100384371408692684046744000
def mw198 : ℤ := 21103920314388313294609636920000
def mw199 : ℤ := 16469381557250290349351326656000
def mw200 : ℤ := 14560201487267194951276916832000
def mw201 : ℤ := 18396549941982303586319088264000
def mw202 : ℤ := 11980528165499088484090233432000
def mw203 : ℤ := 10952798973248217183579352872000
def mw204 : ℤ := 14578189802016112790170268616000
def mw205 : ℤ := 15478221943629080849577283920000
def mw206 : ℤ := 8034470974894994446837548528000
def mw207 : ℤ := 11659861803662890053428464272000
def mw208 : ℤ := 498976833393285224973503508000
def mw209 : ℤ := 629910945813287414531671416000
def mw210 : ℤ := 1051382892674233351185869916000
def mw211 : ℤ := 742089860850624305917450424256
def mw212 : ℤ := 846138916302282535467580768800
def mw213 : ℤ := 764850591730674543631541437125
def mw214 : ℤ := 1095718230427659903451239375600
def mw215 : ℤ := 754083802423397121272857693125
def mw216 : ℤ := 731920085717830366348385326240
def mw217 : ℤ := 763238152168405961106874399200
def mw218 : ℤ := 1094661973291900048845818580000
def mw219 : ℤ := 786476126807342637381942811200
def mw220 : ℤ := 762068622013958133619636374000
def mw221 : ℤ := 1091556356797698941936478476400
def mw222 : ℤ := 844022916964352275848357660000
def mw223 : ℤ := 810845320850771303794355699040
def mw224 : ℤ := 1767815634021874229290670172000
def mw225 : ℤ := 1126550883869065240995718108800
def mw226 : ℤ := 1109768034494135079078048140800
def mw227 : ℤ := 90292879513029026251252357600
def mw228 : ℤ := 109985781337934572651113640800
def mw229 : ℤ := 292939191840282874688534594400
def mw230 : ℤ := 157887751424758813351657764000
def mw231 : ℤ := 246002714121159356069394972000
def mw232 : ℤ := 333170439872234535863376084000
def mw233 : ℤ := 141059979294163231126061160000
def mw234 : ℤ := 1232440210909438990125010344000
def mw235 : ℤ := 4131229970209207549158827352000
def mw236 : ℤ := 2334083522571902061516884328000
def mw237 : ℤ := 1921514726575194021080769960000
def mw238 : ℤ := 4255598249147096082597654288000
def mw239 : ℤ := 3704001631163596377494399520000
def mw240 : ℤ := 3153954937484633011205780304000
def mw241 : ℤ := 2602358319501133306102525536000
def mw242 : ℤ := 5488038460056535072722664632000
def mw243 : ℤ := 4936441842073035367619409864000
def mw244 : ℤ := 5075469664059827032286550264000
def mw245 : ℤ := 3310971074220342514766272488000
def mw246 : ℤ := 4523873046076327327183295496000
def mw247 : ℤ := 3009273457341022130651648256000
def mw248 : ℤ := 1907630145678559059259774272000
def mw249 : ℤ := 4241713668250461120776658600000
def mw250 : ℤ := 3829144872253753080340544232000
def mw251 : ℤ := 6163228394825655141857428560000
def mw252 : ℤ := 5208638359834107442820223648000
def mw253 : ℤ := 5061585083163192070465554576000
def mw254 : ℤ := 4106995048171644371428349664000
def mw255 : ℤ := 7395668605735094131982438904000
def mw256 : ℤ := 6441078570743546432945233992000
def mw257 : ℤ := 6983099809738386091546324536000
def mw258 : ℤ := 6028509774746838392509119624000
def mw259 : ℤ := 4513910186011533195977472384000
def mw260 : ℤ := 4366856909340617823622803312000
def mw261 : ℤ := 3412266874349070124585598400000
def mw262 : ℤ := 1796371485485037318234625248000
def mw263 : ℤ := 694728173822574246842751264000
def mw264 : ℤ := 4386395148394072001330790648000
def mw265 : ℤ := 3028811696394476308359635592000
def mw266 : ℤ := 2616242900397768267923521224000
def mw267 : ℤ := 1101643311662463071391873984000
def mw268 : ℤ := 1071860352126503592948751123360
def mw269 : ℤ := 11498357803261580251688161578720
def mw270 : ℤ := 9276003095500548493635225600
def mw271 : ℤ := 536592290108086101069997740000
def mw272 : ℤ := 293914651878803920249028066400
def mw273 : ℤ := 249579314125377367983658606800
def mw274 : ℤ := 562739045396811766909514365200
def mw275 : ℤ := 250243355689765480903198615200
def mw276 : ℤ := 292424858191711069997322427200
def mw277 : ℤ := 248523056989617513378237811200
def mw278 : ℤ := 247913492473875728904154027200
def mw279 : ℤ := 513240534651853678139621443600
def mw280 : ℤ := 244562685939597989644416674400
def mw281 : ℤ := 286772477093101573418053578600
def mw282 : ℤ := 245417440495416406468897707600
def mw283 : ℤ := 677321281661484602428357500000
def mw284 : ℤ := 40429927695421299605998428000
def mw285 : ℤ := 581869864271221885209502652000
def mw286 : ℤ := 7252331581840327551996467040
def mw287 : ℤ := 398125885794966154563207069600
def mw288 : ℤ := 322957894600134264753358876800
def mw289 : ℤ := 207359975709881075337512256000
def mw290 : ℤ := 751679911948318898098481928000
def mw291 : ℤ := 859062756512364454969693632000
def mw292 : ℤ := 322148533692136670613635112000
def mw293 : ℤ := 240537571823462047391514216960
def mw294 : ℤ := 668159921731839020531983936000
def mw295 : ℤ := 417599951082399387832489960000
def mw296 : ℤ := 601343929558655118478785542400
def mw297 : ℤ := 300671964779327559239392771200
def mw298 : ℤ := 716432741347640878104800256000
def mw299 : ℤ := 150335982389663779619696385600
def mw300 : ℤ := 75167991194831889809848192800
def mw301 : ℤ := 41457544103081686175085409920
def mw302 : ℤ := 124372632309245058525256229760
def mw303 : ℤ := 64803605169061468266076840320
def mw304 : ℤ := 736440911031083313557784605400
def mw305 : ℤ := 297299090250836229913012222875
def mw306 : ℤ := 567569684190548069709035776650
def mw307 : ℤ := 92055113878885414194723075675
def mw308 : ℤ := 456875322337808676476781770240
def mw309 : ℤ := 319462806956402984837484589760
def mw310 : ℤ := 318730540681933364489643242720
def mw311 : ℤ := 228437661168904338238390885120
def mw312 : ℤ := 708944465696599670395006195200
def mw313 : ℤ := 293862034584025774517664921600
def mw314 : ℤ := 287221897762084490249865189600
def mw315 : ℤ := 88618058212074958799375774400
def mw316 : ℤ := 663206113071012594885650956800
def mw317 : ℤ := 288144740505827390078995516800
def mw318 : ℤ := 82900764133876574360706369600
def mw319 : ℤ := 714990138049721902382450436000
def mw320 : ℤ := 394184842923457946907256710000
def mw321 : ℤ := 359995034542517321479275744000
def mw322 : ℤ := 661681153312689567728662992000
def mw323 : ℤ := 44999379317814665184909468000
def mw324 : ℤ := 348723527279041017116133120000
def mw325 : ℤ := 332249515064279321909724324000
def mw326 : ℤ := 174361763639520508558066560000
def mw327 : ℤ := 346232644941333581279589312000
def mw328 : ℤ := 332560875356492751389292300000
def mw329 : ℤ := 43279080617666697659948664000
def mw330 : ℤ := 341356128815399305486919040000
def mw331 : ℤ := 42669516101924913185864880000
def mw332 : ℤ := 26502865987144424267529216000
def mw333 : ℤ := 76493134494189111023224653600
def mw334 : ℤ := 477302315959519184685103660800
def mw335 : ℤ := 264906765866890713803927104800
def mw336 : ℤ := 632354332958439101927206012800
def mw337 : ℤ := 59662789494939898085637957600
def mw338 : ℤ := 336281177153297607391777579200
def mw339 : ℤ := 289314270660275217566233542000
def mw340 : ℤ := 331328440506696888858759954000
def mw341 : ℤ := 168140588576648803695888789600
def mw342 : ℤ := 528441849812324811615650481600
def mw343 : ℤ := 271299207598491417170245457400
def mw344 : ℤ := 355348524589075289386744066800
def mw345 : ℤ := 132110462453081202903912620400
def mw346 : ℤ := 66055231226540601451956310200
def mw347 : ℤ := 615993116559805724842664592800
def mw348 : ℤ := 443683353668416035677149631600
def mw349 : ℤ := 314549676541177391409020217600
def mw350 : ℤ := 673042492813024550246226873600
def mw351 : ℤ := 39318709567647173926127527200
def mw352 : ℤ := 326114002884603030799057725600
def mw353 : ℤ := 344037408342565109599659771000
def mw354 : ℤ := 163057001442301515399528862800
def mw355 : ℤ := 321387712987724726004868483200
def mw356 : ℤ := 510639127207525353594830565600
def mw357 : ℤ := 80346928246931181501217120800
def mw358 : ℤ := 40173464123465590750608560400
def mw359 : ℤ := 416196221806632918200521378176
def mw360 : ℤ := 309293031823609045268419491744
def mw361 : ℤ := 231434634690027750347830205280
def mw362 : ℤ := 208098110903316459100260689088
def mw363 : ℤ := 650306596572863934688314653400
def mw364 : ℤ := 286532300943558807554328478875
def mw365 : ℤ := 263949964518670947082245937950
def mw366 : ℤ := 162576649143215983672078663350
def mw367 : ℤ := 81288324571607991836039331675
def mw368 : ℤ := 589103262805102914426403264650
def mw369 : ℤ := 662696627472270570703417185600
def mw370 : ℤ := 420331598212183612746773335200
def mw371 : ℤ := 354682702027412418122955676800
def mw372 : ℤ := 308326534414053375444787332000
def mw373 : ℤ := 177341351013706209061477838400
def mw374 : ℤ := 485667885427759584506265170400
def mw375 : ℤ := 88670675506853104530738919200
def mw376 : ℤ := 44335337753426552265369459600
def mw377 : ℤ := 663009236441465793567743008800
def mw378 : ℤ := 72075990162998373645303117600
def mw379 : ℤ := 30920010318335161645450752000
def mw380 : ℤ := 247789903405302374943510684000
def mw381 : ℤ := 1521541879183622677442145084000
def mw382 : ℤ := 421471946860945936654198500000
def mw383 : ℤ := -907347424974087139789493023200
def mw384 : ℤ := 42545927033351559225221536800
def mw385 : ℤ := -2834451018876836834654987808000
def mw386 : ℤ := -2936225306591919552406564368000
def mw387 : ℤ := 2834451018876836834654987808000
def mw388 : ℤ := 354306377359604604331873476000
def mw389 : ℤ := 22388523167113777440775008000
def mw390 : ℤ := 3864641764886844000383505818560
def mw391 : ℤ := 3624210819926313988543319840
def mw392 : ℤ := -3106559312724132734919690240000
def mw393 : ℤ := 344537257832877515477879808000
def mw394 : ℤ := 2029064951518998801408000
def wb0 : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(4,mw4),(5,mw5),(6,mw6),(7,mw7),(8,mw8),(9,mw9),(10,mw10),(11,mw11),(12,mw12),(13,mw13),(14,mw14),(15,mw15),(16,mw16),(17,mw17),(18,mw18),(19,mw19),(20,mw6),(21,mw7),(22,mw8),(23,mw9),(24,mw20),(25,mw10),(26,mw11),(27,mw12),(28,mw21),(29,mw22),(30,mw18),(31,mw23)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r107.form),(mw1,RowTable.r379.form),(mw2,RowTable.r303.form),(mw3,RowTable.r329.form),(mw4,RowTable.r240.form),(mw5,RowTable.r134.form),(mw6,RowTable.r420.form),(mw7,RowTable.r400.form),(mw8,RowTable.r1077.form),(mw9,RowTable.r31.form),(mw10,RowTable.r17.form),(mw11,RowTable.r148.form),(mw12,RowTable.r466.form),(mw13,RowTable.r69.form),(mw14,RowTable.r169.form),(mw15,RowTable.r1078.form),(mw16,RowTable.r355.form),(mw17,RowTable.r346.form),(mw18,RowTable.r481.form),(mw19,RowTable.r345.form),(mw6,RowTable.r397.form),(mw7,RowTable.r1079.form),(mw8,RowTable.r100.form),(mw9,RowTable.r171.form),(mw20,RowTable.r407.form),(mw10,RowTable.r365.form),(mw11,RowTable.r135.form),(mw12,RowTable.r311.form),(mw21,RowTable.r1080.form),(mw22,RowTable.r443.form),(mw18,RowTable.r369.form),(mw23,RowTable.r125.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(32,mw24),(33,mw25),(34,mw7),(35,mw26),(36,mw8),(37,mw9),(38,mw10),(39,mw11),(40,mw12),(41,mw27),(42,mw28),(43,mw29),(44,mw30),(45,mw31),(46,mw32),(48,mw33),(49,mw34),(50,mw35),(51,mw13),(52,mw20),(53,mw36),(54,mw5),(55,mw37),(56,mw38),(57,mw5),(58,mw39),(59,mw10),(60,mw40),(61,mw41),(62,mw42),(63,mw43)]
def wb1q : List (ℤ × Form) := [(mw24,RowTable.r467.form),(mw25,RowTable.r371.form),(mw7,RowTable.r1082.form),(mw26,RowTable.r231.form),(mw8,RowTable.r349.form),(mw9,RowTable.r164.form),(mw10,RowTable.r98.form),(mw11,RowTable.r452.form),(mw12,RowTable.r302.form),(mw27,RowTable.r1083.form),(mw28,RowTable.r249.form),(mw29,RowTable.r214.form),(mw30,RowTable.r425.form),(mw31,RowTable.r259.form),(mw32,RowTable.r377.form),(mw33,RowTable.r1084.form),(mw34,RowTable.r188.form),(mw35,RowTable.r354.form),(mw13,RowTable.r261.form),(mw20,RowTable.r482.form),(mw36,RowTable.r471.form),(mw5,RowTable.r1085.form),(mw37,RowTable.r186.form),(mw38,RowTable.r307.form),(mw5,RowTable.r160.form),(mw39,RowTable.r203.form),(mw10,RowTable.r200.form),(mw40,RowTable.r37.form),(mw41,RowTable.r224.form),(mw42,RowTable.r454.form),(mw43,RowTable.r65.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(64,mw44),(65,mw45),(66,mw46),(67,mw47),(68,mw37),(69,mw48),(70,mw33),(71,mw49),(72,mw35),(73,mw50),(74,mw20),(75,mw36),(76,mw5),(77,mw6),(78,mw51),(79,mw52),(80,mw53),(81,mw39),(82,mw10),(83,mw40),(84,mw41),(85,mw42),(86,mw54),(87,mw55),(88,mw47),(89,mw56),(90,mw8),(91,mw57),(92,mw58),(93,mw59),(94,mw60),(95,mw61)]
def wb2q : List (ℤ × Form) := [(mw44,RowTable.r401.form),(mw45,RowTable.r84.form),(mw46,RowTable.r82.form),(mw47,RowTable.r438.form),(mw37,RowTable.r7.form),(mw48,RowTable.r170.form),(mw33,RowTable.r268.form),(mw49,RowTable.r265.form),(mw35,RowTable.r142.form),(mw50,RowTable.r108.form),(mw20,RowTable.r77.form),(mw36,RowTable.r464.form),(mw5,RowTable.r25.form),(mw6,RowTable.r218.form),(mw51,RowTable.r167.form),(mw52,RowTable.r451.form),(mw53,RowTable.r194.form),(mw39,RowTable.r21.form),(mw10,RowTable.r272.form),(mw40,RowTable.r350.form),(mw41,RowTable.r262.form),(mw42,RowTable.r331.form),(mw54,RowTable.r313.form),(mw55,RowTable.r48.form),(mw47,RowTable.r215.form),(mw56,RowTable.r34.form),(mw8,RowTable.r210.form),(mw57,RowTable.r395.form),(mw58,RowTable.r10.form),(mw59,RowTable.r449.form),(mw60,RowTable.r476.form),(mw61,RowTable.r204.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw50),(97,mw20),(98,mw36),(99,mw5),(100,mw6),(101,mw39),(102,mw51),(103,mw53),(104,mw9),(105,mw10),(106,mw40),(107,mw41),(108,mw62),(109,mw63),(110,mw64),(111,mw58),(112,mw65),(113,mw10),(114,mw66),(115,mw67),(116,mw61),(117,mw20),(118,mw36),(119,mw5),(120,mw6),(121,mw51),(122,mw53),(123,mw9),(124,mw11),(125,mw10),(126,mw40),(127,mw41)]
def wb3q : List (ℤ × Form) := [(mw50,RowTable.r45.form),(mw20,RowTable.r342.form),(mw36,RowTable.r117.form),(mw5,RowTable.r478.form),(mw6,RowTable.r480.form),(mw39,RowTable.r334.form),(mw51,RowTable.r225.form),(mw53,RowTable.r348.form),(mw9,RowTable.r66.form),(mw10,RowTable.r130.form),(mw40,RowTable.r299.form),(mw41,RowTable.r71.form),(mw62,RowTable.r137.form),(mw63,RowTable.r184.form),(mw64,RowTable.r341.form),(mw58,RowTable.r340.form),(mw65,RowTable.r306.form),(mw10,RowTable.r81.form),(mw66,RowTable.r177.form),(mw67,RowTable.r168.form),(mw61,RowTable.r68.form),(mw20,RowTable.r447.form),(mw36,RowTable.r61.form),(mw5,RowTable.r405.form),(mw6,RowTable.r320.form),(mw51,RowTable.r391.form),(mw53,RowTable.r295.form),(mw9,RowTable.r198.form),(mw11,RowTable.r257.form),(mw10,RowTable.r236.form),(mw40,RowTable.r133.form),(mw41,RowTable.r428.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(128,mw62),(129,mw68),(130,mw69),(131,mw70),(132,mw71),(133,mw72),(134,mw73),(135,mw74),(136,mw5),(137,mw6),(138,mw51),(139,mw53),(140,mw9),(141,mw10),(142,mw40),(143,mw41),(144,mw62),(145,mw75),(146,mw43),(147,mw71),(148,mw76),(149,mw73),(150,mw5),(151,mw6),(152,mw51),(153,mw53),(154,mw9),(155,mw10),(156,mw40),(157,mw44),(158,mw41),(159,mw62)]
def wb4q : List (ℤ × Form) := [(mw62,RowTable.r78.form),(mw68,RowTable.r291.form),(mw69,RowTable.r269.form),(mw70,RowTable.r106.form),(mw71,RowTable.r165.form),(mw72,RowTable.r11.form),(mw73,RowTable.r381.form),(mw74,RowTable.r97.form),(mw5,RowTable.r1.form),(mw6,RowTable.r254.form),(mw51,RowTable.r386.form),(mw53,RowTable.r163.form),(mw9,RowTable.r52.form),(mw10,RowTable.r314.form),(mw40,RowTable.r101.form),(mw41,RowTable.r2.form),(mw62,RowTable.r172.form),(mw75,RowTable.r235.form),(mw43,RowTable.r343.form),(mw71,RowTable.r20.form),(mw76,RowTable.r5.form),(mw73,RowTable.r364.form),(mw5,RowTable.r457.form),(mw6,RowTable.r1088.form),(mw51,RowTable.r1089.form),(mw53,RowTable.r1090.form),(mw9,RowTable.r1091.form),(mw10,RowTable.r1092.form),(mw40,RowTable.r1093.form),(mw44,RowTable.r30.form),(mw41,RowTable.r1094.form),(mw62,RowTable.r1095.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(160,mw14),(161,mw15),(162,mw77),(163,mw78),(164,mw79),(165,mw19),(166,mw6),(167,mw80),(168,mw81),(169,mw53),(170,mw9),(171,mw10),(172,mw40),(173,mw41),(174,mw62),(175,mw82),(176,mw83),(177,mw79),(178,mw23),(179,mw84),(180,mw24),(181,mw25),(182,mw85),(183,mw86),(184,mw87),(185,mw9),(186,mw10),(187,mw40),(188,mw41),(189,mw62),(190,mw88),(191,mw89)]
def wb5q : List (ℤ × Form) := [(mw14,RowTable.r1096.form),(mw15,RowTable.r1097.form),(mw77,RowTable.r1098.form),(mw78,RowTable.r1099.form),(mw79,RowTable.r1206.form),(mw19,RowTable.r1285.form),(mw6,RowTable.r1252.form),(mw80,RowTable.r1130.form),(mw81,RowTable.r105.form),(mw53,RowTable.r1165.form),(mw9,RowTable.r1832.form),(mw10,RowTable.r1207.form),(mw40,RowTable.r1286.form),(mw41,RowTable.r1253.form),(mw62,RowTable.r1131.form),(mw82,RowTable.r1166.form),(mw83,RowTable.r1833.form),(mw79,RowTable.r1208.form),(mw23,RowTable.r1287.form),(mw84,RowTable.r6.form),(mw24,RowTable.r1254.form),(mw25,RowTable.r1132.form),(mw85,RowTable.r1167.form),(mw86,RowTable.r1834.form),(mw87,RowTable.r1209.form),(mw9,RowTable.r1288.form),(mw10,RowTable.r1255.form),(mw40,RowTable.r1133.form),(mw41,RowTable.r1168.form),(mw62,RowTable.r1835.form),(mw88,RowTable.r408.form),(mw89,RowTable.r1202.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(192,mw90),(193,mw27),(194,mw28),(195,mw29),(196,mw30),(197,mw31),(199,mw33),(200,mw34),(201,mw48),(202,mw91),(203,mw35),(204,mw13),(205,mw20),(206,mw36),(207,mw5),(208,mw37),(209,mw38),(210,mw39),(211,mw10),(212,mw33),(213,mw40),(214,mw41),(215,mw42),(216,mw43),(217,mw44),(218,mw45),(219,mw46),(220,mw47),(221,mw48),(222,mw33),(223,mw28)]
def wb6q : List (ℤ × Form) := [(mw90,RowTable.r1281.form),(mw27,RowTable.r1248.form),(mw28,RowTable.r1126.form),(mw29,RowTable.r1161.form),(mw30,RowTable.r1836.form),(mw31,RowTable.r1203.form),(mw33,RowTable.r1249.form),(mw34,RowTable.r1127.form),(mw48,RowTable.r24.form),(mw91,RowTable.r1162.form),(mw35,RowTable.r1837.form),(mw13,RowTable.r1204.form),(mw20,RowTable.r1283.form),(mw36,RowTable.r1250.form),(mw5,RowTable.r1128.form),(mw37,RowTable.r1163.form),(mw38,RowTable.r1838.form),(mw39,RowTable.r1205.form),(mw10,RowTable.r1284.form),(mw33,RowTable.r176.form),(mw40,RowTable.r1251.form),(mw41,RowTable.r1129.form),(mw42,RowTable.r1164.form),(mw43,RowTable.r1839.form),(mw44,RowTable.r1210.form),(mw45,RowTable.r1289.form),(mw46,RowTable.r1256.form),(mw47,RowTable.r1134.form),(mw48,RowTable.r1169.form),(mw33,RowTable.r1840.form),(mw28,RowTable.r461.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(224,mw92),(225,mw34),(226,mw35),(227,mw50),(228,mw20),(229,mw36),(230,mw5),(231,mw6),(232,mw51),(233,mw93),(234,mw53),(235,mw2),(236,mw39),(237,mw10),(238,mw40),(239,mw41),(240,mw42),(241,mw54),(242,mw55),(243,mw47),(244,mw56),(245,mw57),(246,mw50),(247,mw58),(248,mw49),(249,mw35),(250,mw50),(251,mw20),(252,mw36),(253,mw5),(254,mw6),(255,mw51)]
def wb7q : List (ℤ × Form) := [(mw92,RowTable.r287.form),(mw34,RowTable.r1211.form),(mw35,RowTable.r1290.form),(mw50,RowTable.r1257.form),(mw20,RowTable.r1135.form),(mw36,RowTable.r1170.form),(mw5,RowTable.r1841.form),(mw6,RowTable.r1212.form),(mw51,RowTable.r1291.form),(mw93,RowTable.r1258.form),(mw53,RowTable.r1136.form),(mw2,RowTable.r380.form),(mw39,RowTable.r1171.form),(mw10,RowTable.r1842.form),(mw40,RowTable.r1213.form),(mw41,RowTable.r1292.form),(mw42,RowTable.r1259.form),(mw54,RowTable.r1137.form),(mw55,RowTable.r1172.form),(mw47,RowTable.r1843.form),(mw56,RowTable.r1191.form),(mw57,RowTable.r1237.form),(mw50,RowTable.r179.form),(mw58,RowTable.r1115.form),(mw49,RowTable.r1109.form),(mw35,RowTable.r1218.form),(mw50,RowTable.r1297.form),(mw20,RowTable.r1264.form),(mw36,RowTable.r1142.form),(mw5,RowTable.r1177.form),(mw6,RowTable.r1844.form),(mw51,RowTable.r1219.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(256,mw53),(257,mw20),(258,mw9),(259,mw10),(260,mw40),(261,mw41),(262,mw62),(263,mw63),(264,mw64),(265,mw58),(266,mw59),(267,mw60),(268,mw26),(269,mw61),(270,mw20),(271,mw36),(272,mw5),(273,mw6),(274,mw51),(275,mw53),(276,mw9),(277,mw10),(278,mw40),(279,mw4),(280,mw41),(281,mw62),(282,mw66),(283,mw67),(284,mw61),(285,mw70),(286,mw71),(287,mw72)]
def wb8q : List (ℤ × Form) := [(mw53,RowTable.r1298.form),(mw20,RowTable.r383.form),(mw9,RowTable.r1265.form),(mw10,RowTable.r1143.form),(mw40,RowTable.r1178.form),(mw41,RowTable.r1845.form),(mw62,RowTable.r1220.form),(mw63,RowTable.r1299.form),(mw64,RowTable.r1266.form),(mw58,RowTable.r1144.form),(mw59,RowTable.r1179.form),(mw60,RowTable.r1846.form),(mw26,RowTable.r378.form),(mw61,RowTable.r1221.form),(mw20,RowTable.r1300.form),(mw36,RowTable.r1267.form),(mw5,RowTable.r1145.form),(mw6,RowTable.r1180.form),(mw51,RowTable.r1847.form),(mw53,RowTable.r1214.form),(mw9,RowTable.r1293.form),(mw10,RowTable.r1260.form),(mw40,RowTable.r1138.form),(mw4,RowTable.r297.form),(mw41,RowTable.r1173.form),(mw62,RowTable.r1848.form),(mw66,RowTable.r1215.form),(mw67,RowTable.r1294.form),(mw61,RowTable.r1261.form),(mw70,RowTable.r1139.form),(mw71,RowTable.r1174.form),(mw72,RowTable.r1849.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(288,mw73),(289,mw5),(290,mw5),(291,mw6),(292,mw51),(293,mw53),(294,mw9),(295,mw10),(296,mw40),(297,mw41),(298,mw62),(299,mw68),(300,mw69),(301,mw6),(302,mw75),(303,mw71),(304,mw76),(305,mw73),(306,mw5),(307,mw6),(308,mw51),(309,mw53),(310,mw9),(311,mw10),(312,mw52),(313,mw40),(314,mw41),(315,mw62),(316,mw14),(317,mw15),(318,mw77),(319,mw78)]
def wb9q : List (ℤ × Form) := [(mw73,RowTable.r1216.form),(mw5,RowTable.r1295.form),(mw5,RowTable.r22.form),(mw6,RowTable.r1262.form),(mw51,RowTable.r1140.form),(mw53,RowTable.r1175.form),(mw9,RowTable.r1850.form),(mw10,RowTable.r1217.form),(mw40,RowTable.r1296.form),(mw41,RowTable.r1263.form),(mw62,RowTable.r1141.form),(mw68,RowTable.r1176.form),(mw69,RowTable.r1851.form),(mw6,RowTable.r122.form),(mw75,RowTable.r1222.form),(mw71,RowTable.r1301.form),(mw76,RowTable.r1268.form),(mw73,RowTable.r1146.form),(mw5,RowTable.r1181.form),(mw6,RowTable.r1852.form),(mw51,RowTable.r1223.form),(mw53,RowTable.r1302.form),(mw9,RowTable.r1269.form),(mw10,RowTable.r1147.form),(mw52,RowTable.r368.form),(mw40,RowTable.r1182.form),(mw41,RowTable.r1853.form),(mw62,RowTable.r1224.form),(mw14,RowTable.r1303.form),(mw15,RowTable.r1270.form),(mw77,RowTable.r1148.form),(mw78,RowTable.r1183.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(320,mw79),(321,mw19),(322,mw6),(323,mw8),(324,mw51),(325,mw53),(326,mw9),(327,mw10),(328,mw40),(329,mw41),(330,mw62),(331,mw82),(332,mw83),(333,mw79),(334,mw29),(335,mw39),(336,mw23),(337,mw24),(338,mw25),(339,mw80),(340,mw53),(341,mw9),(342,mw10),(343,mw40),(344,mw41),(345,mw62),(346,mw10),(347,mw94),(348,mw95),(349,mw96),(350,mw97),(351,mw98)]
def wb10q : List (ℤ × Form) := [(mw79,RowTable.r1854.form),(mw19,RowTable.r1225.form),(mw6,RowTable.r1304.form),(mw8,RowTable.r1065.form),(mw51,RowTable.r1271.form),(mw53,RowTable.r1149.form),(mw9,RowTable.r1184.form),(mw10,RowTable.r1855.form),(mw40,RowTable.r1192.form),(mw41,RowTable.r1238.form),(mw62,RowTable.r1116.form),(mw82,RowTable.r1110.form),(mw83,RowTable.r1107.form),(mw79,RowTable.r1196.form),(mw29,RowTable.r412.form),(mw39,RowTable.r440.form),(mw23,RowTable.r1275.form),(mw24,RowTable.r1242.form),(mw25,RowTable.r1120.form),(mw80,RowTable.r1155.form),(mw53,RowTable.r1856.form),(mw9,RowTable.r1197.form),(mw10,RowTable.r1276.form),(mw40,RowTable.r1243.form),(mw41,RowTable.r1121.form),(mw62,RowTable.r1156.form),(mw10,RowTable.r388.form),(mw94,RowTable.r1857.form),(mw95,RowTable.r1198.form),(mw96,RowTable.r1277.form),(mw97,RowTable.r1244.form),(mw98,RowTable.r1122.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(352,mw99),(353,mw100),(354,mw101),(355,mw102),(356,mw103),(357,mw11),(358,mw104),(359,mw105),(360,mw106),(361,mw107),(362,mw108),(363,mw109),(364,mw110),(365,mw111),(366,mw112),(367,mw113),(368,mw74),(369,mw96),(370,mw114),(371,mw98),(372,mw115),(373,mw101),(374,mw116),(375,mw103),(376,mw117),(377,mw105),(378,mw106),(379,mw118),(380,mw119),(381,mw120),(383,mw112)]
def wb11q : List (ℤ × Form) := [(mw99,RowTable.r1157.form),(mw100,RowTable.r1858.form),(mw101,RowTable.r1193.form),(mw102,RowTable.r1272.form),(mw103,RowTable.r1239.form),(mw11,RowTable.r483.form),(mw104,RowTable.r1117.form),(mw105,RowTable.r1152.form),(mw106,RowTable.r1859.form),(mw107,RowTable.r1194.form),(mw108,RowTable.r1273.form),(mw109,RowTable.r1240.form),(mw110,RowTable.r1118.form),(mw111,RowTable.r1153.form),(mw112,RowTable.r1860.form),(mw113,RowTable.r1195.form),(mw74,RowTable.r475.form),(mw96,RowTable.r1274.form),(mw114,RowTable.r1241.form),(mw98,RowTable.r1119.form),(mw115,RowTable.r1154.form),(mw101,RowTable.r1861.form),(mw116,RowTable.r1199.form),(mw103,RowTable.r1278.form),(mw117,RowTable.r1245.form),(mw105,RowTable.r1123.form),(mw106,RowTable.r1158.form),(mw118,RowTable.r263.form),(mw119,RowTable.r1862.form),(mw120,RowTable.r1200.form),(mw112,RowTable.r1246.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(384,mw113),(385,mw96),(386,mw114),(387,mw98),(388,mw115),(389,mw100),(390,mw121),(391,mw101),(392,mw116),(393,mw103),(394,mw117),(395,mw105),(396,mw106),(397,mw119),(398,mw120),(399,mw88),(400,mw56),(401,mw57),(402,mw58),(403,mw122),(404,mw92),(405,mw2),(406,mw50),(407,mw20),(408,mw26),(409,mw4),(410,mw5),(411,mw6),(412,mw7),(413,mw8),(414,mw123),(415,mw9)]
def wb12q : List (ℤ × Form) := [(mw113,RowTable.r1124.form),(mw96,RowTable.r1159.form),(mw114,RowTable.r1863.form),(mw98,RowTable.r1201.form),(mw115,RowTable.r1280.form),(mw100,RowTable.r1247.form),(mw121,RowTable.r1066.form),(mw101,RowTable.r1125.form),(mw116,RowTable.r1160.form),(mw103,RowTable.r1864.form),(mw117,RowTable.r1190.form),(mw105,RowTable.r1236.form),(mw106,RowTable.r1114.form),(mw119,RowTable.r1108.form),(mw120,RowTable.r1106.form),(mw88,RowTable.r410.form),(mw56,RowTable.r317.form),(mw57,RowTable.r104.form),(mw58,RowTable.r207.form),(mw122,RowTable.r1063.form),(mw92,RowTable.r418.form),(mw2,RowTable.r1067.form),(mw50,RowTable.r437.form),(mw20,RowTable.r309.form),(mw26,RowTable.r301.form),(mw4,RowTable.r465.form),(mw5,RowTable.r361.form),(mw6,RowTable.r1068.form),(mw7,RowTable.r233.form),(mw8,RowTable.r390.form),(mw123,RowTable.r18.form),(mw9,RowTable.r62.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(416,mw10),(417,mw11),(418,mw12),(419,mw63),(420,mw64),(421,mw58),(422,mw124),(423,mw125),(424,mw126),(426,mw20),(427,mw26),(428,mw4),(429,mw5),(430,mw6),(431,mw7),(432,mw8),(433,mw9),(434,mw10),(435,mw11),(436,mw33),(437,mw12),(438,mw127),(439,mw128),(440,mw126),(441,mw70),(442,mw71),(443,mw26),(444,mw4),(445,mw5),(446,mw6),(447,mw129)]
def wb13q : List (ℤ × Form) := [(mw10,RowTable.r80.form),(mw11,RowTable.r374.form),(mw12,RowTable.r1069.form),(mw63,RowTable.r111.form),(mw64,RowTable.r38.form),(mw58,RowTable.r256.form),(mw124,RowTable.r212.form),(mw125,RowTable.r209.form),(mw126,RowTable.r1071.form),(mw20,RowTable.r288.form),(mw26,RowTable.r245.form),(mw4,RowTable.r223.form),(mw5,RowTable.r363.form),(mw6,RowTable.r402.form),(mw7,RowTable.r1072.form),(mw8,RowTable.r367.form),(mw9,RowTable.r75.form),(mw10,RowTable.r131.form),(mw11,RowTable.r248.form),(mw33,RowTable.r29.form),(mw12,RowTable.r362.form),(mw127,RowTable.r1073.form),(mw128,RowTable.r153.form),(mw126,RowTable.r305.form),(mw70,RowTable.r178.form),(mw71,RowTable.r190.form),(mw26,RowTable.r462.form),(mw4,RowTable.r1074.form),(mw5,RowTable.r182.form),(mw6,RowTable.r292.form),(mw129,RowTable.r473.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(448,mw7),(449,mw8),(450,mw9),(451,mw10),(452,mw11),(453,mw12),(454,mw130),(455,mw131),(456,mw75),(457,mw71),(458,mw132),(459,mw132),(464,mw132),(466,mw133),(468,mw134),(469,mw135),(470,mw136),(471,mw137),(472,mw138),(473,mw139),(474,mw140),(475,mw141),(476,mw142),(477,mw143),(478,mw144),(479,mw145)]
def wb14q : List (ℤ × Form) := [(mw7,RowTable.r159.form),(mw8,RowTable.r389.form),(mw9,RowTable.r64.form),(mw10,RowTable.r1075.form),(mw11,RowTable.r258.form),(mw12,RowTable.r285.form),(mw130,RowTable.r315.form),(mw131,RowTable.r445.form),(mw75,RowTable.r450.form),(mw71,RowTable.r1076.form),(mw132,RowTable.r1865.form),(mw132,RowTable.r1866.form),(mw132,RowTable.r16.form),(mw133,RowTable.r202.form),(mw134,RowTable.r458.form),(mw135,RowTable.r434.form),(mw136,RowTable.r1231.form),(mw137,RowTable.r1043.form),(mw138,RowTable.r436.form),(mw139,RowTable.r319.form),(mw140,RowTable.r119.form),(mw141,RowTable.r208.form),(mw142,RowTable.r281.form),(mw143,RowTable.r351.form),(mw144,RowTable.r109.form),(mw145,RowTable.r278.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(480,mw146),(481,mw147),(482,mw148),(483,mw149),(484,mw150),(485,mw151),(486,mw152),(487,mw153),(488,mw154),(489,mw155),(490,mw156),(491,mw157),(492,mw158),(493,mw159),(494,mw160),(495,mw161),(496,mw162),(497,mw163),(498,mw164),(499,mw165),(500,mw166),(501,mw167),(502,mw168),(503,mw169),(504,mw170),(505,mw171),(506,mw172),(507,mw173),(508,mw174),(509,mw175),(510,mw149),(511,mw150)]
def wb15q : List (ℤ × Form) := [(mw146,RowTable.r26.form),(mw147,RowTable.r1227.form),(mw148,RowTable.r57.form),(mw149,RowTable.r415.form),(mw150,RowTable.r205.form),(mw151,RowTable.r87.form),(mw152,RowTable.r252.form),(mw153,RowTable.r413.form),(mw154,RowTable.r49.form),(mw155,RowTable.r373.form),(mw156,RowTable.r94.form),(mw157,RowTable.r356.form),(mw158,RowTable.r477.form),(mw159,RowTable.r241.form),(mw160,RowTable.r316.form),(mw161,RowTable.r392.form),(mw162,RowTable.r85.form),(mw163,RowTable.r183.form),(mw164,RowTable.r335.form),(mw165,RowTable.r195.form),(mw166,RowTable.r323.form),(mw167,RowTable.r99.form),(mw168,RowTable.r333.form),(mw169,RowTable.r216.form),(mw170,RowTable.r102.form),(mw171,RowTable.r375.form),(mw172,RowTable.r76.form),(mw173,RowTable.r1228.form),(mw174,RowTable.r199.form),(mw175,RowTable.r274.form),(mw149,RowTable.r143.form),(mw150,RowTable.r271.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(512,mw176),(513,mw153),(514,mw154),(515,mw156),(516,mw177),(517,mw158),(518,mw178),(519,mw159),(520,mw160),(521,mw179),(522,mw137),(523,mw180),(524,mw138),(525,mw181),(526,mw140),(527,mw141),(528,mw182),(529,mw183),(530,mw184),(531,mw185),(532,mw186),(533,mw187),(534,mw188),(535,mw175),(536,mw189),(537,mw190),(538,mw191),(539,mw192),(540,mw193),(541,mw153),(542,mw194),(543,mw156)]
def wb16q : List (ℤ × Form) := [(mw176,RowTable.r83.form),(mw153,RowTable.r330.form),(mw154,RowTable.r90.form),(mw156,RowTable.r201.form),(mw177,RowTable.r213.form),(mw158,RowTable.r40.form),(mw178,RowTable.r251.form),(mw159,RowTable.r336.form),(mw160,RowTable.r206.form),(mw179,RowTable.r229.form),(mw137,RowTable.r358.form),(mw180,RowTable.r419.form),(mw138,RowTable.r173.form),(mw181,RowTable.r35.form),(mw140,RowTable.r406.form),(mw141,RowTable.r1230.form),(mw182,RowTable.r280.form),(mw183,RowTable.r112.form),(mw184,RowTable.r44.form),(mw185,RowTable.r56.form),(mw186,RowTable.r385.form),(mw187,RowTable.r468.form),(mw188,RowTable.r1226.form),(mw175,RowTable.r96.form),(mw189,RowTable.r270.form),(mw190,RowTable.r232.form),(mw191,RowTable.r39.form),(mw192,RowTable.r174.form),(mw193,RowTable.r46.form),(mw153,RowTable.r1229.form),(mw194,RowTable.r157.form),(mw156,RowTable.r359.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(544,mw177),(545,mw158),(546,mw159),(547,mw160),(548,mw179),(549,mw137),(550,mw138),(551,mw195),(552,mw139),(553,mw140),(554,mw141),(555,mw196),(556,mw197),(557,mw198),(558,mw199),(559,mw200),(560,mw191),(561,mw201),(562,mw202),(563,mw203),(564,mw204),(565,mw205),(566,mw206),(567,mw207),(568,mw177),(569,mw158),(570,mw159),(571,mw160),(572,mw179),(574,mw208)]
def wb17q : List (ℤ × Form) := [(mw177,RowTable.r33.form),(mw158,RowTable.r126.form),(mw159,RowTable.r91.form),(mw160,RowTable.r1150.form),(mw179,RowTable.r211.form),(mw137,RowTable.r474.form),(mw138,RowTable.r239.form),(mw195,RowTable.r55.form),(mw139,RowTable.r325.form),(mw140,RowTable.r27.form),(mw141,RowTable.r1185.form),(mw196,RowTable.r337.form),(mw197,RowTable.r417.form),(mw198,RowTable.r197.form),(mw199,RowTable.r253.form),(mw200,RowTable.r414.form),(mw191,RowTable.r1111.form),(mw201,RowTable.r433.form),(mw202,RowTable.r155.form),(mw203,RowTable.r50.form),(mw204,RowTable.r455.form),(mw205,RowTable.r58.form),(mw206,RowTable.r144.form),(mw207,RowTable.r1086.form),(mw177,RowTable.r456.form),(mw158,RowTable.r432.form),(mw159,RowTable.r192.form),(mw160,RowTable.r459.form),(mw179,RowTable.r86.form),(mw208,RowTable.r4.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(577,mw209),(578,mw209),(579,mw209),(580,mw210),(581,mw210),(582,mw210),(583,mw211),(584,mw212),(585,mw213),(586,mw210),(587,mw214),(588,mw210),(589,mw210),(590,mw210),(591,mw210),(592,mw210),(593,mw215),(594,mw216),(595,mw212),(596,mw217),(597,mw210),(598,mw210),(599,mw218),(600,mw210),(601,mw210),(602,mw210),(603,mw210),(604,mw210),(605,mw219),(606,mw220),(607,mw212)]
def wb18q : List (ℤ × Form) := [(mw209,RowTable.r1872.form),(mw209,RowTable.r1873.form),(mw209,RowTable.r1874.form),(mw210,RowTable.r1875.form),(mw210,RowTable.r1876.form),(mw210,RowTable.r1877.form),(mw211,RowTable.r1878.form),(mw212,RowTable.r1879.form),(mw213,RowTable.r1880.form),(mw210,RowTable.r1881.form),(mw214,RowTable.r1882.form),(mw210,RowTable.r1883.form),(mw210,RowTable.r1314.form),(mw210,RowTable.r1321.form),(mw210,RowTable.r1327.form),(mw210,RowTable.r1334.form),(mw215,RowTable.r1233.form),(mw216,RowTable.r1112.form),(mw212,RowTable.r1330.form),(mw217,RowTable.r1355.form),(mw210,RowTable.r1340.form),(mw210,RowTable.r1347.form),(mw218,RowTable.r1884.form),(mw210,RowTable.r1885.form),(mw210,RowTable.r1886.form),(mw210,RowTable.r1887.form),(mw210,RowTable.r1888.form),(mw210,RowTable.r1889.form),(mw219,RowTable.r1890.form),(mw220,RowTable.r1891.form),(mw212,RowTable.r1892.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(608,mw219),(609,mw210),(610,mw210),(611,mw221),(612,mw210),(613,mw210),(614,mw210),(615,mw210),(616,mw222),(617,mw222),(618,mw222),(619,mw210),(620,mw210),(621,mw210),(622,mw223),(623,mw223),(624,mw223),(625,mw210),(626,mw224),(627,mw210),(628,mw224),(629,mw210),(630,mw224),(631,mw210),(632,mw224),(633,mw210),(634,mw224),(635,mw225),(636,mw210),(637,mw210),(638,mw224),(639,mw209)]
def wb19q : List (ℤ × Form) := [(mw219,RowTable.r1893.form),(mw210,RowTable.r1894.form),(mw210,RowTable.r1895.form),(mw221,RowTable.r1896.form),(mw210,RowTable.r1897.form),(mw210,RowTable.r286.form),(mw210,RowTable.r430.form),(mw210,RowTable.r79.form),(mw222,RowTable.r435.form),(mw222,RowTable.r411.form),(mw222,RowTable.r145.form),(mw210,RowTable.r42.form),(mw210,RowTable.r421.form),(mw210,RowTable.r403.form),(mw223,RowTable.r289.form),(mw223,RowTable.r166.form),(mw223,RowTable.r234.form),(mw210,RowTable.r446.form),(mw224,RowTable.r180.form),(mw210,RowTable.r1044.form),(mw224,RowTable.r128.form),(mw210,RowTable.r1046.form),(mw224,RowTable.r1045.form),(mw210,RowTable.r1048.form),(mw224,RowTable.r1047.form),(mw210,RowTable.r1050.form),(mw224,RowTable.r1049.form),(mw225,RowTable.r1054.form),(mw210,RowTable.r1055.form),(mw210,RowTable.r1052.form),(mw224,RowTable.r1051.form),(mw209,RowTable.r54.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(640,mw226),(655,mw227),(656,mw228),(657,mw229),(659,mw230),(660,mw231),(661,mw232)]
def wb20q : List (ℤ × Form) := [(mw226,RowTable.r1898.form),(mw227,RowTable.r1305.form),(mw228,RowTable.r1341.form),(mw229,RowTable.r1309.form),(mw230,RowTable.r1348.form),(mw231,RowTable.r1908.form),(mw232,RowTable.r1909.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(707,mw233)]
def wb21q : List (ℤ × Form) := [(mw233,RowTable.r1927.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(768,mw234),(769,mw235),(771,mw236),(772,mw237),(773,mw238),(774,mw239),(775,mw240),(776,mw241),(777,mw242),(778,mw243),(779,mw244),(780,mw245),(781,mw246),(782,mw247),(783,mw248),(784,mw249),(785,mw250),(786,mw251),(787,mw252),(788,mw253),(789,mw254),(790,mw255),(791,mw240),(792,mw256),(793,mw257),(794,mw258),(795,mw259),(796,mw260),(797,mw261),(798,mw262),(799,mw263)]
def wb22q : List (ℤ × Form) := [(mw234,RowTable.r67.form),(mw235,RowTable.r326.form),(mw236,RowTable.r372.form),(mw237,RowTable.r132.form),(mw238,RowTable.r282.form),(mw239,RowTable.r89.form),(mw240,RowTable.r1058.form),(mw241,RowTable.r95.form),(mw242,RowTable.r283.form),(mw243,RowTable.r150.form),(mw244,RowTable.r72.form),(mw245,RowTable.r149.form),(mw246,RowTable.r242.form),(mw247,RowTable.r1059.form),(mw248,RowTable.r121.form),(mw249,RowTable.r32.form),(mw250,RowTable.r63.form),(mw251,RowTable.r12.form),(mw252,RowTable.r154.form),(mw253,RowTable.r1060.form),(mw254,RowTable.r28.form),(mw255,RowTable.r347.form),(mw240,RowTable.r1056.form),(mw256,RowTable.r123.form),(mw257,RowTable.r152.form),(mw258,RowTable.r124.form),(mw259,RowTable.r1061.form),(mw260,RowTable.r60.form),(mw261,RowTable.r327.form),(mw262,RowTable.r442.form),(mw263,RowTable.r273.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(800,mw264),(801,mw265),(802,mw266),(803,mw267),(804,mw268),(807,mw269),(810,mw270),(811,mw271),(812,mw271),(813,mw271),(817,mw272),(818,mw273),(819,mw273),(820,mw274),(821,mw274),(822,mw274),(823,mw274),(828,mw275),(829,mw276),(830,mw277),(831,mw278)]
def wb23q : List (ℤ × Form) := [(mw264,RowTable.r277.form),(mw265,RowTable.r185.form),(mw266,RowTable.r227.form),(mw267,RowTable.r1057.form),(mw268,RowTable.r1950.form),(mw269,RowTable.r1953.form),(mw270,RowTable.r1956.form),(mw271,RowTable.r1957.form),(mw271,RowTable.r1958.form),(mw271,RowTable.r1959.form),(mw272,RowTable.r1963.form),(mw273,RowTable.r1964.form),(mw273,RowTable.r1965.form),(mw274,RowTable.r1313.form),(mw274,RowTable.r1320.form),(mw274,RowTable.r1326.form),(mw274,RowTable.r1333.form),(mw275,RowTable.r1339.form),(mw276,RowTable.r1346.form),(mw277,RowTable.r1966.form),(mw278,RowTable.r1967.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(832,mw279),(833,mw279),(834,mw279),(835,mw279),(840,mw280),(841,mw281),(842,mw282),(843,mw280),(844,mw283),(845,mw283),(846,mw283),(847,mw284),(848,mw284),(849,mw284),(850,mw285),(851,mw285),(852,mw285),(853,mw286),(854,mw286),(855,mw286),(856,mw287),(857,mw287),(858,mw287),(859,mw287),(860,mw287),(861,mw287),(862,mw287),(863,mw287)]
def wb24q : List (ℤ × Form) := [(mw279,RowTable.r1968.form),(mw279,RowTable.r1969.form),(mw279,RowTable.r1970.form),(mw279,RowTable.r1971.form),(mw280,RowTable.r1976.form),(mw281,RowTable.r1977.form),(mw282,RowTable.r1978.form),(mw280,RowTable.r1979.form),(mw283,RowTable.r53.form),(mw283,RowTable.r312.form),(mw283,RowTable.r463.form),(mw284,RowTable.r293.form),(mw284,RowTable.r139.form),(mw284,RowTable.r138.form),(mw285,RowTable.r127.form),(mw285,RowTable.r429.form),(mw285,RowTable.r439.form),(mw286,RowTable.r399.form),(mw286,RowTable.r115.form),(mw286,RowTable.r191.form),(mw287,RowTable.r187.form),(mw287,RowTable.r226.form),(mw287,RowTable.r250.form),(mw287,RowTable.r360.form),(mw287,RowTable.r228.form),(mw287,RowTable.r396.form),(mw287,RowTable.r136.form),(mw287,RowTable.r338.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(864,mw287),(865,mw287),(866,mw288),(867,mw288),(868,mw287),(869,mw287)]
def wb25q : List (ℤ × Form) := [(mw287,RowTable.r339.form),(mw287,RowTable.r14.form),(mw288,RowTable.r118.form),(mw288,RowTable.r264.form),(mw287,RowTable.r479.form),(mw287,RowTable.r161.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(984,mw289),(985,mw290),(991,mw291)]
def wb26q : List (ℤ × Form) := [(mw289,RowTable.r2056.form),(mw290,RowTable.r2057.form),(mw291,RowTable.r2063.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(992,mw292),(998,mw293),(999,mw290),(1005,mw294),(1006,mw295),(1012,mw289),(1013,mw290),(1019,mw291),(1020,mw292)]
def wb27q : List (ℤ × Form) := [(mw292,RowTable.r2064.form),(mw293,RowTable.r2070.form),(mw290,RowTable.r2071.form),(mw294,RowTable.r2077.form),(mw295,RowTable.r2078.form),(mw289,RowTable.r2084.form),(mw290,RowTable.r2085.form),(mw291,RowTable.r2091.form),(mw292,RowTable.r2092.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(1026,mw293),(1027,mw290),(1033,mw294),(1034,mw295),(1040,mw289),(1041,mw290),(1047,mw291),(1048,mw292),(1054,mw293),(1055,mw290)]
def wb28q : List (ℤ × Form) := [(mw293,RowTable.r2098.form),(mw290,RowTable.r2099.form),(mw294,RowTable.r2105.form),(mw295,RowTable.r2106.form),(mw289,RowTable.r2112.form),(mw290,RowTable.r2113.form),(mw291,RowTable.r2119.form),(mw292,RowTable.r2120.form),(mw293,RowTable.r2126.form),(mw290,RowTable.r2127.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(1061,mw294),(1062,mw295),(1066,mw296),(1068,mw297),(1070,mw297),(1073,mw296),(1074,mw298),(1075,mw297),(1077,mw297),(1080,mw296),(1082,mw297),(1084,mw297)]
def wb29q : List (ℤ × Form) := [(mw294,RowTable.r2133.form),(mw295,RowTable.r2134.form),(mw296,RowTable.r2138.form),(mw297,RowTable.r2140.form),(mw297,RowTable.r2142.form),(mw296,RowTable.r2144.form),(mw298,RowTable.r2145.form),(mw297,RowTable.r2146.form),(mw297,RowTable.r2148.form),(mw296,RowTable.r2150.form),(mw297,RowTable.r2152.form),(mw297,RowTable.r2154.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(1088,mw296),(1089,mw298),(1090,mw297),(1092,mw297),(1096,mw296),(1098,mw297),(1100,mw297),(1104,mw296),(1105,mw298),(1106,mw297),(1108,mw297),(1112,mw296),(1114,mw297),(1116,mw297)]
def wb30q : List (ℤ × Form) := [(mw296,RowTable.r2157.form),(mw298,RowTable.r2158.form),(mw297,RowTable.r2159.form),(mw297,RowTable.r2161.form),(mw296,RowTable.r2164.form),(mw297,RowTable.r2166.form),(mw297,RowTable.r2168.form),(mw296,RowTable.r2171.form),(mw298,RowTable.r2172.form),(mw297,RowTable.r2173.form),(mw297,RowTable.r2175.form),(mw296,RowTable.r2178.form),(mw297,RowTable.r2180.form),(mw297,RowTable.r2182.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(1120,mw296),(1121,mw298),(1122,mw297),(1124,mw297),(1128,mw296),(1130,mw297),(1132,mw297),(1136,mw296),(1137,mw298),(1138,mw297),(1140,mw297),(1144,mw296),(1146,mw297),(1148,mw297),(1151,mw296)]
def wb31q : List (ℤ × Form) := [(mw296,RowTable.r2185.form),(mw298,RowTable.r2186.form),(mw297,RowTable.r2187.form),(mw297,RowTable.r2189.form),(mw296,RowTable.r2192.form),(mw297,RowTable.r2194.form),(mw297,RowTable.r2196.form),(mw296,RowTable.r2199.form),(mw298,RowTable.r2200.form),(mw297,RowTable.r2201.form),(mw297,RowTable.r2203.form),(mw296,RowTable.r2206.form),(mw297,RowTable.r2208.form),(mw297,RowTable.r2210.form),(mw296,RowTable.r2213.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(1152,mw298),(1153,mw297),(1155,mw297),(1158,mw296),(1159,mw297),(1160,mw299),(1162,mw300),(1163,mw296),(1164,mw296),(1167,mw300),(1168,mw301),(1169,mw302),(1170,mw303),(1171,mw304),(1173,mw305),(1174,mw306),(1176,mw307),(1177,mw308),(1179,mw309),(1182,mw310),(1183,mw311)]
def wb32q : List (ℤ × Form) := [(mw298,RowTable.r2214.form),(mw297,RowTable.r2215.form),(mw297,RowTable.r2217.form),(mw296,RowTable.r2220.form),(mw297,RowTable.r2221.form),(mw299,RowTable.r2222.form),(mw300,RowTable.r2224.form),(mw296,RowTable.r2225.form),(mw296,RowTable.r2226.form),(mw300,RowTable.r2229.form),(mw301,RowTable.r2230.form),(mw302,RowTable.r2231.form),(mw303,RowTable.r2232.form),(mw304,RowTable.r2233.form),(mw305,RowTable.r2235.form),(mw306,RowTable.r2236.form),(mw307,RowTable.r2238.form),(mw308,RowTable.r2239.form),(mw309,RowTable.r2241.form),(mw310,RowTable.r2244.form),(mw311,RowTable.r2245.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(1184,mw312),(1186,mw313),(1189,mw314),(1190,mw315),(1191,mw316),(1193,mw317),(1196,mw229),(1197,mw318),(1200,mw319),(1201,mw320),(1206,mw319),(1207,mw320),(1213,mw319),(1214,mw320)]
def wb33q : List (ℤ × Form) := [(mw312,RowTable.r2246.form),(mw313,RowTable.r2248.form),(mw314,RowTable.r2251.form),(mw315,RowTable.r2252.form),(mw316,RowTable.r2253.form),(mw317,RowTable.r2255.form),(mw229,RowTable.r2258.form),(mw318,RowTable.r2259.form),(mw319,RowTable.r2262.form),(mw320,RowTable.r2263.form),(mw319,RowTable.r2268.form),(mw320,RowTable.r2269.form),(mw319,RowTable.r2275.form),(mw320,RowTable.r2276.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(1220,mw319),(1221,mw320),(1226,mw321),(1227,mw322),(1229,mw323),(1231,mw324),(1234,mw325),(1235,mw326),(1237,mw327),(1240,mw328),(1241,mw329),(1243,mw330),(1246,mw232),(1247,mw331)]
def wb34q : List (ℤ × Form) := [(mw319,RowTable.r2282.form),(mw320,RowTable.r2283.form),(mw321,RowTable.r2288.form),(mw322,RowTable.r2289.form),(mw323,RowTable.r2291.form),(mw324,RowTable.r2293.form),(mw325,RowTable.r2296.form),(mw326,RowTable.r2297.form),(mw327,RowTable.r2299.form),(mw328,RowTable.r2302.form),(mw329,RowTable.r2303.form),(mw330,RowTable.r2305.form),(mw232,RowTable.r2308.form),(mw331,RowTable.r2309.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1248,mw332),(1249,mw333),(1251,mw334),(1253,mw335),(1254,mw336),(1256,mw337),(1257,mw338),(1259,mw339),(1260,mw340),(1262,mw341),(1263,mw341),(1264,mw342),(1266,mw343),(1267,mw344),(1269,mw345),(1270,mw346),(1271,mw334),(1273,mw335),(1274,mw336),(1277,mw337)]
def wb35q : List (ℤ × Form) := [(mw332,RowTable.r2310.form),(mw333,RowTable.r2311.form),(mw334,RowTable.r2313.form),(mw335,RowTable.r2315.form),(mw336,RowTable.r2316.form),(mw337,RowTable.r2318.form),(mw338,RowTable.r2319.form),(mw339,RowTable.r2321.form),(mw340,RowTable.r2322.form),(mw341,RowTable.r2324.form),(mw341,RowTable.r2325.form),(mw342,RowTable.r2326.form),(mw343,RowTable.r2328.form),(mw344,RowTable.r2329.form),(mw345,RowTable.r2331.form),(mw346,RowTable.r2332.form),(mw334,RowTable.r2333.form),(mw335,RowTable.r2335.form),(mw336,RowTable.r2336.form),(mw337,RowTable.r2339.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(1280,mw347),(1281,mw348),(1286,mw347),(1287,mw348),(1293,mw347),(1294,mw348),(1300,mw347),(1301,mw348),(1306,mw349),(1307,mw350),(1309,mw351),(1311,mw352)]
def wb36q : List (ℤ × Form) := [(mw347,RowTable.r2342.form),(mw348,RowTable.r2343.form),(mw347,RowTable.r2348.form),(mw348,RowTable.r2349.form),(mw347,RowTable.r2355.form),(mw348,RowTable.r2356.form),(mw347,RowTable.r2362.form),(mw348,RowTable.r2363.form),(mw349,RowTable.r2368.form),(mw350,RowTable.r2369.form),(mw351,RowTable.r2371.form),(mw352,RowTable.r2373.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(1312,mw353),(1314,mw354),(1315,mw354),(1317,mw355),(1318,mw356),(1320,mw357),(1321,mw358),(1323,mw349),(1324,mw350),(1327,mw351),(1329,mw300),(1331,mw359),(1333,mw360),(1334,mw361),(1336,mw362),(1337,mw362),(1338,mw363),(1340,mw364),(1341,mw365),(1343,mw366)]
def wb37q : List (ℤ × Form) := [(mw353,RowTable.r2374.form),(mw354,RowTable.r2376.form),(mw354,RowTable.r2377.form),(mw355,RowTable.r2379.form),(mw356,RowTable.r2380.form),(mw357,RowTable.r2382.form),(mw358,RowTable.r2383.form),(mw349,RowTable.r2385.form),(mw350,RowTable.r2386.form),(mw351,RowTable.r2389.form),(mw300,RowTable.r2391.form),(mw359,RowTable.r2393.form),(mw360,RowTable.r2395.form),(mw361,RowTable.r2396.form),(mw362,RowTable.r2398.form),(mw362,RowTable.r2399.form),(mw363,RowTable.r2400.form),(mw364,RowTable.r2402.form),(mw365,RowTable.r2403.form),(mw366,RowTable.r2405.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(1344,mw367),(1345,mw363),(1347,mw364),(1348,mw368),(1351,mw367),(1354,mw369),(1355,mw370),(1361,mw369),(1362,mw370),(1368,mw369),(1369,mw370),(1374,mw371),(1375,mw372)]
def wb38q : List (ℤ × Form) := [(mw367,RowTable.r2406.form),(mw363,RowTable.r2407.form),(mw364,RowTable.r2409.form),(mw368,RowTable.r2410.form),(mw367,RowTable.r2413.form),(mw369,RowTable.r2416.form),(mw370,RowTable.r2417.form),(mw369,RowTable.r2423.form),(mw370,RowTable.r2424.form),(mw369,RowTable.r2430.form),(mw370,RowTable.r2431.form),(mw371,RowTable.r2436.form),(mw372,RowTable.r2437.form)]
theorem wb38_scan_common : scanOk common rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_common : valid rows common wb38 = true := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).2
def wb39 : Weights := [(1377,mw373),(1378,mw373),(1380,mw371),(1381,mw374),(1383,mw375),(1384,mw376),(1386,mw371),(1387,mw377),(1390,mw376),(1392,mw378),(1393,mw379),(1394,mw34),(1398,mw380),(1399,mw381),(1401,mw382),(1402,mw383),(1403,mw384),(1404,mw209),(1406,mw385),(1407,mw382)]
def wb39q : List (ℤ × Form) := [(mw373,RowTable.r2439.form),(mw373,RowTable.r2440.form),(mw371,RowTable.r2442.form),(mw374,RowTable.r2443.form),(mw375,RowTable.r2445.form),(mw376,RowTable.r2446.form),(mw371,RowTable.r2448.form),(mw377,RowTable.r2449.form),(mw376,RowTable.r2452.form),(mw378,RowTable.r2454.form),(mw379,RowTable.r2455.form),(mw34,RowTable.r2456.form),(mw380,RowTable.r886.form),(mw381,RowTable.r887.form),(mw382,RowTable.r889.form),(mw383,RowTable.r2460.form),(mw384,RowTable.r2461.form),(mw209,RowTable.r2462.form),(mw385,RowTable.r2464.form),(mw382,RowTable.r2465.form)]
theorem wb39_scan_common : scanOk common rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_common : valid rows common wb39 = true := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).2
def wb40 : Weights := [(1408,mw386),(1409,mw387),(1410,mw388),(1411,mw389),(1416,mw390),(1426,mw391)]
def wb40q : List (ℤ × Form) := [(mw386,RowTable.r2466.form),(mw387,RowTable.r2467.form),(mw388,RowTable.r1668.form),(mw389,RowTable.r2602.form),(mw390,RowTable.r2473.form),(mw391,RowTable.r2481.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(1529,mw392)]
def wb41q : List (ℤ × Form) := [(mw392,RowTable.r2584.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(1539,mw393),(1540,mw394),(1544,mw208)]
def wb42q : List (ℤ × Form) := [(mw393,RowTable.r2594.form),(mw394,RowTable.r2595.form),(mw208,RowTable.r1817.form)]
theorem wb42_scan_common : scanOk common rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_common : valid rows common wb42 = true := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).2
end j1_residue_1
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel_j1_residue_1
