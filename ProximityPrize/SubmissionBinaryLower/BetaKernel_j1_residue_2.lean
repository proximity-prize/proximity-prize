import ProximityPrize.SubmissionBinaryLower.BetaKernel_j1_residue_1_4_0
set_option Elab.async false

-- merged module BetaKernel_j1_residue_1_6_0
section Merged_BetaKernel_j1_residue_1_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42)))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q)))))))))))))))))))))))))))))))))))))))))))
    16192501278321454137884802957064000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb0 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb29 ++ (wb30 ++ (wb31 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (wb38 ++ (wb39 ++ (wb40 ++ (wb41 ++ (wb42)))))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb29q ++ (wb30q ++ (wb31q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (wb38q ++ (wb39q ++ (wb40q ++ (wb41q ++ (wb42q)))))))))))))))))))))))))))))))))))))))))))
    16192501278321454137884802957064000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb31 wb31_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, valid_mono rows mono wb38 wb38_valid_common, valid_mono rows mono wb39 wb39_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb29q_eq, wb30q_eq, wb31q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, wb38q_eq, wb39q_eq, wb40q_eq, wb41q_eq, wb42q_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1.case6_1

end Merged_BetaKernel_j1_residue_1_6_0

-- merged module BetaKernel_j1_residue_1_all
section Merged_BetaKernel_j1_residue_1_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j1_residue_1

end Merged_BetaKernel_j1_residue_1_all

-- merged module BetaKernel_j1_residue_2
section Merged_BetaKernel_j1_residue_2
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r2603 : Row := ⟨(n 0 (n 0 (n (-51) (n 0 (n (-612) (n 0 (n (-408) (n (-64) (n 0 (n (-1176) z z) (n (-408) z z)) (n (-360) (n (-360) z z) z)) (n 0 (n (-360) (n (-768) z z) z) (n (-768) (n (-360) z z) z))) (n (-816) (n 0 (n (-192) (n (-1176) z z) (n (-64) z z)) (n (-360) (n (-768) z z) z)) (n 0 (n (-360) (n (-972) z z) (n (-64) z z)) (n 0 (n (-408) z z) z)))) (n (-816) (n (-816) (n 0 (n (-64) (n (-768) z z) z) (n (-360) (n (-768) z z) (n (-64) z z))) (n 0 (n (-768) (n (-360) z z) z) (n (-564) (n (-768) z z) z))) (n (-408) (n (-64) (n (-564) (n (-360) z z) z) (n (-768) (n (-360) z z) (n (-128) z z))) (n 0 (n 0 (n (-564) z z) (n (-64) z z)) (n (-360) (n (-408) z z) z))))) (n (-612) (n (-240) (n (-816) (n 0 (n 0 (n (-360) z z) (n (-64) z z)) (n (-768) (n (-768) z z) (n (-64) z z))) (n 0 (n (-360) (n (-768) z z) z) (n 0 (n (-1176) z z) (n (-128) z z)))) (n 0 (n 0 (n (-360) (n (-768) z z) z) (n (-768) (n (-768) z z) z)) (n 0 z (n (-768) z z)))) (n (-816) (n 0 (n (-64) (n (-240) (n (-360) z z) z) (n (-360) (n (-768) z z) z)) (n 0 (n 0 (n (-360) z z) (n (-64) z z)) (n (-360) (n (-240) z z) (n 128 z z)))) (n 0 (n 0 (n (-64) (n (-768) z z) (n (-64) z z)) (n (-768) (n (-768) z z) z)) (n 0 (n (-360) (n (-360) z z) (n (-64) z z)) (n (-360) (n (-240) z z) z)))))) (n 12 (n (-612) (n (-408) (n (-408) (n 0 (n 0 z (n (-408) z z)) (n (-768) (n (-360) z z) (n (-64) z z))) (n 0 (n (-360) (n (-1176) z z) (n (-64) z z)) (n 0 (n (-360) z z) z))) (n (-816) (n (-64) (n (-360) (n (-768) z z) z) (n (-360) (n (-768) z z) (n (-128) z z))) (n 0 (n (-564) (n (-360) z z) (n (-64) z z)) (n (-768) (n (-612) z z) z)))) (n (-816) (n 0 (n 0 (n 0 (n (-360) z z) (n (-64) z z)) (n (-360) (n (-768) z z) (n (-64) z z))) (n 0 (n (-360) (n (-192) z z) (n (-64) z z)) (n (-768) (n (-768) z z) (n (-128) z z)))) (n (-816) (n 0 (n (-564) (n (-768) z z) z) (n (-768) (n (-360) z z) z)) (n 0 (n (-360) (n (-768) z z) z) (n (-768) (n (-408) z z) z))))) (n (-612) (n (-612) (n (-816) (n (-64) (n 0 (n (-768) z z) z) (n (-1176) (n (-360) z z) z)) (n 0 (n (-564) (n (-564) z z) z) (n (-192) (n (-360) z z) z))) (n (-408) (n 0 (n (-360) (n (-768) z z) (n (-64) z z)) (n (-360) (n (-360) z z) z)) (n 0 (n (-360) (n (-360) z z) (n (-64) z z)) (n 0 (n (-240) z z) z)))) (n (-408) (n (-816) (n 0 (n (-192) (n (-360) z z) z) (n (-360) z z)) (n 0 (n 0 (n (-564) z z) z) (n 0 (n (-240) z z) z))) (n 0 (n (-64) (n 0 (n (-360) z z) z) (n (-1176) (n (-768) z z) (n (-128) z z))) (n 0 (n 0 (n (-768) z z) (n (-64) z z)) (n (-360) (n (-240) z z) z))))))) (n 3 (n (-64) (n 0 (n (-408) (n (-408) (n 0 (n 0 (n (-360) z z) (n (-408) z z)) (n (-360) (n (-360) z z) (n (-64) z z))) (n (-64) (n (-360) (n (-360) z z) z) (n (-1176) (n (-360) z z) (n (-128) z z)))) (n 0 (n 0 (n (-408) (n (-768) z z) z) (n (-360) (n (-768) z z) z)) (n 0 (n (-564) (n (-360) z z) z) (n (-360) (n (-612) z z) z)))) (n 0 (n (-408) (n (-64) (n 0 (n (-360) z z) z) (n (-360) (n (-360) z z) z)) (n 0 (n (-972) (n (-360) z z) (n (-64) z z)) (n (-564) (n (-768) z z) z))) (n (-816) (n 0 (n (-612) (n (-1176) z z) (n (-64) z z)) (n (-768) (n (-360) z z) z)) (n (-64) (n (-360) (n (-564) z z) (n (-64) z z)) (n 0 (n (-408) z z) z))))) (n 0 (n (-408) (n 0 (n 0 (n (-64) (n (-768) z z) z) (n (-768) (n (-1176) z z) (n (-64) z z))) (n 0 (n (-564) z (n (-64) z z)) (n 0 (n (-768) z z) z))) (n (-816) (n (-64) (n (-360) (n (-768) z z) z) (n (-360) (n (-768) z z) (n (-128) z z))) (n 0 (n (-768) z (n (-64) z z)) (n (-768) (n (-240) z z) z)))) (n (-408) (n (-408) (n 0 (n 0 (n (-360) z z) (n (-64) z z)) (n (-768) (n (-768) z z) (n (-64) z z))) (n (-64) (n 0 (n (-564) z z) (n (-64) z z)) (n (-360) (n (-240) z z) z))) (n (-64) (n 0 (n 128 (n (-768) z z) z) (n (-360) (n (-1176) z z) z)) (n 0 (n (-768) z z) (n (-360) (n (-240) z z) z)))))) (n 0 (n 0 (n (-240) (n (-816) (n (-64) (n 0 (n (-768) z z) z) (n (-768) (n (-360) z z) z)) (n 0 (n (-360) (n (-768) z z) z) (n 0 (n (-768) z z) z))) (n (-408) (n 0 (n (-408) (n (-768) z z) (n (-64) z z)) (n (-360) (n (-768) z z) z)) (n (-64) (n (-768) z (n (-64) z z)) (n (-768) z z)))) (n 0 (n 0 (n 0 (n (-192) (n (-360) z z) z) (n (-360) (n (-768) z z) (n (-64) z z))) (n 0 (n (-360) (n (-192) z z) z) (n (-972) z (n (-64) z z)))) (n (-816) (n (-64) (n (-360) (n (-768) z z) z) (n (-1176) (n (-360) z z) (n (-128) z z))) (n 0 (n (-360) (n (-972) z z) (n (-64) z z)) (n (-360) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-768) z z) (n (-64) z z)) (n (-360) z (n (-64) z z))) (n (-64) (n (-768) (n (-360) z z) z) (n (-360) (n (-1176) z z) (n (-128) z z)))) (n 0 (n 0 (n (-612) (n (-360) z z) z) (n (-1176) (n (-360) z z) z)) (n 0 (n 0 (n (-768) z z) z) (n (-768) (n (-408) z z) z)))) (n (-408) (n (-816) (n (-64) (n (-192) (n (-768) z z) z) (n (-360) (n (-768) z z) (n (-128) z z))) (n 0 (n (-360) (n (-768) z z) (n (-64) z z)) (n 0 (n (-408) z z) z))) (n 0 (n 0 (n (-564) (n (-1176) z z) (n (-64) z z)) (n (-768) (n (-768) z z) z)) (n (-64) (n (-768) (n (-360) z z) (n (-64) z z)) (n (-768) (n (-408) z z) z)))))))) (n 51 (n 24 (n (-128) (n 0 (n 0 (n (-408) (n 0 (n (-128) z (n (-408) z z)) (n (-768) (n (-360) z z) (n (-128) z z))) (n 0 (n 0 (n (-1176) z z) (n (-128) z z)) (n (-768) (n (-768) z z) z))) (n (-816) (n (-128) (n (-240) (n (-360) z z) z) (n (-768) (n (-360) z z) (n (-64) z z))) (n 0 (n (-768) z z) (n (-360) (n (-408) z z) z)))) (n 0 (n 0 (n 0 (n 0 (n (-1176) z z) (n (-128) z z)) (n (-768) (n (-360) z z) z)) (n (-128) (n (-768) z (n 128 z z)) (n (-564) (n (-360) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-408) (n (-768) z z) z) (n (-360) (n (-768) z z) (n (-64) z z))) (n 0 (n (-360) (n (-768) z z) z) (n (-768) (n (-408) z z) z))))) (n 0 (n (-408) (n (-816) (n (-128) (n 0 (n (-360) z z) z) (n (-360) (n (-768) z z) z)) (n 0 (n (-360) (n (-1176) z z) z) (n (-360) (n (-360) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-408) (n (-360) z z) (n (-128) z z)) (n (-1176) (n (-768) z z) z)) (n (-128) (n (-360) (n (-360) z z) (n (-128) z z)) (n (-768) (n (-240) z z) z)))) (n 0 (n (-408) (n 0 (n (-192) (n (-768) z z) z) (n (-768) (n (-768) z z) (n (-128) z z))) (n 0 (n (-360) (n (-360) z z) z) (n 0 (n (-240) z z) (n (-128) z z)))) (n 0 (n (-128) (n 0 (n (-768) z z) z) (n (-1176) (n (-768) z z) (n (-64) z z))) (n 0 (n (-768) (n (-768) z z) z) (n (-768) (n (-240) z z) z)))))) (n 102 (n 0 (n 0 (n (-612) (n 0 (n 0 (n (-360) z z) (n (-612) z z)) (n (-360) (n (-768) z z) z)) (n (-128) (n (-192) (n (-360) z z) z) (n (-360) (n (-768) z z) (n (-64) z z)))) (n 0 (n 0 (n (-240) (n (-360) z z) z) (n (-768) (n (-360) z z) (n (-64) z z))) (n 0 (n (-768) (n (-768) z z) z) (n (-360) (n (-612) z z) z)))) (n 0 (n (-408) (n (-128) (n 0 (n (-768) z z) z) (n (-768) (n (-360) z z) z)) (n 0 (n 0 (n (-360) z z) z) (n (-768) (n (-1176) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-612) (n (-360) z z) (n (-128) z z)) (n (-768) (n (-768) z z) z)) (n (-128) (n (-768) (n (-768) z z) (n (-128) z z)) (n 0 (n (-612) z z) z))))) (n 0 (n (-612) (n 0 (n 0 (n (-128) (n (-360) z z) z) (n 0 (n (-768) z z) (n (-128) z z))) (n 0 (n (-564) z (n (-128) z z)) (n (-360) (n (-768) z z) z))) (n (-816) (n (-128) (n (-408) (n (-1176) z z) z) (n (-768) (n (-768) z z) (n (-64) z z))) (n 0 (n (-768) (n (-360) z z) z) (n (-360) (n (-240) z z) z)))) (n 0 (n (-408) (n 0 (n (-240) (n (-768) z z) (n (-128) z z)) (n (-768) (n (-360) z z) (n 128 z z))) (n (-128) (n (-360) (n (-768) z z) (n (-128) z z)) (n (-360) (n (-408) z z) z))) (n (-128) (n 0 (n (-360) (n (-768) z z) z) (n (-360) (n (-360) z z) (n (-64) z z))) (n 0 (n (-360) z z) (n (-768) (n (-240) z z) z))))))) (n 0 (n (-72) (n 0 (n 0 (n (-816) (n (-128) (n 0 (n (-768) z z) (n (-612) z z)) (n (-360) (n (-768) z z) z)) (n 64 (n 0 (n (-768) z z) z) (n (-564) (n (-768) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-192) (n (-360) z z) (n (-128) z z)) (n (-768) (n (-360) z z) z)) (n 0 (n (-768) z (n (-128) z z)) (n (-360) (n (-408) z z) z)))) (n (-408) (n (-816) (n 0 (n (-128) (n (-768) z z) z) (n (-768) (n (-360) z z) (n (-128) z z))) (n 0 z (n (-768) (n (-768) z z) z))) (n (-408) (n (-128) (n (-360) (n (-360) z z) z) (n (-360) (n (-768) z z) (n (-64) z z))) (n 64 (n (-768) (n (-768) z z) z) (n (-360) (n (-612) z z) z))))) (n (-408) (n (-408) (n (-408) (n 0 (n 0 (n (-360) z z) (n (-128) z z)) (n (-768) z z)) (n 0 (n (-360) (n (-360) z z) z) (n (-360) (n (-1176) z z) (n (-64) z z)))) (n 0 (n 0 (n (-408) (n (-768) z z) z) (n (-768) (n (-1176) z z) (n (-64) z z))) (n 0 (n 0 (n (-360) z z) z) (n (-972) (n (-240) z z) z)))) (n 0 (n (-408) (n (-128) (n (-240) (n (-768) z z) z) (n (-1176) (n (-1176) z z) (n (-64) z z))) (n 64 (n (-360) (n (-564) z z) z) (n (-768) (n (-240) z z) z))) (n 0 (n 0 (n 0 (n (-1176) z z) (n (-128) z z)) (n (-768) (n (-360) z z) z)) (n 0 (n (-1176) (n (-360) z z) (n (-128) z z)) (n (-768) (n (-240) z z) z)))))) (n (-612) (n (-408) (n (-408) (n (-612) (n 0 (n 0 (n (-360) z z) z) (n (-360) (n (-768) z z) (n (-128) z z))) (n 0 (n (-192) (n (-768) z z) (n (-128) z z)) (n (-360) (n (-768) z z) z))) (n (-816) (n (-128) (n (-192) (n (-360) z z) z) (n (-768) (n (-360) z z) (n (-64) z z))) (n 64 (n (-972) (n (-360) z z) z) (n (-564) (n (-240) z z) z)))) (n (-408) (n (-408) (n 0 (n 0 (n (-768) z z) (n (-128) z z)) (n (-768) (n (-360) z z) z)) (n 0 (n (-768) (n (-360) z z) (n (-128) z z)) (n 0 (n (-240) z z) z))) (n (-816) (n 0 (n (-564) (n (-360) z z) z) (n (-360) (n (-768) z z) (n (-64) z z))) (n 0 (n (-768) z z) (n (-360) z z))))) (n (-408) (n (-408) (n (-408) (n (-128) (n 0 (n (-768) z z) z) (n (-768) (n (-360) z z) z)) (n 64 (n (-564) z (n (-64) z z)) (n (-360) (n (-360) z z) (n (-64) z z)))) (n (-408) (n 0 (n (-360) (n (-768) z z) (n (-128) z z)) (n (-360) (n (-768) z z) z)) (n 0 (n (-360) (n (-360) z z) (n (-128) z z)) (n 0 (n (-408) z z) z)))) (n 0 (n (-408) (n 0 (n (-240) (n (-768) z z) z) (n (-768) (n (-360) z z) (n (-64) z z))) (n 0 (n (-768) (n (-768) z z) z) (n (-360) (n (-408) z z) z))) (n 0 (n (-128) (n 0 (n (-360) z z) z) (n (-360) (n (-1176) z z) (n (-64) z z))) (n 64 z (n (-768) (n (-408) z z) z))))))))), .le⟩
end RowTable
namespace j1_residue_2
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
  r2466,r2467,r1668,r2603,r2469,r2470,r2471,r2472,r2473,r2474,r2475,r905,r906,r2476,r2477,r2478,r2479,r2480,r2481,r2482,r2483,r2484,r2485,r2486,r2487,r2488,r2489,r2490,r2491,r2492,r2493,r2494,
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
def mw0 : ℤ := 36798194313732928656810201713280
def mw1 : ℤ := 43197741405126837866808395084160
def mw2 : ℤ := 18657618361206972341285844466560
def mw3 : ℤ := 47451042360469690966319037255360
def mw4 : ℤ := 50208627262342941387645905787840
def mw5 : ℤ := 36320396789711483319336669403200
def mw6 : ℤ := 65872956133614310234796655040320
def mw7 : ℤ := 75373442501554122944757437603520
def mw8 : ℤ := 51336052961397796871951189031360
def mw9 : ℤ := 91037771372825491791908186856000
def mw10 : ℤ := 67000381832669165719101938283840
def mw11 : ℤ := 79258453102482228850389589379520
def mw12 : ℤ := 108811012446385055765849575016640
def mw13 : ℤ := 30211683139401221886269665824000
def mw14 : ℤ := 83598129857945522853789955436160
def mw15 : ℤ := 86355714759818773275116823968640
def mw16 : ℤ := 69061226685729009490944489427200
def mw17 : ℤ := 71818811587602259912271357959680
def mw18 : ℤ := 101371370931505086827731343596800
def mw19 : ℤ := 57930581114970801843962121575040
def mw20 : ℤ := 60688166016844052265288990107520
def mw21 : ℤ := 70188652384783864975249772670720
def mw22 : ℤ := 46151262844627538902443524098560
def mw23 : ℤ := 85852981256055233822400521923200
def mw24 : ℤ := 34321947232478341188436593719040
def mw25 : ℤ := 61815591715898907749594273351040
def mw26 : ℤ := 74073662985711970880881924446720
def mw27 : ℤ := 103626222329614797796341910083840
def mw28 : ℤ := 90671411010988328015569941599040
def mw29 : ℤ := 93428995912861578436896810131520
def mw30 : ℤ := 96186580814734828858223678664000
def mw31 : ℤ := 79540765440230120368587573746880
def mw32 : ℤ := 82298350342103370789914442279360
def mw33 : ℤ := 111850909686006197705374427916480
def mw34 : ℤ := 65003862268013607005742107737920
def mw35 : ℤ := 46580018502291404319724244814720
def mw36 : ℤ := 40966472727857280932935859165760
def mw37 : ℤ := 80668191139284975852892856990400
def mw38 : ℤ := 56630801599128649780086608418240
def mw39 : ℤ := 68888872868941712911374259513920
def mw40 : ℤ := 98441432212844539826834245151040
def mw41 : ℤ := 47982791457521768793334927507200
def mw42 : ℤ := 25667548742974721009827833861120
def mw43 : ℤ := 32067095834368630219826027232000
def mw44 : ℤ := 14536903172216513362845466008960
def mw45 : ℤ := 20936450263610422572843659379840
def mw46 : ℤ := 47958810953228029530387679080960
def mw47 : ℤ := 33194521533423485704131310475520
def mw48 : ℤ := 15664328871271368847150749252480
def mw49 : ℤ := 22063875962665278057148942623360
def mw50 : ℤ := 23191301661720133541454225866880
def mw51 : ℤ := 62244347373562773166874994067200
def mw52 : ℤ := 63623139824499398377538428333440
def mw53 : ℤ := 52492494253741190730556060481280
def mw54 : ℤ := 91545539965583830355976828681600
def mw55 : ℤ := 92924332416520455566640262947840
def mw56 : ℤ := 81793686845762247919657895095680
def mw57 : ℤ := 120846732557604887545078663296000
def mw58 : ℤ := 122225525008541512755742097562240
def mw59 : ℤ := 47277733068234039534453286032960
def mw60 : ℤ := 53677280159627948744451479403840
def mw61 : ℤ := 36147087497475831887470918180800
def mw62 : ℤ := 42546634588869741097469111551680
def mw63 : ℤ := 72099193932772568012929097188800
def mw64 : ℤ := 21610184325259318524625452171840
def mw65 : ℤ := 28009731416653227734623645542720
def mw66 : ℤ := 37274513196530687371776201424320
def mw67 : ℤ := 16879085845895020087641277690560
def mw68 : ℤ := 49532584466343750503063852520000
def mw69 : ℤ := 29137157115708083218928928786240
def mw70 : ℤ := 18006511544949875571946560934080
def mw71 : ℤ := 57059557256792515197367329134400
def mw72 : ℤ := 86612116600695342112827314771520
def mw73 : ℤ := 72723886128063884044518078386880
def mw74 : ℤ := 75881211094312461508826079429120
def mw75 : ℤ := 75481471029937134465844946919360
def mw76 : ℤ := 86360749848813572386469163748800
def mw77 : ℤ := 87739542299750197597132598015040
def mw78 : ℤ := 76608896728991989950150230162880
def mw79 : ℤ := 115661942440834629575570998363200
def mw80 : ℤ := 117040734891771254786234432629440
def mw81 : ℤ := 57757271822735150412096370352640
def mw82 : ℤ := 64156818914129059622094563723520
def mw83 : ℤ := 66914403816002310043421432256000
def mw84 : ℤ := 43220368650518637049250904343680
def mw85 : ℤ := 77260003545249086719489513695360
def mw86 : ℤ := 49619915741912546259249097714560
def mw87 : ℤ := 79172475085815373174709083351680
def mw88 : ℤ := 58884697521790005896401653596160
def mw89 : ℤ := 38489270171154338612266729862400
def mw90 : ℤ := 68041829515057165527726715499520
def mw91 : ℤ := 44347794349573492533556187587200
def mw92 : ℤ := 23952366998937825249421263853440
def mw93 : ℤ := 12821721428179617602438896001280
def mw94 : ℤ := 51874767140022257227859664201600
def mw95 : ℤ := 81427326483925084143319649838720
def mw96 : ℤ := 67539096011293626075010413454080
def mw97 : ℤ := 70296680913166876496337281986560
def mw98 : ℤ := 106592141723136265700431181654400
def mw99 : ℤ := 82554752182979939627624933082240
def mw100 : ℤ := 71424106612221731980642565230080
def mw101 : ℤ := 110477152324064371606063333430400
def mw102 : ℤ := 140029711667967198521523319067520
def mw103 : ℤ := 64830552975777955573876356515520
def mw104 : ℤ := 71230100067171864783874549886400
def mw105 : ℤ := 73987684969045115205201418418880
def mw106 : ℤ := 44576533856063463077471829350400
def mw107 : ℤ := 80494881847049324421027105768000
def mw108 : ℤ := 60099454496413657136892182034240
def mw109 : ℤ := 62857039398286907558219050566720
def mw110 : ℤ := 18767576882167567279913598920640
def mw111 : ℤ := 7636931311409359632931231068480
def mw112 : ℤ := 46689977023251999258351999268800
def mw113 : ℤ := 76242536367154826173811984905920
def mw114 : ℤ := 62354305894523368105502748521280
def mw115 : ℤ := 65111890796396618526829617053760
def mw116 : ℤ := 101407351606366007730923516721600
def mw117 : ℤ := 105182403686333518697927914043520
def mw118 : ℤ := 77369962066209681658117268149440
def mw119 : ℤ := 66239316495451474011134900297280
def mw120 : ℤ := 105292362207294113636555668497600
def mw121 : ℤ := 134844921551196940552015654134720
def mw122 : ℤ := 81709638821672975661517634206080
def mw123 : ℤ := 84467223723546226082844502738560
def mw124 : ℤ := 40377761207426885804539051092480
def mw125 : ℤ := 69930320551329712719999036729600
def mw126 : ℤ := 29247115636668678157556683240320
def mw127 : ℤ := 58799674980571505073016668877440
def mw128 : ℤ := 106561196137270143908591348309760
def mw129 : ℤ := 41505186906481741288844334336000
def mw130 : ℤ := 71057746250384568204304319973120
def mw131 : ℤ := 57169515777753110135995083588480
def mw132 : ℤ := 59927100679626360557321952120960
def mw133 : ℤ := 96222561489595749761415851788800
def mw134 : ℤ := 72185171949439423688609603216640
def mw135 : ℤ := 61054526378681216041627235364480
def mw136 : ℤ := 100107572090523855667048003564800
def mw137 : ℤ := 129660131434426682582507989201920
def mw138 : ℤ := 61987945532686204329164503264320
def mw139 : ℤ := 64745530434559454750491371796800
def mw140 : ℤ := 50857299961927996682182135412160
def mw141 : ℤ := 53614884863801247103509003944640
def mw142 : ℤ := 51984725660982852166487418655680
def mw143 : ℤ := 54742310562856102587814287188160
def mw144 : ℤ := 55869736261910958072119570431680
def mw145 : ℤ := 94922781973753597697540338632000
def mw146 : ℤ := 124475341317656424613000324269120
def mw147 : ℤ := 72467484287187315206807587584000
def mw148 : ℤ := 75225069189060565628134456116480
def mw149 : ℤ := 104777628532963392543594441753600
def mw150 : ℤ := 73594909986242170691112870827520
def mw151 : ℤ := 32740829896017526171607820024000
def mw152 : ℤ := 49557520446085844618306622255360
def mw153 : ℤ := 50684946145140700102611905498880
def mw154 : ℤ := 89737991856983339728032673699200
def mw155 : ℤ := 119290551200886166643492659336320
def mw156 : ℤ := 94077668612446633731433039755840
def mw157 : ℤ := 96835253514319884152759908288320
def mw158 : ℤ := 99592838416193134574086776820800
def mw159 : ℤ := 39140376987411435381606013394880
def mw160 : ℤ := 95205094311501489215738322999360
def mw161 : ℤ := 71167704771345163142932074427200
def mw162 : ℤ := 100720264115247990058392060064320
def mw163 : ℤ := 45500156028370442133104240566080
def mw164 : ℤ := 84553201740213081758525008766400
def mw165 : ℤ := 114105761084115908673984994403520
def mw166 : ℤ := 68692936331314262297065999032000
def mw167 : ℤ := 40204451915191234372673299870080
def mw168 : ℤ := 46603999006585143582671493240960
def mw169 : ℤ := 17953611869588158754982014728320
def mw170 : ℤ := 33868255595072381655913103267520
def mw171 : ℤ := 10479538754501110877643084319680
def mw172 : ℤ := 74102678579000509255181512653120
def mw173 : ℤ := 13472828244436714371778179533760
def mw174 : ℤ := 32089723079760429402268536491520
def mw175 : ℤ := 11694295729124762118133612757760
def mw176 : ℤ := 53699907405019747926893988663360
def mw177 : ℤ := 33304480054384080642759064929600
def mw178 : ℤ := 41395228385521146350216579881920
def mw179 : ℤ := 70947787729423973265676565519040
def mw180 : ℤ := 75310091730279066451519440835200
def mw181 : ℤ := 54914664379643399167384517101440
def mw182 : ℤ := 57672249281516649588711385633920
def mw183 : ℤ := 76524848704902717692009969273280
def mw184 : ℤ := 79282433606775968113336837805760
def mw185 : ℤ := 70696420977542203539318414496320
def mw186 : ℤ := 72075213428478828749981848762560
def mw187 : ℤ := 46799935544212594196979753722880
def mw188 : ℤ := 68410119869471912721605205894720
def mw189 : ℤ := 44372730329315586648798957322560
def mw190 : ℤ := 25333859020568798855225030083200
def mw191 : ℤ := 23981179829364929974384970720640
def mw192 : ℤ := 11723108559551866843097319624960
def mw193 : ℤ := 16557873634200581847134460040320
def mw194 : ℤ := 4299802364387518715846808944640
def mw195 : ℤ := 9134567439036233719883949360000
def mw196 : ℤ := 17375590115143254439784187932160
def mw197 : ℤ := 21485854208220373741951115827200
def mw198 : ℤ := 26320619282869088745988256242560
def mw199 : ℤ := 14062548013056025614700605146880
def mw200 : ℤ := 99997613569563260728420249110720
def mw201 : ℤ := 18897313087704740618737745562240
def mw202 : ℤ := 27138335763811761338637984134400
def mw203 : ℤ := 28517128214748386549301418400640
def mw204 : ℤ := 31973100838460476342675124549760
def mw205 : ℤ := 33351893289397101553338558816000
def mw206 : ℤ := 21093822019584038422050907720320
def mw207 : ℤ := 20499093945920083851187889667840
def mw208 : ℤ := 19146414754716214970347830305280
def mw209 : ℤ := 28740116622027104571088128240000
def mw210 : ℤ := 27387437430823235690248068877440
def mw211 : ℤ := 101376406020499885939083683376960
def mw212 : ℤ := 19964131235658887562997558197120
def mw213 : ℤ := 12540825040494539435747047516800
def mw214 : ℤ := 29726876884327394461851354399360
def mw215 : ℤ := 22303570689163046334600843719040
def mw216 : ℤ := 54351014221276844696233272195840
def mw217 : ℤ := 35379358439918782058538222706560
def mw218 : ℤ := 36758150890855407269201656972800
def mw219 : ℤ := 60750561312670753906231465566720
def mw220 : ℤ := 63508146214544004327558334099200
def mw221 : ℤ := 11130645570758207646982367852160
def mw222 : ℤ := 28683465478302123686405438334720
def mw223 : ℤ := 8288038127666456402270514600960
def mw224 : ℤ := 36210438268750888380708914949120
def mw225 : ℤ := 65762997612653715296168900586240
def mw226 : ℤ := 90927812851864896853280432401920
def mw227 : ℤ := 66890423311708570780474183829760
def mw228 : ℤ := 17530192662152116856980561223040
def mw229 : ℤ := 94812823452793002758912584177920
def mw230 : ℤ := 124365382796695829674372569815040
def mw231 : ℤ := 50293649803561442211030890506560
def mw232 : ℤ := 29898222452925774926895966772800
def mw233 : ℤ := 59450781796828601842355952409920
def mw234 : ℤ := 31025648151980630411201250016320
def mw235 : ℤ := 60578207495883457326661235653440
def mw236 : ℤ := 85743022735094638883772767469120
def mw237 : ℤ := 61705633194938312810966518896960
def mw238 : ℤ := 89628033336022744789404919245120
def mw239 : ℤ := 119180592679925571704864904882240
def mw240 : ℤ := 71903834128820760735656342678400
def mw241 : ℤ := 51508406778185093451521418944640
def mw242 : ℤ := 54265991680058343872848287477120
def mw243 : ℤ := 25840858035210372441693585083520
def mw244 : ℤ := 55393417379113199357153570720640
def mw245 : ℤ := 14547354268129853039118916571520
def mw246 : ℤ := 80558232618324380914265102536320
def mw247 : ℤ := 56520843078168054841458853964160
def mw248 : ℤ := 84443243219252486819897254312320
def mw249 : ℤ := 113995802563155313735357239949440
def mw250 : ℤ := 73118591103444411976146871116480
def mw251 : ℤ := 75876176005317662397473739648960
def mw252 : ℤ := 12677866776686838417353949686400
def mw253 : ℤ := 2779978038823179318932798094720
def mw254 : ℤ := 59634399937126002633851913907200
def mw255 : ℤ := 71610614782175351894063244192000
def mw256 : ℤ := 36386039429806990970734479792000
def mw257 : ℤ := 69496211577908180008798601947200
def mw258 : ℤ := 73381222178836285914430753723200
def mw259 : ℤ := 108831113714514533505295690958400
def mw260 : ℤ := 85357437023885635174642084008000
def mw261 : ℤ := 53806884035733843775403686243200
def mw262 : ℤ := 57691894636661949681035838019200
def mw263 : ℤ := 21003566983299335994660051350400
def mw264 : ℤ := 38424411589226188799329257801600
def mw265 : ℤ := 42309422190154294704961409577600
def mw266 : ℤ := 9027352138249986734448721065600
def mw267 : ℤ := 26448196744176839539117927516800
def mw268 : ℤ := 30333207345104945444750079292800
def mw269 : ℤ := 46323882115437142402351032067200
def mw270 : ℤ := 11065724297669184563043499075200
def mw271 : ℤ := 25659230402500398400430509776000
def mw272 : ℤ := 37635445247549747660641840060800
def mw273 : ℤ := 69668109481711298941247168304000
def mw274 : ℤ := 63744726721363995207020238518400
def mw275 : ℤ := 87956996055569939302393110321600
def mw276 : ℤ := 91842006656498045208025262097600
def mw277 : ℤ := 95727017257426151113657413873600
def mw278 : ℤ := 58559936604593737237512573585600
def mw279 : ℤ := 75980781210520590042181780036800
def mw280 : ℤ := 79865791811448695947813931812800
def mw281 : ℤ := 83750802412376801853446083588800
def mw282 : ℤ := 43177464158086082261438145144000
def mw283 : ℤ := 60598308764012935066107351595200
def mw284 : ℤ := 81165571327290848011689444969600
def mw285 : ℤ := 64483319364941040971739503371200
def mw286 : ℤ := 21263406627406581569610262584000
def mw287 : ℤ := 25148417228334687475242414360000
def mw288 : ℤ := 33239621472455930829821592868800
def mw289 : ℤ := 37124632073384036735453744644800
def mw290 : ℤ := 81808297111912748900630007700800
def mw291 : ℤ := 93784511956962098160841337985600
def mw292 : ℤ := 98154678385307336308959873830400
def mw293 : ℤ := 48362254274856340230945810076800
def mw294 : ℤ := 102039688986235442214592025606400
def mw295 : ℤ := 105924699587163548120224177382400
def mw296 : ℤ := 75289204018502979959832791212800
def mw297 : ℤ := 82772205938799681332885445388800
def mw298 : ℤ := 86657216539727787238517597164800
def mw299 : ℤ := 90542227140655893144149748940800
def mw300 : ℤ := 43437303802193327836388356377600
def mw301 : ℤ := 47322314403121433742020508153600
def mw302 : ℤ := 78566012295606543883938418656000
def mw303 : ℤ := 55413518647242677096599686662400
def mw304 : ℤ := 65783098880783193035615016528000
def mw305 : ℤ := 31939841956613778765946079712000
def mw306 : ℤ := 19963627111564429505734749427200
def mw307 : ℤ := 59298529248170783002231838438400
def mw308 : ℤ := 74681001694678437978306266880000
def mw309 : ℤ := 114015903831284791474803355891200
def mw310 : ℤ := 104946103113586427599663539182400
def mw311 : ℤ := 112716124315442639410927842734400
def mw312 : ℤ := 65611200976980074103166450171200
def mw313 : ℤ := 77587415822029423363377780456000
def mw314 : ℤ := 54113739131400525032724173505600
def mw315 : ℤ := 42137524286351175772512843220800
def mw316 : ℤ := 50228728530472419127092021729600
def mw317 : ℤ := 26755051839843520796438414779200
def mw318 : ℤ := 14778836994794171536227084494400
def mw319 : ℤ := 3662649074002632148637729326800
def mw320 : ℤ := 910490547380164697167831209600
def mw321 : ℤ := 2484460671407537857904138068800
def mw322 : ℤ := 2808510053705678980998367127100
def mw323 : ℤ := 1171859280476947680678122092800
def mw324 : ℤ := 2766317096171251728980458879680
def mw325 : ℤ := 1683982496672886794527729174050
def mw326 : ℤ := 2984739632480515970433538740960
def mw327 : ℤ := 1630759721650100767717368265350
def mw328 : ℤ := 982622747062597363130172195200
def mw329 : ℤ := 1696369699703344594913348807520
def mw330 : ℤ := 2983425892862423922931597196760
def mw331 : ℤ := 1853550199538856287244640307520
def mw332 : ℤ := 1453589653292210756619320974720
def mw333 : ℤ := 2953306172016374617110644739840
def mw334 : ℤ := 1674398329794934566245080257600
def mw335 : ℤ := 1818409412748286262540023868480
def mw336 : ℤ := 1626970506616401766175045289600
def mw337 : ℤ := 1867669500241983827011281859200
def mw338 : ℤ := 7340410257435082909465904520000
def mw339 : ℤ := 3118354010241879778771835553120
def mw340 : ℤ := 3021852342018701780276577908480
def mw341 : ℤ := 2099519297703802470271377349440
def mw342 : ℤ := 656692197636312154559916273600
def mw343 : ℤ := 1672571029807051409256110037720
def mw344 : ℤ := 2677529151892244469804372788400
def mw345 : ℤ := 1221933209956745110944930185760
def mw346 : ℤ := 5680334348939856617266102848000
def mw347 : ℤ := 18825357094772929969035748780800
def mw348 : ℤ := 13362413810491941786028761523200
def mw349 : ℤ := 9086591950398162333129201004800
def mw350 : ℤ := 22449005760890104119157962528000
def mw351 : ℤ := 27122982703494651163477532044800
def mw352 : ℤ := 14766926299338018950395303852800
def mw353 : ℤ := 19440903241942565994714873369600
def mw354 : ℤ := 28129340109829960736424065376000
def mw355 : ℤ := 32803317052434507780743634892800
def mw356 : ℤ := 23853518249736181283524504857600
def mw357 : ℤ := 21678352942617147619019655878400
def mw358 : ℤ := 28527495192340728327844074374400
def mw359 : ℤ := 20827102207385158520532304608000
def mw360 : ℤ := 13145022745833073351769645932800
def mw361 : ℤ := 26507436556325015137798407456000
def mw362 : ℤ := 22231614696231235684898846937600
def mw363 : ℤ := 35594028506723177470927608460800
def mw364 : ℤ := 37536533807187230423743684348800
def mw365 : ℤ := 27911949045171092302164949785600
def mw366 : ℤ := 29854454345635145254981025673600
def mw367 : ℤ := 41274362855663034088193711308800
def mw368 : ℤ := 43216868156127087041009787196800
def mw369 : ℤ := 36998540995569254635294150790400
def mw370 : ℤ := 38941046296033307588110226678400
def mw371 : ℤ := 31240653311077737780798456912000
def mw372 : ℤ := 21616068549061599659219722348800
def mw373 : ℤ := 23558573849525652612035798236800
def mw374 : ℤ := 13977959957661577811707886112000
def mw375 : ℤ := 6295880496109492642945227436800
def mw376 : ℤ := 20447260648277875567661406700800
def mw377 : ℤ := 19658294306601434428973988960000
def mw378 : ℤ := 15382472446507654976074428441600
def mw379 : ℤ := 7682079461552085168762658675200
def mw380 : ℤ := 5346236400429500970880005234176
def mw381 : ℤ := 56572753732169695762442221796352
def mw382 : ℤ := 45853467711938730790464782880
def mw383 : ℤ := 1683326560149771138259209367200
def mw384 : ℤ := 1359277177851630015164980308900
def mw385 : ℤ := 718701497382242353982480533440
def mw386 : ℤ := 218422536309264241453079861280
def mw387 : ℤ := 1524722736935626035668353247370
def mw388 : ℤ := 1830769375772759318590680691320
def mw389 : ℤ := 228805097598913812197684541120
def mw390 : ℤ := 723253373850445108835107648320
def mw391 : ℤ := 217108796691172193951138317080
def mw392 : ℤ := 210081117515751263457793822320
def mw393 : ℤ := 1098288300866736941696331768710
def mw394 : ℤ := 1512351400469917265650068898760
def mw395 : ℤ := 1152296531249760462212036611760
def mw396 : ℤ := 177013639661956148572600611840
def mw397 : ℤ := 669624150001278375548648609760
def mw398 : ℤ := 186989075845122888130185860160
def mw399 : ℤ := 2418635659088858233465420551000
def mw400 : ℤ := 2094586276790717110371191492700
def mw401 : ℤ := 2025183015868285791848317787800
def mw402 : ℤ := 1701133633570144668754088729500
def mw403 : ℤ := 1267786677668683841735394968640
def mw404 : ℤ := 633893338834341920867697484320
def mw405 : ℤ := 647854308065284181882398778400
def mw406 : ℤ := 810062341612603291659057811200
def mw407 : ℤ := 2288621680280402750381685787200
def mw408 : ℤ := 1620124683225206583318115622400
def mw409 : ℤ := 3541073788985151974553924868800
def mw410 : ℤ := 1327902670869431990457721825800
def mw411 : ℤ := 1296197529192564492376916233200
def mw412 : ℤ := 837565600779415382162538650400
def mw413 : ℤ := 857490164791136091729092779200
def mw414 : ℤ := 2051482564387738750031510947200
def mw415 : ℤ := 1714980329582272183458185558400
def mw416 : ℤ := 2754168502544007091319719342400
def mw417 : ℤ := 1721355314090004432074824589000
def mw418 : ℤ := 2736015010888883778159081136160
def mw419 : ℤ := 666051258659251595364114200320
def mw420 : ℤ := 2342625836387909636492289641280
def mw421 : ℤ := 1332102517318503190728228400640
def mw422 : ℤ := 2624100200061996482834638059000
def mw423 : ℤ := 648098764596282246188458116600
def mw424 : ℤ := 324049382298141123094229058300
def mw425 : ℤ := 2341934310939303262389017210400
def mw426 : ℤ := 616791171165554030892856209600
def mw427 : ℤ := 2638186361350095023319837585600
def mw428 : ℤ := 1233582342331108061785712419200
def mw429 : ℤ := 3017552843282568924451740822200
def mw430 : ℤ := 5006830871024916017948746442560
def mw431 : ℤ := 3920297729254560975211554292200
def mw432 : ℤ := 5105351046012311146891262424000
def mw433 : ℤ := 4313750372475133416828657055400
def mw434 : ℤ := 2478751652289606382187747408160
def mw435 : ℤ := 2535573355337367683470789937280
def mw436 : ℤ := 4855949586027545051561766451200
def mw437 : ℤ := 5071146710674735366941579874560
def mw438 : ℤ := 262167913980522081493428475008
def mw439 : ℤ := 786503741941566244480285425024
def mw440 : ℤ := 568351360339211400494340365568
def mw441 : ℤ := 6492063937784078705350892448240
def mw442 : ℤ := 853700949757437090186769803450
def mw443 : ℤ := 4067818639301117286150793614540
def mw444 : ℤ := 1135557374521150961263090614330
def mw445 : ℤ := 1243884088624955232716520015680
def mw446 : ℤ := 257953835719985262057445857920
def mw447 : ℤ := 2277619519617382421413344079360
def mw448 : ℤ := 3567388698217308731700573368960
def mw449 : ℤ := 118602714695871639725392210695
def mw450 : ℤ := 1915306604954687003350004596575
def mw451 : ℤ := 1254160089217022600988482825025
def mw452 : ℤ := 5967184113358128087783048110880
def mw453 : ℤ := 788090971704193262990789261280
def mw454 : ℤ := 1069947396467907134067110072160
def mw455 : ℤ := 2965059558802397567300889999900
def mw456 : ℤ := 4208304844345938178838071726650
def mw457 : ℤ := 2929054071880381886957086771200
def mw458 : ℤ := 1633912529421817034256140874600
def mw459 : ℤ := 2912107315153373686461155493450
def mw460 : ℤ := 1492897120515892481438210349600
def mw461 : ℤ := 5317610343618163842128964139200
def mw462 : ℤ := 510661522362627683274005352000
def mw463 : ℤ := 1428044136071506934891881370400
def mw464 : ℤ := 2666911794864630114382773192000
def mw465 : ℤ := 2010219597228317959822856918400
def mw466 : ℤ := 1399326713253959535465840557280
def mw467 : ℤ := 2670501472716823539311028293640
def mw468 : ℤ := 498965221454886065027459127960
def mw469 : ℤ := 1343105279850592091519084599200
def mw470 : ℤ := 491937542279465134534114633200
def mw471 : ℤ := 131009907748396373687042236800
def mw472 : ℤ := 640443834221761739552049596160
def mw473 : ℤ := 4709740114674034549132716110880
def mw474 : ℤ := 630910471868681570659497761280
def mw475 : ℤ := 4513399595078628325205337698880
def mw476 : ℤ := 912766896632395441735818572160
def mw477 : ℤ := 1008400635510148535971945625920
def mw478 : ℤ := 22470382605178565312871468160
def mw479 : ℤ := 2513102972732189118157918469120
def mw480 : ℤ := 2625454885758081944722275809920
def mw481 : ℤ := 5492111740358944927763417744160
def mw482 : ℤ := 728706925079295367988335465440
def mw483 : ℤ := 275553289285363774289037185280
def mw484 : ℤ := 2021126699686018478129312552640
def mw485 : ℤ := 1010563349843009239064656276320
def mw486 : ℤ := 2112190686664619379356847042580
def mw487 : ℤ := 4634739280414827272810093205310
def mw488 : ℤ := 2292218121274697781075863186080
def mw489 : ℤ := 1952330504724659087196752667160
def mw490 : ℤ := 2220207147430666420388256728680
def mw491 : ℤ := 3284533520839239259917472129060
def mw492 : ℤ := 1078565457020231172437538915360
def mw493 : ℤ := 5421193259492079169379131997760
def mw494 : ℤ := 458870064425670019648921422720
def mw495 : ℤ := 1213527240674840001746045216160
def mw496 : ℤ := 1581530514518457975552127740000
def mw497 : ℤ := 1902961149529984493249938841280
def mw498 : ℤ := 1158368946485565088898220901920
def mw499 : ℤ := 3525860384690398653437934816960
def mw500 : ℤ := 937691001217673518413013342080
def mw501 : ℤ := 468845500608836759206506671040
def mw502 : ℤ := 1149265821917780073942545066880
def mw503 : ℤ := 163335569012810103283470909120
def mw504 : ℤ := 2372237786324557580187319028160
def mw505 : ℤ := 3188915631388608096604673573760
def mw506 : ℤ := 6066281737601790490868005178640
def mw507 : ℤ := 800478174734651063376408894750
def mw508 : ℤ := 38768552161692599509850847645
def mw509 : ℤ := 2048363542511652070375906868325
def mw510 : ℤ := 1121103151660057533962580553275
def mw511 : ℤ := 4174264189346689339771515431940
def mw512 : ℤ := 1082334599498364934452729705630
def mw513 : ℤ := 2634168440634405526294144122960
def mw514 : ℤ := 1781355345044805214587612198720
def mw515 : ℤ := 3077552874237369706964528431920
def mw516 : ℤ := 4373750403429934199341444665120
def mw517 : ℤ := 1409836630198695915481372910880
def mw518 : ℤ := 1336143777613638083382968121600
def mw519 : ℤ := 2001115844291912450117602688640
def mw520 : ℤ := 3337259621905550533500570810240
def mw521 : ℤ := 1000557922145956225058801344320
def mw522 : ℤ := 500278961072978112529400672160
def mw523 : ℤ := 5338375466197462983618173498880
def mw524 : ℤ := 618608849597029010604209223360
def mw525 : ℤ := 152844892373129102634882609600
def mw526 : ℤ := 6354045497773237820867420709600
def mw527 : ℤ := 17384572969420638343707645300
def mw528 : ℤ := 1573970124027373160736306859200
def mw529 : ℤ := -7635927624850724370494564545920
def mw530 : ℤ := 281856424763713871076320810880
def mw531 : ℤ := -14134588919468584466726794968000
def mw532 : ℤ := -22389765948741928520477482588800
def mw533 : ℤ := 11542193861083455481972962501600
def mw534 : ℤ := 1784208187902993696684557016300
def mw535 : ℤ := 75874212281680391430652600800
def mw536 : ℤ := 18942007415839992972867920621696
def mw537 : ℤ := 17831652827091722809357049344
def mw538 : ℤ := -15356454248092501811408293152000
def mw539 : ℤ := 1703128800729152857931549078400
def mw540 : ℤ := 10030145880937997172758400
def wb0 : Weights := [(0,mw0),(1,mw1),(2,mw2),(3,mw3),(4,mw4),(5,mw5),(6,mw6),(7,mw7),(8,mw8),(9,mw9),(10,mw10),(11,mw11),(12,mw12),(13,mw13),(14,mw14),(15,mw15),(16,mw16),(17,mw17),(18,mw18),(19,mw19),(20,mw20),(21,mw21),(22,mw22),(23,mw23),(24,mw24),(25,mw25),(26,mw26),(27,mw27),(28,mw28),(29,mw29),(30,mw30),(31,mw31)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r107.form),(mw1,RowTable.r379.form),(mw2,RowTable.r303.form),(mw3,RowTable.r329.form),(mw4,RowTable.r240.form),(mw5,RowTable.r134.form),(mw6,RowTable.r420.form),(mw7,RowTable.r400.form),(mw8,RowTable.r1077.form),(mw9,RowTable.r31.form),(mw10,RowTable.r17.form),(mw11,RowTable.r148.form),(mw12,RowTable.r466.form),(mw13,RowTable.r69.form),(mw14,RowTable.r169.form),(mw15,RowTable.r1078.form),(mw16,RowTable.r355.form),(mw17,RowTable.r346.form),(mw18,RowTable.r481.form),(mw19,RowTable.r345.form),(mw20,RowTable.r397.form),(mw21,RowTable.r1079.form),(mw22,RowTable.r100.form),(mw23,RowTable.r171.form),(mw24,RowTable.r407.form),(mw25,RowTable.r365.form),(mw26,RowTable.r135.form),(mw27,RowTable.r311.form),(mw28,RowTable.r1080.form),(mw29,RowTable.r443.form),(mw30,RowTable.r369.form),(mw31,RowTable.r125.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(32,mw32),(33,mw33),(34,mw34),(35,mw35),(36,mw36),(37,mw37),(38,mw38),(39,mw39),(40,mw40),(41,mw41),(42,mw42),(43,mw43),(44,mw44),(45,mw45),(46,mw46),(48,mw47),(49,mw48),(50,mw49),(51,mw13),(52,mw24),(53,mw50),(54,mw51),(55,mw52),(56,mw53),(57,mw51),(58,mw54),(59,mw55),(60,mw56),(61,mw57),(62,mw58),(63,mw59)]
def wb1q : List (ℤ × Form) := [(mw32,RowTable.r467.form),(mw33,RowTable.r371.form),(mw34,RowTable.r1082.form),(mw35,RowTable.r231.form),(mw36,RowTable.r349.form),(mw37,RowTable.r164.form),(mw38,RowTable.r98.form),(mw39,RowTable.r452.form),(mw40,RowTable.r302.form),(mw41,RowTable.r1083.form),(mw42,RowTable.r249.form),(mw43,RowTable.r214.form),(mw44,RowTable.r425.form),(mw45,RowTable.r259.form),(mw46,RowTable.r377.form),(mw47,RowTable.r1084.form),(mw48,RowTable.r188.form),(mw49,RowTable.r354.form),(mw13,RowTable.r261.form),(mw24,RowTable.r482.form),(mw50,RowTable.r471.form),(mw51,RowTable.r1085.form),(mw52,RowTable.r186.form),(mw53,RowTable.r307.form),(mw51,RowTable.r160.form),(mw54,RowTable.r203.form),(mw55,RowTable.r200.form),(mw56,RowTable.r37.form),(mw57,RowTable.r224.form),(mw58,RowTable.r454.form),(mw59,RowTable.r65.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(64,mw60),(65,mw61),(66,mw62),(67,mw63),(68,mw52),(69,mw64),(70,mw65),(71,mw66),(72,mw67),(73,mw68),(74,mw69),(75,mw70),(76,mw71),(77,mw72),(78,mw73),(79,mw74),(80,mw75),(81,mw76),(82,mw77),(83,mw78),(84,mw79),(85,mw80),(86,mw81),(87,mw82),(88,mw83),(89,mw84),(90,mw85),(91,mw86),(92,mw87),(93,mw88),(94,mw89),(95,mw90)]
def wb2q : List (ℤ × Form) := [(mw60,RowTable.r401.form),(mw61,RowTable.r84.form),(mw62,RowTable.r82.form),(mw63,RowTable.r438.form),(mw52,RowTable.r7.form),(mw64,RowTable.r170.form),(mw65,RowTable.r268.form),(mw66,RowTable.r265.form),(mw67,RowTable.r142.form),(mw68,RowTable.r108.form),(mw69,RowTable.r77.form),(mw70,RowTable.r464.form),(mw71,RowTable.r25.form),(mw72,RowTable.r218.form),(mw73,RowTable.r167.form),(mw74,RowTable.r451.form),(mw75,RowTable.r194.form),(mw76,RowTable.r21.form),(mw77,RowTable.r272.form),(mw78,RowTable.r350.form),(mw79,RowTable.r262.form),(mw80,RowTable.r331.form),(mw81,RowTable.r313.form),(mw82,RowTable.r48.form),(mw83,RowTable.r215.form),(mw84,RowTable.r34.form),(mw85,RowTable.r210.form),(mw86,RowTable.r395.form),(mw87,RowTable.r10.form),(mw88,RowTable.r449.form),(mw89,RowTable.r476.form),(mw90,RowTable.r204.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw91),(97,mw92),(98,mw93),(99,mw94),(100,mw95),(101,mw54),(102,mw96),(103,mw97),(104,mw98),(105,mw99),(106,mw100),(107,mw101),(108,mw102),(109,mw103),(110,mw104),(111,mw105),(112,mw106),(113,mw55),(114,mw107),(115,mw108),(116,mw109),(117,mw110),(118,mw111),(119,mw112),(120,mw113),(121,mw114),(122,mw115),(123,mw116),(124,mw117),(125,mw118),(126,mw119),(127,mw120)]
def wb3q : List (ℤ × Form) := [(mw91,RowTable.r45.form),(mw92,RowTable.r342.form),(mw93,RowTable.r117.form),(mw94,RowTable.r478.form),(mw95,RowTable.r480.form),(mw54,RowTable.r334.form),(mw96,RowTable.r225.form),(mw97,RowTable.r348.form),(mw98,RowTable.r66.form),(mw99,RowTable.r130.form),(mw100,RowTable.r299.form),(mw101,RowTable.r71.form),(mw102,RowTable.r137.form),(mw103,RowTable.r184.form),(mw104,RowTable.r341.form),(mw105,RowTable.r340.form),(mw106,RowTable.r306.form),(mw55,RowTable.r81.form),(mw107,RowTable.r177.form),(mw108,RowTable.r168.form),(mw109,RowTable.r68.form),(mw110,RowTable.r447.form),(mw111,RowTable.r61.form),(mw112,RowTable.r405.form),(mw113,RowTable.r320.form),(mw114,RowTable.r391.form),(mw115,RowTable.r295.form),(mw116,RowTable.r198.form),(mw117,RowTable.r257.form),(mw118,RowTable.r236.form),(mw119,RowTable.r133.form),(mw120,RowTable.r428.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(128,mw121),(129,mw122),(130,mw123),(131,mw124),(132,mw125),(133,mw126),(134,mw127),(135,mw128),(136,mw129),(137,mw130),(138,mw131),(139,mw132),(140,mw133),(141,mw134),(142,mw135),(143,mw136),(144,mw137),(145,mw138),(146,mw59),(147,mw139),(148,mw140),(149,mw141),(150,mw5),(151,mw6),(152,mw142),(153,mw143),(154,mw9),(155,mw10),(156,mw144),(157,mw60),(158,mw145),(159,mw146)]
def wb4q : List (ℤ × Form) := [(mw121,RowTable.r78.form),(mw122,RowTable.r291.form),(mw123,RowTable.r269.form),(mw124,RowTable.r106.form),(mw125,RowTable.r165.form),(mw126,RowTable.r11.form),(mw127,RowTable.r381.form),(mw128,RowTable.r97.form),(mw129,RowTable.r1.form),(mw130,RowTable.r254.form),(mw131,RowTable.r386.form),(mw132,RowTable.r163.form),(mw133,RowTable.r52.form),(mw134,RowTable.r314.form),(mw135,RowTable.r101.form),(mw136,RowTable.r2.form),(mw137,RowTable.r172.form),(mw138,RowTable.r235.form),(mw59,RowTable.r343.form),(mw139,RowTable.r20.form),(mw140,RowTable.r5.form),(mw141,RowTable.r364.form),(mw5,RowTable.r457.form),(mw6,RowTable.r1088.form),(mw142,RowTable.r1089.form),(mw143,RowTable.r1090.form),(mw9,RowTable.r1091.form),(mw10,RowTable.r1092.form),(mw144,RowTable.r1093.form),(mw60,RowTable.r30.form),(mw145,RowTable.r1094.form),(mw146,RowTable.r1095.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(160,mw14),(161,mw15),(162,mw147),(163,mw148),(164,mw149),(165,mw19),(166,mw20),(167,mw150),(168,mw151),(169,mw152),(170,mw23),(171,mw25),(172,mw153),(173,mw154),(174,mw155),(175,mw156),(176,mw157),(177,mw158),(178,mw31),(179,mw159),(180,mw32),(181,mw33),(182,mw160),(183,mw161),(184,mw162),(185,mw37),(186,mw38),(187,mw163),(188,mw164),(189,mw165),(190,mw166),(191,mw167)]
def wb5q : List (ℤ × Form) := [(mw14,RowTable.r1096.form),(mw15,RowTable.r1097.form),(mw147,RowTable.r1098.form),(mw148,RowTable.r1099.form),(mw149,RowTable.r1206.form),(mw19,RowTable.r1285.form),(mw20,RowTable.r1252.form),(mw150,RowTable.r1130.form),(mw151,RowTable.r105.form),(mw152,RowTable.r1165.form),(mw23,RowTable.r1832.form),(mw25,RowTable.r1207.form),(mw153,RowTable.r1286.form),(mw154,RowTable.r1253.form),(mw155,RowTable.r1131.form),(mw156,RowTable.r1166.form),(mw157,RowTable.r1833.form),(mw158,RowTable.r1208.form),(mw31,RowTable.r1287.form),(mw159,RowTable.r6.form),(mw32,RowTable.r1254.form),(mw33,RowTable.r1132.form),(mw160,RowTable.r1167.form),(mw161,RowTable.r1834.form),(mw162,RowTable.r1209.form),(mw37,RowTable.r1288.form),(mw38,RowTable.r1255.form),(mw163,RowTable.r1133.form),(mw164,RowTable.r1168.form),(mw165,RowTable.r1835.form),(mw166,RowTable.r408.form),(mw167,RowTable.r1202.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(192,mw168),(193,mw41),(194,mw42),(195,mw43),(196,mw44),(197,mw45),(199,mw47),(200,mw48),(201,mw64),(202,mw169),(203,mw49),(204,mw13),(205,mw24),(206,mw50),(207,mw51),(208,mw52),(209,mw53),(210,mw54),(211,mw55),(212,mw65),(213,mw56),(214,mw57),(215,mw58),(216,mw59),(217,mw60),(218,mw61),(219,mw62),(220,mw63),(221,mw64),(222,mw65),(223,mw42)]
def wb6q : List (ℤ × Form) := [(mw168,RowTable.r1281.form),(mw41,RowTable.r1248.form),(mw42,RowTable.r1126.form),(mw43,RowTable.r1161.form),(mw44,RowTable.r1836.form),(mw45,RowTable.r1203.form),(mw47,RowTable.r1249.form),(mw48,RowTable.r1127.form),(mw64,RowTable.r24.form),(mw169,RowTable.r1162.form),(mw49,RowTable.r1837.form),(mw13,RowTable.r1204.form),(mw24,RowTable.r1283.form),(mw50,RowTable.r1250.form),(mw51,RowTable.r1128.form),(mw52,RowTable.r1163.form),(mw53,RowTable.r1838.form),(mw54,RowTable.r1205.form),(mw55,RowTable.r1284.form),(mw65,RowTable.r176.form),(mw56,RowTable.r1251.form),(mw57,RowTable.r1129.form),(mw58,RowTable.r1164.form),(mw59,RowTable.r1839.form),(mw60,RowTable.r1210.form),(mw61,RowTable.r1289.form),(mw62,RowTable.r1256.form),(mw63,RowTable.r1134.form),(mw64,RowTable.r1169.form),(mw65,RowTable.r1840.form),(mw42,RowTable.r461.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(224,mw170),(225,mw171),(226,mw67),(227,mw68),(228,mw69),(229,mw70),(230,mw71),(231,mw72),(232,mw73),(233,mw172),(234,mw75),(235,mw173),(236,mw76),(237,mw77),(238,mw78),(239,mw79),(240,mw80),(241,mw81),(242,mw82),(243,mw83),(244,mw84),(245,mw86),(246,mw68),(247,mw87),(248,mw174),(249,mw175),(250,mw91),(251,mw92),(252,mw93),(253,mw94),(254,mw95),(255,mw96)]
def wb7q : List (ℤ × Form) := [(mw170,RowTable.r287.form),(mw171,RowTable.r1211.form),(mw67,RowTable.r1290.form),(mw68,RowTable.r1257.form),(mw69,RowTable.r1135.form),(mw70,RowTable.r1170.form),(mw71,RowTable.r1841.form),(mw72,RowTable.r1212.form),(mw73,RowTable.r1291.form),(mw172,RowTable.r1258.form),(mw75,RowTable.r1136.form),(mw173,RowTable.r380.form),(mw76,RowTable.r1171.form),(mw77,RowTable.r1842.form),(mw78,RowTable.r1213.form),(mw79,RowTable.r1292.form),(mw80,RowTable.r1259.form),(mw81,RowTable.r1137.form),(mw82,RowTable.r1172.form),(mw83,RowTable.r1843.form),(mw84,RowTable.r1191.form),(mw86,RowTable.r1237.form),(mw68,RowTable.r179.form),(mw87,RowTable.r1115.form),(mw174,RowTable.r1109.form),(mw175,RowTable.r1218.form),(mw91,RowTable.r1297.form),(mw92,RowTable.r1264.form),(mw93,RowTable.r1142.form),(mw94,RowTable.r1177.form),(mw95,RowTable.r1844.form),(mw96,RowTable.r1219.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(256,mw97),(257,mw69),(258,mw98),(259,mw99),(260,mw100),(261,mw101),(262,mw102),(263,mw103),(264,mw104),(265,mw105),(266,mw176),(267,mw177),(268,mw178),(269,mw109),(270,mw110),(271,mw111),(272,mw112),(273,mw113),(274,mw114),(275,mw115),(276,mw116),(277,mw118),(278,mw119),(279,mw179),(280,mw120),(281,mw121),(282,mw180),(283,mw181),(284,mw182),(285,mw124),(286,mw125),(287,mw126)]
def wb8q : List (ℤ × Form) := [(mw97,RowTable.r1298.form),(mw69,RowTable.r383.form),(mw98,RowTable.r1265.form),(mw99,RowTable.r1143.form),(mw100,RowTable.r1178.form),(mw101,RowTable.r1845.form),(mw102,RowTable.r1220.form),(mw103,RowTable.r1299.form),(mw104,RowTable.r1266.form),(mw105,RowTable.r1144.form),(mw176,RowTable.r1179.form),(mw177,RowTable.r1846.form),(mw178,RowTable.r378.form),(mw109,RowTable.r1221.form),(mw110,RowTable.r1300.form),(mw111,RowTable.r1267.form),(mw112,RowTable.r1145.form),(mw113,RowTable.r1180.form),(mw114,RowTable.r1847.form),(mw115,RowTable.r1214.form),(mw116,RowTable.r1293.form),(mw118,RowTable.r1260.form),(mw119,RowTable.r1138.form),(mw179,RowTable.r297.form),(mw120,RowTable.r1173.form),(mw121,RowTable.r1848.form),(mw180,RowTable.r1215.form),(mw181,RowTable.r1294.form),(mw182,RowTable.r1261.form),(mw124,RowTable.r1139.form),(mw125,RowTable.r1174.form),(mw126,RowTable.r1849.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(288,mw127),(289,mw129),(290,mw71),(291,mw130),(292,mw131),(293,mw132),(294,mw133),(295,mw134),(296,mw135),(297,mw136),(298,mw137),(299,mw183),(300,mw184),(301,mw72),(302,mw138),(303,mw139),(304,mw140),(305,mw141),(306,mw5),(307,mw6),(308,mw142),(309,mw143),(310,mw9),(311,mw10),(312,mw185),(313,mw144),(314,mw145),(315,mw146),(316,mw14),(317,mw15),(318,mw147),(319,mw148)]
def wb9q : List (ℤ × Form) := [(mw127,RowTable.r1216.form),(mw129,RowTable.r1295.form),(mw71,RowTable.r22.form),(mw130,RowTable.r1262.form),(mw131,RowTable.r1140.form),(mw132,RowTable.r1175.form),(mw133,RowTable.r1850.form),(mw134,RowTable.r1217.form),(mw135,RowTable.r1296.form),(mw136,RowTable.r1263.form),(mw137,RowTable.r1141.form),(mw183,RowTable.r1176.form),(mw184,RowTable.r1851.form),(mw72,RowTable.r122.form),(mw138,RowTable.r1222.form),(mw139,RowTable.r1301.form),(mw140,RowTable.r1268.form),(mw141,RowTable.r1146.form),(mw5,RowTable.r1181.form),(mw6,RowTable.r1852.form),(mw142,RowTable.r1223.form),(mw143,RowTable.r1302.form),(mw9,RowTable.r1269.form),(mw10,RowTable.r1147.form),(mw185,RowTable.r368.form),(mw144,RowTable.r1182.form),(mw145,RowTable.r1853.form),(mw146,RowTable.r1224.form),(mw14,RowTable.r1303.form),(mw15,RowTable.r1270.form),(mw147,RowTable.r1148.form),(mw148,RowTable.r1183.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(320,mw149),(321,mw19),(322,mw20),(323,mw186),(324,mw187),(325,mw152),(326,mw23),(327,mw25),(328,mw153),(329,mw154),(330,mw155),(331,mw156),(332,mw157),(333,mw158),(334,mw43),(335,mw76),(336,mw31),(337,mw32),(338,mw33),(339,mw188),(340,mw189),(341,mw37),(342,mw38),(343,mw163),(344,mw164),(345,mw165),(346,mw77),(347,mw190),(348,mw191),(349,mw192),(350,mw193),(351,mw194)]
def wb10q : List (ℤ × Form) := [(mw149,RowTable.r1854.form),(mw19,RowTable.r1225.form),(mw20,RowTable.r1304.form),(mw186,RowTable.r1065.form),(mw187,RowTable.r1271.form),(mw152,RowTable.r1149.form),(mw23,RowTable.r1184.form),(mw25,RowTable.r1855.form),(mw153,RowTable.r1192.form),(mw154,RowTable.r1238.form),(mw155,RowTable.r1116.form),(mw156,RowTable.r1110.form),(mw157,RowTable.r1107.form),(mw158,RowTable.r1196.form),(mw43,RowTable.r412.form),(mw76,RowTable.r440.form),(mw31,RowTable.r1275.form),(mw32,RowTable.r1242.form),(mw33,RowTable.r1120.form),(mw188,RowTable.r1155.form),(mw189,RowTable.r1856.form),(mw37,RowTable.r1197.form),(mw38,RowTable.r1276.form),(mw163,RowTable.r1243.form),(mw164,RowTable.r1121.form),(mw165,RowTable.r1156.form),(mw77,RowTable.r388.form),(mw190,RowTable.r1857.form),(mw191,RowTable.r1198.form),(mw192,RowTable.r1277.form),(mw193,RowTable.r1244.form),(mw194,RowTable.r1122.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(352,mw195),(353,mw196),(354,mw197),(355,mw198),(356,mw199),(357,mw200),(358,mw201),(359,mw202),(360,mw203),(361,mw204),(362,mw205),(363,mw206),(364,mw207),(365,mw208),(366,mw209),(367,mw210),(368,mw211),(369,mw192),(370,mw212),(371,mw194),(372,mw213),(373,mw197),(374,mw214),(375,mw199),(376,mw215),(377,mw202),(378,mw203),(379,mw216),(380,mw217),(381,mw218),(383,mw209)]
def wb11q : List (ℤ × Form) := [(mw195,RowTable.r1157.form),(mw196,RowTable.r1858.form),(mw197,RowTable.r1193.form),(mw198,RowTable.r1272.form),(mw199,RowTable.r1239.form),(mw200,RowTable.r483.form),(mw201,RowTable.r1117.form),(mw202,RowTable.r1152.form),(mw203,RowTable.r1859.form),(mw204,RowTable.r1194.form),(mw205,RowTable.r1273.form),(mw206,RowTable.r1240.form),(mw207,RowTable.r1118.form),(mw208,RowTable.r1153.form),(mw209,RowTable.r1860.form),(mw210,RowTable.r1195.form),(mw211,RowTable.r475.form),(mw192,RowTable.r1274.form),(mw212,RowTable.r1241.form),(mw194,RowTable.r1119.form),(mw213,RowTable.r1154.form),(mw197,RowTable.r1861.form),(mw214,RowTable.r1199.form),(mw199,RowTable.r1278.form),(mw215,RowTable.r1245.form),(mw202,RowTable.r1123.form),(mw203,RowTable.r1158.form),(mw216,RowTable.r263.form),(mw217,RowTable.r1862.form),(mw218,RowTable.r1200.form),(mw209,RowTable.r1246.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(384,mw210),(385,mw192),(386,mw212),(387,mw194),(388,mw213),(389,mw196),(390,mw219),(391,mw197),(392,mw214),(393,mw199),(394,mw215),(395,mw202),(396,mw203),(397,mw217),(398,mw218),(399,mw220),(400,mw84),(401,mw86),(402,mw87),(403,mw221),(404,mw222),(405,mw223),(406,mw91),(407,mw92),(408,mw224),(409,mw225),(410,mw94),(411,mw95),(412,mw226),(413,mw227),(414,mw228),(415,mw98)]
def wb12q : List (ℤ × Form) := [(mw210,RowTable.r1124.form),(mw192,RowTable.r1159.form),(mw212,RowTable.r1863.form),(mw194,RowTable.r1201.form),(mw213,RowTable.r1280.form),(mw196,RowTable.r1247.form),(mw219,RowTable.r1066.form),(mw197,RowTable.r1125.form),(mw214,RowTable.r1160.form),(mw199,RowTable.r1864.form),(mw215,RowTable.r1190.form),(mw202,RowTable.r1236.form),(mw203,RowTable.r1114.form),(mw217,RowTable.r1108.form),(mw218,RowTable.r1106.form),(mw220,RowTable.r410.form),(mw84,RowTable.r317.form),(mw86,RowTable.r104.form),(mw87,RowTable.r207.form),(mw221,RowTable.r1063.form),(mw222,RowTable.r418.form),(mw223,RowTable.r1067.form),(mw91,RowTable.r437.form),(mw92,RowTable.r309.form),(mw224,RowTable.r301.form),(mw225,RowTable.r465.form),(mw94,RowTable.r361.form),(mw95,RowTable.r1068.form),(mw226,RowTable.r233.form),(mw227,RowTable.r390.form),(mw228,RowTable.r18.form),(mw98,RowTable.r62.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(416,mw99),(417,mw229),(418,mw230),(419,mw103),(420,mw104),(421,mw105),(422,mw231),(423,mw232),(424,mw233),(426,mw110),(427,mw234),(428,mw235),(429,mw112),(430,mw113),(431,mw236),(432,mw237),(433,mw116),(434,mw118),(435,mw238),(436,mw47),(437,mw239),(438,mw240),(439,mw241),(440,mw242),(441,mw124),(442,mw125),(443,mw243),(444,mw244),(445,mw129),(446,mw130),(447,mw245)]
def wb13q : List (ℤ × Form) := [(mw99,RowTable.r80.form),(mw229,RowTable.r374.form),(mw230,RowTable.r1069.form),(mw103,RowTable.r111.form),(mw104,RowTable.r38.form),(mw105,RowTable.r256.form),(mw231,RowTable.r212.form),(mw232,RowTable.r209.form),(mw233,RowTable.r1071.form),(mw110,RowTable.r288.form),(mw234,RowTable.r245.form),(mw235,RowTable.r223.form),(mw112,RowTable.r363.form),(mw113,RowTable.r402.form),(mw236,RowTable.r1072.form),(mw237,RowTable.r367.form),(mw116,RowTable.r75.form),(mw118,RowTable.r131.form),(mw238,RowTable.r248.form),(mw47,RowTable.r29.form),(mw239,RowTable.r362.form),(mw240,RowTable.r1073.form),(mw241,RowTable.r153.form),(mw242,RowTable.r305.form),(mw124,RowTable.r178.form),(mw125,RowTable.r190.form),(mw243,RowTable.r462.form),(mw244,RowTable.r1074.form),(mw129,RowTable.r182.form),(mw130,RowTable.r292.form),(mw245,RowTable.r473.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(448,mw246),(449,mw247),(450,mw133),(451,mw134),(452,mw248),(453,mw249),(454,mw250),(455,mw251),(456,mw138),(457,mw139),(458,mw252),(459,mw252),(464,mw252),(466,mw253),(468,mw254),(469,mw255),(470,mw256),(471,mw257),(472,mw258),(473,mw259),(474,mw260),(475,mw258),(476,mw261),(477,mw262),(478,mw254),(479,mw263)]
def wb14q : List (ℤ × Form) := [(mw246,RowTable.r159.form),(mw247,RowTable.r389.form),(mw133,RowTable.r64.form),(mw134,RowTable.r1075.form),(mw248,RowTable.r258.form),(mw249,RowTable.r285.form),(mw250,RowTable.r315.form),(mw251,RowTable.r445.form),(mw138,RowTable.r450.form),(mw139,RowTable.r1076.form),(mw252,RowTable.r1865.form),(mw252,RowTable.r1866.form),(mw252,RowTable.r16.form),(mw253,RowTable.r202.form),(mw254,RowTable.r458.form),(mw255,RowTable.r434.form),(mw256,RowTable.r1231.form),(mw257,RowTable.r1043.form),(mw258,RowTable.r436.form),(mw259,RowTable.r319.form),(mw260,RowTable.r119.form),(mw258,RowTable.r208.form),(mw261,RowTable.r281.form),(mw262,RowTable.r351.form),(mw254,RowTable.r109.form),(mw263,RowTable.r278.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(480,mw264),(481,mw265),(482,mw266),(483,mw267),(484,mw268),(485,mw269),(486,mw270),(487,mw265),(488,mw267),(489,mw271),(490,mw268),(491,mw272),(492,mw265),(493,mw268),(494,mw273),(495,mw255),(496,mw274),(497,mw254),(498,mw275),(499,mw276),(500,mw277),(501,mw278),(502,mw279),(503,mw280),(504,mw281),(505,mw282),(506,mw283),(507,mw284),(508,mw285),(509,mw277),(510,mw286),(511,mw287)]
def wb15q : List (ℤ × Form) := [(mw264,RowTable.r26.form),(mw265,RowTable.r1227.form),(mw266,RowTable.r57.form),(mw267,RowTable.r415.form),(mw268,RowTable.r205.form),(mw269,RowTable.r87.form),(mw270,RowTable.r252.form),(mw265,RowTable.r413.form),(mw267,RowTable.r49.form),(mw271,RowTable.r373.form),(mw268,RowTable.r94.form),(mw272,RowTable.r356.form),(mw265,RowTable.r477.form),(mw268,RowTable.r241.form),(mw273,RowTable.r316.form),(mw255,RowTable.r392.form),(mw274,RowTable.r85.form),(mw254,RowTable.r183.form),(mw275,RowTable.r335.form),(mw276,RowTable.r195.form),(mw277,RowTable.r323.form),(mw278,RowTable.r99.form),(mw279,RowTable.r333.form),(mw280,RowTable.r216.form),(mw281,RowTable.r102.form),(mw282,RowTable.r375.form),(mw283,RowTable.r76.form),(mw284,RowTable.r1228.form),(mw285,RowTable.r199.form),(mw277,RowTable.r274.form),(mw286,RowTable.r143.form),(mw287,RowTable.r271.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(512,mw288),(513,mw289),(514,mw286),(515,mw287),(516,mw283),(517,mw289),(518,mw254),(519,mw287),(520,mw285),(521,mw277),(522,mw280),(523,mw290),(524,mw281),(525,mw291),(526,mw277),(527,mw281),(528,mw292),(529,mw293),(530,mw294),(531,mw295),(532,mw296),(533,mw297),(534,mw298),(535,mw299),(536,mw300),(537,mw301),(538,mw302),(539,mw303),(540,mw304),(541,mw305),(542,mw300),(543,mw306)]
def wb16q : List (ℤ × Form) := [(mw288,RowTable.r83.form),(mw289,RowTable.r330.form),(mw286,RowTable.r90.form),(mw287,RowTable.r201.form),(mw283,RowTable.r213.form),(mw289,RowTable.r40.form),(mw254,RowTable.r251.form),(mw287,RowTable.r336.form),(mw285,RowTable.r206.form),(mw277,RowTable.r229.form),(mw280,RowTable.r358.form),(mw290,RowTable.r419.form),(mw281,RowTable.r173.form),(mw291,RowTable.r35.form),(mw277,RowTable.r406.form),(mw281,RowTable.r1230.form),(mw292,RowTable.r280.form),(mw293,RowTable.r112.form),(mw294,RowTable.r44.form),(mw295,RowTable.r56.form),(mw296,RowTable.r385.form),(mw297,RowTable.r468.form),(mw298,RowTable.r1226.form),(mw299,RowTable.r96.form),(mw300,RowTable.r270.form),(mw301,RowTable.r232.form),(mw302,RowTable.r39.form),(mw303,RowTable.r174.form),(mw304,RowTable.r46.form),(mw305,RowTable.r1229.form),(mw300,RowTable.r157.form),(mw306,RowTable.r359.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(544,mw303),(545,mw305),(546,mw306),(547,mw307),(548,mw299),(549,mw308),(550,mw302),(551,mw273),(552,mw309),(553,mw299),(554,mw302),(555,mw310),(556,mw259),(557,mw311),(558,mw312),(559,mw257),(560,mw258),(561,mw313),(562,mw255),(563,mw314),(564,mw260),(565,mw312),(566,mw315),(567,mw258),(568,mw316),(569,mw317),(570,mw318),(571,mw314),(572,mw260),(574,mw319)]
def wb17q : List (ℤ × Form) := [(mw303,RowTable.r33.form),(mw305,RowTable.r126.form),(mw306,RowTable.r91.form),(mw307,RowTable.r1150.form),(mw299,RowTable.r211.form),(mw308,RowTable.r474.form),(mw302,RowTable.r239.form),(mw273,RowTable.r55.form),(mw309,RowTable.r325.form),(mw299,RowTable.r27.form),(mw302,RowTable.r1185.form),(mw310,RowTable.r337.form),(mw259,RowTable.r417.form),(mw311,RowTable.r197.form),(mw312,RowTable.r253.form),(mw257,RowTable.r414.form),(mw258,RowTable.r1111.form),(mw313,RowTable.r433.form),(mw255,RowTable.r155.form),(mw314,RowTable.r50.form),(mw260,RowTable.r455.form),(mw312,RowTable.r58.form),(mw315,RowTable.r144.form),(mw258,RowTable.r1086.form),(mw316,RowTable.r456.form),(mw317,RowTable.r432.form),(mw318,RowTable.r192.form),(mw314,RowTable.r459.form),(mw260,RowTable.r86.form),(mw319,RowTable.r4.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(577,mw320),(578,mw320),(579,mw320),(580,mw321),(581,mw322),(582,mw321),(583,mw323),(584,mw324),(585,mw325),(586,mw321),(587,mw326),(588,mw321),(589,mw321),(590,mw321),(591,mw322),(592,mw321),(593,mw327),(594,mw328),(595,mw324),(596,mw329),(597,mw321),(598,mw321),(599,mw330),(600,mw321),(601,mw321),(602,mw321),(603,mw322),(604,mw321),(605,mw331),(606,mw332),(607,mw324)]
def wb18q : List (ℤ × Form) := [(mw320,RowTable.r1872.form),(mw320,RowTable.r1873.form),(mw320,RowTable.r1874.form),(mw321,RowTable.r1875.form),(mw322,RowTable.r1876.form),(mw321,RowTable.r1877.form),(mw323,RowTable.r1878.form),(mw324,RowTable.r1879.form),(mw325,RowTable.r1880.form),(mw321,RowTable.r1881.form),(mw326,RowTable.r1882.form),(mw321,RowTable.r1883.form),(mw321,RowTable.r1314.form),(mw321,RowTable.r1321.form),(mw322,RowTable.r1327.form),(mw321,RowTable.r1334.form),(mw327,RowTable.r1233.form),(mw328,RowTable.r1112.form),(mw324,RowTable.r1330.form),(mw329,RowTable.r1355.form),(mw321,RowTable.r1340.form),(mw321,RowTable.r1347.form),(mw330,RowTable.r1884.form),(mw321,RowTable.r1885.form),(mw321,RowTable.r1886.form),(mw321,RowTable.r1887.form),(mw322,RowTable.r1888.form),(mw321,RowTable.r1889.form),(mw331,RowTable.r1890.form),(mw332,RowTable.r1891.form),(mw324,RowTable.r1892.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(608,mw331),(609,mw321),(610,mw321),(611,mw333),(612,mw321),(613,mw321),(614,mw322),(615,mw321),(616,mw334),(617,mw321),(618,mw335),(619,mw321),(620,mw322),(621,mw321),(622,mw336),(623,mw321),(624,mw337),(625,mw321),(626,mw338),(627,mw321),(628,mw338),(629,mw321),(630,mw338),(631,mw321),(632,mw338),(633,mw321),(634,mw338),(635,mw339),(636,mw321),(637,mw321),(638,mw338),(639,mw320)]
def wb19q : List (ℤ × Form) := [(mw331,RowTable.r1893.form),(mw321,RowTable.r1894.form),(mw321,RowTable.r1895.form),(mw333,RowTable.r1896.form),(mw321,RowTable.r1897.form),(mw321,RowTable.r286.form),(mw322,RowTable.r430.form),(mw321,RowTable.r79.form),(mw334,RowTable.r435.form),(mw321,RowTable.r411.form),(mw335,RowTable.r145.form),(mw321,RowTable.r42.form),(mw322,RowTable.r421.form),(mw321,RowTable.r403.form),(mw336,RowTable.r289.form),(mw321,RowTable.r166.form),(mw337,RowTable.r234.form),(mw321,RowTable.r446.form),(mw338,RowTable.r180.form),(mw321,RowTable.r1044.form),(mw338,RowTable.r128.form),(mw321,RowTable.r1046.form),(mw338,RowTable.r1045.form),(mw321,RowTable.r1048.form),(mw338,RowTable.r1047.form),(mw321,RowTable.r1050.form),(mw338,RowTable.r1049.form),(mw339,RowTable.r1054.form),(mw321,RowTable.r1055.form),(mw321,RowTable.r1052.form),(mw338,RowTable.r1051.form),(mw320,RowTable.r54.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(640,mw340),(657,mw341),(659,mw342),(660,mw343),(661,mw344)]
def wb20q : List (ℤ × Form) := [(mw340,RowTable.r1898.form),(mw341,RowTable.r1309.form),(mw342,RowTable.r1348.form),(mw343,RowTable.r1908.form),(mw344,RowTable.r1909.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(707,mw345)]
def wb21q : List (ℤ × Form) := [(mw345,RowTable.r1927.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(768,mw346),(769,mw347),(771,mw348),(772,mw349),(773,mw350),(774,mw351),(775,mw352),(776,mw353),(777,mw354),(778,mw355),(779,mw356),(780,mw357),(781,mw358),(782,mw359),(783,mw360),(784,mw361),(785,mw362),(786,mw363),(787,mw364),(788,mw365),(789,mw366),(790,mw367),(791,mw352),(792,mw368),(793,mw369),(794,mw370),(795,mw371),(796,mw372),(797,mw373),(798,mw374),(799,mw375)]
def wb22q : List (ℤ × Form) := [(mw346,RowTable.r67.form),(mw347,RowTable.r326.form),(mw348,RowTable.r372.form),(mw349,RowTable.r132.form),(mw350,RowTable.r282.form),(mw351,RowTable.r89.form),(mw352,RowTable.r1058.form),(mw353,RowTable.r95.form),(mw354,RowTable.r283.form),(mw355,RowTable.r150.form),(mw356,RowTable.r72.form),(mw357,RowTable.r149.form),(mw358,RowTable.r242.form),(mw359,RowTable.r1059.form),(mw360,RowTable.r121.form),(mw361,RowTable.r32.form),(mw362,RowTable.r63.form),(mw363,RowTable.r12.form),(mw364,RowTable.r154.form),(mw365,RowTable.r1060.form),(mw366,RowTable.r28.form),(mw367,RowTable.r347.form),(mw352,RowTable.r1056.form),(mw368,RowTable.r123.form),(mw369,RowTable.r152.form),(mw370,RowTable.r124.form),(mw371,RowTable.r1061.form),(mw372,RowTable.r60.form),(mw373,RowTable.r327.form),(mw374,RowTable.r442.form),(mw375,RowTable.r273.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(800,mw376),(801,mw377),(802,mw378),(803,mw379),(804,mw380),(807,mw381),(810,mw382),(811,mw383),(812,mw384),(813,mw384),(817,mw385),(818,mw386),(819,mw386),(820,mw387),(821,mw388),(822,mw387),(823,mw387),(828,mw389),(829,mw390),(830,mw391),(831,mw392)]
def wb23q : List (ℤ × Form) := [(mw376,RowTable.r277.form),(mw377,RowTable.r185.form),(mw378,RowTable.r227.form),(mw379,RowTable.r1057.form),(mw380,RowTable.r1950.form),(mw381,RowTable.r1953.form),(mw382,RowTable.r1956.form),(mw383,RowTable.r1957.form),(mw384,RowTable.r1958.form),(mw384,RowTable.r1959.form),(mw385,RowTable.r1963.form),(mw386,RowTable.r1964.form),(mw386,RowTable.r1965.form),(mw387,RowTable.r1313.form),(mw388,RowTable.r1320.form),(mw387,RowTable.r1326.form),(mw387,RowTable.r1333.form),(mw389,RowTable.r1339.form),(mw390,RowTable.r1346.form),(mw391,RowTable.r1966.form),(mw392,RowTable.r1967.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(832,mw393),(833,mw394),(834,mw395),(835,mw393),(840,mw396),(841,mw397),(842,mw398),(843,mw396),(844,mw399),(845,mw400),(846,mw400),(850,mw401),(851,mw402),(852,mw402),(856,mw403),(857,mw403),(858,mw403),(859,mw403),(860,mw403),(861,mw403),(862,mw403),(863,mw403)]
def wb24q : List (ℤ × Form) := [(mw393,RowTable.r1968.form),(mw394,RowTable.r1969.form),(mw395,RowTable.r1970.form),(mw393,RowTable.r1971.form),(mw396,RowTable.r1976.form),(mw397,RowTable.r1977.form),(mw398,RowTable.r1978.form),(mw396,RowTable.r1979.form),(mw399,RowTable.r53.form),(mw400,RowTable.r312.form),(mw400,RowTable.r463.form),(mw401,RowTable.r127.form),(mw402,RowTable.r429.form),(mw402,RowTable.r439.form),(mw403,RowTable.r187.form),(mw403,RowTable.r226.form),(mw403,RowTable.r250.form),(mw403,RowTable.r360.form),(mw403,RowTable.r228.form),(mw403,RowTable.r396.form),(mw403,RowTable.r136.form),(mw403,RowTable.r338.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(864,mw403),(865,mw403),(866,mw404),(867,mw404),(868,mw403),(869,mw403)]
def wb25q : List (ℤ × Form) := [(mw403,RowTable.r339.form),(mw403,RowTable.r14.form),(mw404,RowTable.r118.form),(mw404,RowTable.r264.form),(mw403,RowTable.r479.form),(mw403,RowTable.r161.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(982,mw405),(984,mw406),(985,mw407),(986,mw408),(988,mw408),(991,mw409)]
def wb26q : List (ℤ × Form) := [(mw405,RowTable.r2054.form),(mw406,RowTable.r2056.form),(mw407,RowTable.r2057.form),(mw408,RowTable.r2058.form),(mw408,RowTable.r2060.form),(mw409,RowTable.r2063.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(992,mw410),(993,mw411),(995,mw411),(996,mw412),(998,mw413),(999,mw414),(1000,mw415),(1002,mw415),(1005,mw416),(1006,mw417),(1007,mw411),(1009,mw411),(1010,mw418),(1012,mw419),(1013,mw420),(1014,mw421),(1016,mw419),(1019,mw409),(1020,mw422),(1021,mw423),(1023,mw424)]
def wb27q : List (ℤ × Form) := [(mw410,RowTable.r2064.form),(mw411,RowTable.r2065.form),(mw411,RowTable.r2067.form),(mw412,RowTable.r2068.form),(mw413,RowTable.r2070.form),(mw414,RowTable.r2071.form),(mw415,RowTable.r2072.form),(mw415,RowTable.r2074.form),(mw416,RowTable.r2077.form),(mw417,RowTable.r2078.form),(mw411,RowTable.r2079.form),(mw411,RowTable.r2081.form),(mw418,RowTable.r2082.form),(mw419,RowTable.r2084.form),(mw420,RowTable.r2085.form),(mw421,RowTable.r2086.form),(mw419,RowTable.r2088.form),(mw409,RowTable.r2091.form),(mw422,RowTable.r2092.form),(mw423,RowTable.r2093.form),(mw424,RowTable.r2095.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(1024,mw425),(1026,mw426),(1027,mw427),(1028,mw428),(1030,mw426),(1033,mw416),(1034,mw429),(1035,mw423),(1037,mw424),(1038,mw418),(1040,mw419),(1041,mw430),(1044,mw419),(1047,mw409),(1048,mw431),(1051,mw424),(1052,mw425),(1054,mw426),(1055,mw432)]
def wb28q : List (ℤ × Form) := [(mw425,RowTable.r2096.form),(mw426,RowTable.r2098.form),(mw427,RowTable.r2099.form),(mw428,RowTable.r2100.form),(mw426,RowTable.r2102.form),(mw416,RowTable.r2105.form),(mw429,RowTable.r2106.form),(mw423,RowTable.r2107.form),(mw424,RowTable.r2109.form),(mw418,RowTable.r2110.form),(mw419,RowTable.r2112.form),(mw430,RowTable.r2113.form),(mw419,RowTable.r2116.form),(mw409,RowTable.r2119.form),(mw431,RowTable.r2120.form),(mw424,RowTable.r2123.form),(mw425,RowTable.r2124.form),(mw426,RowTable.r2126.form),(mw432,RowTable.r2127.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(1058,mw426),(1061,mw416),(1062,mw433),(1065,mw424),(1066,mw434),(1068,mw435),(1070,mw435),(1073,mw434),(1074,mw436),(1075,mw435),(1077,mw435),(1080,mw434),(1082,mw435),(1084,mw435)]
def wb29q : List (ℤ × Form) := [(mw426,RowTable.r2130.form),(mw416,RowTable.r2133.form),(mw433,RowTable.r2134.form),(mw424,RowTable.r2137.form),(mw434,RowTable.r2138.form),(mw435,RowTable.r2140.form),(mw435,RowTable.r2142.form),(mw434,RowTable.r2144.form),(mw436,RowTable.r2145.form),(mw435,RowTable.r2146.form),(mw435,RowTable.r2148.form),(mw434,RowTable.r2150.form),(mw435,RowTable.r2152.form),(mw435,RowTable.r2154.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(1088,mw434),(1089,mw436),(1090,mw435),(1092,mw435),(1096,mw434),(1098,mw435),(1100,mw435),(1104,mw434),(1105,mw436),(1106,mw435),(1108,mw435),(1112,mw434),(1114,mw435),(1116,mw435)]
def wb30q : List (ℤ × Form) := [(mw434,RowTable.r2157.form),(mw436,RowTable.r2158.form),(mw435,RowTable.r2159.form),(mw435,RowTable.r2161.form),(mw434,RowTable.r2164.form),(mw435,RowTable.r2166.form),(mw435,RowTable.r2168.form),(mw434,RowTable.r2171.form),(mw436,RowTable.r2172.form),(mw435,RowTable.r2173.form),(mw435,RowTable.r2175.form),(mw434,RowTable.r2178.form),(mw435,RowTable.r2180.form),(mw435,RowTable.r2182.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(1120,mw434),(1121,mw436),(1122,mw435),(1124,mw435),(1128,mw434),(1130,mw435),(1132,mw435),(1136,mw434),(1137,mw436),(1138,mw435),(1140,mw435),(1144,mw434),(1146,mw435),(1148,mw435),(1151,mw434)]
def wb31q : List (ℤ × Form) := [(mw434,RowTable.r2185.form),(mw436,RowTable.r2186.form),(mw435,RowTable.r2187.form),(mw435,RowTable.r2189.form),(mw434,RowTable.r2192.form),(mw435,RowTable.r2194.form),(mw435,RowTable.r2196.form),(mw434,RowTable.r2199.form),(mw436,RowTable.r2200.form),(mw435,RowTable.r2201.form),(mw435,RowTable.r2203.form),(mw434,RowTable.r2206.form),(mw435,RowTable.r2208.form),(mw435,RowTable.r2210.form),(mw434,RowTable.r2213.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(1152,mw436),(1153,mw435),(1155,mw435),(1158,mw434),(1159,mw435),(1160,mw403),(1162,mw404),(1163,mw434),(1164,mw437),(1167,mw404),(1168,mw438),(1169,mw439),(1170,mw440),(1171,mw441),(1173,mw442),(1174,mw443),(1176,mw444),(1177,mw434),(1179,mw445),(1181,mw446),(1182,mw447),(1183,mw448)]
def wb32q : List (ℤ × Form) := [(mw436,RowTable.r2214.form),(mw435,RowTable.r2215.form),(mw435,RowTable.r2217.form),(mw434,RowTable.r2220.form),(mw435,RowTable.r2221.form),(mw403,RowTable.r2222.form),(mw404,RowTable.r2224.form),(mw434,RowTable.r2225.form),(mw437,RowTable.r2226.form),(mw404,RowTable.r2229.form),(mw438,RowTable.r2230.form),(mw439,RowTable.r2231.form),(mw440,RowTable.r2232.form),(mw441,RowTable.r2233.form),(mw442,RowTable.r2235.form),(mw443,RowTable.r2236.form),(mw444,RowTable.r2238.form),(mw434,RowTable.r2239.form),(mw445,RowTable.r2241.form),(mw446,RowTable.r2243.form),(mw447,RowTable.r2244.form),(mw448,RowTable.r2245.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(1184,mw441),(1186,mw442),(1188,mw449),(1189,mw450),(1190,mw451),(1191,mw452),(1193,mw453),(1196,mw341),(1197,mw454),(1200,mw455),(1201,mw456),(1203,mw424),(1206,mw457),(1207,mw458),(1209,mw411),(1210,mw411),(1213,mw455),(1214,mw459)]
def wb33q : List (ℤ × Form) := [(mw441,RowTable.r2246.form),(mw442,RowTable.r2248.form),(mw449,RowTable.r2250.form),(mw450,RowTable.r2251.form),(mw451,RowTable.r2252.form),(mw452,RowTable.r2253.form),(mw453,RowTable.r2255.form),(mw341,RowTable.r2258.form),(mw454,RowTable.r2259.form),(mw455,RowTable.r2262.form),(mw456,RowTable.r2263.form),(mw424,RowTable.r2265.form),(mw457,RowTable.r2268.form),(mw458,RowTable.r2269.form),(mw411,RowTable.r2271.form),(mw411,RowTable.r2272.form),(mw455,RowTable.r2275.form),(mw459,RowTable.r2276.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(1216,mw423),(1217,mw424),(1220,mw455),(1221,mw456),(1224,mw424),(1226,mw460),(1227,mw461),(1229,mw462),(1231,mw463),(1234,mw464),(1235,mw465),(1237,mw466),(1240,mw467),(1241,mw468),(1243,mw469),(1246,mw344),(1247,mw470)]
def wb34q : List (ℤ × Form) := [(mw423,RowTable.r2278.form),(mw424,RowTable.r2279.form),(mw455,RowTable.r2282.form),(mw456,RowTable.r2283.form),(mw424,RowTable.r2286.form),(mw460,RowTable.r2288.form),(mw461,RowTable.r2289.form),(mw462,RowTable.r2291.form),(mw463,RowTable.r2293.form),(mw464,RowTable.r2296.form),(mw465,RowTable.r2297.form),(mw466,RowTable.r2299.form),(mw467,RowTable.r2302.form),(mw468,RowTable.r2303.form),(mw469,RowTable.r2305.form),(mw344,RowTable.r2308.form),(mw470,RowTable.r2309.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1248,mw471),(1249,mw472),(1251,mw473),(1253,mw474),(1254,mw475),(1256,mw476),(1257,mw434),(1259,mw477),(1261,mw478),(1262,mw479),(1263,mw480),(1264,mw481),(1266,mw482),(1267,mw483),(1269,mw484),(1270,mw485),(1271,mw473),(1273,mw474),(1274,mw475),(1277,mw476)]
def wb35q : List (ℤ × Form) := [(mw471,RowTable.r2310.form),(mw472,RowTable.r2311.form),(mw473,RowTable.r2313.form),(mw474,RowTable.r2315.form),(mw475,RowTable.r2316.form),(mw476,RowTable.r2318.form),(mw434,RowTable.r2319.form),(mw477,RowTable.r2321.form),(mw478,RowTable.r2323.form),(mw479,RowTable.r2324.form),(mw480,RowTable.r2325.form),(mw481,RowTable.r2326.form),(mw482,RowTable.r2328.form),(mw483,RowTable.r2329.form),(mw484,RowTable.r2331.form),(mw485,RowTable.r2332.form),(mw473,RowTable.r2333.form),(mw474,RowTable.r2335.form),(mw475,RowTable.r2336.form),(mw476,RowTable.r2339.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(1280,mw486),(1281,mw487),(1283,mw424),(1286,mw488),(1287,mw489),(1289,mw411),(1290,mw411),(1293,mw490),(1294,mw491),(1296,mw423),(1297,mw424),(1300,mw486),(1301,mw487),(1304,mw424),(1306,mw492),(1307,mw493),(1309,mw494),(1311,mw495)]
def wb36q : List (ℤ × Form) := [(mw486,RowTable.r2342.form),(mw487,RowTable.r2343.form),(mw424,RowTable.r2345.form),(mw488,RowTable.r2348.form),(mw489,RowTable.r2349.form),(mw411,RowTable.r2351.form),(mw411,RowTable.r2352.form),(mw490,RowTable.r2355.form),(mw491,RowTable.r2356.form),(mw423,RowTable.r2358.form),(mw424,RowTable.r2359.form),(mw486,RowTable.r2362.form),(mw487,RowTable.r2363.form),(mw424,RowTable.r2366.form),(mw492,RowTable.r2368.form),(mw493,RowTable.r2369.form),(mw494,RowTable.r2371.form),(mw495,RowTable.r2373.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(1312,mw496),(1314,mw497),(1315,mw497),(1317,mw498),(1318,mw499),(1320,mw500),(1321,mw501),(1323,mw492),(1324,mw493),(1327,mw494),(1329,mw404),(1331,mw434),(1333,mw502),(1335,mw503),(1336,mw504),(1337,mw505),(1338,mw506),(1340,mw507),(1342,mw508),(1343,mw509)]
def wb37q : List (ℤ × Form) := [(mw496,RowTable.r2374.form),(mw497,RowTable.r2376.form),(mw497,RowTable.r2377.form),(mw498,RowTable.r2379.form),(mw499,RowTable.r2380.form),(mw500,RowTable.r2382.form),(mw501,RowTable.r2383.form),(mw492,RowTable.r2385.form),(mw493,RowTable.r2386.form),(mw494,RowTable.r2389.form),(mw404,RowTable.r2391.form),(mw434,RowTable.r2393.form),(mw502,RowTable.r2395.form),(mw503,RowTable.r2397.form),(mw504,RowTable.r2398.form),(mw505,RowTable.r2399.form),(mw506,RowTable.r2400.form),(mw507,RowTable.r2402.form),(mw508,RowTable.r2404.form),(mw509,RowTable.r2405.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(1344,mw510),(1345,mw506),(1347,mw507),(1348,mw511),(1351,mw512),(1354,mw513),(1355,mw514),(1357,mw411),(1358,mw411),(1361,mw513),(1362,mw515),(1364,mw423),(1365,mw424),(1368,mw513),(1369,mw516),(1372,mw424),(1374,mw517),(1375,mw518)]
def wb38q : List (ℤ × Form) := [(mw510,RowTable.r2406.form),(mw506,RowTable.r2407.form),(mw507,RowTable.r2409.form),(mw511,RowTable.r2410.form),(mw512,RowTable.r2413.form),(mw513,RowTable.r2416.form),(mw514,RowTable.r2417.form),(mw411,RowTable.r2419.form),(mw411,RowTable.r2420.form),(mw513,RowTable.r2423.form),(mw515,RowTable.r2424.form),(mw423,RowTable.r2426.form),(mw424,RowTable.r2427.form),(mw513,RowTable.r2430.form),(mw516,RowTable.r2431.form),(mw424,RowTable.r2434.form),(mw517,RowTable.r2436.form),(mw518,RowTable.r2437.form)]
theorem wb38_scan_common : scanOk common rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_common : valid rows common wb38 = true := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).2
def wb39 : Weights := [(1377,mw519),(1378,mw519),(1380,mw517),(1381,mw520),(1383,mw521),(1384,mw522),(1386,mw517),(1387,mw523),(1390,mw522),(1392,mw524),(1393,mw525),(1394,mw48),(1399,mw526),(1400,mw527),(1401,mw528),(1402,mw529),(1403,mw530),(1404,mw320),(1406,mw531),(1407,mw528)]
def wb39q : List (ℤ × Form) := [(mw519,RowTable.r2439.form),(mw519,RowTable.r2440.form),(mw517,RowTable.r2442.form),(mw520,RowTable.r2443.form),(mw521,RowTable.r2445.form),(mw522,RowTable.r2446.form),(mw517,RowTable.r2448.form),(mw523,RowTable.r2449.form),(mw522,RowTable.r2452.form),(mw524,RowTable.r2454.form),(mw525,RowTable.r2455.form),(mw48,RowTable.r2456.form),(mw526,RowTable.r887.form),(mw527,RowTable.r1581.form),(mw528,RowTable.r889.form),(mw529,RowTable.r2460.form),(mw530,RowTable.r2461.form),(mw320,RowTable.r2462.form),(mw531,RowTable.r2464.form),(mw528,RowTable.r2465.form)]
theorem wb39_scan_common : scanOk common rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_common : valid rows common wb39 = true := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).2
def wb40 : Weights := [(1408,mw532),(1409,mw533),(1410,mw534),(1411,mw535),(1416,mw536),(1426,mw537)]
def wb40q : List (ℤ × Form) := [(mw532,RowTable.r2466.form),(mw533,RowTable.r2467.form),(mw534,RowTable.r1668.form),(mw535,RowTable.r2603.form),(mw536,RowTable.r2473.form),(mw537,RowTable.r2481.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(1529,mw538)]
def wb41q : List (ℤ × Form) := [(mw538,RowTable.r2584.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(1539,mw539),(1540,mw540),(1544,mw319)]
def wb42q : List (ℤ × Form) := [(mw539,RowTable.r2594.form),(mw540,RowTable.r2595.form),(mw319,RowTable.r1817.form)]
theorem wb42_scan_common : scanOk common rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_common : valid rows common wb42 = true := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).2
end j1_residue_2
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel_j1_residue_2
