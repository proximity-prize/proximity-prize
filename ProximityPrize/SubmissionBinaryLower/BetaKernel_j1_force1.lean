import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_4_0
set_option Elab.async false

-- merged module BetaKernel_j0_6_0
section Merged_BetaKernel_j0_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private def b29w : Weights := [(1025,202069786320),(1026,37420330800),(1038,mw98),(1041,-179617587840),(1042,mw125)]
private def b29wq : List (ℤ × Form) := [(202069786320,RowTable.r1025.form),(37420330800,RowTable.r1026.form),(mw98,RowTable.r1038.form),(-179617587840,RowTable.r1041.form),(mw125,RowTable.r1042.form)]
private theorem b29w_scan_active6_0 : scanOk active6_0 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active6_0 : valid rows active6_0 b29w = true := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).2
private theorem mono : ∀ i, common i = true → active6_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb33 ++ (wb27 ++ (b29w))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb33q ++ (wb27q ++ (b29wq))))))))))))))))))))))))))))))
    7588119846914400 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb27 wb27_valid_common, b29w_valid_active6_0⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb33q_eq, wb27q_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private def b29w : Weights := [(1025,239490117120),(1027,74840661600),(1038,mw98),(1041,-104776926240),(1042,mw98)]
private def b29wq : List (ℤ × Form) := [(239490117120,RowTable.r1025.form),(74840661600,RowTable.r1027.form),(mw98,RowTable.r1038.form),(-104776926240,RowTable.r1041.form),(mw98,RowTable.r1042.form)]
private theorem b29w_scan_active6_1 : scanOk active6_1 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active6_1 : valid rows active6_1 b29w = true := (scan_valid_pairs rows active6_1 b29w b29wq b29w_scan_active6_1).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active6_1 b29w b29wq b29w_scan_active6_1).2
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb29 ++ (wb1 ++ (wb2 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb11 ++ (wb12 ++ (wb13 ++ (wb14 ++ (wb15 ++ (wb16 ++ (wb17 ++ (wb18 ++ (wb19 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb33 ++ (wb27 ++ (b29w))))))))))))))))))))))))))))))
    (wb29q ++ (wb1q ++ (wb2q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb11q ++ (wb12q ++ (wb13q ++ (wb14q ++ (wb15q ++ (wb16q ++ (wb17q ++ (wb18q ++ (wb19q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb33q ++ (wb27q ++ (b29wq))))))))))))))))))))))))))))))
    7588119846914400 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb29 wb29_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb2 wb2_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb11 wb11_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb14 wb14_valid_common, valid_mono rows mono wb15 wb15_valid_common, valid_mono rows mono wb16 wb16_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb19 wb19_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb27 wb27_valid_common, b29w_valid_active6_1⟩)
    (by simp only [pairs_append, wb29q_eq, wb1q_eq, wb2q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb11q_eq, wb12q_eq, wb13q_eq, wb14q_eq, wb15q_eq, wb16q_eq, wb17q_eq, wb18q_eq, wb19q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb33q_eq, wb27q_eq, b29wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0.case6_1

end Merged_BetaKernel_j0_6_0

-- merged module BetaKernel_j0_all
section Merged_BetaKernel_j0_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j0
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j0

end Merged_BetaKernel_j0_all

-- merged module BetaKernel_j1_force1
section Merged_BetaKernel_j1_force1
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r1043 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))), .le⟩
def r1044 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)), .le⟩
def r1045 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))), .le⟩
def r1046 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)), .le⟩
def r1047 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))), .le⟩
def r1048 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)), .le⟩
def r1049 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))), .le⟩
def r1050 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)), .le⟩
def r1051 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))), .le⟩
def r1052 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)), .le⟩
def r1053 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)), .le⟩
def r1054 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))), .le⟩
def r1055 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)), .le⟩
def r1056 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))), .le⟩
def r1057 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)), .le⟩
def r1058 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))), .le⟩
def r1059 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)), .le⟩
def r1060 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))), .le⟩
def r1061 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)), .le⟩
def r1062 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))), .le⟩
def r1063 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)), .le⟩
def r1064 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))), .le⟩
def r1065 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .le⟩
def r1066 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z)), .le⟩
def r1067 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))), .le⟩
def r1068 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z)), .le⟩
def r1069 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))), .le⟩
def r1070 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)), .le⟩
def r1071 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z)), .le⟩
def r1072 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .le⟩
def r1073 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z)), .le⟩
def r1074 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r1075 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z)), .le⟩
def r1076 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r1077 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z)), .le⟩
def r1078 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .le⟩
def r1079 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z)), .le⟩
def r1080 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r1081 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))), .le⟩
def r1082 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z)), .le⟩
def r1083 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z))), .le⟩
def r1084 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z)), .le⟩
def r1085 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))))), .le⟩
def r1086 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)), .le⟩
def r1087 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)), .le⟩
def r1088 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) z), .le⟩
def r1089 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))), .le⟩
def r1090 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z) z), .le⟩
def r1091 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z)), .le⟩
def r1092 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) z), .le⟩
def r1093 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z))), .le⟩
def r1094 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) z), .le⟩
def r1095 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)), .le⟩
def r1096 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))) z), .le⟩
def r1097 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))))), .le⟩
def r1098 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z) z), .le⟩
def r1099 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z)), .le⟩
def r1100 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))), .le⟩
def r1101 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)), .le⟩
def r1102 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))), .le⟩
def r1103 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)), .le⟩
def r1104 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))), .le⟩
def r1105 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)), .le⟩
def r1106 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) z)), .le⟩
def r1107 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)) z), .le⟩
def r1108 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) z) z), .le⟩
def r1109 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z)), .le⟩
def r1110 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z)), .le⟩
def r1111 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))), .le⟩
def r1112 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))))), .le⟩
def r1113 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) z)), .le⟩
def r1114 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z))), .le⟩
def r1115 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z) z), .le⟩
def r1116 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z) z), .le⟩
def r1117 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) z) z), .le⟩
def r1118 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))) z), .le⟩
def r1119 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) z) z), .le⟩
def r1120 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) z), .le⟩
def r1121 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z) z), .le⟩
def r1122 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) z), .le⟩
def r1123 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)) z), .le⟩
def r1124 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) z) z), .le⟩
def r1125 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) z), .le⟩
def r1126 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z)), .le⟩
def r1127 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z))), .le⟩
def r1128 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z)), .le⟩
def r1129 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))))), .le⟩
def r1130 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z)), .le⟩
def r1131 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z))), .le⟩
def r1132 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z)), .le⟩
def r1133 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)))), .le⟩
def r1134 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z)), .le⟩
def r1135 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z))), .le⟩
def r1136 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z)), .le⟩
def r1137 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r1138 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z)), .le⟩
def r1139 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))))), .le⟩
def r1140 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z)), .le⟩
def r1141 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))), .le⟩
def r1142 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)), .le⟩
def r1143 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r1144 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)), .le⟩
def r1145 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z))), .le⟩
def r1146 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z)), .le⟩
def r1147 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))), .le⟩
def r1148 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) z)), .le⟩
def r1149 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z))), .le⟩
def r1150 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))), .le⟩
def r1151 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) z), .le⟩
def r1152 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) z)), .le⟩
def r1153 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)))), .le⟩
def r1154 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) z)), .le⟩
def r1155 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))))), .le⟩
def r1156 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z)), .le⟩
def r1157 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z))), .le⟩
def r1158 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z))), .le⟩
def r1159 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) z)), .le⟩
def r1160 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))))), .le⟩
def r1161 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))) z), .le⟩
def r1162 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) z), .le⟩
def r1163 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) z), .le⟩
def r1164 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) z), .le⟩
def r1165 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) z), .le⟩
def r1166 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) z), .le⟩
def r1167 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) z), .le⟩
def r1168 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z) z), .le⟩
def r1169 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) z), .le⟩
def r1170 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) z), .le⟩
def r1171 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) z), .le⟩
def r1172 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) z), .le⟩
def r1173 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)) z), .le⟩
def r1174 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z) z), .le⟩
def r1175 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) z), .le⟩
def r1176 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z) z), .le⟩
def r1177 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)) z), .le⟩
def r1178 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z) z), .le⟩
def r1179 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))) z), .le⟩
def r1180 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z) z), .le⟩
def r1181 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) z), .le⟩
def r1182 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z) z), .le⟩
def r1183 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))))) z), .le⟩
def r1184 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) z) z), .le⟩
def r1185 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)), .le⟩
def r1186 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) z) z), .le⟩
def r1187 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) z)), .le⟩
def r1188 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))) z), .le⟩
def r1189 : Row := ⟨(n 0 (n 0 (n 0 z (n (-1) z z)) z) z), .le⟩
def r1190 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z) z)), .le⟩
def r1191 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z), .le⟩
def r1192 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))) z), .le⟩
def r1193 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) z)), .le⟩
def r1194 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z))), .le⟩
def r1195 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) z)), .le⟩
def r1196 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z))), .le⟩
def r1197 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) z)), .le⟩
def r1198 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)))), .le⟩
def r1199 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))))), .le⟩
def r1200 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) z)), .le⟩
def r1201 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z))), .le⟩
def r1202 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) z), .le⟩
def r1203 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) z), .le⟩
def r1204 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) z), .le⟩
def r1205 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) z), .le⟩
def r1206 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) z), .le⟩
def r1207 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) z), .le⟩
def r1208 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) z), .le⟩
def r1209 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) z), .le⟩
def r1210 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) z), .le⟩
def r1211 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) z), .le⟩
def r1212 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) z), .le⟩
def r1213 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) z), .le⟩
def r1214 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) z), .le⟩
def r1215 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) z), .le⟩
def r1216 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z), .le⟩
def r1217 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z) z), .le⟩
def r1218 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) z), .le⟩
def r1219 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) z), .le⟩
def r1220 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) z), .le⟩
def r1221 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z) z), .le⟩
def r1222 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) z), .le⟩
def r1223 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z) z), .le⟩
def r1224 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z)) z), .le⟩
def r1225 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z) z), .le⟩
def r1226 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))), .le⟩
def r1227 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))), .le⟩
def r1228 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))), .le⟩
def r1229 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)), .le⟩
def r1230 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)), .le⟩
def r1231 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)), .le⟩
def r1232 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)) z), .le⟩
def r1233 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) z)), .le⟩
def r1234 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) z) z), .le⟩
def r1235 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)))), .le⟩
def r1236 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z)) z), .le⟩
def r1237 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .le⟩
def r1238 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)))), .le⟩
def r1239 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))))), .le⟩
def r1240 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z)), .le⟩
def r1241 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z))), .le⟩
def r1242 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) z)), .le⟩
def r1243 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r1244 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) z)), .le⟩
def r1245 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) z)), .le⟩
def r1246 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)))), .le⟩
def r1247 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) z)), .le⟩
def r1248 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) z), .le⟩
def r1249 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) z), .le⟩
def r1250 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z) z), .le⟩
def r1251 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) z), .le⟩
def r1252 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z) z), .le⟩
def r1253 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) z), .le⟩
def r1254 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z) z), .le⟩
def r1255 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) z), .le⟩
def r1256 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z) z), .le⟩
def r1257 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) z), .le⟩
def r1258 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) z), .le⟩
def r1259 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) z), .le⟩
def r1260 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z) z), .le⟩
def r1261 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) z), .le⟩
def r1262 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z) z), .le⟩
def r1263 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z), .le⟩
def r1264 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) z), .le⟩
def r1265 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) z), .le⟩
def r1266 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) z), .le⟩
def r1267 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) z), .le⟩
def r1268 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z) z), .le⟩
def r1269 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) z), .le⟩
def r1270 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) z) z), .le⟩
def r1271 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)) z), .le⟩
def r1272 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))) z), .le⟩
def r1273 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z) z), .le⟩
def r1274 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z)) z), .le⟩
def r1275 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) z) z), .le⟩
def r1276 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z)) z), .le⟩
def r1277 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) z) z), .le⟩
def r1278 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) z) z), .le⟩
def r1279 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))) z), .le⟩
def r1280 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) z) z), .le⟩
def r1281 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r1282 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)), .le⟩
def r1283 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))), .le⟩
def r1284 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)), .le⟩
def r1285 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))), .le⟩
def r1286 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)), .le⟩
def r1287 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))), .le⟩
def r1288 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z)), .le⟩
def r1289 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r1290 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)), .le⟩
def r1291 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r1292 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r1293 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)))), .le⟩
def r1294 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z)), .le⟩
def r1295 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z))), .le⟩
def r1296 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z)), .le⟩
def r1297 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))))), .le⟩
def r1298 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z)), .le⟩
def r1299 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z))), .le⟩
def r1300 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z)), .le⟩
def r1301 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))), .le⟩
def r1302 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z)), .le⟩
def r1303 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z))), .le⟩
def r1304 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z)), .le⟩
def r1305 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) z) z), .le⟩
def r1306 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z))), .le⟩
def r1307 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)) z), .le⟩
def r1308 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1309 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) z) z), .le⟩
def r1310 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) z)), .le⟩
def r1311 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))) z), .le⟩
def r1312 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))))), .le⟩
def r1313 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z) z) z), .le⟩
def r1314 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z) z)), .le⟩
def r1315 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)) z), .le⟩
def r1316 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z))), .le⟩
def r1317 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z) z), .le⟩
def r1318 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z)), .le⟩
def r1319 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z) z), .le⟩
def r1320 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) z), .le⟩
def r1321 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)))), .le⟩
def r1322 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) z) z), .le⟩
def r1323 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) z)), .le⟩
def r1324 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z)) z), .le⟩
def r1325 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z))), .le⟩
def r1326 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) z) z), .le⟩
def r1327 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) z)), .le⟩
def r1328 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))) z), .le⟩
def r1329 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))))), .le⟩
def r1330 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z)), .le⟩
def r1331 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) z) z), .le⟩
def r1332 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) z)), .le⟩
def r1333 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z)) z), .le⟩
def r1334 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z))), .le⟩
def r1335 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z) z), .le⟩
def r1336 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z)), .le⟩
def r1337 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z))) z), .le⟩
def r1338 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)))), .le⟩
def r1339 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z) z) z), .le⟩
def r1340 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z) z)), .le⟩
def r1341 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) z), .le⟩
def r1342 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)) z), .le⟩
def r1343 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z))), .le⟩
def r1344 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) z) z), .le⟩
def r1345 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) z)), .le⟩
def r1346 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))) z), .le⟩
def r1347 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))))), .le⟩
def r1348 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z) z), .le⟩
def r1349 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z)), .le⟩
def r1350 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z)) z), .le⟩
def r1351 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)))), .le⟩
def r1352 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z) z), .le⟩
def r1353 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z)), .le⟩
def r1354 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z)) z), .le⟩
def r1355 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z))), .le⟩
def r1356 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))), .le⟩
def r1357 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-16) z z) z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z))), .le⟩
def r1358 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 17 z z) z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z)), .le⟩
def r1359 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)))), .le⟩
def r1360 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))) z), .le⟩
def r1361 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)))), .le⟩
def r1362 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)), .le⟩
def r1363 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-16) z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) z)), .le⟩
def r1364 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 17 z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z))), .le⟩
def r1365 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) z)), .le⟩
def r1366 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z))), .le⟩
def r1367 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) z)), .le⟩
def r1368 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z)), .le⟩
def r1369 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))), .le⟩
def r1370 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-16) z z) z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))))), .le⟩
def r1371 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 17 z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z)), .le⟩
def r1372 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z))), .le⟩
def r1373 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))))))), .le⟩
def r1374 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z))), .le⟩
def r1375 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))))))), .le⟩
def r1376 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z)), .le⟩
def r1377 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-16) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) z)), .le⟩
def r1378 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 17 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)))), .le⟩
def r1379 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z) z)), .le⟩
def r1380 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)))), .le⟩
def r1381 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) z)), .le⟩
def r1382 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z)) z)), .le⟩
def r1383 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r1384 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-16) z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z))), .le⟩
def r1385 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 9 z z) z) z)) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))))), .le⟩
def r1386 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))))), .le⟩
def r1387 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) z), .le⟩
def r1388 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))))), .le⟩
def r1389 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)), .le⟩
def r1390 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-16) z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) z)), .le⟩
def r1391 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 9 z z) z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z)), .le⟩
def r1392 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) z)), .le⟩
def r1393 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z))), .le⟩
def r1394 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z)) z)), .le⟩
def r1395 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z)), .le⟩
def r1396 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))), .le⟩
def r1397 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-16) z z) z) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)))), .le⟩
def r1398 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 9 z z) z) z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z))), .le⟩
def r1399 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z))), .le⟩
def r1400 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z)))), .le⟩
def r1401 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z))), .le⟩
def r1402 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z)))), .le⟩
def r1403 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)), .le⟩
def r1404 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-16) z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) z)), .le⟩
def r1405 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 9 z z) z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z)), .le⟩
def r1406 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z) z)), .le⟩
def r1407 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))))), .le⟩
def r1408 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z)), .le⟩
def r1409 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)))) z)), .le⟩
def r1410 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r1411 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 18 z z) z) z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r1412 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)))), .le⟩
def r1413 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))) z), .le⟩
def r1414 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)))), .le⟩
def r1415 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)), .le⟩
def r1416 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 18 z z) z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)), .le⟩
def r1417 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z))) z)), .le⟩
def r1418 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z))), .le⟩
def r1419 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) z)), .le⟩
def r1420 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z)), .le⟩
def r1421 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r1422 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 18 z z) z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r1423 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z))), .le⟩
def r1424 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z))))), .le⟩
def r1425 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z))), .le⟩
def r1426 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z))))), .le⟩
def r1427 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r1428 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 18 z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r1429 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z) z)), .le⟩
def r1430 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r1431 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) z) z)), .le⟩
def r1432 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z)))) z)) z)), .le⟩
def r1433 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 13 z z) z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z)), .le⟩
def r1434 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 20 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-7) z z) z) z))))) z))), .le⟩
def r1435 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .le⟩
def r1436 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))))), .le⟩
def r1437 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-16) z z) z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))))), .le⟩
def r1438 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 18 z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)), .le⟩
def r1439 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z))), .le⟩
def r1440 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z)) z), .le⟩
def r1441 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z)))))))), .le⟩
def r1442 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z)), .le⟩
def r1443 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-16) z z) z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) z)), .le⟩
def r1444 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 18 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r1445 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z) z)), .le⟩
def r1446 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r1447 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z) z)), .le⟩
def r1448 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z)) z)), .le⟩
def r1449 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z))), .le⟩
def r1450 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-16) z z) z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z))), .le⟩
def r1451 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 18 z z) z)) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)), .le⟩
def r1452 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))))), .le⟩
def r1453 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z)) z))), .le⟩
def r1454 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z))))), .le⟩
def r1455 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z))))), .le⟩
def r1456 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z)), .le⟩
def r1457 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-16) z z) z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z) z)), .le⟩
def r1458 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 18 z z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z))), .le⟩
def r1459 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) z)) z)), .le⟩
def r1460 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z))), .le⟩
def r1461 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)) z)) z)), .le⟩
def r1462 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)) z)) z)), .le⟩
def r1463 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)))), .le⟩
def r1464 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-16) z z) z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)))), .le⟩
def r1465 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 9 z z) z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z))), .le⟩
def r1466 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))) z))), .le⟩
def r1467 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)) z), .le⟩
def r1468 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)) z)))), .le⟩
def r1469 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z)), .le⟩
def r1470 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-16) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z)), .le⟩
def r1471 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 9 z z) z)) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z)), .le⟩
def r1472 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z) z) z)), .le⟩
def r1473 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))))), .le⟩
def r1474 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z) z) z)), .le⟩
def r1475 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) z)), .le⟩
def r1476 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z))), .le⟩
def r1477 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-16) z z) z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z))), .le⟩
def r1478 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 9 z z) z)) z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)))), .le⟩
def r1479 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z)))), .le⟩
def r1480 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z) z) z))), .le⟩
def r1481 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z)))), .le⟩
def r1482 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z)))), .le⟩
def r1483 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z)), .le⟩
def r1484 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-16) z z) z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z) z)), .le⟩
def r1485 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 9 z z) z)) z)) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z)), .le⟩
def r1486 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z))) z)), .le⟩
def r1487 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))), .le⟩
def r1488 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z))) z)), .le⟩
def r1489 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z))) z)), .le⟩
def r1490 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))), .le⟩
def r1491 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 18 z z) z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))), .le⟩
def r1492 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z) z))), .le⟩
def r1493 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)) z), .le⟩
def r1494 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z))))), .le⟩
def r1495 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z)), .le⟩
def r1496 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 18 z z) z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z)), .le⟩
def r1497 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) z) z)), .le⟩
def r1498 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))), .le⟩
def r1499 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))) z) z)), .le⟩
def r1500 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) z)) z)), .le⟩
def r1501 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z))), .le⟩
def r1502 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 18 z z) z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z))), .le⟩
def r1503 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))))))), .le⟩
def r1504 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)))) z))), .le⟩
def r1505 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))))), .le⟩
def r1506 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))))), .le⟩
def r1507 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z)), .le⟩
def r1508 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 18 z z) z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z)), .le⟩
def r1509 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)) z)), .le⟩
def r1510 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z))), .le⟩
def r1511 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z) z)) z)), .le⟩
def r1512 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z) z)) z)), .le⟩
def r1513 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 13 z z) z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z)), .le⟩
def r1514 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-11) z z) z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 20 z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-7) z z) z))) z) z) z)))), .le⟩
def r1515 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)))), .le⟩
def r1516 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) z))), .le⟩
def r1517 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-16) z z) z))) z) z)) z))), .le⟩
def r1518 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 18 z z) z))) z) z)) z))), .le⟩
def r1519 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z))), .le⟩
def r1520 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z) z))))), .le⟩
def r1521 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))))), .le⟩
def r1522 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))))), .le⟩
def r1523 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z) z) z)), .le⟩
def r1524 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-16) z z) z))) z)) z) z) z)), .le⟩
def r1525 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 18 z z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r1526 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r1527 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r1528 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) z))), .le⟩
def r1529 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r1530 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z)))), .le⟩
def r1531 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-16) z z) z))) z)) z)))), .le⟩
def r1532 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 18 z z) z))) z)) z)))), .le⟩
def r1533 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)))), .le⟩
def r1534 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z)))), .le⟩
def r1535 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z)))), .le⟩
def r1536 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z)))), .le⟩
def r1537 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)))) z)), .le⟩
def r1538 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-16) z z) z))) z)))) z)), .le⟩
def r1539 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 9 z z) z))) z)))) z)), .le⟩
def r1540 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))))), .le⟩
def r1541 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))))), .le⟩
def r1542 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))))), .le⟩
def r1543 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) z)), .le⟩
def r1544 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z) z))), .le⟩
def r1545 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-16) z z) z)))) z) z) z))), .le⟩
def r1546 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 9 z z) z)))) z) z) z))), .le⟩
def r1547 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z))), .le⟩
def r1548 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z) z)))), .le⟩
def r1549 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z)))), .le⟩
def r1550 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z)))), .le⟩
def r1551 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) z) z)), .le⟩
def r1552 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-16) z z) z)))) z)) z) z)), .le⟩
def r1553 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 9 z z) z)))) z)) z) z)), .le⟩
def r1554 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z))), .le⟩
def r1555 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z))), .le⟩
def r1556 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) z))), .le⟩
def r1557 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z))), .le⟩
def r1558 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z))))), .le⟩
def r1559 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 18 z z) z)))) z))))), .le⟩
def r1560 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))))), .le⟩
def r1561 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z))))), .le⟩
def r1562 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))))), .le⟩
def r1563 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))))), .le⟩
def r1564 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z)) z)), .le⟩
def r1565 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 18 z z) z))))) z)) z)), .le⟩
def r1566 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)))), .le⟩
def r1567 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)))), .le⟩
def r1568 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)))), .le⟩
def r1569 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)))), .le⟩
def r1570 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) z))), .le⟩
def r1571 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 18 z z) z)))))) z))), .le⟩
def r1572 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z))), .le⟩
def r1573 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z))))))))), .le⟩
def r1574 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))))), .le⟩
def r1575 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z))), .le⟩
def r1576 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 13 z z)) z) z) z) z) z) z) z)), .le⟩
def r1577 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 20 z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-7) z z)) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-13) z z)) z) z) z) z) z) z) z)), .le⟩
def r1578 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z) z)), .le⟩
def r1579 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n (-1) z z)) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 (n 1 z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z (n 1 z z)) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z (n 1 z z)) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))))), .le⟩
def r1580 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 z (n 1 z z)) (n 0 (n 1 z z) z)))))))), .le⟩
def r1581 : Row := ⟨(n 1 (n 0 z (n (-1) z z)) z), .le⟩
def r1582 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) (n 0 (n (-1) (n (-11) (n (-30) z z) z) (n 0 (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-5) z z))) (n 0 (n (-4) (n 0 (n (-9) z z) z) (n (-9) z z)) (n (-9) (n (-12) z z) z))) (n 0 (n (-1) (n (-15) (n 0 (n (-17) z z) z) (n (-1) z z)) (n (-1) (n (-9) z z) (n (-4) z z))) (n (-15) (n (-12) (n (-3) (n (-33) z z) z) (n (-13) (n (-1) z z) z)) (n (-12) (n (-14) (n (-1) z z) z) (n (-4) z z))))) (n 0 (n 0 (n 0 (n (-10) (n (-5) (n (-5) z z) z) (n (-15) z z)) (n (-13) (n (-4) z z) (n (-8) z z))) (n 0 (n (-15) (n (-8) (n (-20) z z) z) (n (-1) z z)) (n 0 (n (-1) z z) (n (-5) z z)))) (n (-1) (n 0 (n 0 (n (-14) (n (-29) z z) z) (n 0 (n (-1) z z) z)) (n (-7) (n (-3) (n (-1) z z) z) (n (-11) z z))) (n 0 (n 0 (n (-8) z z) (n (-1) z z)) (n (-4) (n (-4) z z) (n (-16) z z)))))) (n (-2) (n (-1) (n 0 (n (-1) (n (-1) (n (-8) (n (-35) z z) z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-3) (n (-1) (n (-13) z z) z) (n 0 (n (-1) z z) z)) (n (-6) (n (-7) (n (-1) z z) z) (n (-8) z z)))) (n 0 (n 0 (n (-1) (n 0 (n (-24) z z) z) (n (-8) z z)) (n (-10) (n (-6) z z) (n (-1) z z))) (n (-10) (n (-2) (n (-1) (n (-1) z z) z) (n (-3) z z)) (n (-1) (n (-7) z z) (n (-11) z z))))) (n 0 (n (-1) (n 0 (n (-7) (n (-12) (n (-12) z z) z) (n (-3) (n (-1) z z) z)) (n (-10) (n 0 (n (-1) z z) z) (n (-16) z z))) (n (-9) (n (-1) (n (-13) (n (-28) z z) z) (n (-8) z z)) (n (-6) (n (-8) z z) (n (-4) z z)))) (n 0 (n 0 (n (-7) (n (-9) (n (-33) z z) z) (n (-12) z z)) (n (-1) z (n (-8) z z))) (n (-3) (n (-9) (n (-5) z z) (n (-6) (n (-1) z z) z)) (n 0 z (n (-20) z z))))))) (n 0 (n (-1) (n 0 (n 0 (n 0 (n (-1) (n (-15) (n (-32) z z) (n (-1) z z)) z) (n (-1) (n (-1) z z) (n (-2) (n (-1) z z) z))) (n 0 (n (-8) (n (-16) (n (-12) z z) z) (n (-4) z z)) (n (-13) (n (-16) z z) z))) (n (-1) (n 0 (n 0 (n (-4) (n (-21) z z) z) (n 0 (n (-1) z z) z)) (n (-1) (n (-13) (n (-1) z z) z) (n (-1) z z))) (n (-6) (n (-5) (n (-1) z z) (n (-6) z z)) (n (-6) (n (-16) z z) (n (-8) z z))))) (n (-1) (n 0 (n (-1) (n (-14) (n (-2) (n (-9) z z) z) (n (-8) z z)) (n (-6) (n (-8) z z) (n (-12) (n (-1) z z) z))) (n (-7) (n 0 (n (-9) (n (-21) z z) z) (n 0 (n (-1) z z) z)) (n (-15) (n (-1) (n (-1) z z) z) (n (-9) z z)))) (n 0 (n (-1) (n 0 (n (-5) (n (-32) z z) z) (n (-8) z z)) (n (-2) (n (-2) z z) (n (-15) z z))) (n (-1) (n (-5) (n (-12) (n (-1) z z) z) (n (-1) z z)) (n 0 (n (-1) z z) (n (-19) z z)))))) (n 0 (n 0 (n (-1) (n 0 (n (-1) (n (-12) (n (-2) z z) z) (n (-11) (n (-1) z z) z)) (n (-9) (n (-9) (n (-1) z z) z) z)) (n 0 (n (-1) (n 0 (n (-17) z z) z) (n (-16) z z)) (n (-1) (n (-4) z z) (n (-12) z z)))) (n 0 (n (-1) (n (-7) (n (-10) (n (-25) z z) z) (n (-1) z z)) (n (-14) (n (-10) z z) (n (-1) z z))) (n (-3) (n 0 (n (-1) z z) (n (-1) (n (-1) z z) z)) (n 0 (n (-11) (n (-1) z z) z) (n (-12) z z))))) (n 0 (n 0 (n 0 (n (-2) (n (-1) (n (-13) z z) z) (n (-16) z z)) (n (-5) z (n (-9) z z))) (n (-13) (n (-8) (n (-8) (n (-31) z z) z) (n (-9) z z)) (n (-9) (n (-10) z z) z))) (n (-1) (n 0 (n (-11) (n (-6) (n (-5) z z) z) (n (-5) (n (-1) z z) z)) (n (-1) (n (-8) (n (-1) z z) z) (n (-3) z z))) (n (-1) (n (-4) (n (-2) z z) (n (-10) z z)) (n 0 (n (-4) z z) (n (-27) z z)))))))) (n 1 (n 0 (n 0 (n (-4) (n 0 (n 0 (n 0 (n (-13) (n (-31) z z) z) z) (n 0 z (n (-7) z z))) (n 0 (n (-6) (n (-1) (n (-11) z z) z) (n (-2) z z)) (n (-11) (n (-14) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) (n (-20) z z) z) (n (-12) z z)) (n 0 (n (-11) z z) (n (-6) z z))) (n (-5) (n (-3) (n 0 (n (-33) z z) z) (n (-4) z z)) (n (-4) (n (-15) z z) (n (-7) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n (-12) (n (-16) (n (-8) z z) z) (n (-6) z z)) (n (-15) (n (-6) z z) (n (-10) z z))) (n (-15) (n (-1) (n (-7) (n (-21) z z) z) (n (-12) z z)) (n (-1) z (n (-7) z z)))) (n 0 (n 0 (n (-3) (n (-16) (n (-31) z z) z) z) (n (-9) (n (-5) z z) (n (-13) (n (-1) z z) z))) (n (-7) (n (-1) (n (-10) z z) z) (n 0 (n (-6) z z) (n (-18) z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-10) (n (-36) z z) (n (-1) z z)) (n (-9) z z)) (n (-7) (n (-7) z z) (n (-1) z z))) (n 0 (n 0 (n (-12) (n (-16) z z) z) (n (-1) z z)) (n (-8) (n (-9) z z) (n (-10) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-8) (n (-25) z z) z) z) (n (-12) (n (-8) z z) z)) (n (-11) (n (-1) z z) (n (-8) (n (-9) z z) (n (-12) z z))))) (n 0 (n 0 (n 0 (n (-9) (n 0 (n (-13) z z) z) (n (-5) z z)) (n (-3) (n (-1) z z) (n (-7) (n (-1) z z) z))) (n (-11) (n (-6) (n (-6) (n (-29) z z) z) (n (-7) z z)) (n (-7) (n (-9) z z) (n (-1) z z)))) (n 0 (n 0 (n (-9) (n (-4) (n (-1) z z) z) (n (-14) z z)) (n 0 (n (-1) z z) (n (-10) z z))) (n 0 (n (-11) (n (-7) z z) (n (-8) z z)) (n 0 (n (-1) z z) (n (-24) (n (-1) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) (n (-32) z z) z) z) (n 0 z (n (-1) z z))) (n 0 (n (-1) (n 0 (n (-13) z z) z) (n (-1) z z)) (n (-4) (n (-5) z z) (n (-1) z z)))) (n 0 (n 0 (n (-11) (n 0 (n (-23) z z) z) (n (-1) z z)) (n (-8) (n (-15) z z) (n 0 (n (-1) z z) z))) (n (-8) (n (-7) z (n (-8) z z)) (n (-8) (n (-6) z z) (n (-10) z z))))) (n 0 (n 0 (n 0 (n (-5) (n (-1) (n (-11) z z) z) (n (-10) z z)) (n (-8) (n (-1) z z) (n (-14) z z))) (n (-8) (n (-11) (n (-11) (n (-25) z z) z) (n (-1) z z)) (n (-16) (n (-16) z z) (n (-2) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n (-7) (n (-33) z z) z) (n (-10) z z)) (n (-4) (n (-1) z z) (n (-6) z z))) (n 0 (n (-7) (n (-14) z z) (n (-16) z z)) (n 0 (n (-8) (n (-1) z z) z) (n (-20) z z)))))) (n (-1) (n 0 (n 0 (n 0 (n (-8) (n (-3) (n (-3) z z) z) (n (-13) z z)) (n (-11) (n (-11) z z) (n (-1) (n (-1) z z) z))) (n 0 (n 0 (n (-1) (n (-19) z z) z) z) (n (-3) (n (-6) z z) (n (-14) z z)))) (n 0 (n 0 (n (-1) (n (-12) (n (-28) z z) z) (n (-4) z z)) (n (-5) (n (-12) z z) (n (-9) z z))) (n (-5) (n (-1) (n (-16) z z) z) (n (-1) (n (-12) z z) (n (-15) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n (-4) (n (-8) (n (-16) z z) z) z) (n 0 (n (-1) z z) (n (-11) z z))) (n (-14) (n (-10) (n (-10) (n (-32) z z) z) (n (-11) z z)) (n (-11) (n (-12) z z) (n (-1) z z)))) (n 0 (n (-1) (n (-13) (n (-1) (n (-8) z z) z) (n (-7) z z)) (n (-7) (n (-10) z z) (n (-5) (n (-1) z z) z))) (n 0 (n (-6) (n (-4) z z) (n (-12) z z)) (n (-9) z (n (-28) z z))))))))), .eq⟩
def r1583 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 1 z z))) (n 2 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))))) (n (-1) (n 0 (n 0 (n 4 z z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z) (n 0 z (n 1 z (n 0 z (n 0 (n 1 z z) z)))))), .le⟩
def r1584 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 (n 2 z z) z) (n (-1) z z)) (n 0 z (n 2 (n (-1) z z) z))) (n 1 (n 5 (n (-1) (n (-1) z z) z) z) (n 4 (n 3 z z) (n (-1) (n 1 z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 6 z z) (n 1 z z))) (n 0 (n 1 (n 0 (n (-1) z z) z) z) (n (-1) (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 5 (n 0 (n (-1) z z) z) z) (n 2 (n 3 z z) (n 7 (n 1 z z) z))) (n 0 (n 0 (n (-1) z z) (n 0 (n (-1) z z) z)) (n 1 z (n 4 z z)))) (n 0 (n 0 (n 1 (n 1 (n (-1) z z) z) (n (-1) z z)) (n 2 (n 2 z z) (n 4 z z))) (n 1 (n 1 (n 5 z z) z) (n (-1) (n 1 z z) (n 0 (n 1 z z) z)))))) (n 2 (n 0 (n 0 (n 0 (n 0 (n 3 (n 1 z z) z) (n (-1) (n (-1) z z) z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n (-1) z z)) (n 3 (n 2 z z) (n 5 z z)))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) z z)) (n 5 (n 5 z z) (n 0 (n 1 z z) z))) (n 1 (n 1 z (n 0 (n (-1) z z) z)) (n 0 (n 4 z z) (n 1 z z))))) (n 0 (n 0 (n 0 (n 2 (n (-1) z z) (n 2 z z)) (n 1 (n (-1) z z) (n (-1) z z))) (n 6 (n 0 z (n (-1) z z)) (n 5 (n 7 z z) (n (-1) (n 1 z z) z)))) (n 0 (n 0 (n 6 (n 0 (n (-1) z z) z) (n 1 (n (-1) z z) z)) (n 0 (n (-1) z z) (n 1 z z))) (n 0 (n 2 (n 2 z z) (n 5 z z)) (n (-1) (n (-1) (n 1 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 1 (n (-1) z z) (n (-1) (n (-1) z z) z)) (n 0 (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n 1 (n (-1) (n (-1) z z) z) (n (-1) z z)) (n 0 (n 2 z z) z)) (n 5 (n 2 z (n 1 z z)) (n 1 (n (-1) z z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n (-1) (n (-1) z z) z) (n 1 (n (-1) z z) z)) (n 5 (n (-1) z z) (n 3 (n (-1) z z) z))) (n 8 (n 1 (n 4 (n (-1) z z) z) (n (-1) z z)) z)) (n 0 (n 0 (n 1 (n 4 z z) (n 5 z z)) (n 3 (n (-1) z z) (n 0 (n 1 z z) z))) (n 0 (n 6 (n 1 z z) (n 0 (n (-1) z z) z)) (n (-1) z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n 4 z z)) (n 6 (n 2 z z) (n (-1) (n (-1) z z) z))) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n (-1) z z)) (n 2 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 5 (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 1 (n 1 z z) z)) (n 2 (n 1 z z) (n (-1) z z)))) (n 0 (n 0 (n 0 (n 3 (n 0 (n (-1) z z) z) (n (-1) z z)) (n 0 (n (-1) z z) (n 2 (n 1 z z) z))) (n 2 (n 5 (n 1 (n 1 z z) z) (n 4 (n (-1) z z) z)) (n 2 (n 5 z z) (n (-1) z z)))) (n 0 (n 0 (n 2 (n (-1) (n (-1) z z) z) (n 4 z z)) (n 0 (n 7 z z) (n 2 z z))) (n 0 (n 3 (n 1 z z) (n 1 z z)) (n (-1) (n (-1) (n (-1) z z) z) (n 1 (n 1 z z) z)))))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 1 (n 2 (n 1 z z) (n (-1) z z)) (n (-1) (n 1 z z) z)) (n 1 (n (-1) (n 1 z z) z) z)) (n 0 (n 3 (n 0 (n 1 z z) z) (n 1 z z)) (n 2 (n 1 z z) z))) (n 0 (n 1 (n 0 z (n (-1) z z)) (n 1 (n 4 z z) (n (-1) (n (-1) z z) z))) (n 6 (n 4 (n (-1) (n (-1) z z) z) (n 3 (n 1 z z) z)) (n 3 (n 0 (n 1 z z) z) (n 1 z z))))) (n 0 (n 0 (n 0 (n 3 (n (-1) z z) (n 3 z z)) (n 0 (n 1 z z) (n 5 z z))) (n 0 (n 0 (n 6 (n (-1) z z) z) (n (-1) z z)) (n 0 (n (-1) z z) (n 2 (n (-1) z z) z)))) (n 1 (n 0 (n 0 (n (-1) (n 1 z z) z) (n (-1) (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 2 z z))) (n 0 (n 0 (n 3 z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n 2 z z)))))) (n 0 (n 1 (n 0 (n 1 (n 1 (n 1 z (n (-1) z z)) (n 6 z z)) (n 8 (n 4 z z) z)) (n 1 (n 1 (n (-1) z z) (n 0 (n 1 z z) z)) (n 1 (n 0 (n 1 z z) z) (n 3 z z)))) (n 0 (n 0 (n 1 (n 7 (n (-1) z z) z) (n (-1) z z)) (n 3 (n 3 z z) (n (-1) z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) (n (-1) z z)) (n (-1) (n 2 z z) (n 0 (n (-1) z z) z))))) (n 0 (n 1 (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n 1 z z) z)) (n 2 (n 0 (n 1 z z) z) (n 4 z z))) (n 4 (n 7 (n 3 (n (-1) z z) z) (n 6 z z)) (n 4 (n 6 z z) z))) (n 0 (n 0 (n 4 (n 1 (n (-1) z z) z) (n (-1) z z)) (n 1 z (n (-1) (n (-1) z z) z))) (n 1 (n 0 z (n 3 (n 1 z z) z)) (n (-1) z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 5 z (n 1 z z)) (n (-1) z z)) (n 1 (n (-1) z z) (n 0 (n 1 z z) z))) (n 0 (n 2 (n (-1) (n (-1) z z) z) z) (n 5 (n 4 z z) (n 0 (n (-1) z z) z)))) (n 1 (n 0 (n 0 (n (-1) (n 1 z z) z) (n 0 (n 1 z z) z)) (n 7 (n 0 (n 1 z z) z) (n (-1) z z))) (n 3 (n 0 (n (-1) z z) (n (-1) z z)) (n (-1) (n 5 z z) (n 2 z z))))) (n 1 (n 0 (n 1 (n 4 (n 0 (n 1 z z) z) (n (-1) z z)) (n 3 z (n 1 (n (-1) z z) z))) (n 7 (n 0 (n 2 (n (-1) z z) z) (n 0 (n 1 z z) z)) (n (-1) (n (-1) (n 1 z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 2 (n (-1) z z) z) (n 3 z z)) (n 1 z (n 3 z z))) (n 1 (n 4 (n (-1) (n 1 z z) z) (n (-1) z z)) (n (-1) (n (-1) z z) (n 0 (n (-1) z z) z)))))) (n 1 (n 0 (n 1 (n 0 (n 7 (n 2 (n (-1) z z) z) (n 2 (n 1 z z) z)) (n 4 (n 0 (n 1 z z) z) z)) (n 0 (n 1 (n 0 (n 1 z z) z) (n (-1) z z)) (n 0 (n (-1) z z) (n (-1) z z)))) (n 0 (n 1 (n 0 (n 3 z z) (n (-1) z z)) (n 4 (n (-1) z z) (n 6 (n (-1) z z) z))) (n 0 (n 0 (n (-1) z z) (n (-1) (n 1 z z) z)) (n 0 (n (-1) (n 1 z z) z) (n 1 z z))))) (n 0 (n 0 (n 0 (n 1 (n (-1) z z) (n (-1) z z)) (n 1 z z)) (n 1 (n 3 (n (-1) z z) (n 2 z z)) (n 0 (n 3 z z) (n 0 (n (-1) z z) z)))) (n 1 (n 0 (n 0 z (n 2 (n 1 z z) z)) (n 6 (n 5 (n 1 z z) z) z)) (n 1 (n 1 (n (-1) z z) (n (-1) z z)) (n 6 (n (-1) z z) z)))))))), .le⟩
def r1585 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z)) (n 2 z z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 1 z z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 1 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z))) (n 1 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z)))))), .le⟩
def r1586 : Row := ⟨(n (-262144) (n 0 (n 0 (n 0 (n 2 (n 0 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 14 z z)))) (n 1 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 14 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) (n 0 (n 1 z z) z))))) (n 1 (n 0 (n 1 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 16 z z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 (n 1 z z) z))) (n 2 (n 8 (n 10 z z) (n 8 z z)) (n 2 (n 2 z z) z))))) (n 2 (n 0 (n 1 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 16 (n 1 z z) z)))) (n 0 (n 1 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 (n 1 z z) z))) (n 2 (n 6 (n 8 z z) (n 6 z z)) (n 2 (n 2 z z) (n 16 z z)))) (n 1 (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 14 (n 14 z z) (n 14 z z))) (n 2 (n 10 (n 10 z z) (n 10 z z)) (n 2 (n 2 z z) (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 1 (n 0 (n 1 (n 2 (n 4 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 14 z z)))) (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 14 z z) (n 12 (n 1 z z) z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) z)))) (n 0 (n 1 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 2 (n 6 (n 8 z z) (n 6 z z)) (n 2 (n 16 z z) (n 16 (n 1 z z) z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 6 z z)) (n 14 (n 14 z z) (n 14 z z))) (n 2 (n 10 (n 10 z z) (n 8 z z)) (n 2 (n 2 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 16 z z)))) (n 1 (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) (n 0 (n 1 z z) z))))) (n 1 (n 0 (n 1 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) (n 16 z z)))) (n 0 (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 14 (n 16 z z) (n 14 (n 1 z z) z))) (n 2 (n 10 (n 10 z z) (n 10 z z)) (n 2 (n 2 z z) z))))))) (n 0 (n (-1) (n 0 (n 2 (n 0 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 (n 1 z z) z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 14 z z)))) (n 0 (n 0 (n 4 (n 4 z z) (n 4 (n 1 z z) z)) (n 12 (n 14 (n 1 z z) z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 2 (n 6 (n 8 z z) (n 6 (n 1 z z) z)) (n 16 (n 16 (n 1 z z) z) (n 16 z z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 z z))) (n 2 (n 8 (n 10 (n 1 z z) z) (n 8 z z)) (n 2 (n 2 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 4 z z) (n 4 (n 1 z z) z)) (n 12 (n 12 (n 1 z z) z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 16 z z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 (n 1 z z) z)) (n 2 (n 2 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) (n 16 z z)))) (n 0 (n 0 (n 6 (n 6 z z) (n 6 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n 14 z z))) (n 2 (n 10 (n 10 z z) (n 10 z z)) (n 2 (n 2 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 (n 1 z z) z)) (n 16 (n 16 (n 1 z z) z) (n 14 z z)))) (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z))) (n 2 (n 8 (n 8 (n 1 z z) z) (n 8 z z)) (n 2 (n 2 z z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 (n 1 z z) z)) (n 12 (n 12 (n 1 z z) z) (n 12 z z))) (n 2 (n 6 (n 8 z z) (n 6 z z)) (n 2 (n 2 z z) (n 16 z z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 6 z z)) (n 14 (n 14 z z) (n 14 z z))) (n 2 (n 10 (n 10 z z) (n 8 (n 1 z z) z)) (n 2 (n 2 z z) z))))) (n 2 (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 16 z z)))) (n 0 (n 0 (n 4 (n 6 z z) (n 4 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n 14 z z))) (n 2 (n 8 (n 8 z z) (n 8 z z)) (n 2 (n 2 z z) z)))) (n 0 (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 2 (n 8 (n 8 z z) (n 8 (n 1 z z) z)) (n 2 (n 2 (n 1 z z) z) (n 16 z z)))) (n 0 (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 16 (n 16 z z) (n 14 z z))) (n 2 (n 10 (n 10 (n 1 z z) z) (n 10 z z)) (n 4 (n 2 (n 1 z z) z) z)))))))), .eq⟩
def r1587 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n 14 z z) (n (-2) (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 6 (n (-2) z z) z))) (n 0 (n 8 (n (-2) z z) (n 8 z z)) (n 12 (n 14 z z) (n (-2) (n 1 z z) z)))) (n 0 (n 1 (n 14 (n (-2) z z) (n 0 (n (-2) z z) z)) (n 0 (n 14 (n (-1) z z) z) (n 4 z z))) (n 14 (n 12 (n 2 z z) (n 12 (n 1 z z) z)) (n 10 (n 14 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 14 (n 4 z z) (n 14 z z)) (n 14 (n 6 z z) (n 14 z z))) (n 0 (n 14 (n 6 z z) (n 0 (n (-2) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 8 z z)))) (n 1 (n 0 (n 0 (n 14 z z) (n (-2) (n 1 z z) z)) (n 8 (n 4 (n 1 z z) z) (n 14 z z))) (n 0 (n 0 (n 12 (n (-1) z z) z) z) (n 2 (n 4 z z) (n 0 (n 1 z z) z)))))) (n 4 (n 1 (n 0 (n 1 (n 0 (n 10 z z) (n (-2) (n (-2) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n (-2) z z))) (n 0 (n 2 z (n (-2) (n 1 z z) z)) (n 8 (n 8 (n 1 z z) z) (n 12 z z)))) (n 0 (n 0 (n 0 (n (-2) z z) (n 6 z z)) (n 14 (n 10 z z) (n 0 (n 1 z z) z))) (n 10 (n 2 (n 0 (n 1 z z) z) (n 2 (n (-2) z z) z)) (n 0 (n 10 (n (-1) z z) z) z)))) (n 0 (n 1 (n 0 (n 8 (n 10 z z) (n 4 (n 1 z z) z)) (n 10 (n (-2) (n 1 z z) z) (n 14 z z))) (n 14 (n 0 (n 12 z z) (n 6 z z)) (n 10 (n 14 z z) (n 2 (n 1 z z) z)))) (n 0 (n 0 (n 12 (n 8 z z) (n 12 (n (-2) z z) z)) (n 0 (n (-2) (n (-1) z z) z) (n 8 z z))) (n 2 (n 10 (n 6 z z) (n 10 (n 1 z z) z)) (n (-2) (n (-2) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 14 z z) (n (-2) z z)) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 8 (n 14 z z) (n 2 (n (-2) z z) z)) (n 12 (n 14 (n (-1) z z) z) (n (-2) z z)))) (n 1 (n 0 (n 0 (n 2 z z) (n (-2) (n 1 z z) z)) (n 0 (n 14 (n 1 z z) z) z)) (n 10 (n 6 (n 0 (n (-1) z z) z) (n 6 z z)) (n 6 (n 14 z z) (n 0 (n 1 z z) z))))) (n 1 (n 0 (n 1 (n 14 z (n 8 (n (-2) z z) z)) (n 10 (n 6 (n (-1) z z) z) (n 14 z z))) (n 14 (n 0 (n 12 z z) (n (-2) (n 1 z z) z)) (n 14 (n 0 (n 1 z z) z) (n 8 z z)))) (n 0 (n 0 (n 0 (n 8 z z) (n 12 z z)) (n 4 z (n 14 (n 1 z z) z))) (n 0 (n 10 (n 12 (n 1 z z) z) (n 0 (n (-2) z z) z)) (n (-2) z z))))) (n 0 (n 0 (n 1 (n 0 (n 0 (n 10 z z) (n 14 (n 1 z z) z)) (n 14 (n 10 (n 1 z z) z) (n (-2) z z))) (n 0 (n 0 (n (-2) z z) (n 14 z z)) (n 2 (n 4 z z) (n 12 (n 1 z z) z)))) (n 0 (n 1 (n 6 (n 14 z z) (n 0 (n (-2) z z) z)) (n 14 (n 10 (n (-1) z z) z) z)) (n 4 (n 0 z (n 0 (n 1 z z) z)) (n (-2) (n 10 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 4 z (n 14 z z)) (n 4 (n (-2) z z) (n 10 (n 1 z z) z))) (n 14 (n 12 (n 8 z z) (n 12 (n (-2) z z) z)) (n 10 (n 14 (n (-1) z z) z) (n (-2) z z)))) (n 1 (n 0 (n 12 (n 4 z z) (n 8 (n 1 z z) z)) (n 0 (n 14 (n 1 z z) z) (n 4 z z))) (n 0 (n 6 (n 2 (n (-1) z z) z) (n 10 z z)) (n (-2) (n 2 (n (-2) z z) z) (n 0 (n 1 z z) z)))))))) (n 0 (n 0 (n 0 (n 4 (n 1 (n 0 (n 0 (n 14 z z) (n (-2) (n 1 z z) z)) (n 0 (n (-2) (n 1 z z) z) (n 6 z z))) (n 0 (n 8 z (n 2 z z)) (n 12 (n 14 z z) z))) (n 0 (n 1 (n 0 z (n 10 z z)) (n 0 (n 14 z z) (n 4 (n (-2) z z) z))) (n 10 (n 6 (n (-2) z z) (n 6 (n 1 z z) z)) (n 6 (n 14 (n 1 z z) z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 14 (n 14 z z) (n 8 z z)) (n 14 (n 6 z z) (n 14 z z))) (n 14 (n 0 (n 12 z z) (n 10 z z)) (n 0 (n (-2) z z) (n 8 (n (-2) z z) z)))) (n 1 (n 0 (n 2 (n 14 z z) (n (-2) (n 1 z z) z)) (n 8 (n 4 (n 1 z z) z) (n 14 (n 1 z z) z))) (n 6 (n 0 (n 12 z z) (n (-2) z z)) (n (-2) (n 4 z z) z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n 10 z z) (n 14 z z)) (n 14 (n 10 z z) z)) (n 0 (n 0 (n 10 z z) (n 0 (n 1 z z) z)) (n 8 (n 8 (n 1 z z) z) (n 12 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 14 z z) (n (-2) z z)) (n 14 (n 10 z z) (n (-2) z z))) (n 10 (n 0 (n (-2) (n 1 z z) z) (n (-2) z z)) (n 6 (n 10 z z) (n 0 (n (-2) z z) z))))) (n 0 (n 1 (n 0 (n 8 (n (-2) z z) (n 4 (n 1 z z) z)) (n 4 (n 0 (n 1 z z) z) (n 10 (n 1 z z) z))) (n 14 (n 12 (n 8 z z) (n 12 z z)) (n 10 (n 14 z z) z))) (n 0 (n 0 (n 12 (n 4 z z) (n 12 z z)) (n 0 z (n 8 (n (-2) z z) z))) (n 0 (n 10 (n 6 z z) (n 10 (n 1 z z) z)) (n (-2) z (n 0 (n 1 z z) z))))))) (n (-2) (n 0 (n 0 (n 0 (n 0 (n 0 (n 10 z z) (n (-2) z z)) (n 0 (n (-2) z z) (n 0 (n 1 z z) z))) (n 0 (n 2 (n (-2) z z) z) (n 8 (n 8 z z) (n 0 (n (-2) z z) z)))) (n 1 (n 0 (n 10 (n (-2) z z) (n 0 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n (-2) (n 1 z z) z))) (n 10 (n 6 (n (-2) z z) (n 6 z z)) (n 6 (n 10 z z) z)))) (n 1 (n 0 (n 1 (n 8 z (n 8 z z)) (n 10 z (n 14 (n (-2) z z) z))) (n 14 (n 10 (n 12 z z) (n 0 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n 2 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 8 z z) (n 12 z z)) (n 4 z (n 8 z z))) (n 0 (n 10 (n 12 (n 1 z z) z) (n 14 z z)) (n (-2) (n 6 z z) (n 0 (n (-2) z z) z)))))) (n 2 (n 0 (n 1 (n 0 (n 14 (n 4 z z) (n 14 (n 1 z z) z)) (n 14 (n 10 (n 1 z z) z) z)) (n 0 (n 0 z (n (-2) z z)) (n 2 (n 4 z z) (n 12 z z)))) (n 0 (n 1 (n 0 (n 14 z z) (n 2 z z)) (n 8 (n 10 z z) (n 14 (n (-2) z z) z))) (n 4 (n 0 (n 14 z z) (n (-2) (n 1 z z) z)) (n 0 (n 10 (n 1 z z) z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 4 (n 6 z z) (n (-2) z z)) (n 0 z (n 10 z z))) (n 14 (n 12 (n 8 z z) (n 12 z z)) (n 10 (n 14 z z) (n 0 (n (-2) z z) z)))) (n 1 (n 0 (n 12 z (n 8 (n 1 z z) z)) (n 12 (n 14 (n 1 z z) z) (n 4 (n 1 z z) z))) (n 0 (n 6 (n 2 z z) (n 10 z z)) (n 14 (n (-2) z z) z)))))))), .le⟩
def r1588 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-2) (n 0 (n 0 (n (-5) (n 2 (n 10 z z) (n (-1) z z)) (n (-4) z z)) (n (-4) (n (-4) z z) (n (-2) z z))) (n 0 (n (-1) (n (-3) (n 3 z z) z) z) (n (-4) (n (-3) z z) (n (-5) z z)))) (n 0 (n 0 (n (-1) (n (-5) (n 6 z z) z) (n (-2) z z)) (n (-6) (n (-2) z z) (n (-3) (n (-1) z z) z))) (n 2 (n (-1) (n (-2) (n 11 z z) z) z) (n 2 (n 3 z z) (n 1 z z))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 2 z z) z) (n 2 z z)) (n (-2) (n (-3) z z) (n (-1) z z))) (n 0 (n (-5) (n (-8) (n 7 z z) z) (n (-6) z z)) (n (-7) (n (-6) z z) (n (-4) (n (-1) z z) z)))) (n 0 (n 0 (n (-7) (n 1 (n 10 z z) z) (n (-7) z z)) (n (-4) (n (-4) z z) (n (-2) z z))) (n (-1) (n (-7) (n (-1) z z) (n (-6) z z)) (n (-2) (n 1 z z) (n 5 z z)))))) (n 0 (n 0 (n 0 (n 0 (n (-7) (n 1 (n 12 z z) (n 1 z z)) (n (-8) z z)) (n (-8) (n (-8) z z) (n (-5) z z))) (n 0 (n (-2) (n (-6) (n 5 z z) z) (n (-3) z z)) (n (-5) (n (-4) z z) (n (-3) z z)))) (n 0 (n 0 (n (-4) (n (-8) (n 8 z z) z) (n (-4) z z)) (n (-3) (n (-3) z z) (n (-6) z z))) (n 1 (n (-3) (n (-6) z z) (n (-2) z z)) (n 0 (n 2 z z) (n 3 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n (-2) (n 4 z z) z) z) (n (-3) (n (-5) z z) (n (-1) z z))) (n 2 (n (-8) (n 0 (n 10 z z) z) (n (-8) z z)) (n 2 (n 3 z z) (n (-5) z z)))) (n 0 (n 0 (n 0 (n 0 (n 12 z z) z) (n 1 z z)) (n (-6) (n (-7) z z) (n (-3) (n (-1) z z) z))) (n (-3) (n (-2) (n (-2) z z) (n (-1) z z)) (n (-6) (n (-1) z z) (n 7 z z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) (n 2 (n 10 z z) z) (n (-6) z z)) (n (-6) (n (-6) z z) (n (-3) z z))) (n 1 (n (-1) (n (-4) (n 4 z z) z) (n (-1) z z)) (n (-4) (n (-3) z z) (n (-7) (n (-1) z z) z)))) (n 0 (n 0 (n (-3) (n (-6) (n 7 z z) z) (n (-3) z z)) (n (-8) (n (-2) z z) (n (-4) z z))) (n 1 (n (-2) (n (-4) z z) (n (-1) z z)) (n 1 (n 3 z z) (n 2 z z))))) (n 0 (n 0 (n 0 (n 1 (n (-1) (n 3 z z) z) (n 1 z z)) (n (-3) (n (-3) z z) (n (-1) z z))) (n 2 (n (-7) (n 0 (n 8 z z) z) (n (-7) z z)) (n 3 (n (-8) z z) (n (-4) z z)))) (n 0 (n 0 (n (-8) (n 0 (n 11 z z) z) (n 1 z z)) (n (-5) (n (-5) z z) (n (-2) z z))) (n (-2) (n (-2) (n (-1) z z) (n (-8) z z)) (n (-4) z (n 6 (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n (-8) (n 1 (n 1 z z) z) (n 2 z z)) (n (-2) (n (-2) z z) (n (-7) z z))) (n 0 (n (-4) (n (-7) (n 6 z z) z) (n (-4) z z)) (n (-6) (n (-5) z z) (n (-3) z z)))) (n 0 (n 0 (n (-5) (n 1 (n 9 z z) z) (n (-6) z z)) (n (-3) (n (-3) z z) (n (-8) (n (-1) z z) z))) (n 0 (n (-5) (n (-8) z z) (n (-4) z z)) (n (-1) (n 2 z z) (n 4 z z))))) (n 0 (n 0 (n 0 (n (-1) (n (-4) (n 5 z z) z) z) (n (-4) (n (-7) z z) (n (-2) z z))) (n 2 (n (-1) (n (-1) (n 11 z z) z) z) (n 2 (n 3 z z) (n (-7) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n 2 z z) z) z) (n (-8) (n (-3) z z) (n (-4) z z))) (n (-4) (n (-3) (n (-3) z z) (n (-1) z z)) (n (-8) (n (-2) z z) (n 9 z z)))))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n (-1) (n (-6) (n 2 (n 10 z z) z) (n (-5) z z)) (n (-5) (n (-5) z z) (n (-2) z z))) (n 0 (n (-1) (n (-4) (n 4 z z) z) (n (-1) (n (-1) z z) z)) (n (-4) (n (-3) (n (-1) z z) z) (n (-6) z z)))) (n 0 (n 0 (n (-2) (n (-6) (n 7 z z) z) (n (-2) z z)) (n (-7) (n (-2) z z) (n (-3) z z))) (n 1 (n (-2) (n (-3) (n 12 z z) z) (n (-1) z z)) (n 1 (n 3 z z) (n 2 z z))))) (n 0 (n (-1) (n 0 (n 1 (n 0 (n 3 z z) z) (n 1 (n (-1) z z) z)) (n (-2) (n (-3) (n (-1) z z) z) (n (-1) (n 1 z z) z))) (n 3 (n (-6) (n 0 (n 7 z z) z) (n (-6) z z)) (n (-8) (n (-7) z z) (n (-4) z z)))) (n 0 (n (-1) (n (-7) (n 1 (n 11 z z) z) (n (-8) z z)) (n (-4) (n (-4) z z) (n (-2) z z))) (n (-1) (n (-8) (n (-1) z z) (n (-7) (n (-1) z z) z)) (n (-3) (n 1 (n (-1) z z) z) (n 6 z z)))))) (n 1 (n 0 (n 0 (n 0 (n (-8) (n 1 (n 12 z z) z) (n 2 z z)) (n (-2) (n (-2) z z) (n (-6) (n (-1) z z) z))) (n 0 (n (-3) (n (-6) (n 6 z z) z) (n (-4) z z)) (n (-5) (n (-4) z z) (n (-3) z z)))) (n (-1) (n 0 (n (-5) (n 1 (n 8 z z) z) (n (-5) (n (-1) z z) z)) (n (-3) (n (-3) (n (-1) z z) z) (n (-7) z z))) (n 1 (n (-4) (n (-7) z z) (n (-3) z z)) (n 0 (n 2 z z) (n 3 z z))))) (n (-1) (n 0 (n (-1) (n 0 (n (-3) (n 4 z z) z) z) (n (-4) (n (-6) z z) (n (-2) z z))) (n 2 (n (-1) (n (-1) (n 10 z z) z) (n 0 (n (-1) z z) z)) (n 2 (n 3 (n (-1) z z) z) (n (-6) z z)))) (n 0 (n 1 (n 0 (n (-1) (n 1 z z) z) (n 1 z z)) (n (-7) (n (-8) z z) (n (-3) z z))) (n (-4) (n (-2) (n (-2) (n (-1) z z) z) (n (-1) z z)) (n (-7) (n (-2) (n 1 z z) z) (n 8 z z))))))) (n 0 (n 0 (n 0 (n (-1) (n 0 (n (-7) (n 1 (n 11 z z) z) (n (-7) (n (-1) z z) z)) (n (-7) (n (-7) (n (-1) z z) z) (n (-4) z z))) (n 0 (n (-2) (n (-5) (n 4 z z) z) (n (-2) z z)) (n (-5) (n (-4) z z) (n (-8) z z)))) (n 0 (n (-1) (n (-3) (n (-7) (n 8 z z) z) (n (-4) z z)) (n (-3) (n (-2) z z) (n (-5) z z))) (n 1 (n (-2) (n (-5) z z) (n (-1) (n (-1) z z) z)) (n 1 (n 2 (n (-1) z z) z) (n 3 z z))))) (n 0 (n 0 (n 0 (n 0 (n (-2) (n 4 z z) z) (n 1 z z)) (n (-3) (n (-4) z z) (n (-1) z z))) (n 2 (n (-7) (n 0 (n 9 z z) z) (n (-8) z z)) (n 3 (n 4 z z) (n (-5) z z)))) (n (-1) (n 0 (n (-8) (n 0 (n 11 z z) z) (n 1 (n (-1) z z) z)) (n (-5) (n (-6) (n (-1) z z) z) (n (-3) z z))) (n (-3) (n (-2) (n (-1) z z) (n (-8) z z)) (n (-5) z (n 6 z z)))))) (n (-1) (n (-1) (n 0 (n (-1) (n 1 (n 0 (n 1 z z) z) (n 2 z z)) (n (-2) (n (-2) z z) (n (-8) z z))) (n 1 (n (-5) (n (-8) (n 7 z z) z) (n (-5) (n (-1) z z) z)) (n (-6) (n (-5) (n (-1) z z) z) (n (-3) z z)))) (n 0 (n 0 (n (-6) (n 1 (n 10 z z) z) (n (-6) z z)) (n (-4) (n (-3) z z) (n (-2) z z))) (n 0 (n (-6) (n (-8) (n (-1) z z) z) (n (-5) z z)) (n (-2) (n 2 z z) (n 5 z z))))) (n 0 (n (-1) (n 0 (n (-1) (n (-4) (n 6 z z) z) (n (-1) (n (-1) z z) z)) (n (-5) (n (-8) (n (-1) z z) z) (n (-2) z z))) (n 2 (n (-1) (n (-1) (n 11 z z) z) z) (n 2 (n 3 z z) (n (-8) z z)))) (n 0 (n 0 (n 0 (n (-2) (n 3 z z) z) z) (n (-4) (n (-3) z z) (n (-4) z z))) (n (-5) (n (-3) (n (-3) z z) (n (-1) (n (-1) z z) z)) (n 2 (n (-3) z z) (n 9 z z))))))))), .eq⟩
def r1589 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))), .eq⟩
def r1590 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 6 z z) z) (n 0 (n (-2) z z) z)))), .le⟩
def r1591 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 z (n 0 z (n 0 (n (-2) z z) z)))), .le⟩
def r1592 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) (n 0 z (n 0 (n 1 z z) z))) (n 0 z (n 0 z (n 0 (n (-4) z z) z)))), .le⟩
def r1593 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-8) z z) z) (n 0 (n 5 z z) z))) (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)), .le⟩
def r1594 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) (n 0 (n (-1) z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))), .le⟩
def r1595 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z)))), .le⟩
def r1596 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) (n 0 (n 0 (n 0 z (n 4 z z)) z) z)), .le⟩
def r1597 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n 0 z (n 0 z (n (-2) z z))) z)), .le⟩
def r1598 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 z (n (-2) z z)) z)) (n 0 (n 0 z (n 0 z (n (-4) z z))) z)), .le⟩
def r1599 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) (n 0 z (n 5 z z))) (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n (-1) z z)) z))), .le⟩
def r1600 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 2 z z)) (n 0 z (n (-1) z z))) z) (n 0 (n 0 z (n 0 z (n (-1) z z))) z)), .le⟩
def r1601 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 (n 0 z (n 0 z (n (-2) z z))) (n 0 (n 0 z (n 1 z z)) z))), .le⟩
def r1602 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 z (n 0 z (n 0 z (n (-2) z z))))), .eq⟩
def r1603 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) (n 0 z (n 6 z z))))), .le⟩
def r1604 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))), .le⟩
def r1605 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))), .le⟩
def r1606 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 (n 0 (n 0 (n 5 z z) z) z) (n 0 z (n (-8) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)), .le⟩
def r1607 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 2 z z)))) (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))), .le⟩
def r1608 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 (n 0 (n 0 (n 2 z z) z) z) z))), .le⟩
def r1609 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)), .le⟩
def r1610 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)), .le⟩
def r1611 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)), .le⟩
def r1612 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) (n 0 (n 0 (n (-8) z z) z) z)) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))), .le⟩
def r1613 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 2 z z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)), .le⟩
def r1614 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))), .le⟩
def r1615 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))), .eq⟩
def r1616 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n 6 z z) z)) (n 0 z (n 0 (n (-2) z z) z))))), .le⟩
def r1617 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))), .le⟩
def r1618 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))), .le⟩
def r1619 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n (-8) z z) z)) (n 0 z (n 0 (n 5 z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)), .le⟩
def r1620 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) (n 0 (n 0 z (n 0 (n 8 z z) z)) (n 0 z (n 0 (n (-2) z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 z (n 0 z (n 0 (n (-4) z z) z))))), .le⟩
def r1621 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) (n 0 z (n 0 z (n 0 (n (-2) z z) z))))), .le⟩
def r1622 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)), .le⟩
def r1623 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)), .le⟩
def r1624 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)), .le⟩
def r1625 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) (n 0 (n 0 z (n 5 z z)) z)) (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))), .le⟩
def r1626 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) (n 0 (n 0 z (n (-2) z z)) z)) (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) (n 0 (n 0 (n 0 z (n 1 z z)) z) z))), .le⟩
def r1627 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) (n 0 (n 0 (n 0 z (n 1 z z)) z) z))), .le⟩
def r1628 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))), .eq⟩
def r1629 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) (n 0 (n 0 z (n 0 z (n (-2) z z))) (n 0 (n 0 z (n 6 z z)) z)))), .le⟩
def r1630 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))), .le⟩
def r1631 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z))), .le⟩
def r1632 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) (n 0 (n 0 z (n 0 z (n 5 z z))) (n 0 (n 0 z (n (-8) z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)), .le⟩
def r1633 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) (n 0 (n 0 z (n 0 z (n (-2) z z))) (n 0 (n 0 z (n 8 z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 (n 0 z (n 0 z (n (-4) z z))) z))), .le⟩
def r1634 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) (n 0 (n 0 z (n 0 z (n 2 z z))) z))), .le⟩
def r1635 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)), .le⟩
def r1636 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)), .le⟩
def r1637 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-2) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)), .le⟩
def r1638 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) (n 0 z (n 0 z (n (-8) z z)))) (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))), .le⟩
def r1639 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) (n 0 z (n 0 z (n 8 z z)))) (n 0 z (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 1 z z)))))), .le⟩
def r1640 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n (-1) z z)))))), .le⟩
def r1641 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))), .eq⟩
def r1642 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))), .le⟩
def r1643 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))), .le⟩
def r1644 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))), .le⟩
def r1645 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)), .le⟩
def r1646 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))), .le⟩
def r1647 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))), .le⟩
def r1648 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)), .le⟩
def r1649 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)), .le⟩
def r1650 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)), .le⟩
def r1651 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) (n 0 z (n 0 (n 0 (n 5 z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))), .le⟩
def r1652 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)), .le⟩
def r1653 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))), .le⟩
def r1654 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))), .eq⟩
def r1655 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) (n 0 z (n 0 (n 0 (n 6 z z) z) z))))), .le⟩
def r1656 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))), .le⟩
def r1657 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))), .le⟩
def r1658 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)), .le⟩
def r1659 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))), .le⟩
def r1660 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))), .le⟩
def r1661 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z)), .le⟩
def r1662 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)), .le⟩
def r1663 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)), .le⟩
def r1664 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r1665 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)), .le⟩
def r1666 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r1667 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) (n 8 (n 8 z z) (n 8 (n (-2) z z) z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z)))) (n 1 (n 0 (n 2 (n 2 z z) (n 2 (n (-2) z z) z)) (n 10 (n 12 (n (-2) z z) z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 0 z (n 0 (n 1 z z) z))))) (n 1 (n 0 (n 1 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 4 (n 4 z z) (n 4 (n (-2) z z) z)) (n 14 (n 14 (n (-2) z z) z) (n 14 z z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 12 (n 12 z z) (n 12 (n 1 z z) z))) (n 0 (n 6 (n 8 (n (-2) z z) z) (n 6 z z)) z)))) (n 0 (n 0 (n 1 (n 0 (n 0 (n 2 z z) (n 0 (n (-2) z z) z)) (n 8 (n 8 (n (-2) z z) z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 (n 1 z z) z)))) (n 0 (n 1 (n 2 (n 2 z z) (n 2 z z)) (n 12 (n 12 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 (n (-2) z z) z)) (n 0 (n 0 (n (-2) z z) z) z)))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 (n 1 z z) z))) (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 0 z (n 14 z z)))) (n 1 (n 0 (n 4 (n 4 z z) (n 4 (n (-2) z z) z)) (n 12 (n 12 (n (-2) z z) z) (n 12 z z))) (n 0 (n 8 (n 8 z z) (n 8 z z)) (n 0 z (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) (n 8 (n 8 z z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 (n (-2) z z) z)) (n 14 (n 14 (n (-2) z z) z) (n 12 z z)))) (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 12 z z) (n 10 (n 1 z z) z))) (n 0 (n 6 (n 6 (n (-2) z z) z) (n 6 z z)) z))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 (n (-2) z z) z)) (n 10 (n 10 (n (-2) z z) z) (n 10 z z))) (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 0 (n 14 z z) (n 14 (n 1 z z) z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 0 (n 8 (n 8 z z) (n 6 (n (-2) z z) z)) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 z z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 2 (n (-2) z z) z)) (n 12 (n 12 (n (-2) z z) z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 (n (-2) z z) z)) (n 0 (n 0 (n (-2) z z) z) (n 14 z z)))) (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 12 (n 14 z z) (n 12 (n 1 z z) z))) (n 0 (n 8 (n 8 (n (-2) z z) z) (n 8 z z)) (n 0 (n 0 (n (-2) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) (n 8 (n 8 z z) (n 8 (n 1 z z) z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z)))) (n (-2) (n 0 (n 2 (n 2 z z) (n 2 (n 1 z z) z)) (n 10 (n 12 (n 1 z z) z) (n 10 (n (-2) z z) z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) z))) (n (-2) (n 0 (n (-2) (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 4 (n 6 z z) (n 4 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n 14 (n (-2) z z) z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 2 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 0 (n 6 (n 8 (n 1 z z) z) (n 6 z z)) z)))) (n 0 (n 0 (n (-2) (n 0 (n 0 (n 2 z z) (n 2 (n 1 z z) z)) (n 10 (n 10 (n 1 z z) z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 z z)))) (n 0 (n (-2) (n 2 (n 4 z z) (n 2 z z)) (n 12 (n 12 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 0 (n (-2) z z) z))))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) (n 0 z (n 14 z z)))) (n (-2) (n 0 (n 4 (n 4 z z) (n 4 (n 1 z z) z)) (n 12 (n 12 (n 1 z z) z) (n 12 (n (-2) z z) z))) (n 0 (n 8 (n 8 z z) (n 8 z z)) z))))) (n 0 (n (-2) (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) (n 8 (n 8 z z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 (n 1 z z) z)) (n 14 (n 14 (n 1 z z) z) (n 12 (n (-2) z z) z)))) (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 12 (n 12 z z) (n 10 z z))) (n 0 (n 6 (n 6 (n 1 z z) z) (n 6 z z)) z))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 (n 1 z z) z)) (n 10 (n 10 (n 1 z z) z) (n 10 (n (-2) z z) z))) (n 0 (n 4 (n 6 z z) (n 4 z z)) (n 0 z (n 14 z z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 4 z z)) (n 12 (n 12 z z) (n 12 z z))) (n 0 (n 8 (n 8 z z) (n 6 (n 1 z z) z)) (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 8 z z))) (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 14 z z)))) (n 0 (n 0 (n 2 (n 4 z z) (n 2 (n 1 z z) z)) (n 12 (n 12 (n 1 z z) z) (n 12 (n (-2) z z) z))) (n 0 (n 6 (n 6 z z) (n 6 z z)) z))) (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 2 z z)) (n 10 (n 10 z z) (n 10 z z))) (n 0 (n 6 (n 6 z z) (n 6 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 14 (n (-2) z z) z)))) (n 0 (n 0 (n 4 (n 4 z z) (n 4 z z)) (n 14 (n 14 z z) (n 12 z z))) (n 0 (n 8 (n 8 (n 1 z z) z) (n 8 z z)) (n 2 (n 0 (n 1 z z) z) z)))))))), .le⟩
def r1668 : Row := ⟨(n 0 (n 0 z (n (-1) z z)) (n 0 (n (-16) z z) (n 0 (n 16 z z) z))), .le⟩
def r1669 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)), .le⟩
def r1670 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z)), .le⟩
def r1671 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))), .le⟩
def r1672 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r1673 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))) z)), .le⟩
def r1674 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r1675 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))), .le⟩
def r1676 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))), .le⟩
def r1677 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))), .le⟩
def r1678 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 20 z z)) z) z) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-7) z z) z)))))), .le⟩
def r1679 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)))), .le⟩
def r1680 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)))), .le⟩
def r1681 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)), .le⟩
def r1682 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))), .le⟩
def r1683 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 11 z z)) z) z)))), .le⟩
def r1684 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))) (n (-1) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 (n 1 z z) z)) (n 1 (n 1 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 (n 1 z z) z) (n 1 z z)) (n 1 (n 1 (n 1 z z) z) z))))))) (n 0 (n (-8) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 0 (n 1 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 1 (n 1 z z) (n 1 z z)) (n 1 (n 1 z z) z)))))))), .le⟩
def r1685 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z (n 1 z z)) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)) (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) (n (-1) z z) z) (n (-1) z z)) (n (-1) (n (-1) (n (-1) z z) z) z))))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n 0 (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n (-1) (n (-1) z z) (n (-1) z z)) (n (-1) (n (-1) z z) z)))))))), .le⟩
def r1686 : Row := ⟨(n 1 (n 0 (n 0 z (n 4 z z)) (n (-1) z z)) (n (-1) (n (-8) z (n (-1) z z)) z)), .le⟩
def r1687 : Row := ⟨(n 0 (n 0 (n (-1) z z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) z), .le⟩
def r1688 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) (n 0 z (n (-1) z z))), .le⟩
def r1689 : Row := ⟨(n (-3499) z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)))), .le⟩
def r1690 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)))), .le⟩
def r1691 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)))), .le⟩
def r1692 : Row := ⟨(n (-20999) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z) z)))), .le⟩
def r1693 : Row := ⟨(n (-59999) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 6 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z) z)), .le⟩
def r1694 : Row := ⟨(n (-165000) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z))) z), .le⟩
def r1695 : Row := ⟨(n (-5396000) (n 20 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-24) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 27 z z)) z) z) z) z) z))) z), .le⟩
def r1696 : Row := ⟨(n (-8443654) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 855 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 285 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1079) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1250 z z)) z) z) z) z) z)))), .le⟩
def r1697 : Row := ⟨(n (-8218788) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 855 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1079) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z)))), .le⟩
def r1698 : Row := ⟨(n (-8144175) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 855 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1079) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z)))), .le⟩
def r1699 : Row := ⟨(n (-8113225) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 855 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1079) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1249 z z)) z) z) z) z) z)))), .le⟩
def r1700 : Row := ⟨(n (-72692046) (n 235 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 384 z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1495 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-970) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1326 z z)) z) z) z) z) z)))), .le⟩
def r1701 : Row := ⟨(n (-201721429) (n 706 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-559) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1962 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-759) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1437 z z)) z) z) z) z) z)))), .le⟩
def r1702 : Row := ⟨(n (-356502766) (n 1272 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1690) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2478 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-520) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1497 z z)) z) z) z) z) z)))), .le⟩
def r1703 : Row := ⟨(n (-549979437) (n 1979 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3103) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 284 z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3055 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-245) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1460 z z)) z) z) z) z) z)))), .le⟩
def r1704 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1705 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)))), .le⟩
def r1706 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1707 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z))), .le⟩
def r1708 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)))), .le⟩
def r1709 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1710 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1711 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z))), .le⟩
def r1712 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z))), .le⟩
def r1713 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z)), .le⟩
def r1714 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z) z)), .le⟩
def r1715 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z)), .le⟩
def r1716 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z))), .le⟩
def r1717 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z)), .le⟩
def r1718 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z)), .le⟩
def r1719 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z)), .le⟩
def r1720 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)))), .le⟩
def r1721 : Row := ⟨(n 1482349 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)) z)))), .le⟩
def r1722 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z) z), .le⟩
def r1723 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z)), .le⟩
def r1724 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z)) z), .le⟩
def r1725 : Row := ⟨(n (-15) z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-524288) z z)) z) z) z))) z))), .le⟩
def r1726 : Row := ⟨(n 10485745 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4194304) z z)) z)) (n 0 (n 0 (n 0 z (n 8388608 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 10485760 z z)) z) z) z)))))), .le⟩
def r1727 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z)), .le⟩
def r1728 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))))), .le⟩
def r1729 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z))), .le⟩
def r1730 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))))), .le⟩
def r1731 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z)) z) z)), .le⟩
def r1732 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z))) z)), .le⟩
def r1733 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z))))) z)), .le⟩
def r1734 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)))) z))), .le⟩
def r1735 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z))), .le⟩
def r1736 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) z)), .le⟩
def r1737 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z)) z), .le⟩
def r1738 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) z)), .le⟩
def r1739 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z) z), .le⟩
def r1740 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) z)), .le⟩
def r1741 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z)), .le⟩
def r1742 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) z)), .le⟩
def r1743 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))))), .le⟩
def r1744 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) z), .le⟩
def r1745 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)))), .le⟩
def r1746 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z))), .le⟩
def r1747 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) z)), .le⟩
def r1748 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))))), .le⟩
def r1749 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))))), .le⟩
def r1750 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) z) z)), .le⟩
def r1751 : Row := ⟨(n 5242874 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1048575) z z)) z)) z) z) z) z)) z), .le⟩
def r1752 : Row := ⟨(n (-28) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z) z) z)) z), .le⟩
def r1753 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z)), .le⟩
def r1754 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))))), .le⟩
def r1755 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z))), .le⟩
def r1756 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)))), .le⟩
def r1757 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z)), .le⟩
def r1758 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z))), .le⟩
def r1759 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))))), .le⟩
def r1760 : Row := ⟨(n 1572849 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-524288) z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z))))) z), .le⟩
def r1761 : Row := ⟨(n 2621425 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-524288) z z)) z)) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)))) z)), .le⟩
def r1762 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))))), .le⟩
def r1763 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z)), .le⟩
def r1764 : Row := ⟨(n 1572849 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5242880 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1048576) z z)) z)) (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4194304) z z)) z) z)) z) z) z))), .le⟩
def r1765 : Row := ⟨(n 262129 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-262144) z z)) z)) (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-524288) z z)) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 524288 z z)) z) z) z))) z))), .le⟩
def r1766 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-524288) z z)) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-524288) z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2621440 z z)) z) z) z))) z))), .le⟩
def r1767 : Row := ⟨(n 1048574 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1048575) z z)) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 10485760 z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 6291456 z z)) z) z) z))) z) z)), .le⟩
def r1768 : Row := ⟨(n 524273 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-524288) z z)) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 6291456 z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) z))) z) z)), .le⟩
def r1769 : Row := ⟨(n 5242874 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1048575) z z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)) z)), .le⟩
def r1770 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1048576 z z)) z)) z) z) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z))), .le⟩
def r1771 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z))), .le⟩
def r1772 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4194304) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))))), .le⟩
def r1773 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z))), .le⟩
def r1774 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)) z)), .le⟩
def r1775 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z)) z))) z)), .le⟩
def r1776 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z))) z) z))), .le⟩
def r1777 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1048576 z z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))))), .le⟩
def r1778 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 10485760 z z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3145728) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 16777216 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4194304) z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 18874368 z z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 20971520 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 35651584 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8388608) z z)) z) z)) z)) z))), .le⟩
def r1779 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2097152 z z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3145728) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 16777216 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4194304) z z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 18874368 z z)) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 12582912 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 35651584 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z))) z) z))), .le⟩
def r1780 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 10485760 z z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3145728) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 16777216 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8388608) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 18874368 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) (n 0 (n 0 (n 0 z (n 20971520 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 35651584 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4194304) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8388608) z z)) z) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-10485760) z z)) z) z) z)))))), .le⟩
def r1781 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2097152 z z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3145728) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 16777216 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8388608) z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 3145728 z z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 18874368 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) (n 0 (n 0 (n 0 z (n 12582912 z z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 35651584 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4194304) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z) (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-10485760) z z)) z) z) z)))))), .le⟩
def r1782 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z))), .le⟩
def r1783 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)))), .le⟩
def r1784 : Row := ⟨(n (-1) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z))), .le⟩
def r1785 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)) z) z)) z), .eq⟩
def r1786 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)) z) z))), .eq⟩
def r1787 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)) z)) z)), .eq⟩
def r1788 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z))) z), .eq⟩
def r1789 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) z)), .eq⟩
def r1790 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1048575) z z)) z)) z) z) z) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z))), .eq⟩
def r1791 : Row := ⟨(n (-1482999) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)))), .le⟩
def r1792 : Row := ⟨(n 1048574 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 10485760 z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 6291456 z z)) z) z) z))) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)) z)))), .le⟩
def r1793 : Row := ⟨(n (-1069545) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-10485760) z z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-6291456) z z)) z) z) z))) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z)) z)))), .le⟩
def r1794 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))) z)), .le⟩
def r1795 : Row := ⟨(n 57671610 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 15 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 10485760 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-6291456) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 33554432 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-14) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8388608 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 52428800 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-10485760) z z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-10) z z)) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 31457280 z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-10485760) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 71303168 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-10) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8388608 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-19) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-10) z z)) z) z) z) z))))), .le⟩
def r1796 : Row := ⟨(n 0 z (n 1 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))) z)), .eq⟩
def r1797 : Row := ⟨(n 2097152 (n 0 (n 1 z z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))))) z), .eq⟩
def r1798 : Row := ⟨(n 2097152 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) z) z)) (n 1 (n 0 z (n 2 z z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1048576) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))))), .eq⟩
def r1799 : Row := ⟨(n 1048576 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) z) z)) (n 0 (n 4 z z) (n 1 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 4194304 z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-5242880) z z)) z) z) z))) z))), .eq⟩
def r1800 : Row := ⟨(n (-5242874) (n (-1) z z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z))), .eq⟩
def r1801 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)))), .eq⟩
def r1802 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)))), .eq⟩
def r1803 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)))) z), .eq⟩
def r1804 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) z)), .eq⟩
def r1805 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))))), .eq⟩
def r1806 : Row := ⟨(n 11009985 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)) z))), .le⟩
def r1807 : Row := ⟨(n (-5518542) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z))), .le⟩
def r1808 : Row := ⟨(n (-318677137914) (n 1206632 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1447522) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-100585) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1430426 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-98975) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1367804 z z)) z) z) z) z) z)))), .le⟩
def r1809 : Row := ⟨(n (-317864298651) (n 1199777 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1452164) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-100585) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1430426 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-99229) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1367804 z z)) z) z) z) z) z)))), .le⟩
def r1810 : Row := ⟨(n (-317196669767) (n 1192923 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1456806) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-100585) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1430426 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-99484) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1367803 z z)) z) z) z) z) z)))), .le⟩
def r1811 : Row := ⟨(n (-316674251295) (n 1186068 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1461449) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-100585) z z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1430425 z z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-99739) z z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1367804 z z)) z) z) z) z) z)))), .le⟩
def r1812 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n 10 (n 30 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 4 (n (-1) z z) z))) (n 0 (n 4 (n 0 (n 8 z z) z) (n 8 z z)) (n 8 (n 12 z z) z))) (n 0 (n 1 (n 14 (n 0 (n 16 z z) (n 1 z z)) (n 0 (n (-1) z z) z)) (n 0 (n 8 (n (-1) z z) z) (n 4 z z))) (n 14 (n 12 (n 2 (n 32 z z) z) (n 12 (n 1 z z) z)) (n 12 (n 14 (n 1 z z) z) (n 4 z z))))) (n 0 (n 0 (n 0 (n 10 (n 4 (n 4 z z) z) (n 14 z z)) (n 12 (n 4 z z) (n 8 z z))) (n (-1) (n 14 (n 8 (n 20 z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 4 z z)))) (n 1 (n 0 (n 0 (n 14 (n 28 z z) z) (n 0 (n 1 z z) z)) (n 6 (n 2 (n 1 z z) z) (n 10 z z))) (n 0 (n 0 (n 8 (n (-1) z z) z) z) (n 4 (n 4 z z) (n 16 z z)))))) (n 2 (n 1 (n 0 (n 1 (n 0 (n 8 (n 34 z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 1 (n 2 (n 0 (n 12 z z) z) (n 0 (n 1 z z) z)) (n 6 (n 6 (n 1 z z) z) (n 8 z z)))) (n 0 (n 0 (n 0 (n 0 (n 24 z z) z) (n 8 z z)) (n 10 (n 6 z z) z)) (n 10 (n 2 (n 0 (n 1 z z) z) (n 2 (n (-1) z z) z)) (n 0 (n 6 (n (-1) z z) z) (n 10 z z))))) (n 0 (n 1 (n 0 (n 6 (n 12 (n 12 z z) z) (n 2 (n 1 z z) z)) (n 10 (n 0 (n 1 z z) z) (n 16 z z))) (n 8 (n 0 (n 12 (n 28 z z) z) (n 8 z z)) (n 6 (n 8 z z) (n 4 z z)))) (n 0 (n 0 (n 6 (n 8 (n 32 z z) z) (n 12 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 8 z z))) (n 2 (n 8 (n 4 z z) (n 6 (n 1 z z) z)) (n 0 z (n 20 z z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 14 (n 32 z z) (n 1 z z)) z) (n 0 z (n 2 (n 1 z z) z))) (n 0 (n 8 (n 16 (n 12 z z) z) (n 4 (n (-1) z z) z)) (n 12 (n 16 (n (-1) z z) z) z))) (n 1 (n 0 (n 0 (n 4 (n 20 z z) z) (n 0 (n 1 z z) z)) (n 0 (n 12 (n 1 z z) z) z)) (n 6 (n 4 (n 0 (n (-1) z z) z) (n 6 z z)) (n 6 (n 16 z z) (n 8 z z))))) (n 1 (n 0 (n 1 (n 14 (n 2 (n 8 z z) z) (n 8 (n (-1) z z) z)) (n 6 (n 8 (n (-1) z z) z) (n 12 z z))) (n 6 (n 0 (n 8 (n 20 z z) z) (n 0 (n 1 z z) z)) (n 14 (n 0 (n 1 z z) z) (n 8 z z)))) (n 0 (n 1 (n 0 (n 4 (n 32 z z) z) (n 8 z z)) (n 2 (n 2 z z) (n 14 z z))) (n 0 (n 4 (n 12 (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 18 z z)))))) (n 0 (n 0 (n 1 (n 0 (n 0 (n 12 (n 2 z z) z) (n 10 (n 1 z z) z)) (n 8 (n 8 (n 1 z z) z) (n 0 (n (-1) z z) z))) (n 0 (n 0 (n 0 (n 16 z z) z) (n 16 z z)) (n 0 (n 4 z z) (n 12 z z)))) (n 0 (n 1 (n 6 (n 10 (n 24 z z) z) (n 0 (n (-1) z z) z)) (n 14 (n 10 (n (-1) z z) z) z)) (n 2 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 10 (n 1 z z) z) (n 12 z z))))) (n 0 (n 0 (n 0 (n 2 (n 0 (n 12 z z) z) (n 16 z z)) (n 4 z (n 8 z z))) (n 12 (n 8 (n 8 (n 30 z z) z) (n 8 (n (-1) z z) z)) (n 8 (n 10 (n (-1) z z) z) z))) (n 1 (n (-1) (n 10 (n 6 (n 4 z z) z) (n 4 (n 1 z z) z)) (n 0 (n 8 (n 1 z z) z) (n 2 z z))) (n 0 (n 4 (n 2 (n (-1) z z) z) (n 10 z z)) (n 0 (n 4 (n (-1) z z) z) (n 26 z z)))))))) (n (-1) (n 0 (n 0 (n 4 (n 0 (n 0 (n 0 (n 12 (n 30 z z) (n (-1) z z)) z) (n 0 z (n 6 z z))) (n 0 (n 6 (n 0 (n 10 z z) z) (n 2 z z)) (n 10 (n 14 z z) z))) (n (-1) (n 0 (n 0 (n 0 (n 20 z z) z) (n 12 z z)) (n 0 (n 10 z z) (n 6 (n (-1) z z) z))) (n 4 (n 2 (n 0 (n 32 z z) z) (n 4 z z)) (n 4 (n 14 z z) (n 6 (n 1 z z) z))))) (n (-1) (n 0 (n (-1) (n 12 (n 16 (n 8 z z) z) (n 6 z z)) (n 14 (n 6 z z) (n 10 z z))) (n 14 (n 0 (n 6 (n 20 z z) z) (n 12 z z)) (n 0 z (n 6 (n (-1) z z) z)))) (n 0 (n 0 (n 2 (n 16 (n 30 z z) z) z) (n 8 (n 4 z z) (n 12 (n 1 z z) z))) (n 6 (n 0 (n 10 z z) z) (n 0 (n 6 z z) (n 18 z z)))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n 10 (n 36 z z) z) (n 8 z z)) (n 6 (n 6 z z) z)) (n 0 (n 0 (n 12 (n 16 z z) z) z) (n 8 (n 8 z z) (n 10 (n 1 z z) z)))) (n 0 (n (-1) (n 0 (n 8 (n 24 z z) z) z) (n 12 (n 8 z z) z)) (n 10 z (n 8 (n 8 z z) (n 12 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 8 (n 0 (n 12 z z) z) (n 4 z z)) (n 2 z (n 6 (n 1 z z) z))) (n 10 (n 6 (n 6 (n 28 z z) z) (n 6 z z)) (n 6 (n 8 z z) z))) (n (-1) (n 0 (n 8 (n 4 z z) (n 14 z z)) (n 0 z (n 10 (n (-1) z z) z))) (n 0 (n 10 (n 6 z z) (n 8 z z)) (n 0 z (n 24 (n 1 z z) z))))))) (n 0 (n 0 (n (-1) (n 0 (n (-1) (n 0 (n 6 (n 32 z z) z) z) z) (n (-1) (n 0 (n 0 (n 12 z z) z) z) (n 4 (n 4 z z) (n 0 (n (-1) z z) z)))) (n 0 (n 0 (n 10 (n 0 (n 22 z z) z) z) (n 8 (n 14 z z) (n 0 (n 1 z z) z))) (n 8 (n 6 z (n 8 z z)) (n 8 (n 6 z z) (n 10 z z))))) (n 0 (n (-1) (n 0 (n 4 (n 0 (n 10 z z) z) (n 10 z z)) (n 8 z (n 14 (n (-1) z z) z))) (n 8 (n 10 (n 10 (n 24 z z) z) z) (n 16 (n 16 z z) (n 2 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 6 (n 32 z z) z) (n 10 z z)) (n 4 z (n 6 z z))) (n 0 (n 6 (n 14 z z) (n 16 z z)) (n 0 (n 8 (n 1 z z) z) (n 20 (n (-1) z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 8 (n 2 (n 2 z z) z) (n 12 z z)) (n 10 (n 10 z z) (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 18 z z) z) z) (n 2 (n 6 z z) (n 14 z z)))) (n (-1) (n 0 (n 0 (n 12 (n 28 z z) z) (n 4 z z)) (n 4 (n 12 z z) (n 8 (n (-1) z z) z))) (n 4 (n 0 (n 16 z z) z) (n 0 (n 12 z z) (n 14 (n 1 z z) z))))) (n (-1) (n 0 (n (-1) (n 4 (n 8 (n 16 z z) z) z) (n 0 z (n 10 z z))) (n 14 (n 10 (n 10 (n 32 z z) z) (n 10 z z)) (n 10 (n 12 z z) (n 0 (n (-1) z z) z)))) (n 0 (n 1 (n 12 (n 0 (n 8 z z) z) (n 6 z z)) (n 6 (n 10 z z) (n 4 (n 1 z z) z))) (n 0 (n 6 (n 4 z z) (n 12 z z)) (n 8 z (n 28 z z))))))))), .le⟩
def r1813 : Row := ⟨(n (-343726864050) (n 1363823 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-169801) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1548125) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 19 z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1644 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1531030 z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3062315 z z)) z) z) z) z) z)))), .le⟩
def r1814 : Row := ⟨(n (-342914027589) (n 1356968 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-169801) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1552768) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 19 z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1390 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1531030 z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3062315 z z)) z) z) z) z) z)))), .le⟩
def r1815 : Row := ⟨(n (-342246401506) (n 1350114 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-169801) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1557410) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 19 z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1135 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1531030 z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3062315 z z)) z) z) z) z) z)))), .le⟩
def r1816 : Row := ⟨(n (-341723985834) (n 1343259 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-169801) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1562052) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 19 z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 880 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1531029 z z)) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3062314 z z)) z) z) z) z) z)))), .le⟩
def r1817 : Row := ⟨(n 5 (n (-2) (n 0 (n 1 z z) z) z) (n 2 (n 0 z (n 4 z z)) z)), .le⟩
def r1818 : Row := ⟨(n 4 (n (-1) z (n 1 z z)) (n 1 (n 0 z (n 4 z z)) z)), .le⟩
def r1819 : Row := ⟨(n 1048575 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) z) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z))), .lt⟩
def r1820 : Row := ⟨(n 1048575 (n 0 (n 0 (n 1 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z)) z) z) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z) z))) z))), .eq⟩
def r1821 : Row := ⟨(n (-1048575) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2097152 z z)) z) z)) z) z) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2097152) z z)) z) z) z))) z))), .le⟩
def r1822 : Row := ⟨(n 2 (n (-1) (n 1 z z) (n 0 z (n 2 z z))) z), .le⟩
def r1823 : Row := ⟨(n (-1) (n 0 (n 0 (n 1 z z) z) z) (n (-1) (n 4 z (n (-2) z z)) (n 1 z z))), .eq⟩
def r1824 : Row := ⟨(n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 z (n 1 z z))) z), .le⟩
def r1825 : Row := ⟨(n 2 (n 0 (n 1 (n (-4) z z) z) (n 0 z (n 2 z z))) (n (-1) z z)), .eq⟩
def r1826 : Row := ⟨(n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-1) z z))) z), .eq⟩
def r1827 : Row := ⟨(n 1 (n 0 (n 0 (n (-1) z z) z) z) (n 1 (n (-4) z (n 2 z z)) (n (-1) z z))), .le⟩
def r1828 : Row := ⟨(n (-1) (n 0 z (n 0 z (n 1 z z))) (n (-1) (n 4 z (n (-2) z z)) (n 1 z z))), .eq⟩
def r1829 : Row := ⟨(n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n (-1) z z))) z), .le⟩
end RowTable
namespace j1_force1
open RowTable
def rows : Array Row := #[
  r50,r455,r1043,r247,r360,r128,r387,r393,r114,r284,r250,r1044,r151,r436,r175,r36,r294,r396,r1045,r219,r92,r382,r376,r228,r319,r1046,r344,r322,r189,r279,r338,r1047,
  r427,r230,r244,r119,r290,r136,r1048,r366,r162,r221,r196,r14,r1049,r308,r208,r300,r453,r324,r339,r1050,r74,r238,r116,r275,r161,r296,r1051,r394,r15,r460,r472,r479,
  r1052,r13,r276,r129,r1053,r220,r118,r1054,r59,r321,r424,r193,r264,r1055,r357,r293,r469,r67,r326,r149,r1056,r442,r273,r277,r185,r227,r435,r1057,r141,r372,r132,r282,
  r89,r1058,r95,r283,r150,r217,r72,r242,r1059,r121,r32,r63,r12,r154,r1060,r28,r58,r181,r347,r123,r152,r124,r1061,r60,r327,r41,r54,r243,r158,r1062,r107,r379,
  r306,r461,r412,r1063,r18,r255,r29,r1064,r473,r303,r69,r407,r231,r377,r160,r7,r451,r210,r53,r334,r81,r257,r97,r343,r30,r105,r6,r408,r24,r286,r176,r287,
  r380,r179,r383,r378,r297,r22,r122,r368,r318,r1065,r440,r388,r483,r475,r263,r1066,r410,r317,r104,r23,r207,r418,r1067,r437,r309,r301,r465,r361,r1068,r233,r73,r390,
  r62,r80,r374,r1069,r111,r38,r256,r212,r209,r1070,r1071,r288,r245,r223,r363,r402,r1072,r367,r75,r131,r399,r248,r362,r1073,r153,r305,r178,r190,r462,r1074,r182,r144,
  r289,r292,r159,r389,r64,r1075,r258,r285,r315,r445,r450,r93,r1076,r329,r240,r134,r420,r400,r1077,r31,r17,r148,r103,r466,r169,r1078,r355,r346,r481,r345,r397,r1079,
  r100,r328,r171,r365,r135,r311,r1080,r443,r369,r125,r467,r371,r1081,r1082,r349,r164,r98,r452,r302,r1083,r249,r214,r425,r127,r259,r422,r1084,r188,r354,r261,r482,r471,
  r1085,r186,r42,r307,r203,r200,r37,r224,r454,r65,r401,r84,r82,r156,r438,r170,r268,r265,r142,r108,r77,r464,r25,r218,r9,r167,r194,r21,r272,r350,r262,r331,
  r313,r48,r215,r70,r34,r395,r10,r449,r476,r204,r45,r342,r117,r478,r1086,r1087,r480,r225,r348,r66,r130,r299,r71,r137,r184,r341,r139,r340,r177,r168,r68,r447,
  r61,r405,r320,r391,r295,r411,r198,r236,r133,r428,r78,r291,r269,r106,r165,r11,r51,r381,r1,r254,r386,r163,r52,r314,r101,r2,r172,r246,r235,r20,r5,r364,
  r457,r1088,r1089,r1090,r1091,r1092,r352,r1093,r1094,r1095,r1096,r1097,r1098,r1099,r1100,r312,r430,r3,r456,r332,r444,r1101,r115,r166,r0,r448,r426,r1102,r429,r432,r421,r47,
  r470,r423,r1103,r138,r145,r370,r409,r222,r192,r1104,r463,r79,r441,r398,r353,r1105,r191,r234,r110,r459,r404,r43,r88,r439,r403,r304,r146,r140,r416,r226,r86,r180,
  r431,r147,r120,r260,r187,r446,r267,r266,r384,r1106,r1107,r1108,r1109,r1110,r474,r337,r1111,r16,r310,r202,r237,r113,r4,r1112,r1113,r1114,r1115,r1116,r1117,r1118,r1119,r1120,
  r1121,r1122,r1123,r1124,r1125,r1126,r1127,r1128,r1129,r1130,r1131,r1132,r1133,r1134,r1135,r1136,r1137,r1138,r1139,r1140,r1141,r1142,r1143,r1144,r1145,r1146,r1147,r1148,r1149,r270,r419,r143,
  r183,r415,r112,r359,r44,r213,r216,r94,r351,r1150,r27,r253,r1151,r1152,r1153,r1154,r1155,r1156,r1157,r1158,r1159,r1160,r1161,r1162,r1163,r1164,r1165,r1166,r1167,r1168,r1169,r1170,
  r1171,r1172,r1173,r1174,r1175,r1176,r1177,r1178,r1179,r1180,r1181,r1182,r1183,r1184,r232,r173,r271,r335,r205,r46,r33,r56,r40,r102,r356,r109,r211,r1185,r414,r8,r1186,r1187,
  r1188,r458,r434,r87,r1189,r1190,r1191,r1192,r1193,r1194,r1195,r1196,r1197,r1198,r1199,r1200,r1201,r1202,r1203,r1204,r1205,r1206,r1207,r1208,r1209,r1210,r1211,r1212,r1213,r1214,r1215,r1216,
  r1217,r1218,r1219,r1220,r1221,r1222,r1223,r1224,r1225,r1226,r229,r199,r316,r1227,r1228,r1229,r1230,r90,r99,r49,r1231,r239,r417,r433,r1232,r1233,r1234,r1235,r1236,r1237,r1238,r1239,
  r1240,r1241,r1242,r1243,r1244,r1245,r1246,r1247,r1248,r1249,r1250,r1251,r1252,r1253,r1254,r1255,r1256,r1257,r1258,r1259,r1260,r1261,r1262,r1263,r1264,r1265,r1266,r1267,r1268,r1269,r1270,r1271,
  r96,r358,r274,r392,r57,r251,r157,r280,r201,r333,r373,r281,r91,r325,r197,r19,r1272,r1273,r1274,r1275,r1276,r1277,r1278,r1279,r1280,r1281,r1282,r1283,r1284,r1285,r1286,r1287,
  r1288,r1289,r1290,r1291,r1292,r1293,r1294,r1295,r1296,r1297,r1298,r1299,r1300,r1301,r1302,r1303,r1304,r468,r206,r76,r241,r26,r85,r174,r406,r330,r323,r413,r155,r1305,r1306,r1307,
  r1308,r1309,r1310,r1311,r1312,r1313,r1314,r1315,r1316,r1317,r1318,r1319,r1320,r1321,r1322,r1323,r1324,r1325,r1326,r1327,r1328,r1329,r1330,r1331,r1332,r1333,r1334,r1335,r1336,r1337,r1338,r1339,
  r1340,r1341,r1342,r1343,r1344,r1345,r1346,r1347,r1348,r1349,r1350,r1351,r1352,r1353,r1354,r1355,r1356,r1357,r1358,r1359,r1360,r1361,r1362,r1363,r1364,r1365,r1366,r1367,r1368,r1369,r1370,r1371,
  r1372,r1373,r1374,r1375,r1376,r1377,r1378,r1379,r1380,r1381,r1382,r1383,r1384,r1385,r1386,r1387,r1388,r1389,r1390,r1391,r1392,r1393,r1394,r1395,r1396,r1397,r1398,r1399,r1400,r1401,r1402,r1403,
  r1404,r1405,r1406,r1407,r1408,r1409,r1410,r1411,r1412,r1413,r1414,r1415,r1416,r1417,r1418,r1419,r1420,r1421,r1422,r1423,r1424,r1425,r1426,r1427,r1428,r1429,r1430,r1431,r1432,r1433,r1434,r1435,
  r1436,r1437,r1438,r1439,r1440,r1441,r1442,r1443,r1444,r1445,r1446,r1447,r1448,r1449,r1450,r1451,r1452,r1453,r1454,r1455,r1456,r1457,r1458,r1459,r1460,r1461,r1462,r1463,r1464,r1465,r1466,r1467,
  r1468,r1469,r1470,r1471,r1472,r1473,r1474,r1475,r1476,r1477,r1478,r1479,r1480,r1481,r1482,r1483,r1484,r1485,r1486,r1487,r1488,r1489,r1490,r1491,r1492,r1493,r1494,r1495,r1496,r1497,r1498,r1499,
  r1500,r1501,r1502,r1503,r1504,r1505,r1506,r1507,r1508,r1509,r1510,r1511,r1512,r1513,r1514,r1515,r1516,r1517,r1518,r1519,r1520,r1521,r1522,r1523,r1524,r1525,r1526,r1527,r1528,r1529,r1530,r1531,
  r1532,r1533,r1534,r1535,r1536,r1537,r1538,r1539,r1540,r1541,r1542,r1543,r1544,r1545,r1546,r1547,r1548,r1549,r1550,r1551,r1552,r1553,r1554,r1555,r1556,r1557,r1558,r1559,r1560,r1561,r1562,r1563,
  r1564,r1565,r1566,r1567,r1568,r1569,r1570,r1571,r1572,r1573,r1574,r1575,r1576,r1577,r1578,r1579,r1580,r886,r887,r1581,r889,r1582,r1583,r1584,r1585,r1586,r1587,r1588,r1589,r1590,r1591,r1592,
  r1593,r1594,r1595,r1596,r1597,r1598,r1599,r1600,r1601,r1602,r1603,r1604,r1605,r1606,r1607,r1608,r1609,r1610,r1611,r1612,r1613,r1614,r1615,r1616,r1617,r1618,r1619,r1620,r1621,r1622,r1623,r1624,
  r1625,r1626,r1627,r1628,r1629,r1630,r1631,r1632,r1633,r1634,r1635,r1636,r1637,r1638,r1639,r1640,r1641,r1642,r1643,r1644,r1645,r1646,r1647,r1648,r1649,r1650,r1651,r1652,r1653,r1654,r1655,r1656,
  r1657,r1658,r1659,r1660,r1661,r1662,r1663,r1664,r1665,r1666,r1667,r1668,r1669,r1670,r1671,r1672,r1673,r1674,r1675,r1676,r1677,r1678,r1679,r1680,r1681,r1682,r1683,r1684,r1685,r1686,r1687,r1688,
  r1689,r1690,r1691,r1692,r1693,r905,r906,r1694,r1695,r1696,r1697,r1698,r1699,r1700,r1701,r1702,r1703,r1704,r1705,r1706,r1707,r1708,r1709,r1710,r1711,r1712,r1713,r1714,r1715,r1716,r1717,r1718,
  r1719,r1720,r1721,r1722,r1723,r1724,r1725,r1726,r1727,r1728,r1729,r1730,r1731,r1732,r1733,r1734,r1735,r1736,r1737,r1738,r1739,r1740,r1741,r1742,r1743,r1744,r1745,r1746,r1747,r1748,r1749,r1750,
  r1751,r1752,r1753,r1754,r1755,r1756,r1757,r1758,r1759,r1760,r1761,r1762,r1763,r1764,r1765,r1766,r1767,r1768,r1769,r1770,r1771,r1772,r1773,r1774,r1775,r1776,r1777,r1778,r1779,r1780,r1781,r1782,
  r1783,r1784,r1785,r1786,r1787,r1788,r1789,r1790,r1791,r1792,r1793,r1794,r1795,r1796,r1797,r1798,r1799,r1800,r1801,r1802,r1803,r1804,r1805,r1806,r1807,r1808,r1809,r1810,r1811,r1812,r1813,r1814,
  r1815,r1816,r1817,r1026,r1027,r1818,r1819,r1820,r1821,r1032,r1822,r1823,r1824,r1036,r1037,r1825,r1826,r1827,r1828,r1829
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 1252) || [1252,1253,1254,1255].contains i
def active0_1 (i : ℕ) : Bool := (i < 1252) || [1252,1253,1256].contains i
def active1_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1257,1258,1259,1260].contains i
def active1_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1257,1258,1259,1260].contains i
def active2_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1259,1260,1261,1262,1263].contains i
def active2_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1259,1260,1261,1262,1263].contains i
def active3_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1257,1258,1264,1265].contains i
def active3_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1257,1258,1264,1265].contains i
def active4_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1261,1262,1263,1264,1265].contains i
def active4_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1261,1262,1263,1264,1265].contains i
def active5_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1257,1258,1266,1267].contains i
def active5_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1257,1258,1266,1267].contains i
def active6_0 (i : ℕ) : Bool := (i < 1252) || [1254,1255,1261,1262,1263,1266,1267].contains i
def active6_1 (i : ℕ) : Bool := (i < 1252) || [1252,1256,1261,1262,1263,1266,1267].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 1252
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 4008767329050421431887352960
def mw1 : ℤ := 2567161675809408443075069760
def mw2 : ℤ := 2940167406061266492165774720
def mw3 : ℤ := 4419158480609827684700530560
def mw4 : ℤ := 2549346932773552550171332800
def mw5 : ℤ := 5089333743439227836358604800
def mw6 : ℤ := 6363740871061199226674673600
def mw7 : ℤ := 8903727681726874512861945600
def mw8 : ℤ := 4286856946183736972455087680
def mw9 : ℤ := 5765848020732298164989843520
def mw10 : ℤ := 7244839095280859357524599360
def mw11 : ℤ := 8723830169829420550059355200
def mw12 : ℤ := 4046152750357969635609825600
def mw13 : ℤ := 3589506818210603663909215680
def mw14 : ℤ := 5068497892759164856443971520
def mw15 : ℤ := 6547488967307726048978727360
def mw16 : ℤ := 3198686344922889721914773760
def mw17 : ℤ := 4677677419471450914449529600
def mw18 : ℤ := 4073445554678879675791535040
def mw19 : ℤ := 5347852682300851066107603840
def mw20 : ℤ := 7887839492966526352294875840
def mw21 : ℤ := 4238846230359940835652656640
def mw22 : ℤ := 5717837304908502028187412480
def mw23 : ℤ := 4678942591879821583545427200
def mw24 : ℤ := 7196828379457063220722168320
def mw25 : ℤ := 8675819454005624413256924160
def mw26 : ℤ := 3848025757072226893658214720
def mw27 : ℤ := 5327016831620788086192970560
def mw28 : ℤ := 6806007906169349278727726400
def mw29 : ℤ := 3150675629099093585112342720
def mw30 : ℤ := 4629666703647654777647098560
def mw31 : ℤ := 4331964493540502905540534080
def mw32 : ℤ := 6871951304206178191727806080
def mw33 : ℤ := 5283174456672392822203421760
def mw34 : ℤ := 390820473287713941994441920
def mw35 : ℤ := 6129375689699102066802576000
def mw36 : ℤ := 455380759738995302604712320
def mw37 : ℤ := 1088170601260847250540313920
def mw38 : ℤ := 4892353983384678880208979840
def mw39 : ℤ := 697350127973133308545872000
def mw40 : ℤ := 2176341202521694501080627840
def mw41 : ℤ := 3655332277070255693615383680
def mw42 : ℤ := 1869811547836275134529197760
def mw43 : ℤ := 5562529246214079031867054080
def mw44 : ℤ := 1181288864441409320428191360
def mw45 : ℤ := 3814393938287646676503340800
def mw46 : ℤ := 6232704509043479183525128320
def mw47 : ℤ := 4995682802729055996931532160
def mw48 : ℤ := 6902879771872879335183202560
def mw49 : ℤ := 8810076741016702673434872960
def mw50 : ℤ := 10717273710160526011686543360
def mw51 : ℤ := 12624470679304349349938213760
def mw52 : ℤ := 14531667648448172688189884160
def mw53 : ℤ := 1737510013410184422283754880
def mw54 : ℤ := 3216501087958745614818510720
def mw55 : ℤ := 4695492162507306807353266560
def mw56 : ℤ := 6174483237055867999888022400
def mw57 : ℤ := 1346689540122470480289312960
def mw58 : ℤ := 2825680614671031672824068800
def mw59 : ℤ := 4304671689219592865358824640
def mw60 : ℤ := 5783662763768154057893580480
def mw61 : ℤ := 649339412149337171743440960
def mw62 : ℤ := 2128330486697898364278196800
def mw63 : ℤ := 5349117854709221735203501440
def mw64 : ℤ := 10835078408370223920990517440
def mw65 : ℤ := 2798505749527298515936271040
def mw66 : ℤ := 11505253671199624072648591680
def mw67 : ℤ := 3979794613968707836364462400
def mw68 : ℤ := 6612899687814945192439611840
def mw69 : ℤ := 12175428934029024224306665920
def mw70 : ℤ := 7794188552256354512867803200
def mw71 : ℤ := 10427293626102591868942952640
def mw72 : ℤ := 12845604196858424375964740160
def mw73 : ℤ := 2539986810665675286187272000
def mw74 : ℤ := 11608582490544001189371144000
def mw75 : ℤ := 13515779459687824527622814400
def mw76 : ℤ := 1996028952271807652032753920
def mw77 : ℤ := 3475020026820368844567509760
def mw78 : ℤ := 4954011101368930037102265600
def mw79 : ℤ := 6433002175917491229637021440
def mw80 : ℤ := 7911993250466052422171777280
def mw81 : ℤ := 1298678824298674343486881920
def mw82 : ℤ := 2777669898847235536021637760
def mw83 : ℤ := 4256660973395796728556393600
def mw84 : ℤ := 2386849425559521594027195840
def mw85 : ℤ := 3865840500108082786561951680
def mw86 : ℤ := 1782617560766950355369201280
def mw87 : ℤ := 2963906425208359675797392640
def mw88 : ℤ := 5597011499054597031872542080
def mw89 : ℤ := 17447978096185169113430129280
def mw90 : ℤ := 6778300363496006352300733440
def mw91 : ℤ := 9411405437342243708375882880
def mw92 : ℤ := 18118153359014569265088203520
def mw93 : ℤ := 10592694301783653028804074240
def mw94 : ℤ := 6019293117538621886861575680
def mw95 : ℤ := 13225799375629890384879223680
def mw96 : ℤ := 18788328621843969416746277760
def mw97 : ℤ := 1948018236448011515230322880
def mw98 : ℤ := 3427009310996572707765078720
def mw99 : ℤ := 4906000385545133900299834560
def mw100 : ℤ := 6384991460093695092834590400
def mw101 : ℤ := 3036188837708858765770636800
def mw102 : ℤ := 4515179912257419958305392640
def mw103 : ℤ := 5994170986805981150840148480
def mw104 : ℤ := 2338838709735725457224764800
def mw105 : ℤ := 846201233026709244599154240
def mw106 : ℤ := 5721590907431470014755011200
def mw107 : ℤ := 4581123310294248871305472320
def mw108 : ℤ := 5762412174735658191733663680
def mw109 : ℤ := 8395517248581895547808813120
def mw110 : ℤ := 9576806113023304868237004480
def mw111 : ℤ := 12209911186869542224312153920
def mw112 : ℤ := 24060877784000114305869741120
def mw113 : ℤ := 3685528249858195937514077760
def mw114 : ℤ := 5164519324406757130048833600
def mw115 : ℤ := 6643510398955318322583589440
def mw116 : ℤ := 6354380748953321962690612800
def mw117 : ℤ := 8122501473503879515118345280
def mw118 : ℤ := 2988178121885062628968205760
def mw119 : ℤ := 4467169196433623821502961600
def mw120 : ℤ := 2597357648597348686973763840
def mw121 : ℤ := 4076348723145909879508519680
def mw122 : ℤ := 3565235121533900710738402560
def mw123 : ℤ := 4746523985975310031166593920
def mw124 : ℤ := 7379629059821547387241743360
def mw125 : ℤ := 8560917924262956707669934720
def mw126 : ℤ := 11194022998109194063745084160
def mw127 : ℤ := 7628787876575293353006681600
def mw128 : ℤ := 3637517534034399800711646720
def mw129 : ℤ := 5116508608582960993246402560
def mw130 : ℤ := 6595499683131522185781158400
def mw131 : ℤ := 3246697060746685858717204800
def mw132 : ℤ := 4725688135295247051251960640
def mw133 : ℤ := 6204679209843808243786716480
def mw134 : ℤ := 3730635797214961870599524160
def mw135 : ℤ := 7545029735502608547102864960
def mw136 : ℤ := 8261577718097145300942283200
def mw137 : ℤ := 10178134809348845903178014400
def mw138 : ℤ := 3896036472896023030460645760
def mw139 : ℤ := 5375027547444584222995401600
def mw140 : ℤ := 6854018621993145415530157440
def mw141 : ℤ := 8333009696541706608064913280
def mw142 : ℤ := 9535984845719116691258352000
def mw143 : ℤ := 6529141546742260386535795200
def mw144 : ℤ := 9162246620588497742610944640
def mw145 : ℤ := 4545375885045360202204086720
def mw146 : ℤ := 6024366959593921394738842560
def mw147 : ℤ := 7503358034142482587273598400
def mw148 : ℤ := 8982349108691043779808354240
def mw149 : ℤ := 10461340183239604972343110080
def mw150 : ℤ := 10168774687240968639193953600
def mw151 : ℤ := 4936196358333074144198528640
def mw152 : ℤ := 6415187432881635336733284480
def mw153 : ℤ := 5513253357981912225968725440
def mw154 : ℤ := 8146358431828149582043874880
def mw155 : ℤ := 4222178720555278728550905600
def mw156 : ℤ := 213411391504857296663552640
def mw157 : ℤ := 11443181814862940029510022400
def mw158 : ℤ := 1692402466053418489198308480
def mw159 : ℤ := 3171393540601979681733064320
def mw160 : ℤ := 4650384615150540874267820160
def mw161 : ℤ := 12075971656384791977445624000
def mw162 : ℤ := 604231864792571238657994560
def mw163 : ℤ := 2083222939341132431192750400
def mw164 : ℤ := 13350378784006763367761692800
def mw165 : ℤ := 1253571276941908410401435520
def mw166 : ℤ := 2732562351490469602936191360
def mw167 : ℤ := 13983168625528615315697294400
def mw168 : ℤ := 4211553426039030795470947200
def mw169 : ℤ := 165400675681061159861121600
def mw170 : ℤ := 1478991074548561192534755840
def mw171 : ℤ := 1902910689091245582144876480
def mw172 : ℤ := 3381901763639806774679632320
def mw173 : ℤ := 4860892838188367967214388160
def mw174 : ℤ := 6339883912736929159749144000
def mw175 : ℤ := 814740087830398331604562560
def mw176 : ℤ := 2293731162378959524139318400
def mw177 : ℤ := 1464079499979735503348003520
def mw178 : ℤ := 2943070574528296695882759360
def mw179 : ℤ := 4422061649076857888417515200
def mw180 : ℤ := 2113418912129072675091444480
def mw181 : ℤ := 1040159885437051113737882880
def mw182 : ℤ := 3592409986677633867626200320
def mw183 : ℤ := 5071401061226195060160956160
def mw184 : ℤ := 6550392135774756252695712000
def mw185 : ℤ := 2504239385416786617085886400
def mw186 : ℤ := 2519150959985612306272638720
def mw187 : ℤ := 2762758324278409846834885440
def mw188 : ℤ := 4241749398826971039369641280
def mw189 : ℤ := 5720740473375532231904397120
def mw190 : ℤ := 7199731547924093424439152960
def mw191 : ℤ := 8678722622472654616973908800
def mw192 : ℤ := 3153578797566123788829327360
def mw193 : ℤ := 3998142034534173498807394560
def mw194 : ℤ := 4632569872114684981364083200
def mw195 : ℤ := 3802918209715460960572768320
def mw196 : ℤ := 5281909284264022153107524160
def mw197 : ℤ := 6760900358812583345642280000
def mw198 : ℤ := 2714747608454613710032454400
def mw199 : ℤ := 4452257621864798132316209280
def mw200 : ℤ := 5931248696413359324850965120
def mw201 : ℤ := 7410239770961920517385720960
def mw202 : ℤ := 8889230845510481709920476800
def mw203 : ℤ := 3364087020603950881775895360
def mw204 : ℤ := 4843078095152512074310651200
def mw205 : ℤ := 10621667016865366624326964800
def mw206 : ℤ := 1050785179953299046817841280
def mw207 : ℤ := 1255369126879888849036528320
def mw208 : ℤ := 2101570359906598093635682560
def mw209 : ℤ := 1673364465311335947918768000
def mw210 : ℤ := 2306154306833187895854369600
def mw211 : ℤ := 3152355539859897140453523840
def mw212 : ℤ := 1245158570716073802201853440
def mw213 : ℤ := 1449742517642663604420540480
def mw214 : ℤ := 2295943750669372849019694720
def mw215 : ℤ := 2957982149097122385069511680
def mw216 : ℤ := 1524098621905327125620202240
def mw217 : ℤ := 1867737856074110703302780160
def mw218 : ℤ := 2500527697595962651238381760
def mw219 : ℤ := 3346728930622671895837536000
def mw220 : ℤ := 1439531961478848557585865600
def mw221 : ℤ := 2490317141432147604403706880
def mw222 : ℤ := 2694901088358737406622393920
def mw223 : ℤ := 3541102321385446651221548160
def mw224 : ℤ := 3112896426790184505504633600
def mw225 : ℤ := 3745686268312036453440235200
def mw226 : ℤ := 4591887501338745698039389440
def mw227 : ℤ := 2684690532194922359787719040
def mw228 : ℤ := 2889274479121512162006406080
def mw229 : ℤ := 3735475712148221406605560320
def mw230 : ℤ := 1468780518384746145700080960
def mw231 : ℤ := 2519565698338045192517922240
def mw232 : ℤ := 11291842279694766775985039040
def mw233 : ℤ := 1663153909147520901084093120
def mw234 : ℤ := 2713939089100819947901934400
def mw235 : ℤ := 2918523036027409750120621440
def mw236 : ℤ := 3764724269054118994719775680
def mw237 : ℤ := 4397514110575970942655377280
def mw238 : ℤ := 5338492560192973802123543040
def mw239 : ℤ := 2908312479863594703285946560
def mw240 : ℤ := 3959097659816893750103787840
def mw241 : ℤ := 11962017542524166927643113280
def mw242 : ℤ := 9152886498480620478626883840
def mw243 : ℤ := 12632192805353567079301187520
def mw244 : ℤ := 12334490595246415207194623040
def mw245 : ℤ := 4436973223645683577604267520
def mw246 : ℤ := 12967280436768267155130224640
def mw247 : ℤ := 1689499297586388285481323840
def mw248 : ℤ := 3168490372134949478016079680
def mw249 : ℤ := 4647481446683510670550835520
def mw250 : ℤ := 6126472521232071863085591360
def mw251 : ℤ := 601328696325541034941009920
def mw252 : ℤ := 2080319770874102227475765760
def mw253 : ℤ := 4322604371432625641556473280
def mw254 : ℤ := 17234566704680311816766576640
def mw255 : ℤ := 8136998309720272318059814080
def mw256 : ℤ := 17904741967509711968424650880
def mw257 : ℤ := 11951392248007918994563154880
def mw258 : ℤ := 5915964298194244770139023360
def mw259 : ℤ := 1250668108474878206684450880
def mw260 : ℤ := 2729659183023439399219206720
def mw261 : ℤ := 4208650257572000591753962560
def mw262 : ℤ := 3306716182672277480989403520
def mw263 : ℤ := 7121110120959924157492744320
def mw264 : ℤ := 241969368234138005941159680
def mw265 : ℤ := 10935504059247570833996085120
def mw266 : ℤ := 1900007520624215378427891840
def mw267 : ℤ := 3378998595172776570962647680
def mw268 : ℤ := 4857989669721337763497403520
def mw269 : ℤ := 6336980744269898956032159360
def mw270 : ℤ := 2290827993911929320422333760
def mw271 : ℤ := 6105221932199575996925674560
def mw272 : ℤ := 9919615870487222673429015360
def mw273 : ℤ := 4028338007322113742706088640
def mw274 : ℤ := 5507329081870674935240844480
def mw275 : ℤ := 6986320156419236127775600320
def mw276 : ℤ := 8465311230967797320310356160
def mw277 : ℤ := 1907196969143823338251670400
def mw278 : ℤ := 632789841521851947935601600
def mw279 : ℤ := 104834621636791106317136880
def mw280 : ℤ := 46559131590281034943938720
def mw281 : ℤ := 161464293598530775213549760
def mw282 : ℤ := 19604523172193553242929280
def mw283 : ℤ := 214102947297631072858457280
def mw284 : ℤ := 150307293432708183443992320
def mw285 : ℤ := 7748334755257036761620800
def mw286 : ℤ := 179853426216856292313653240
def mw287 : ℤ := 39175561698215466103157760
def mw288 : ℤ := 98095123409756704831279680
def mw289 : ℤ := 231758812070322959106484800
def mw290 : ℤ := 283423221742511517467760960
def mw291 : ℤ := 115879406035161479553242400
def mw292 : ℤ := 69320274444880444609303680
def mw293 : ℤ := 336776069618725841633649120
def mw294 : ℤ := 57939703017580739776621200
def mw295 : ℤ := 773504082173777268380626560
def mw296 : ℤ := 1885472672170306144199514240
def mw297 : ℤ := 1215297409340905992541440000
def mw298 : ℤ := 118743098840439905945873760
def mw299 : ℤ := 327807489429335286439932864
def mw300 : ℤ := 3568561724852144628215095488
def mw301 : ℤ := 71976598073942427879293280
def mw302 : ℤ := 6669056301453992408202240
def mw303 : ℤ := 17474074983592641098604920
def mw304 : ℤ := 23175881207032295910648480
def mw305 : ℤ := 411297201685823841873353440
def mw306 : ℤ := 279700567438073097761084640
def mw307 : ℤ := 322041200359243107716893920
def mw308 : ℤ := 226347719561858773595196480
def mw309 : ℤ := 710746599348513987096712160
def mw310 : ℤ := 73703736717608860966128480
def mw311 : ℤ := 558410262632427978674181280
def mw312 : ℤ := 672727901870353913366742960
def mw313 : ℤ := 434328280727375996085284160
def mw314 : ℤ := 375889892600130037164235200
def mw315 : ℤ := 322537044723915712998347040
def mw316 : ℤ := 577471738001270968015480320
def mw317 : ℤ := 606058711716767449437417120
def mw318 : ℤ := 618510853157211593296798080
def mw319 : ℤ := 167543815707350037914518560
def mw320 : ℤ := 254934693277355255017133280
def mw321 : ℤ := 30993339021028147046483200
def mw322 : ℤ := 7817457813995851135834720
def mw323 : ℤ := 373621936014768816514499360
def mw324 : ℤ := 412709225084748072193672960
def mw325 : ℤ := 12916102418047139590319040
def mw326 : ℤ := 296339324160558657058080000
def mw327 : ℤ := 180459918125397177504837600
def mw328 : ℤ := 127591307729845778828929920
def mw329 : ℤ := 682306507022134482711263040
def mw330 : ℤ := 103748161842427148500053600
def mw331 : ℤ := 116063734191798317884479520
def mw332 : ℤ := 260636499500794909829176840
def mw333 : ℤ := 253972047190087040141767440
def mw334 : ℤ := 267313859652425888711048640
def mw335 : ℤ := 207496323684854297000107200
def mw336 : ℤ := 120845445461091572722375875
def mw337 : ℤ := 41385722988134498652163485
def mw338 : ℤ := 393027334432280815605658320
def mw339 : ℤ := 335087631414700075829037120
def mw340 : ℤ := 8208130442494511410136640
def mw341 : ℤ := 72735670839626109521175200
def mw342 : ℤ := 230345841396897829619151520
def mw343 : ℤ := 159678529408272309665870640
def mw344 : ℤ := 191765448017488346737663200
def mw345 : ℤ := 7383569892065568840780960
def mw346 : ℤ := 78961556574833635349337600
def mw347 : ℤ := 349854771198831213510599040
def mw348 : ℤ := 398078150551250226947329440
def mw349 : ℤ := 30414957982528058983975360
def mw350 : ℤ := 633718332148475622788785760
def mw351 : ℤ := 152336336716086008422530880
def mw352 : ℤ := 44263715865808605204205440
def mw353 : ℤ := 204406837766778689961653280
def mw354 : ℤ := 290823915548891470624831680
def mw355 : ℤ := 68499042161549561089608080
def mw356 : ℤ := 119583195731685344362744040
def mw357 : ℤ := 266588589253150514739429040
def mw358 : ℤ := 133294294626575257369714520
def mw359 : ℤ := 152078759847635914218465540
def mw360 : ℤ := 10152408601590157156073820
def mw361 : ℤ := 95359848457191166912583520
def mw362 : ℤ := 25065244812559888805828960
def mw363 : ℤ := 1889363605527592895180480
def mw364 : ℤ := 379550030223237074755153600
def mw365 : ℤ := 388996848250875039231056000
def mw366 : ℤ := 552705863840553125271528960
def mw367 : ℤ := 94453696827521020503674160
def mw368 : ℤ := 271441518182933558519579520
def mw369 : ℤ := 105277307398200595289815040
def mw370 : ℤ := 211528858823312929863261440
def mw371 : ℤ := 229810324016499480539222080
def mw372 : ℤ := 114905162008249740269611040
def mw373 : ℤ := 671149506856311890941705600
def mw374 : ℤ := 123893320007019567007073070
def mw375 : ℤ := 38337848442206504367466290
def mw376 : ℤ := 71367649099210357619485760
def mw377 : ℤ := 239921993579808092930977600
def mw378 : ℤ := 1274407127621971390316068800
def mw379 : ℤ := 12463076286284864498398140
def mw380 : ℤ := 122515219674087659477778720
def mw381 : ℤ := -632789841521851947935601600
def mw382 : ℤ := -964460633058670266151913280
def mw383 : ℤ := -1907196969143823338251670400
def mw384 : ℤ := 294285370229270114493839040
def mw385 : ℤ := 381439393828764667650334080
def mw386 : ℤ := -53352847876214324165888160
def mw387 : ℤ := 51664409672188558361276160
def mw388 : ℤ := 17784282625404774721962720
def mw389 : ℤ := 600726570531806818574835360
def mw390 : ℤ := 456516538678496185868378400
def mw391 : ℤ := 57064567334812023233547300
def mw392 : ℤ := 204583946926589802218687040
def mw393 : ℤ := 106705695752428648331776320
def mw394 : ℤ := 534911590347690794048690880
def mw395 : ℤ := 115432015201974669877238560
def mw396 : ℤ := 89151931724615132341448480
def mw397 : ℤ := 26280083477359537535790080
def mw398 : ℤ := 178303863449230264682896960
def mw399 : ℤ := 21724296973517194052156160
def mw400 : ℤ := 31263279079473577693677120
def mw401 : ℤ := 1139718452074151543141131584
def mw402 : ℤ := 830169282072787751430336
def mw403 : ℤ := 324040399342417853135040
def mw404 : ℤ := 151912176167613249067680000
def mw405 : ℤ := -607649284169968691812761600
def mw406 : ℤ := -75956088083806624533840000
def mw407 : ℤ := 75956088083806624533840000
def mw408 : ℤ := 759560880838066245338400000
def mw409 : ℤ := -151912176167613249067680000
def mw410 : ℤ := 607649284169968691812761600
def mw411 : ℤ := -962124023815176786093129600
def mw412 : ℤ := 628416179836565440320
def wb0 : Weights := [(0,mw0),(2,mw1),(3,mw2),(4,mw3),(5,mw4),(6,mw5),(7,mw6),(8,mw7),(9,mw8),(10,mw9),(11,mw10),(12,mw11),(13,mw12),(14,mw13),(15,mw14),(16,mw15),(17,mw16),(18,mw17),(19,mw18),(20,mw19),(21,mw20),(22,mw21),(23,mw22),(24,mw23),(25,mw24),(26,mw25),(27,mw26),(28,mw27),(29,mw28),(30,mw29),(31,mw30)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r50.form),(mw1,RowTable.r1043.form),(mw2,RowTable.r247.form),(mw3,RowTable.r360.form),(mw4,RowTable.r128.form),(mw5,RowTable.r387.form),(mw6,RowTable.r393.form),(mw7,RowTable.r114.form),(mw8,RowTable.r284.form),(mw9,RowTable.r250.form),(mw10,RowTable.r1044.form),(mw11,RowTable.r151.form),(mw12,RowTable.r436.form),(mw13,RowTable.r175.form),(mw14,RowTable.r36.form),(mw15,RowTable.r294.form),(mw16,RowTable.r396.form),(mw17,RowTable.r1045.form),(mw18,RowTable.r219.form),(mw19,RowTable.r92.form),(mw20,RowTable.r382.form),(mw21,RowTable.r376.form),(mw22,RowTable.r228.form),(mw23,RowTable.r319.form),(mw24,RowTable.r1046.form),(mw25,RowTable.r344.form),(mw26,RowTable.r322.form),(mw27,RowTable.r189.form),(mw28,RowTable.r279.form),(mw29,RowTable.r338.form),(mw30,RowTable.r1047.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(32,mw31),(33,mw32),(34,mw33),(35,mw34),(36,mw35),(37,mw36),(38,mw37),(39,mw1),(40,mw12),(41,mw38),(42,mw39),(43,mw40),(44,mw41),(46,mw42),(47,mw43),(48,mw44),(49,mw45),(50,mw46),(51,mw47),(52,mw48),(53,mw49),(54,mw50),(55,mw51),(56,mw52),(58,mw53),(59,mw54),(60,mw55),(61,mw56),(62,mw57),(63,mw58)]
def wb1q : List (ℤ × Form) := [(mw31,RowTable.r427.form),(mw32,RowTable.r230.form),(mw33,RowTable.r244.form),(mw34,RowTable.r119.form),(mw35,RowTable.r290.form),(mw36,RowTable.r136.form),(mw37,RowTable.r1048.form),(mw1,RowTable.r366.form),(mw12,RowTable.r162.form),(mw38,RowTable.r221.form),(mw39,RowTable.r196.form),(mw40,RowTable.r14.form),(mw41,RowTable.r1049.form),(mw42,RowTable.r208.form),(mw43,RowTable.r300.form),(mw44,RowTable.r453.form),(mw45,RowTable.r324.form),(mw46,RowTable.r339.form),(mw47,RowTable.r1050.form),(mw48,RowTable.r74.form),(mw49,RowTable.r238.form),(mw50,RowTable.r116.form),(mw51,RowTable.r275.form),(mw52,RowTable.r161.form),(mw53,RowTable.r1051.form),(mw54,RowTable.r394.form),(mw55,RowTable.r15.form),(mw56,RowTable.r460.form),(mw57,RowTable.r472.form),(mw58,RowTable.r479.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(64,mw59),(65,mw60),(66,mw61),(67,mw62),(68,mw63),(69,mw64),(70,mw53),(71,mw65),(72,mw66),(73,mw67),(74,mw68),(75,mw69),(76,mw70),(77,mw71),(78,mw72),(79,mw73),(80,mw74),(81,mw75),(82,mw76),(83,mw77),(84,mw78),(85,mw79),(86,mw80),(87,mw81),(88,mw82),(89,mw83),(90,mw45),(91,mw84),(92,mw85),(93,mw86),(94,mw87),(95,mw88)]
def wb2q : List (ℤ × Form) := [(mw59,RowTable.r1052.form),(mw60,RowTable.r13.form),(mw61,RowTable.r276.form),(mw62,RowTable.r129.form),(mw63,RowTable.r1053.form),(mw64,RowTable.r220.form),(mw53,RowTable.r118.form),(mw65,RowTable.r1054.form),(mw66,RowTable.r59.form),(mw67,RowTable.r321.form),(mw68,RowTable.r424.form),(mw69,RowTable.r193.form),(mw70,RowTable.r264.form),(mw71,RowTable.r1055.form),(mw72,RowTable.r357.form),(mw73,RowTable.r293.form),(mw74,RowTable.r469.form),(mw75,RowTable.r67.form),(mw76,RowTable.r326.form),(mw77,RowTable.r149.form),(mw78,RowTable.r1056.form),(mw79,RowTable.r442.form),(mw80,RowTable.r273.form),(mw81,RowTable.r277.form),(mw82,RowTable.r185.form),(mw83,RowTable.r227.form),(mw45,RowTable.r435.form),(mw84,RowTable.r1057.form),(mw85,RowTable.r141.form),(mw86,RowTable.r372.form),(mw87,RowTable.r132.form),(mw88,RowTable.r282.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw89),(97,mw90),(98,mw91),(99,mw92),(100,mw93),(101,mw94),(102,mw95),(103,mw96),(104,mw97),(105,mw98),(106,mw99),(107,mw100),(108,mw101),(109,mw102),(110,mw103),(111,mw104),(112,mw105),(113,mw106),(114,mw97),(115,mw107),(116,mw108),(117,mw109),(118,mw110),(119,mw111),(120,mw112),(121,mw113),(122,mw114),(123,mw115),(124,mw116),(125,mw117),(126,mw118),(127,mw119)]
def wb3q : List (ℤ × Form) := [(mw89,RowTable.r89.form),(mw90,RowTable.r1058.form),(mw91,RowTable.r95.form),(mw92,RowTable.r283.form),(mw93,RowTable.r150.form),(mw94,RowTable.r217.form),(mw95,RowTable.r72.form),(mw96,RowTable.r242.form),(mw97,RowTable.r1059.form),(mw98,RowTable.r121.form),(mw99,RowTable.r32.form),(mw100,RowTable.r63.form),(mw101,RowTable.r12.form),(mw102,RowTable.r154.form),(mw103,RowTable.r1060.form),(mw104,RowTable.r28.form),(mw105,RowTable.r58.form),(mw106,RowTable.r181.form),(mw97,RowTable.r347.form),(mw107,RowTable.r123.form),(mw108,RowTable.r152.form),(mw109,RowTable.r124.form),(mw110,RowTable.r1061.form),(mw111,RowTable.r60.form),(mw112,RowTable.r327.form),(mw113,RowTable.r41.form),(mw114,RowTable.r54.form),(mw115,RowTable.r243.form),(mw116,RowTable.r158.form),(mw117,RowTable.r1062.form),(mw118,RowTable.r107.form),(mw119,RowTable.r379.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(128,mw120),(129,mw121),(130,mw122),(131,mw123),(132,mw124),(133,mw125),(134,mw126),(135,mw127),(136,mw128),(137,mw129),(138,mw130),(139,mw131),(140,mw132),(141,mw133),(142,mw4),(143,mw134),(144,mw6),(145,mw135),(146,mw136),(147,mw137),(148,mw8),(149,mw9),(150,mw10),(151,mw11),(152,mw138),(153,mw139),(154,mw140),(155,mw141),(156,mw16),(157,mw142),(158,mw17),(159,mw8)]
def wb4q : List (ℤ × Form) := [(mw120,RowTable.r306.form),(mw121,RowTable.r461.form),(mw122,RowTable.r412.form),(mw123,RowTable.r1063.form),(mw124,RowTable.r18.form),(mw125,RowTable.r255.form),(mw126,RowTable.r29.form),(mw127,RowTable.r1064.form),(mw128,RowTable.r473.form),(mw129,RowTable.r303.form),(mw130,RowTable.r69.form),(mw131,RowTable.r407.form),(mw132,RowTable.r231.form),(mw133,RowTable.r377.form),(mw4,RowTable.r160.form),(mw134,RowTable.r7.form),(mw6,RowTable.r451.form),(mw135,RowTable.r210.form),(mw136,RowTable.r53.form),(mw137,RowTable.r334.form),(mw8,RowTable.r81.form),(mw9,RowTable.r257.form),(mw10,RowTable.r97.form),(mw11,RowTable.r343.form),(mw138,RowTable.r30.form),(mw139,RowTable.r105.form),(mw140,RowTable.r6.form),(mw141,RowTable.r408.form),(mw16,RowTable.r24.form),(mw142,RowTable.r286.form),(mw17,RowTable.r176.form),(mw8,RowTable.r287.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(160,mw19),(161,mw143),(162,mw144),(163,mw145),(164,mw146),(165,mw147),(166,mw148),(167,mw149),(168,mw150),(169,mw26),(170,mw27),(171,mw28),(172,mw151),(173,mw152),(174,mw31),(175,mw153),(176,mw154),(177,mw155),(178,mw156),(179,mw157),(180,mw105),(181,mw158),(182,mw159),(183,mw160),(184,mw33),(185,mw35),(186,mw36),(187,mw37),(188,mw1),(189,mw12),(190,mw161),(191,mw38)]
def wb5q : List (ℤ × Form) := [(mw19,RowTable.r380.form),(mw143,RowTable.r179.form),(mw144,RowTable.r383.form),(mw145,RowTable.r378.form),(mw146,RowTable.r297.form),(mw147,RowTable.r22.form),(mw148,RowTable.r122.form),(mw149,RowTable.r368.form),(mw150,RowTable.r318.form),(mw26,RowTable.r1065.form),(mw27,RowTable.r440.form),(mw28,RowTable.r388.form),(mw151,RowTable.r483.form),(mw152,RowTable.r475.form),(mw31,RowTable.r263.form),(mw153,RowTable.r1066.form),(mw154,RowTable.r410.form),(mw155,RowTable.r317.form),(mw156,RowTable.r104.form),(mw157,RowTable.r23.form),(mw105,RowTable.r207.form),(mw158,RowTable.r418.form),(mw159,RowTable.r1067.form),(mw160,RowTable.r437.form),(mw33,RowTable.r309.form),(mw35,RowTable.r301.form),(mw36,RowTable.r465.form),(mw37,RowTable.r361.form),(mw1,RowTable.r1068.form),(mw12,RowTable.r233.form),(mw161,RowTable.r73.form),(mw38,RowTable.r390.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(192,mw162),(193,mw163),(195,mw43),(196,mw44),(197,mw45),(198,mw46),(199,mw47),(200,mw48),(201,mw164),(202,mw49),(203,mw50),(204,mw51),(205,mw52),(206,mw53),(207,mw54),(208,mw55),(209,mw56),(210,mw165),(211,mw166),(212,mw167),(213,mw168),(214,mw61),(215,mw62),(216,mw64),(217,mw169),(218,mw65),(219,mw66),(220,mw67),(221,mw68),(222,mw69),(223,mw170)]
def wb6q : List (ℤ × Form) := [(mw162,RowTable.r62.form),(mw163,RowTable.r80.form),(mw43,RowTable.r1069.form),(mw44,RowTable.r111.form),(mw45,RowTable.r38.form),(mw46,RowTable.r256.form),(mw47,RowTable.r212.form),(mw48,RowTable.r209.form),(mw164,RowTable.r1070.form),(mw49,RowTable.r1071.form),(mw50,RowTable.r288.form),(mw51,RowTable.r245.form),(mw52,RowTable.r223.form),(mw53,RowTable.r363.form),(mw54,RowTable.r402.form),(mw55,RowTable.r1072.form),(mw56,RowTable.r367.form),(mw165,RowTable.r75.form),(mw166,RowTable.r131.form),(mw167,RowTable.r399.form),(mw168,RowTable.r248.form),(mw61,RowTable.r362.form),(mw62,RowTable.r1073.form),(mw64,RowTable.r153.form),(mw169,RowTable.r305.form),(mw65,RowTable.r178.form),(mw66,RowTable.r190.form),(mw67,RowTable.r462.form),(mw68,RowTable.r1074.form),(mw69,RowTable.r182.form),(mw170,RowTable.r144.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(224,mw53),(225,mw70),(226,mw71),(227,mw72),(228,mw74),(229,mw75),(230,mw171),(231,mw172),(232,mw173),(233,mw174),(234,mw81),(235,mw54),(236,mw82),(237,mw83),(238,mw175),(239,mw176),(240,mw86),(241,mw87),(242,mw88),(243,mw89),(244,mw90),(245,mw91),(246,mw55),(247,mw92),(248,mw93),(249,mw95),(250,mw96),(251,mw97),(252,mw98),(253,mw99),(254,mw100),(255,mw177)]
def wb7q : List (ℤ × Form) := [(mw53,RowTable.r289.form),(mw70,RowTable.r292.form),(mw71,RowTable.r159.form),(mw72,RowTable.r389.form),(mw74,RowTable.r64.form),(mw75,RowTable.r1075.form),(mw171,RowTable.r258.form),(mw172,RowTable.r285.form),(mw173,RowTable.r315.form),(mw174,RowTable.r445.form),(mw81,RowTable.r450.form),(mw54,RowTable.r93.form),(mw82,RowTable.r1076.form),(mw83,RowTable.r329.form),(mw175,RowTable.r240.form),(mw176,RowTable.r134.form),(mw86,RowTable.r420.form),(mw87,RowTable.r400.form),(mw88,RowTable.r1077.form),(mw89,RowTable.r31.form),(mw90,RowTable.r17.form),(mw91,RowTable.r148.form),(mw55,RowTable.r103.form),(mw92,RowTable.r466.form),(mw93,RowTable.r169.form),(mw95,RowTable.r1078.form),(mw96,RowTable.r355.form),(mw97,RowTable.r346.form),(mw98,RowTable.r481.form),(mw99,RowTable.r345.form),(mw100,RowTable.r397.form),(mw177,RowTable.r1079.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(256,mw178),(257,mw56),(258,mw179),(259,mw104),(260,mw97),(261,mw107),(262,mw108),(263,mw109),(264,mw110),(265,mw111),(266,mw112),(267,mw180),(268,mw181),(269,mw182),(270,mw183),(271,mw184),(272,mw118),(273,mw119),(274,mw185),(275,mw122),(276,mw123),(277,mw124),(278,mw125),(279,mw186),(280,mw126),(281,mw187),(282,mw188),(283,mw189),(284,mw190),(285,mw191),(286,mw128),(287,mw129)]
def wb8q : List (ℤ × Form) := [(mw178,RowTable.r100.form),(mw56,RowTable.r328.form),(mw179,RowTable.r171.form),(mw104,RowTable.r365.form),(mw97,RowTable.r135.form),(mw107,RowTable.r311.form),(mw108,RowTable.r1080.form),(mw109,RowTable.r443.form),(mw110,RowTable.r369.form),(mw111,RowTable.r125.form),(mw112,RowTable.r467.form),(mw180,RowTable.r371.form),(mw181,RowTable.r1081.form),(mw182,RowTable.r1082.form),(mw183,RowTable.r349.form),(mw184,RowTable.r164.form),(mw118,RowTable.r98.form),(mw119,RowTable.r452.form),(mw185,RowTable.r302.form),(mw122,RowTable.r1083.form),(mw123,RowTable.r249.form),(mw124,RowTable.r214.form),(mw125,RowTable.r425.form),(mw186,RowTable.r127.form),(mw126,RowTable.r259.form),(mw187,RowTable.r422.form),(mw188,RowTable.r1084.form),(mw189,RowTable.r188.form),(mw190,RowTable.r354.form),(mw191,RowTable.r261.form),(mw128,RowTable.r482.form),(mw129,RowTable.r471.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(288,mw130),(289,mw192),(290,mw193),(291,mw194),(292,mw4),(293,mw134),(294,mw6),(295,mw135),(296,mw137),(297,mw8),(298,mw9),(299,mw10),(300,mw11),(301,mw61),(302,mw195),(303,mw196),(304,mw197),(305,mw16),(306,mw17),(307,mw198),(308,mw19),(309,mw143),(310,mw144),(311,mw199),(312,mw62),(313,mw200),(314,mw201),(315,mw202),(316,mw26),(317,mw27),(318,mw28),(319,mw203)]
def wb9q : List (ℤ × Form) := [(mw130,RowTable.r1085.form),(mw192,RowTable.r186.form),(mw193,RowTable.r42.form),(mw194,RowTable.r307.form),(mw4,RowTable.r203.form),(mw134,RowTable.r200.form),(mw6,RowTable.r37.form),(mw135,RowTable.r224.form),(mw137,RowTable.r454.form),(mw8,RowTable.r65.form),(mw9,RowTable.r401.form),(mw10,RowTable.r84.form),(mw11,RowTable.r82.form),(mw61,RowTable.r156.form),(mw195,RowTable.r438.form),(mw196,RowTable.r170.form),(mw197,RowTable.r268.form),(mw16,RowTable.r265.form),(mw17,RowTable.r142.form),(mw198,RowTable.r108.form),(mw19,RowTable.r77.form),(mw143,RowTable.r464.form),(mw144,RowTable.r25.form),(mw199,RowTable.r218.form),(mw62,RowTable.r9.form),(mw200,RowTable.r167.form),(mw201,RowTable.r194.form),(mw202,RowTable.r21.form),(mw26,RowTable.r272.form),(mw27,RowTable.r350.form),(mw28,RowTable.r262.form),(mw203,RowTable.r331.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(320,mw204),(321,mw31),(322,mw153),(323,mw205),(324,mw154),(325,mw206),(326,mw207),(327,mw208),(328,mw209),(329,mw210),(330,mw211),(331,mw212),(332,mw213),(333,mw214),(334,mw215),(335,mw216),(336,mw217),(337,mw218),(338,mw219),(339,mw220),(340,mw221),(341,mw222),(342,mw223),(343,mw224),(344,mw225),(345,mw226),(346,mw65),(347,mw227),(348,mw228),(349,mw229),(350,mw105),(351,mw170)]
def wb10q : List (ℤ × Form) := [(mw204,RowTable.r313.form),(mw31,RowTable.r48.form),(mw153,RowTable.r215.form),(mw205,RowTable.r70.form),(mw154,RowTable.r34.form),(mw206,RowTable.r395.form),(mw207,RowTable.r10.form),(mw208,RowTable.r449.form),(mw209,RowTable.r476.form),(mw210,RowTable.r204.form),(mw211,RowTable.r45.form),(mw212,RowTable.r342.form),(mw213,RowTable.r117.form),(mw214,RowTable.r478.form),(mw215,RowTable.r1086.form),(mw216,RowTable.r1087.form),(mw217,RowTable.r480.form),(mw218,RowTable.r225.form),(mw219,RowTable.r348.form),(mw220,RowTable.r66.form),(mw221,RowTable.r130.form),(mw222,RowTable.r299.form),(mw223,RowTable.r71.form),(mw224,RowTable.r137.form),(mw225,RowTable.r184.form),(mw226,RowTable.r341.form),(mw65,RowTable.r139.form),(mw227,RowTable.r340.form),(mw228,RowTable.r177.form),(mw229,RowTable.r168.form),(mw105,RowTable.r68.form),(mw170,RowTable.r447.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(352,mw206),(353,mw230),(354,mw208),(355,mw209),(356,mw231),(357,mw232),(358,mw211),(359,mw212),(360,mw233),(361,mw214),(362,mw234),(363,mw219),(364,mw235),(365,mw236),(366,mw237),(367,mw221),(368,mw238),(369,mw239),(370,mw223),(371,mw224),(372,mw240),(373,mw226),(374,mw227),(376,mw206),(377,mw230),(378,mw208),(379,mw68),(380,mw209),(381,mw231),(382,mw211),(383,mw212)]
def wb11q : List (ℤ × Form) := [(mw206,RowTable.r61.form),(mw230,RowTable.r405.form),(mw208,RowTable.r320.form),(mw209,RowTable.r391.form),(mw231,RowTable.r295.form),(mw232,RowTable.r411.form),(mw211,RowTable.r198.form),(mw212,RowTable.r236.form),(mw233,RowTable.r133.form),(mw214,RowTable.r428.form),(mw234,RowTable.r78.form),(mw219,RowTable.r291.form),(mw235,RowTable.r269.form),(mw236,RowTable.r106.form),(mw237,RowTable.r165.form),(mw221,RowTable.r11.form),(mw238,RowTable.r51.form),(mw239,RowTable.r381.form),(mw223,RowTable.r1.form),(mw224,RowTable.r254.form),(mw240,RowTable.r386.form),(mw226,RowTable.r163.form),(mw227,RowTable.r52.form),(mw206,RowTable.r101.form),(mw230,RowTable.r2.form),(mw208,RowTable.r172.form),(mw68,RowTable.r246.form),(mw209,RowTable.r235.form),(mw231,RowTable.r20.form),(mw211,RowTable.r5.form),(mw212,RowTable.r364.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(384,mw233),(385,mw214),(386,mw217),(387,mw234),(388,mw219),(389,mw220),(390,mw241),(391,mw221),(392,mw239),(393,mw223),(394,mw224),(395,mw240),(396,mw226),(397,mw227),(398,mw242),(399,mw71),(400,mw243),(401,mw244),(402,mw245),(403,mw246),(404,mw247),(405,mw248),(406,mw249),(407,mw250),(408,mw81),(409,mw82),(410,mw83),(411,mw251),(412,mw252),(413,mw33),(414,mw86),(415,mw253)]
def wb12q : List (ℤ × Form) := [(mw233,RowTable.r457.form),(mw214,RowTable.r1088.form),(mw217,RowTable.r1089.form),(mw234,RowTable.r1090.form),(mw219,RowTable.r1091.form),(mw220,RowTable.r1092.form),(mw241,RowTable.r352.form),(mw221,RowTable.r1093.form),(mw239,RowTable.r1094.form),(mw223,RowTable.r1095.form),(mw224,RowTable.r1096.form),(mw240,RowTable.r1097.form),(mw226,RowTable.r1098.form),(mw227,RowTable.r1099.form),(mw242,RowTable.r1100.form),(mw71,RowTable.r312.form),(mw243,RowTable.r430.form),(mw244,RowTable.r3.form),(mw245,RowTable.r456.form),(mw246,RowTable.r332.form),(mw247,RowTable.r444.form),(mw248,RowTable.r1101.form),(mw249,RowTable.r115.form),(mw250,RowTable.r166.form),(mw81,RowTable.r0.form),(mw82,RowTable.r448.form),(mw83,RowTable.r426.form),(mw251,RowTable.r1102.form),(mw252,RowTable.r429.form),(mw33,RowTable.r432.form),(mw86,RowTable.r421.form),(mw253,RowTable.r47.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(416,mw88),(417,mw254),(418,mw255),(419,mw91),(420,mw256),(421,mw257),(422,mw97),(423,mw98),(424,mw258),(425,mw99),(426,mw100),(427,mw259),(428,mw260),(429,mw261),(430,mw104),(431,mw262),(432,mw107),(433,mw263),(434,mw109),(435,mw264),(436,mw265),(437,mw266),(438,mw267),(439,mw268),(440,mw269),(441,mw118),(442,mw119),(443,mw270),(444,mw122),(445,mw271),(446,mw37),(447,mw124)]
def wb13q : List (ℤ × Form) := [(mw88,RowTable.r470.form),(mw254,RowTable.r423.form),(mw255,RowTable.r1103.form),(mw91,RowTable.r138.form),(mw256,RowTable.r145.form),(mw257,RowTable.r370.form),(mw97,RowTable.r409.form),(mw98,RowTable.r222.form),(mw258,RowTable.r192.form),(mw99,RowTable.r1104.form),(mw100,RowTable.r463.form),(mw259,RowTable.r79.form),(mw260,RowTable.r441.form),(mw261,RowTable.r398.form),(mw104,RowTable.r353.form),(mw262,RowTable.r1105.form),(mw107,RowTable.r191.form),(mw263,RowTable.r234.form),(mw109,RowTable.r110.form),(mw264,RowTable.r459.form),(mw265,RowTable.r404.form),(mw266,RowTable.r43.form),(mw267,RowTable.r88.form),(mw268,RowTable.r439.form),(mw269,RowTable.r403.form),(mw118,RowTable.r304.form),(mw119,RowTable.r146.form),(mw270,RowTable.r140.form),(mw122,RowTable.r416.form),(mw271,RowTable.r226.form),(mw37,RowTable.r86.form),(mw124,RowTable.r180.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(448,mw272),(449,mw4),(450,mw273),(451,mw274),(452,mw275),(453,mw276),(454,mw128),(455,mw129),(456,mw130),(457,mw277),(458,mw277),(465,mw277),(467,mw278),(470,mw279),(476,mw280),(477,mw281),(478,mw280),(479,mw282)]
def wb14q : List (ℤ × Form) := [(mw272,RowTable.r431.form),(mw4,RowTable.r147.form),(mw273,RowTable.r120.form),(mw274,RowTable.r260.form),(mw275,RowTable.r187.form),(mw276,RowTable.r446.form),(mw128,RowTable.r267.form),(mw129,RowTable.r266.form),(mw130,RowTable.r384.form),(mw277,RowTable.r1106.form),(mw277,RowTable.r1107.form),(mw277,RowTable.r16.form),(mw278,RowTable.r202.form),(mw279,RowTable.r4.form),(mw280,RowTable.r1117.form),(mw281,RowTable.r1118.form),(mw280,RowTable.r1119.form),(mw282,RowTable.r1120.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(480,mw283),(481,mw280),(482,mw280),(483,mw283),(484,mw280),(485,mw280),(486,mw280),(487,mw284),(488,mw280),(489,mw280),(490,mw285),(491,mw283),(492,mw280),(493,mw280),(494,mw280),(495,mw283),(496,mw280),(497,mw280),(498,mw280),(499,mw286),(500,mw280),(501,mw280),(502,mw287),(503,mw283),(504,mw280),(505,mw280),(506,mw280),(507,mw283),(508,mw280),(509,mw288),(510,mw288),(511,mw289)]
def wb15q : List (ℤ × Form) := [(mw283,RowTable.r1121.form),(mw280,RowTable.r1122.form),(mw280,RowTable.r1123.form),(mw283,RowTable.r1124.form),(mw280,RowTable.r1125.form),(mw280,RowTable.r1126.form),(mw280,RowTable.r1127.form),(mw284,RowTable.r1128.form),(mw280,RowTable.r1129.form),(mw280,RowTable.r1130.form),(mw285,RowTable.r1131.form),(mw283,RowTable.r1132.form),(mw280,RowTable.r1133.form),(mw280,RowTable.r1134.form),(mw280,RowTable.r1135.form),(mw283,RowTable.r1136.form),(mw280,RowTable.r1137.form),(mw280,RowTable.r1138.form),(mw280,RowTable.r1139.form),(mw286,RowTable.r1140.form),(mw280,RowTable.r1141.form),(mw280,RowTable.r1142.form),(mw287,RowTable.r1143.form),(mw283,RowTable.r1144.form),(mw280,RowTable.r1145.form),(mw280,RowTable.r1146.form),(mw280,RowTable.r1147.form),(mw283,RowTable.r1148.form),(mw280,RowTable.r1149.form),(mw288,RowTable.r270.form),(mw288,RowTable.r419.form),(mw289,RowTable.r143.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(512,mw290),(515,mw291),(516,mw291),(517,mw289),(518,mw290),(519,mw291),(520,mw291),(521,mw292),(522,mw293),(523,mw292),(543,mw294)]
def wb16q : List (ℤ × Form) := [(mw290,RowTable.r183.form),(mw291,RowTable.r359.form),(mw291,RowTable.r44.form),(mw289,RowTable.r213.form),(mw290,RowTable.r216.form),(mw291,RowTable.r94.form),(mw291,RowTable.r351.form),(mw292,RowTable.r1150.form),(mw293,RowTable.r27.form),(mw292,RowTable.r253.form),(mw294,RowTable.r1170.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(577,mw295),(578,mw296),(579,mw297),(583,mw298)]
def wb17q : List (ℤ × Form) := [(mw295,RowTable.r458.form),(mw296,RowTable.r434.form),(mw297,RowTable.r87.form),(mw298,RowTable.r1192.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(632,mw299),(635,mw300),(638,mw301),(639,mw302)]
def wb18q : List (ℤ × Form) := [(mw299,RowTable.r1232.form),(mw300,RowTable.r1235.form),(mw301,RowTable.r1238.form),(mw302,RowTable.r1239.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(649,mw303)]
def wb19q : List (ℤ × Form) := [(mw303,RowTable.r1249.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(682,mw304),(683,mw304),(689,mw305),(690,mw305),(692,mw306),(693,mw306),(695,mw306),(696,mw306),(697,mw307),(699,mw307),(700,mw307),(701,mw308),(703,mw308)]
def wb20q : List (ℤ × Form) := [(mw304,RowTable.r373.form),(mw304,RowTable.r281.form),(mw305,RowTable.r1273.form),(mw305,RowTable.r1274.form),(mw306,RowTable.r1276.form),(mw306,RowTable.r1277.form),(mw306,RowTable.r1279.form),(mw306,RowTable.r1280.form),(mw307,RowTable.r1281.form),(mw307,RowTable.r1283.form),(mw307,RowTable.r1284.form),(mw308,RowTable.r1285.form),(mw308,RowTable.r1287.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(704,mw308),(705,mw308),(707,mw308),(708,mw308),(709,mw309),(710,mw310),(711,mw311),(712,mw309),(713,mw312),(715,mw313),(716,mw312),(717,mw312),(719,mw313),(720,mw312),(721,mw314),(722,mw314),(723,mw315),(724,mw315),(727,mw316),(728,mw316),(729,mw316),(730,mw316)]
def wb21q : List (ℤ × Form) := [(mw308,RowTable.r1288.form),(mw308,RowTable.r1289.form),(mw308,RowTable.r1291.form),(mw308,RowTable.r1292.form),(mw309,RowTable.r1293.form),(mw310,RowTable.r1294.form),(mw311,RowTable.r1295.form),(mw309,RowTable.r1296.form),(mw312,RowTable.r1297.form),(mw313,RowTable.r1299.form),(mw312,RowTable.r1300.form),(mw312,RowTable.r1301.form),(mw313,RowTable.r1303.form),(mw312,RowTable.r1304.form),(mw314,RowTable.r468.form),(mw314,RowTable.r206.form),(mw315,RowTable.r76.form),(mw315,RowTable.r241.form),(mw316,RowTable.r174.form),(mw316,RowTable.r406.form),(mw316,RowTable.r330.form),(mw316,RowTable.r323.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(784,mw317),(787,mw318),(789,mw319),(790,mw320),(792,mw321),(794,mw322),(795,mw323),(796,mw324),(797,mw317)]
def wb22q : List (ℤ × Form) := [(mw317,RowTable.r1356.form),(mw318,RowTable.r1359.form),(mw319,RowTable.r1361.form),(mw320,RowTable.r1362.form),(mw321,RowTable.r1364.form),(mw322,RowTable.r1366.form),(mw323,RowTable.r1367.form),(mw324,RowTable.r1368.form),(mw317,RowTable.r1369.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(801,mw325),(802,mw326),(803,mw327),(804,mw317),(807,mw318),(810,mw319),(813,mw328),(814,mw329),(816,mw330),(819,mw331),(820,mw332),(822,mw333),(823,mw333),(826,mw328),(827,mw334),(829,mw335),(830,mw330)]
def wb23q : List (ℤ × Form) := [(mw325,RowTable.r1373.form),(mw326,RowTable.r1374.form),(mw327,RowTable.r1375.form),(mw317,RowTable.r1376.form),(mw318,RowTable.r1379.form),(mw319,RowTable.r1382.form),(mw328,RowTable.r1385.form),(mw329,RowTable.r1386.form),(mw330,RowTable.r1388.form),(mw331,RowTable.r1391.form),(mw332,RowTable.r1392.form),(mw333,RowTable.r1394.form),(mw333,RowTable.r1395.form),(mw328,RowTable.r1398.form),(mw334,RowTable.r1399.form),(mw335,RowTable.r1401.form),(mw330,RowTable.r1402.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(833,mw328),(834,mw329),(837,mw330),(838,mw317),(840,mw318),(842,mw319),(843,mw336),(844,mw337),(847,mw338),(848,mw339),(849,mw317),(852,mw325),(853,mw326),(854,mw327),(855,mw317),(857,mw318),(860,mw319),(861,mw340),(862,mw341),(863,mw342)]
def wb24q : List (ℤ × Form) := [(mw328,RowTable.r1405.form),(mw329,RowTable.r1406.form),(mw330,RowTable.r1409.form),(mw317,RowTable.r1410.form),(mw318,RowTable.r1412.form),(mw319,RowTable.r1414.form),(mw336,RowTable.r1415.form),(mw337,RowTable.r1416.form),(mw338,RowTable.r1419.form),(mw339,RowTable.r1420.form),(mw317,RowTable.r1421.form),(mw325,RowTable.r1424.form),(mw326,RowTable.r1425.form),(mw327,RowTable.r1426.form),(mw317,RowTable.r1427.form),(mw318,RowTable.r1429.form),(mw319,RowTable.r1432.form),(mw340,RowTable.r1433.form),(mw341,RowTable.r1434.form),(mw342,RowTable.r1435.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(864,mw343),(867,mw318),(869,mw319),(870,mw344),(872,mw345),(873,mw346),(875,mw347),(876,mw347),(877,mw348),(881,mw325),(882,mw326),(883,mw327),(884,mw343),(887,mw318),(890,mw319),(893,mw349),(894,mw350)]
def wb25q : List (ℤ × Form) := [(mw343,RowTable.r1436.form),(mw318,RowTable.r1439.form),(mw319,RowTable.r1441.form),(mw344,RowTable.r1442.form),(mw345,RowTable.r1444.form),(mw346,RowTable.r1445.form),(mw347,RowTable.r1447.form),(mw347,RowTable.r1448.form),(mw348,RowTable.r1449.form),(mw325,RowTable.r1453.form),(mw326,RowTable.r1454.form),(mw327,RowTable.r1455.form),(mw343,RowTable.r1456.form),(mw318,RowTable.r1459.form),(mw319,RowTable.r1462.form),(mw349,RowTable.r1465.form),(mw350,RowTable.r1466.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(896,mw351),(899,mw352),(900,mw353),(902,mw354),(903,mw354),(906,mw355),(907,mw356),(909,mw357),(910,mw358),(913,mw349),(914,mw350),(917,mw351),(918,mw343),(920,mw318),(922,mw319),(923,mw359),(924,mw360),(925,mw291),(927,mw339)]
def wb26q : List (ℤ × Form) := [(mw351,RowTable.r1468.form),(mw352,RowTable.r1471.form),(mw353,RowTable.r1472.form),(mw354,RowTable.r1474.form),(mw354,RowTable.r1475.form),(mw355,RowTable.r1478.form),(mw356,RowTable.r1479.form),(mw357,RowTable.r1481.form),(mw358,RowTable.r1482.form),(mw349,RowTable.r1485.form),(mw350,RowTable.r1486.form),(mw351,RowTable.r1489.form),(mw343,RowTable.r1490.form),(mw318,RowTable.r1492.form),(mw319,RowTable.r1494.form),(mw359,RowTable.r1495.form),(mw360,RowTable.r1496.form),(mw291,RowTable.r1497.form),(mw339,RowTable.r1499.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(928,mw339),(929,mw348),(932,mw325),(933,mw326),(934,mw327),(935,mw343),(937,mw318),(940,mw319),(942,mw361),(944,mw320),(946,mw362),(948,mw363),(949,mw364),(950,mw365),(951,mw366),(955,mw325),(956,mw326),(957,mw327),(958,mw366)]
def wb27q : List (ℤ × Form) := [(mw339,RowTable.r1500.form),(mw348,RowTable.r1501.form),(mw325,RowTable.r1504.form),(mw326,RowTable.r1505.form),(mw327,RowTable.r1506.form),(mw343,RowTable.r1507.form),(mw318,RowTable.r1509.form),(mw319,RowTable.r1512.form),(mw361,RowTable.r1514.form),(mw320,RowTable.r1516.form),(mw362,RowTable.r1518.form),(mw363,RowTable.r1520.form),(mw364,RowTable.r1521.form),(mw365,RowTable.r1522.form),(mw366,RowTable.r1523.form),(mw325,RowTable.r1527.form),(mw326,RowTable.r1528.form),(mw327,RowTable.r1529.form),(mw366,RowTable.r1530.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(961,mw318),(964,mw319),(967,mw367),(968,mw368),(970,mw333),(971,mw333),(974,mw369),(975,mw370),(977,mw371),(978,mw372),(981,mw369),(982,mw373),(985,mw372),(986,mw374),(987,mw375),(988,mw291),(990,mw339),(991,mw339)]
def wb28q : List (ℤ × Form) := [(mw318,RowTable.r1533.form),(mw319,RowTable.r1536.form),(mw367,RowTable.r1539.form),(mw368,RowTable.r1540.form),(mw333,RowTable.r1542.form),(mw333,RowTable.r1543.form),(mw369,RowTable.r1546.form),(mw370,RowTable.r1547.form),(mw371,RowTable.r1549.form),(mw372,RowTable.r1550.form),(mw369,RowTable.r1553.form),(mw373,RowTable.r1554.form),(mw372,RowTable.r1557.form),(mw374,RowTable.r1558.form),(mw375,RowTable.r1559.form),(mw291,RowTable.r1560.form),(mw339,RowTable.r1562.form),(mw339,RowTable.r1563.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(992,mw366),(995,mw325),(996,mw326),(997,mw327),(998,mw366),(1000,mw318),(1003,mw319),(1005,mw376),(1006,mw377),(1007,mw378),(1010,mw291),(1011,mw379),(1012,mw380),(1013,mw381),(1016,mw292),(1017,mw382),(1018,mw280),(1019,mw383),(1020,mw384),(1021,mw291),(1023,mw339)]
def wb29q : List (ℤ × Form) := [(mw366,RowTable.r1564.form),(mw325,RowTable.r1567.form),(mw326,RowTable.r1568.form),(mw327,RowTable.r1569.form),(mw366,RowTable.r1570.form),(mw318,RowTable.r1572.form),(mw319,RowTable.r1575.form),(mw376,RowTable.r1577.form),(mw377,RowTable.r1578.form),(mw378,RowTable.r1579.form),(mw291,RowTable.r887.form),(mw379,RowTable.r1581.form),(mw380,RowTable.r889.form),(mw381,RowTable.r1582.form),(mw292,RowTable.r1585.form),(mw382,RowTable.r1586.form),(mw280,RowTable.r1587.form),(mw383,RowTable.r1588.form),(mw384,RowTable.r1589.form),(mw291,RowTable.r1590.form),(mw339,RowTable.r1592.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(1025,mw339),(1027,mw320),(1029,mw385),(1031,mw385),(1033,mw384),(1034,mw291),(1036,mw339),(1038,mw339),(1040,mw320),(1042,mw385),(1044,mw385),(1046,mw386),(1049,mw326),(1050,mw325),(1051,mw327),(1053,mw320),(1055,mw326)]
def wb30q : List (ℤ × Form) := [(mw339,RowTable.r1594.form),(mw320,RowTable.r1596.form),(mw385,RowTable.r1598.form),(mw385,RowTable.r1600.form),(mw384,RowTable.r1602.form),(mw291,RowTable.r1603.form),(mw339,RowTable.r1605.form),(mw339,RowTable.r1607.form),(mw320,RowTable.r1609.form),(mw385,RowTable.r1611.form),(mw385,RowTable.r1613.form),(mw386,RowTable.r1615.form),(mw326,RowTable.r1618.form),(mw325,RowTable.r1619.form),(mw327,RowTable.r1620.form),(mw320,RowTable.r1622.form),(mw326,RowTable.r1624.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(1056,mw325),(1057,mw327),(1059,mw386),(1062,mw339),(1064,mw319),(1065,mw387),(1066,mw320),(1068,mw339),(1070,mw319),(1071,mw387),(1073,mw388),(1074,mw389),(1077,mw319),(1079,mw320),(1080,mw318),(1083,mw319),(1086,mw388),(1087,mw389)]
def wb31q : List (ℤ × Form) := [(mw325,RowTable.r1625.form),(mw327,RowTable.r1626.form),(mw386,RowTable.r1628.form),(mw339,RowTable.r1631.form),(mw319,RowTable.r1633.form),(mw387,RowTable.r1634.form),(mw320,RowTable.r1635.form),(mw339,RowTable.r1637.form),(mw319,RowTable.r1639.form),(mw387,RowTable.r1640.form),(mw388,RowTable.r1642.form),(mw389,RowTable.r1643.form),(mw319,RowTable.r1646.form),(mw320,RowTable.r1648.form),(mw318,RowTable.r1649.form),(mw319,RowTable.r1652.form),(mw388,RowTable.r1655.form),(mw389,RowTable.r1656.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(1090,mw319),(1092,mw320),(1093,mw318),(1096,mw319),(1098,mw390),(1099,mw391),(1100,mw392),(1103,mw393),(1104,mw394),(1105,mw395),(1108,mw393),(1109,mw396),(1110,mw397),(1113,mw393),(1114,mw398),(1115,mw399),(1117,mw400)]
def wb32q : List (ℤ × Form) := [(mw319,RowTable.r1659.form),(mw320,RowTable.r1661.form),(mw318,RowTable.r1662.form),(mw319,RowTable.r1665.form),(mw390,RowTable.r1667.form),(mw391,RowTable.r1668.form),(mw392,RowTable.r1669.form),(mw393,RowTable.r1672.form),(mw394,RowTable.r1673.form),(mw395,RowTable.r1674.form),(mw393,RowTable.r1677.form),(mw396,RowTable.r1678.form),(mw397,RowTable.r1679.form),(mw393,RowTable.r1682.form),(mw398,RowTable.r1683.form),(mw399,RowTable.r1684.form),(mw400,RowTable.r1686.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(1122,mw401),(1132,mw402),(1133,mw403)]
def wb33q : List (ℤ × Form) := [(mw401,RowTable.r1691.form),(mw402,RowTable.r1699.form),(mw403,RowTable.r1700.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(1159,mw404)]
def wb34q : List (ℤ × Form) := [(mw404,RowTable.r1726.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1223,mw405),(1229,mw406),(1230,mw407),(1231,mw408),(1232,mw409),(1233,mw410),(1235,mw411),(1245,mw393),(1246,mw412)]
def wb35q : List (ℤ × Form) := [(mw405,RowTable.r1790.form),(mw406,RowTable.r1796.form),(mw407,RowTable.r1797.form),(mw408,RowTable.r1798.form),(mw409,RowTable.r1799.form),(mw410,RowTable.r1800.form),(mw411,RowTable.r1802.form),(mw393,RowTable.r1812.form),(mw412,RowTable.r1813.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(1250,mw279)]
def wb36q : List (ℤ × Form) := [(mw279,RowTable.r1817.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
end j1_force1
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel_j1_force1
