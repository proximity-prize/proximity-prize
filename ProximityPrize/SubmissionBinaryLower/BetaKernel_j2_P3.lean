import ProximityPrize.SubmissionBinaryLower.BetaKernel_j2_I_4_0
set_option Elab.async false

-- merged module BetaKernel_j2_I_6_0
section Merged_BetaKernel_j2_I_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private def b86w : Weights := [(2820,mw1281),(2823,-116098710909796990405633149756911520000),(2824,mw1014)]
private def b86wq : List (ℤ × Form) := [(mw1281,RowTable.r1038.form),(-116098710909796990405633149756911520000,RowTable.r1041.form),(mw1014,RowTable.r1042.form)]
private theorem b86w_scan_active6_0 : scanOk active6_0 rows.toList 0 b86w b86wq = true := by decide +kernel
private theorem b86w_valid_active6_0 : valid rows active6_0 b86w = true := (scan_valid_pairs rows active6_0 b86w b86wq b86w_scan_active6_0).1
private theorem b86wq_eq : pairs rows b86w = b86wq := (scan_valid_pairs rows active6_0 b86w b86wq b86w_scan_active6_0).2
private theorem mono : ∀ i, common i = true → active6_0 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (wb95 ++ (wb96 ++ (wb97 ++ (wb98 ++ (wb99 ++ (wb100 ++ (wb101 ++ (wb102 ++ (wb103 ++ (wb104 ++ (wb105 ++ (wb106 ++ (wb107 ++ (wb108 ++ (wb109 ++ (wb110 ++ (wb176 ++ (wb177 ++ (wb113 ++ (wb114 ++ (wb115 ++ (wb178 ++ (wb116 ++ (wb117 ++ (wb179 ++ (wb119 ++ (wb120 ++ (wb121 ++ (wb122 ++ (wb123 ++ (wb124 ++ (wb125 ++ (wb180 ++ (wb126 ++ (wb127 ++ (wb128 ++ (wb129 ++ (wb130 ++ (wb131 ++ (wb132 ++ (wb133 ++ (wb134 ++ (wb135 ++ (wb136 ++ (wb137 ++ (wb138 ++ (wb139 ++ (wb140 ++ (wb141 ++ (wb142 ++ (wb143 ++ (wb144 ++ (wb145 ++ (wb146 ++ (wb147 ++ (wb148 ++ (wb149 ++ (wb150 ++ (wb151 ++ (wb152 ++ (wb153 ++ (wb181 ++ (wb154 ++ (wb155 ++ (wb156 ++ (wb157 ++ (wb158 ++ (wb159 ++ (wb160 ++ (wb161 ++ (wb162 ++ (wb163 ++ (wb164 ++ (wb165 ++ (wb166 ++ (wb167 ++ (wb168 ++ (wb169 ++ (wb170 ++ (wb171 ++ (wb172 ++ (wb173 ++ (wb174 ++ (wb182 ++ (wb175 ++ (wb183 ++ (b86w)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (wb95q ++ (wb96q ++ (wb97q ++ (wb98q ++ (wb99q ++ (wb100q ++ (wb101q ++ (wb102q ++ (wb103q ++ (wb104q ++ (wb105q ++ (wb106q ++ (wb107q ++ (wb108q ++ (wb109q ++ (wb110q ++ (wb176q ++ (wb177q ++ (wb113q ++ (wb114q ++ (wb115q ++ (wb178q ++ (wb116q ++ (wb117q ++ (wb179q ++ (wb119q ++ (wb120q ++ (wb121q ++ (wb122q ++ (wb123q ++ (wb124q ++ (wb125q ++ (wb180q ++ (wb126q ++ (wb127q ++ (wb128q ++ (wb129q ++ (wb130q ++ (wb131q ++ (wb132q ++ (wb133q ++ (wb134q ++ (wb135q ++ (wb136q ++ (wb137q ++ (wb138q ++ (wb139q ++ (wb140q ++ (wb141q ++ (wb142q ++ (wb143q ++ (wb144q ++ (wb145q ++ (wb146q ++ (wb147q ++ (wb148q ++ (wb149q ++ (wb150q ++ (wb151q ++ (wb152q ++ (wb153q ++ (wb181q ++ (wb154q ++ (wb155q ++ (wb156q ++ (wb157q ++ (wb158q ++ (wb159q ++ (wb160q ++ (wb161q ++ (wb162q ++ (wb163q ++ (wb164q ++ (wb165q ++ (wb166q ++ (wb167q ++ (wb168q ++ (wb169q ++ (wb170q ++ (wb171q ++ (wb172q ++ (wb173q ++ (wb174q ++ (wb182q ++ (wb175q ++ (wb183q ++ (b86wq)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    8631609209059818822941572429019474634768000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb95 wb95_valid_common, valid_mono rows mono wb96 wb96_valid_common, valid_mono rows mono wb97 wb97_valid_common, valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, valid_mono rows mono wb100 wb100_valid_common, valid_mono rows mono wb101 wb101_valid_common, valid_mono rows mono wb102 wb102_valid_common, valid_mono rows mono wb103 wb103_valid_common, valid_mono rows mono wb104 wb104_valid_common, valid_mono rows mono wb105 wb105_valid_common, valid_mono rows mono wb106 wb106_valid_common, valid_mono rows mono wb107 wb107_valid_common, valid_mono rows mono wb108 wb108_valid_common, valid_mono rows mono wb109 wb109_valid_common, valid_mono rows mono wb110 wb110_valid_common, valid_mono rows mono wb176 wb176_valid_common, valid_mono rows mono wb177 wb177_valid_common, valid_mono rows mono wb113 wb113_valid_common, valid_mono rows mono wb114 wb114_valid_common, valid_mono rows mono wb115 wb115_valid_common, valid_mono rows mono wb178 wb178_valid_common, valid_mono rows mono wb116 wb116_valid_common, valid_mono rows mono wb117 wb117_valid_common, valid_mono rows mono wb179 wb179_valid_common, valid_mono rows mono wb119 wb119_valid_common, valid_mono rows mono wb120 wb120_valid_common, valid_mono rows mono wb121 wb121_valid_common, valid_mono rows mono wb122 wb122_valid_common, valid_mono rows mono wb123 wb123_valid_common, valid_mono rows mono wb124 wb124_valid_common, valid_mono rows mono wb125 wb125_valid_common, valid_mono rows mono wb180 wb180_valid_common, valid_mono rows mono wb126 wb126_valid_common, valid_mono rows mono wb127 wb127_valid_common, valid_mono rows mono wb128 wb128_valid_common, valid_mono rows mono wb129 wb129_valid_common, valid_mono rows mono wb130 wb130_valid_common, valid_mono rows mono wb131 wb131_valid_common, valid_mono rows mono wb132 wb132_valid_common, valid_mono rows mono wb133 wb133_valid_common, valid_mono rows mono wb134 wb134_valid_common, valid_mono rows mono wb135 wb135_valid_common, valid_mono rows mono wb136 wb136_valid_common, valid_mono rows mono wb137 wb137_valid_common, valid_mono rows mono wb138 wb138_valid_common, valid_mono rows mono wb139 wb139_valid_common, valid_mono rows mono wb140 wb140_valid_common, valid_mono rows mono wb141 wb141_valid_common, valid_mono rows mono wb142 wb142_valid_common, valid_mono rows mono wb143 wb143_valid_common, valid_mono rows mono wb144 wb144_valid_common, valid_mono rows mono wb145 wb145_valid_common, valid_mono rows mono wb146 wb146_valid_common, valid_mono rows mono wb147 wb147_valid_common, valid_mono rows mono wb148 wb148_valid_common, valid_mono rows mono wb149 wb149_valid_common, valid_mono rows mono wb150 wb150_valid_common, valid_mono rows mono wb151 wb151_valid_common, valid_mono rows mono wb152 wb152_valid_common, valid_mono rows mono wb153 wb153_valid_common, valid_mono rows mono wb181 wb181_valid_common, valid_mono rows mono wb154 wb154_valid_common, valid_mono rows mono wb155 wb155_valid_common, valid_mono rows mono wb156 wb156_valid_common, valid_mono rows mono wb157 wb157_valid_common, valid_mono rows mono wb158 wb158_valid_common, valid_mono rows mono wb159 wb159_valid_common, valid_mono rows mono wb160 wb160_valid_common, valid_mono rows mono wb161 wb161_valid_common, valid_mono rows mono wb162 wb162_valid_common, valid_mono rows mono wb163 wb163_valid_common, valid_mono rows mono wb164 wb164_valid_common, valid_mono rows mono wb165 wb165_valid_common, valid_mono rows mono wb166 wb166_valid_common, valid_mono rows mono wb167 wb167_valid_common, valid_mono rows mono wb168 wb168_valid_common, valid_mono rows mono wb169 wb169_valid_common, valid_mono rows mono wb170 wb170_valid_common, valid_mono rows mono wb171 wb171_valid_common, valid_mono rows mono wb172 wb172_valid_common, valid_mono rows mono wb173 wb173_valid_common, valid_mono rows mono wb174 wb174_valid_common, valid_mono rows mono wb182 wb182_valid_common, valid_mono rows mono wb175 wb175_valid_common, valid_mono rows mono wb183 wb183_valid_common, b86w_valid_active6_0⟩)
    (by simp only [pairs_append, wb95q_eq, wb96q_eq, wb97q_eq, wb98q_eq, wb99q_eq, wb100q_eq, wb101q_eq, wb102q_eq, wb103q_eq, wb104q_eq, wb105q_eq, wb106q_eq, wb107q_eq, wb108q_eq, wb109q_eq, wb110q_eq, wb176q_eq, wb177q_eq, wb113q_eq, wb114q_eq, wb115q_eq, wb178q_eq, wb116q_eq, wb117q_eq, wb179q_eq, wb119q_eq, wb120q_eq, wb121q_eq, wb122q_eq, wb123q_eq, wb124q_eq, wb125q_eq, wb180q_eq, wb126q_eq, wb127q_eq, wb128q_eq, wb129q_eq, wb130q_eq, wb131q_eq, wb132q_eq, wb133q_eq, wb134q_eq, wb135q_eq, wb136q_eq, wb137q_eq, wb138q_eq, wb139q_eq, wb140q_eq, wb141q_eq, wb142q_eq, wb143q_eq, wb144q_eq, wb145q_eq, wb146q_eq, wb147q_eq, wb148q_eq, wb149q_eq, wb150q_eq, wb151q_eq, wb152q_eq, wb153q_eq, wb181q_eq, wb154q_eq, wb155q_eq, wb156q_eq, wb157q_eq, wb158q_eq, wb159q_eq, wb160q_eq, wb161q_eq, wb162q_eq, wb163q_eq, wb164q_eq, wb165q_eq, wb166q_eq, wb167q_eq, wb168q_eq, wb169q_eq, wb170q_eq, wb171q_eq, wb172q_eq, wb173q_eq, wb174q_eq, wb182q_eq, wb175q_eq, wb183q_eq, b86wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private def b61w : Weights := [(1955,mw831),(1957,mw1023),(1959,mw1146),(1960,mw1099),(1961,mw659),(1965,mw963),(1968,mw1148),(1970,mw1149),(1972,mw1150),(1974,mw1151),(1975,mw1152),(1976,mw1148),(1978,mw1149),(1980,mw1150),(1982,mw1151),(1983,mw1152)]
private def b61wq : List (ℤ × Form) := [(mw831,RowTable.r3613.form),(mw1023,RowTable.r3615.form),(mw1146,RowTable.r3617.form),(mw1099,RowTable.r3618.form),(mw659,RowTable.r3619.form),(mw963,RowTable.r3623.form),(mw1148,RowTable.r3626.form),(mw1149,RowTable.r3628.form),(mw1150,RowTable.r3630.form),(mw1151,RowTable.r3632.form),(mw1152,RowTable.r3633.form),(mw1148,RowTable.r3634.form),(mw1149,RowTable.r3636.form),(mw1150,RowTable.r3638.form),(mw1151,RowTable.r3640.form),(mw1152,RowTable.r3641.form)]
private theorem b61w_scan_active6_1 : scanOk active6_1 rows.toList 0 b61w b61wq = true := by decide +kernel
private theorem b61w_valid_active6_1 : valid rows active6_1 b61w = true := (scan_valid_pairs rows active6_1 b61w b61wq b61w_scan_active6_1).1
private theorem b61wq_eq : pairs rows b61w = b61wq := (scan_valid_pairs rows active6_1 b61w b61wq b61w_scan_active6_1).2
private def b85w : Weights := [(2807,183427331363062159562803303519284000000),(2809,51359652781657404677584924985399520000)]
private def b85wq : List (ℤ × Form) := [(183427331363062159562803303519284000000,RowTable.r1025.form),(51359652781657404677584924985399520000,RowTable.r1027.form)]
private theorem b85w_scan_active6_1 : scanOk active6_1 rows.toList 0 b85w b85wq = true := by decide +kernel
private theorem b85w_valid_active6_1 : valid rows active6_1 b85w = true := (scan_valid_pairs rows active6_1 b85w b85wq b85w_scan_active6_1).1
private theorem b85wq_eq : pairs rows b85w = b85wq := (scan_valid_pairs rows active6_1 b85w b85wq b85w_scan_active6_1).2
private def b86w : Weights := [(2820,mw1281),(2823,-64739058128139585728048224771512000000),(2824,105308867888440392784291778961659520000)]
private def b86wq : List (ℤ × Form) := [(mw1281,RowTable.r1038.form),(-64739058128139585728048224771512000000,RowTable.r1041.form),(105308867888440392784291778961659520000,RowTable.r1042.form)]
private theorem b86w_scan_active6_1 : scanOk active6_1 rows.toList 0 b86w b86wq = true := by decide +kernel
private theorem b86w_valid_active6_1 : valid rows active6_1 b86w = true := (scan_valid_pairs rows active6_1 b86w b86wq b86w_scan_active6_1).1
private theorem b86wq_eq : pairs rows b86w = b86wq := (scan_valid_pairs rows active6_1 b86w b86wq b86w_scan_active6_1).2
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb95 ++ (wb96 ++ (wb97 ++ (wb98 ++ (wb99 ++ (wb100 ++ (wb101 ++ (wb102 ++ (wb103 ++ (wb104 ++ (wb105 ++ (wb106 ++ (wb107 ++ (wb108 ++ (wb109 ++ (wb110 ++ (wb111 ++ (wb112 ++ (wb113 ++ (wb114 ++ (wb115 ++ (wb178 ++ (wb116 ++ (wb117 ++ (wb118 ++ (wb119 ++ (wb120 ++ (wb121 ++ (wb122 ++ (wb123 ++ (wb124 ++ (wb125 ++ (wb180 ++ (wb126 ++ (wb127 ++ (wb128 ++ (wb129 ++ (wb130 ++ (wb131 ++ (wb132 ++ (wb133 ++ (wb134 ++ (wb135 ++ (wb136 ++ (wb137 ++ (wb138 ++ (wb139 ++ (wb140 ++ (wb141 ++ (wb142 ++ (wb143 ++ (wb144 ++ (wb145 ++ (wb146 ++ (wb147 ++ (wb148 ++ (wb149 ++ (wb150 ++ (wb151 ++ (wb152 ++ (wb153 ++ (b61w ++ (wb154 ++ (wb155 ++ (wb156 ++ (wb157 ++ (wb158 ++ (wb159 ++ (wb160 ++ (wb161 ++ (wb162 ++ (wb163 ++ (wb164 ++ (wb165 ++ (wb166 ++ (wb167 ++ (wb168 ++ (wb169 ++ (wb170 ++ (wb171 ++ (wb172 ++ (wb173 ++ (wb174 ++ (wb182 ++ (wb175 ++ (b85w ++ (b86w)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (wb95q ++ (wb96q ++ (wb97q ++ (wb98q ++ (wb99q ++ (wb100q ++ (wb101q ++ (wb102q ++ (wb103q ++ (wb104q ++ (wb105q ++ (wb106q ++ (wb107q ++ (wb108q ++ (wb109q ++ (wb110q ++ (wb111q ++ (wb112q ++ (wb113q ++ (wb114q ++ (wb115q ++ (wb178q ++ (wb116q ++ (wb117q ++ (wb118q ++ (wb119q ++ (wb120q ++ (wb121q ++ (wb122q ++ (wb123q ++ (wb124q ++ (wb125q ++ (wb180q ++ (wb126q ++ (wb127q ++ (wb128q ++ (wb129q ++ (wb130q ++ (wb131q ++ (wb132q ++ (wb133q ++ (wb134q ++ (wb135q ++ (wb136q ++ (wb137q ++ (wb138q ++ (wb139q ++ (wb140q ++ (wb141q ++ (wb142q ++ (wb143q ++ (wb144q ++ (wb145q ++ (wb146q ++ (wb147q ++ (wb148q ++ (wb149q ++ (wb150q ++ (wb151q ++ (wb152q ++ (wb153q ++ (b61wq ++ (wb154q ++ (wb155q ++ (wb156q ++ (wb157q ++ (wb158q ++ (wb159q ++ (wb160q ++ (wb161q ++ (wb162q ++ (wb163q ++ (wb164q ++ (wb165q ++ (wb166q ++ (wb167q ++ (wb168q ++ (wb169q ++ (wb170q ++ (wb171q ++ (wb172q ++ (wb173q ++ (wb174q ++ (wb182q ++ (wb175q ++ (b85wq ++ (b86wq)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    8631609209059818822941572429019474634768000 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb95 wb95_valid_common, valid_mono rows mono wb96 wb96_valid_common, valid_mono rows mono wb97 wb97_valid_common, valid_mono rows mono wb98 wb98_valid_common, valid_mono rows mono wb99 wb99_valid_common, valid_mono rows mono wb100 wb100_valid_common, valid_mono rows mono wb101 wb101_valid_common, valid_mono rows mono wb102 wb102_valid_common, valid_mono rows mono wb103 wb103_valid_common, valid_mono rows mono wb104 wb104_valid_common, valid_mono rows mono wb105 wb105_valid_common, valid_mono rows mono wb106 wb106_valid_common, valid_mono rows mono wb107 wb107_valid_common, valid_mono rows mono wb108 wb108_valid_common, valid_mono rows mono wb109 wb109_valid_common, valid_mono rows mono wb110 wb110_valid_common, valid_mono rows mono wb111 wb111_valid_common, valid_mono rows mono wb112 wb112_valid_common, valid_mono rows mono wb113 wb113_valid_common, valid_mono rows mono wb114 wb114_valid_common, valid_mono rows mono wb115 wb115_valid_common, valid_mono rows mono wb178 wb178_valid_common, valid_mono rows mono wb116 wb116_valid_common, valid_mono rows mono wb117 wb117_valid_common, valid_mono rows mono wb118 wb118_valid_common, valid_mono rows mono wb119 wb119_valid_common, valid_mono rows mono wb120 wb120_valid_common, valid_mono rows mono wb121 wb121_valid_common, valid_mono rows mono wb122 wb122_valid_common, valid_mono rows mono wb123 wb123_valid_common, valid_mono rows mono wb124 wb124_valid_common, valid_mono rows mono wb125 wb125_valid_common, valid_mono rows mono wb180 wb180_valid_common, valid_mono rows mono wb126 wb126_valid_common, valid_mono rows mono wb127 wb127_valid_common, valid_mono rows mono wb128 wb128_valid_common, valid_mono rows mono wb129 wb129_valid_common, valid_mono rows mono wb130 wb130_valid_common, valid_mono rows mono wb131 wb131_valid_common, valid_mono rows mono wb132 wb132_valid_common, valid_mono rows mono wb133 wb133_valid_common, valid_mono rows mono wb134 wb134_valid_common, valid_mono rows mono wb135 wb135_valid_common, valid_mono rows mono wb136 wb136_valid_common, valid_mono rows mono wb137 wb137_valid_common, valid_mono rows mono wb138 wb138_valid_common, valid_mono rows mono wb139 wb139_valid_common, valid_mono rows mono wb140 wb140_valid_common, valid_mono rows mono wb141 wb141_valid_common, valid_mono rows mono wb142 wb142_valid_common, valid_mono rows mono wb143 wb143_valid_common, valid_mono rows mono wb144 wb144_valid_common, valid_mono rows mono wb145 wb145_valid_common, valid_mono rows mono wb146 wb146_valid_common, valid_mono rows mono wb147 wb147_valid_common, valid_mono rows mono wb148 wb148_valid_common, valid_mono rows mono wb149 wb149_valid_common, valid_mono rows mono wb150 wb150_valid_common, valid_mono rows mono wb151 wb151_valid_common, valid_mono rows mono wb152 wb152_valid_common, valid_mono rows mono wb153 wb153_valid_common, b61w_valid_active6_1, valid_mono rows mono wb154 wb154_valid_common, valid_mono rows mono wb155 wb155_valid_common, valid_mono rows mono wb156 wb156_valid_common, valid_mono rows mono wb157 wb157_valid_common, valid_mono rows mono wb158 wb158_valid_common, valid_mono rows mono wb159 wb159_valid_common, valid_mono rows mono wb160 wb160_valid_common, valid_mono rows mono wb161 wb161_valid_common, valid_mono rows mono wb162 wb162_valid_common, valid_mono rows mono wb163 wb163_valid_common, valid_mono rows mono wb164 wb164_valid_common, valid_mono rows mono wb165 wb165_valid_common, valid_mono rows mono wb166 wb166_valid_common, valid_mono rows mono wb167 wb167_valid_common, valid_mono rows mono wb168 wb168_valid_common, valid_mono rows mono wb169 wb169_valid_common, valid_mono rows mono wb170 wb170_valid_common, valid_mono rows mono wb171 wb171_valid_common, valid_mono rows mono wb172 wb172_valid_common, valid_mono rows mono wb173 wb173_valid_common, valid_mono rows mono wb174 wb174_valid_common, valid_mono rows mono wb182 wb182_valid_common, valid_mono rows mono wb175 wb175_valid_common, b85w_valid_active6_1, b86w_valid_active6_1⟩)
    (by simp only [pairs_append, wb95q_eq, wb96q_eq, wb97q_eq, wb98q_eq, wb99q_eq, wb100q_eq, wb101q_eq, wb102q_eq, wb103q_eq, wb104q_eq, wb105q_eq, wb106q_eq, wb107q_eq, wb108q_eq, wb109q_eq, wb110q_eq, wb111q_eq, wb112q_eq, wb113q_eq, wb114q_eq, wb115q_eq, wb178q_eq, wb116q_eq, wb117q_eq, wb118q_eq, wb119q_eq, wb120q_eq, wb121q_eq, wb122q_eq, wb123q_eq, wb124q_eq, wb125q_eq, wb180q_eq, wb126q_eq, wb127q_eq, wb128q_eq, wb129q_eq, wb130q_eq, wb131q_eq, wb132q_eq, wb133q_eq, wb134q_eq, wb135q_eq, wb136q_eq, wb137q_eq, wb138q_eq, wb139q_eq, wb140q_eq, wb141q_eq, wb142q_eq, wb143q_eq, wb144q_eq, wb145q_eq, wb146q_eq, wb147q_eq, wb148q_eq, wb149q_eq, wb150q_eq, wb151q_eq, wb152q_eq, wb153q_eq, b61wq_eq, wb154q_eq, wb155q_eq, wb156q_eq, wb157q_eq, wb158q_eq, wb159q_eq, wb160q_eq, wb161q_eq, wb162q_eq, wb163q_eq, wb164q_eq, wb165q_eq, wb166q_eq, wb167q_eq, wb168q_eq, wb169q_eq, wb170q_eq, wb171q_eq, wb172q_eq, wb173q_eq, wb174q_eq, wb182q_eq, wb175q_eq, b85wq_eq, b86wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I.case6_1

end Merged_BetaKernel_j2_I_6_0

-- merged module BetaKernel_j2_I_all
section Merged_BetaKernel_j2_I_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j2_I

end Merged_BetaKernel_j2_I_all

-- merged module BetaKernel_j2_P3
section Merged_BetaKernel_j2_P3
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r4457 : Row := ⟨(n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 z (n 0 z (n 4 z z)))), .le⟩
def r4458 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 z (n 0 (n 4 z z) z)) z)), .le⟩
def r4459 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) (n 0 z (n 0 (n 0 z (n 4 z z)) z))), .le⟩
def r4460 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)), .le⟩
def r4461 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))), .le⟩
def r4462 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)), .le⟩
def r4463 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))), .le⟩
def r4464 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r4465 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))), .le⟩
def r4466 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)), .le⟩
def r4467 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))), .le⟩
def r4468 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)), .le⟩
def r4469 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))), .le⟩
def r4470 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)), .le⟩
def r4471 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))), .le⟩
def r4472 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)), .le⟩
def r4473 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))), .le⟩
def r4474 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)), .le⟩
def r4475 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))), .le⟩
def r4476 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)), .le⟩
def r4477 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))), .le⟩
def r4478 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)), .le⟩
def r4479 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)), .le⟩
def r4480 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r4481 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)), .le⟩
def r4482 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))), .le⟩
def r4483 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)), .le⟩
def r4484 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))), .le⟩
def r4485 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)), .le⟩
def r4486 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r4487 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)), .le⟩
def r4488 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))), .le⟩
def r4489 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)), .le⟩
def r4490 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))), .le⟩
def r4491 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)), .le⟩
def r4492 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r4493 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)), .le⟩
def r4494 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))), .le⟩
def r4495 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)), .le⟩
def r4496 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))), .le⟩
def r4497 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)), .le⟩
def r4498 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))))), .le⟩
def r4499 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)), .le⟩
def r4500 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z))), .le⟩
def r4501 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z)), .le⟩
def r4502 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))), .le⟩
def r4503 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z)), .le⟩
def r4504 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z))), .le⟩
def r4505 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)), .le⟩
def r4506 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))))), .le⟩
def r4507 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z)), .le⟩
def r4508 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z))), .le⟩
def r4509 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z)), .le⟩
def r4510 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)))), .le⟩
def r4511 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z)), .le⟩
def r4512 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z))), .le⟩
def r4513 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z)), .le⟩
def r4514 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))))), .le⟩
def r4515 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z)), .le⟩
def r4516 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z))), .le⟩
def r4517 : Row := ⟨(n 2 (n 0 (n 0 (n 0 (n (-1) (n 0 (n 0 (n 1 (n (-1) z z) (n 2 z z)) (n 0 z (n (-1) z z))) (n 2 (n 1 (n (-1) z z) (n (-2) z z)) (n 2 z z))) (n 0 (n 1 (n 0 (n 2 z z) (n 1 z z)) z) (n (-1) (n (-3) z (n 2 z z)) (n 1 (n (-4) z z) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 2 z z))) (n (-3) (n 2 (n 2 z z) (n 1 z z)) (n 0 (n 2 z z) z))) (n 0 (n 1 (n 1 (n (-4) z z) z) (n (-1) z z)) (n 2 (n 0 (n 1 z z) (n (-4) z z)) (n 0 (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 2 z z) (n 1 z z)) (n 0 z (n (-2) z z))) (n 1 (n 1 (n (-1) z z) (n 2 z z)) (n 1 z z))) (n 0 (n 2 (n (-1) (n 1 z z) (n (-4) z z)) z) (n 1 (n 0 (n 2 z z) (n 1 z z)) (n (-4) z z)))) (n 0 (n 0 (n (-1) (n (-3) z (n 2 z z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) (n 2 (n 1 z z) z))) (n 0 (n 1 (n 2 z (n (-1) z z)) (n (-1) z z)) (n 1 (n 0 (n (-4) z z) z) (n (-1) (n (-2) z z) z)))))) (n (-2) (n 0 (n 0 (n 0 (n 0 (n (-1) (n 1 z z) (n (-4) z z)) (n 0 z (n 2 z z))) (n 1 (n 0 (n 2 z z) (n 1 z z)) (n (-4) z z))) (n 0 (n 1 (n 1 (n (-1) z z) (n 2 z z)) z) (n 2 (n 1 (n (-1) z z) (n (-2) z z)) (n 2 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 2 z (n (-1) z z)) (n 0 z (n (-4) z z))) (n 1 (n 1 (n (-4) z z) z) (n (-1) (n (-2) z z) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 2 z z)) (n (-3) (n 0 (n 2 z z) (n 1 z z)) (n 0 (n 2 z z) z))))) (n 4 (n 0 (n 0 (n 0 (n 1 (n (-4) z z) z) (n 0 z (n 1 z z))) (n 2 (n (-1) (n 1 z z) (n (-4) z z)) (n 0 (n (-1) z z) z))) (n 0 (n (-3) (n 2 (n 2 z z) (n 1 z z)) z) (n 1 (n 0 (n (-1) z z) (n 2 z z)) (n 1 z z)))) (n 0 (n 0 (n 2 (n 1 (n (-1) z z) (n (-2) z z)) z) (n 1 (n 2 z (n (-1) z z)) (n (-1) (n 2 z z) z))) (n 0 (n (-1) (n (-3) z (n 2 z z)) (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 2 (n 1 z z) z))))))) (n 0 (n (-16) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) z)) (n 0 z (n 1 (n 16 z z) (n 0 (n 16 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 16 (n 0 z (n 1 z z)) z)) (n 0 (n 1 (n 0 (n 16 z z) z) (n 1 z z)) (n 0 (n 0 z (n 16 z z)) (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z (n 16 z z)) z) (n 0 z (n 16 z z)))) (n 0 (n 0 (n 1 (n 16 z z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 1 (n 0 (n 16 z z) z) (n 1 z z)))))) (n (-2) (n 0 (n (-2) (n 0 (n 0 (n 1 z (n 16 z z)) z) (n 0 z (n 16 z z))) (n 0 z (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 16 z z))) (n 1 (n 0 (n 16 z z) z) (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 16 (n 0 z (n 1 z z)) z)))) (n (-2) (n 0 (n 0 (n 0 (n 0 (n 16 z z) z) z) (n 0 (n 1 z (n 16 z z)) (n 0 (n 1 z z) z))) (n 0 (n 16 (n 0 z (n 1 z z)) z) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 1 (n 16 z z) z) (n 0 (n 0 (n 1 z z) z) z))))))), .le⟩
end RowTable
namespace j2_P3
open RowTable
def rows : Array Row := #[
  r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,
  r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,
  r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95,
  r96,r97,r98,r99,r100,r101,r102,r103,r104,r105,r106,r107,r108,r109,r110,r111,r112,r113,r114,r115,r116,r117,r118,r119,r120,r121,r122,r123,r124,r125,r126,r127,
  r128,r129,r130,r131,r132,r133,r134,r135,r136,r137,r138,r139,r140,r141,r142,r143,r144,r145,r146,r147,r148,r149,r150,r151,r152,r153,r154,r155,r156,r157,r158,r159,
  r160,r161,r162,r163,r164,r165,r166,r167,r168,r169,r170,r171,r172,r173,r174,r175,r176,r177,r178,r179,r180,r181,r182,r183,r184,r185,r186,r187,r188,r189,r190,r191,
  r192,r193,r194,r195,r196,r197,r198,r199,r200,r201,r202,r203,r204,r205,r206,r207,r208,r209,r210,r211,r212,r213,r214,r215,r216,r217,r218,r219,r220,r221,r222,r223,
  r224,r225,r226,r227,r228,r229,r230,r231,r232,r233,r234,r235,r236,r237,r238,r239,r240,r241,r242,r243,r244,r245,r246,r247,r248,r249,r250,r251,r252,r253,r254,r255,
  r256,r257,r258,r259,r260,r261,r262,r263,r264,r265,r266,r267,r268,r269,r270,r271,r272,r273,r274,r275,r276,r277,r278,r279,r280,r281,r282,r283,r284,r285,r286,r287,
  r288,r289,r290,r291,r292,r293,r294,r295,r296,r297,r298,r299,r300,r301,r302,r303,r304,r305,r306,r307,r308,r309,r310,r311,r312,r313,r314,r315,r316,r317,r318,r319,
  r320,r321,r322,r323,r324,r325,r326,r327,r328,r329,r330,r331,r332,r333,r334,r335,r336,r337,r338,r339,r340,r341,r342,r343,r344,r345,r346,r347,r348,r349,r350,r351,
  r352,r353,r354,r355,r356,r357,r358,r359,r360,r361,r362,r363,r364,r365,r366,r367,r368,r369,r370,r371,r372,r373,r374,r375,r376,r377,r378,r379,r380,r381,r382,r383,
  r384,r385,r386,r387,r388,r389,r390,r391,r392,r393,r394,r395,r396,r397,r398,r399,r400,r401,r402,r403,r404,r405,r406,r407,r408,r409,r410,r411,r412,r413,r414,r415,
  r416,r417,r418,r419,r420,r421,r422,r423,r424,r425,r426,r427,r428,r429,r430,r431,r432,r433,r434,r435,r436,r437,r438,r439,r440,r441,r442,r443,r444,r445,r446,r447,
  r448,r449,r450,r451,r452,r453,r454,r455,r456,r457,r458,r459,r460,r461,r462,r463,r464,r465,r466,r467,r468,r469,r470,r471,r472,r473,r474,r475,r476,r477,r478,r479,
  r480,r481,r482,r483,r4457,r485,r486,r487,r488,r4458,r490,r491,r492,r493,r4459,r495,r496,r497,r498,r499,r500,r4460,r502,r503,r504,r4461,r506,r507,r508,r509,r510,r511,
  r4462,r513,r514,r515,r516,r517,r518,r4463,r520,r521,r522,r523,r524,r525,r4464,r527,r528,r529,r530,r531,r4465,r533,r534,r535,r536,r537,r4466,r539,r540,r541,r542,r543,
  r4467,r545,r546,r547,r548,r549,r550,r4468,r552,r553,r554,r555,r556,r557,r4469,r559,r560,r561,r562,r563,r564,r4470,r566,r567,r568,r569,r570,r4471,r572,r573,r574,r575,
  r576,r4472,r578,r579,r580,r581,r582,r4473,r584,r585,r586,r587,r588,r589,r4474,r591,r592,r593,r594,r595,r596,r4475,r598,r599,r600,r601,r602,r603,r4476,r605,r606,r607,
  r608,r609,r610,r4477,r612,r613,r614,r615,r616,r617,r4478,r619,r620,r621,r622,r623,r624,r625,r626,r627,r4479,r629,r630,r631,r4480,r633,r634,r635,r636,r637,r638,r4481,
  r640,r641,r642,r643,r644,r645,r4482,r647,r648,r649,r650,r651,r652,r4483,r654,r655,r656,r657,r658,r4484,r660,r661,r662,r663,r664,r4485,r666,r667,r668,r669,r670,r4486,
  r672,r673,r674,r675,r676,r677,r4487,r679,r680,r681,r682,r683,r684,r4488,r686,r687,r688,r689,r690,r691,r4489,r693,r694,r695,r696,r697,r4490,r699,r700,r701,r702,r703,
  r4491,r705,r706,r707,r708,r709,r4492,r711,r712,r713,r714,r715,r716,r4493,r718,r719,r720,r721,r722,r723,r4494,r725,r726,r727,r728,r729,r730,r4495,r732,r733,r734,r735,
  r736,r737,r4496,r739,r740,r741,r742,r743,r744,r4497,r746,r747,r748,r749,r750,r751,r752,r753,r754,r4498,r756,r757,r758,r4499,r760,r761,r762,r763,r764,r765,r4500,r767,
  r768,r769,r770,r771,r772,r4501,r774,r775,r776,r777,r778,r779,r4502,r781,r782,r783,r784,r785,r4503,r787,r788,r789,r790,r791,r4504,r793,r794,r795,r796,r797,r4505,r799,
  r800,r801,r802,r803,r804,r4506,r806,r807,r808,r809,r810,r811,r4507,r813,r814,r815,r816,r817,r818,r4508,r820,r821,r822,r823,r824,r4509,r826,r827,r828,r829,r830,r4510,
  r832,r833,r834,r835,r836,r4511,r838,r839,r840,r841,r842,r843,r4512,r845,r846,r847,r848,r849,r850,r4513,r852,r853,r854,r855,r856,r857,r4514,r859,r860,r861,r862,r863,
  r864,r4515,r866,r867,r868,r869,r870,r871,r4516,r873,r874,r875,r876,r877,r878,r879,r880,r881,r882,r883,r884,r885,r886,r887,r4324,r889,r890,r891,r892,r893,r894,r895,
  r896,r4517,r898,r899,r900,r901,r902,r903,r904,r905,r906,r907,r908,r909,r910,r911,r912,r913,r914,r915,r916,r917,r918,r919,r920,r921,r922,r923,r924,r925,r926,r927,
  r928,r929,r930,r931,r932,r933,r934,r935,r936,r937,r938,r939,r940,r941,r942,r943,r944,r945,r946,r947,r948,r949,r950,r951,r952,r953,r954,r955,r956,r957,r958,r959,
  r960,r961,r962,r963,r964,r965,r966,r967,r968,r969,r970,r971,r972,r973,r974,r975,r976,r977,r978,r979,r980,r981,r982,r983,r984,r985,r986,r987,r988,r989,r990,r991,
  r992,r993,r994,r995,r996,r997,r998,r999,r1000,r1001,r1002,r1003,r1004,r1005,r1006,r1007,r1008,r1009,r1010,r1011,r1012,r1013,r1014,r1015,r1016,r1017,r1018,r1019,r1020,r1021,r1022,r1023,
  r1024,r1025,r1026,r1027,r1028,r1029,r1030,r1031,r1032,r1033,r1034,r1035,r1036,r1037,r1038,r1039,r1040,r1041,r1042
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 1027) || [1027,1028,1029,1030].contains i
def active0_1 (i : ℕ) : Bool := (i < 1027) || [1027,1028,1031].contains i
def active1_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1034,1035].contains i
def active1_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1034,1035].contains i
def active2_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1034,1035,1036,1037,1038].contains i
def active2_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1034,1035,1036,1037,1038].contains i
def active3_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1039,1040].contains i
def active3_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1039,1040].contains i
def active4_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1036,1037,1038,1039,1040].contains i
def active4_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1036,1037,1038,1039,1040].contains i
def active5_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1032,1033,1041,1042].contains i
def active5_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1032,1033,1041,1042].contains i
def active6_0 (i : ℕ) : Bool := (i < 1027) || [1029,1030,1036,1037,1038,1041,1042].contains i
def active6_1 (i : ℕ) : Bool := (i < 1027) || [1027,1031,1036,1037,1038,1041,1042].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 1027
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 1002209870022900
def mw1 : ℤ := 12194213910721920
def mw2 : ℤ := 7021517807377920
def mw3 : ℤ := 600700192646400
def mw4 : ℤ := 604037415938880
def mw5 : ℤ := 5139323870419200
def mw6 : ℤ := 4546966736004000
def mw7 : ℤ := 1848821704033920
def mw8 : ℤ := 1668611646240000
def mw9 : ℤ := 8756873919467520
def mw10 : ℤ := 15885182872204800
def mw11 : ℤ := 2883360924702720
def mw12 : ℤ := 11159674690053120
def mw13 : ℤ := 4832299327511040
def mw14 : ℤ := 70081689142080
def mw15 : ℤ := 6407468721561600
def mw16 : ℤ := 227112978153600
def mw17 : ℤ := 997829764451520
def mw18 : ℤ := 4259131227027600
def mw19 : ℤ := 7575496873929600
def mw20 : ℤ := 547304619966720
def mw21 : ℤ := 614612230729728
def mw22 : ℤ := 4305018047299200
def mw23 : ℤ := 2231768076846000
def mw24 : ℤ := 1034539220668800
def mw25 : ℤ := 123477261821760
def mw26 : ℤ := 5206068336268800
def mw27 : ℤ := 467688007131840
def mw28 : ℤ := 4952439366040320
def mw29 : ℤ := 16686116462400
def mw30 : ℤ := 4521937561310400
def mw31 : ℤ := 7074913380057600
def mw32 : ℤ := 11413303660281600
def mw33 : ℤ := 467211260947200
def mw34 : ℤ := 11326535854677120
def mw35 : ℤ := 7275146777606400
def mw36 : ℤ := 9143991821395200
def mw37 : ℤ := 8476547162899200
def mw38 : ℤ := 1067911453593600
def mw39 : ℤ := 9811436479891200
def mw40 : ℤ := 10178531042064000
def mw41 : ℤ := 485327615963520
def mw42 : ℤ := 5339557267968000
def mw43 : ℤ := 717503007883200
def mw44 : ℤ := 7889195863422720
def mw45 : ℤ := 5005834938720000
def mw46 : ℤ := 6040374159388800
def mw47 : ℤ := 552072081813120
def mw48 : ℤ := 931085298601920
def mw49 : ℤ := 9958274304760320
def mw50 : ℤ := 12614704045574400
def mw51 : ℤ := 6540957653260800
def mw52 : ℤ := 854329162874880
def mw53 : ℤ := 240280077058560
def mw54 : ℤ := 10345392206688000
def mw55 : ℤ := 3337223292480
def mw56 : ℤ := 500583493872000
def mw57 : ℤ := 8443174929974400
def mw58 : ℤ := 10378764439612800
def mw59 : ℤ := 917736405432000
def mw60 : ℤ := 6207235324012800
def mw61 : ℤ := 11546792591980800
def mw62 : ℤ := 139209885914880
def mw63 : ℤ := 980309342166000
def mw64 : ℤ := 1577672311519920
def mw65 : ℤ := 555974519654400
def mw66 : ℤ := 4785578201416320
def mw67 : ℤ := 1891093199072000
def mw68 : ℤ := 817619706657600
def mw69 : ℤ := 11747025989529600
def mw70 : ℤ := 8276313765350400
def mw71 : ℤ := 5172696103344000
def mw72 : ℤ := 14817271418611200
def mw73 : ℤ := 3270478826630400
def mw74 : ℤ := 250291746936000
def mw75 : ℤ := 3971295718051200
def mw76 : ℤ := 9310852986019200
def mw77 : ℤ := 7608869106854400
def mw78 : ℤ := 12414470648025600
def mw79 : ℤ := 2235939605961600
def mw80 : ℤ := 5372929500892800
def mw81 : ℤ := 10291996634008320
def mw82 : ℤ := 10211903274988800
def mw83 : ℤ := 887701395799680
def mw84 : ℤ := 8643408327523200
def mw85 : ℤ := 166861164624000
def mw86 : ℤ := 9424318577963520
def mw87 : ℤ := 2135822907187200
def mw88 : ℤ := 4601196614506800
def mw89 : ℤ := 1902217276713600
def mw90 : ℤ := 565711492189305
def mw91 : ℤ := 533955726796800
def mw92 : ℤ := 2069078441337600
def mw93 : ℤ := 4084761309995520
def mw94 : ℤ := 13562475460638720
def mw95 : ℤ := 12581331812649600
def mw96 : ℤ := 3583059634404096
def mw97 : ℤ := 9344225218944000
def mw98 : ℤ := 6073746392313600
def mw99 : ℤ := 8109452600726400
def mw100 : ℤ := 991155317866560
def mw101 : ℤ := 423827358144960
def mw102 : ℤ := 4254959697912000
def mw103 : ℤ := 231178558988160
def mw104 : ℤ := 516435304511280
def mw105 : ℤ := 1601867180390400
def mw106 : ℤ := 517269610334400
def mw107 : ℤ := 6153839751333120
def mw108 : ℤ := 7408635709305600
def mw109 : ℤ := 51393238704192
def mw110 : ℤ := 4338390280224000
def mw111 : ℤ := 4246616639680800
def mw112 : ℤ := 534432472981440
def mw113 : ℤ := 1040260174884480
def mw114 : ℤ := 6908052215433600
def mw115 : ℤ := 64606557177855
def mw116 : ℤ := 7241774544681600
def mw117 : ℤ := 9090596248715520
def mw118 : ℤ := 8923735084091520
def mw119 : ℤ := 11124077641600
def mw120 : ℤ := 6741191050809600
def mw121 : ℤ := 3103617662006400
def mw122 : ℤ := 1054562560423680
def mw123 : ℤ := 3751038980747520
def mw124 : ℤ := 5286161695288320
def mw125 : ℤ := 784247473732800
def mw126 : ℤ := 73418912434560
def mw127 : ℤ := 6240607556937600
def mw128 : ℤ := 7188378972001920
def mw129 : ℤ := 14430153516683520
def mw130 : ℤ := 10679114535936000
def mw131 : ℤ := 567327959721600
def mw132 : ℤ := 1838253830274400
def mw133 : ℤ := 1635239413315200
def mw134 : ℤ := 9511086383568000
def mw135 : ℤ := 4138156882675200
def mw136 : ℤ := 2059066771460160
def mw137 : ℤ := 236386649884000
def mw138 : ℤ := 8056057028046720
def mw139 : ℤ := 578452037363200
def mw140 : ℤ := 10879347933484800
def mw141 : ℤ := 652093431350592
def mw142 : ℤ := 13649243266243200
def mw143 : ℤ := 3917900145371520
def mw144 : ℤ := 1518436598078400
def mw145 : ℤ := 266977863398400
def mw146 : ℤ := 850991939582400
def mw147 : ℤ := 1201400385292800
def mw148 : ℤ := 800933590195200
def mw149 : ℤ := 86767805604480
def mw150 : ℤ := 617386309108800
def mw151 : ℤ := 1775402791599360
def mw152 : ℤ := 530618503504320
def mw153 : ℤ := 66225053664000
def mw154 : ℤ := 286975232544000
def mw155 : ℤ := 283663979860800
def mw156 : ℤ := 886032784153440
def mw157 : ℤ := 2129148460602240
def mw158 : ℤ := 87602111427600
def mw159 : ℤ := 333722329248000
def mw160 : ℤ := 787584697025280
def mw161 : ℤ := 1855496150618880
def mw162 : ℤ := 546470314143600
def mw163 : ℤ := 2836639798608000
def mw164 : ℤ := 53395572679680
def mw165 : ℤ := 901050288969600
def mw166 : ℤ := -83430582312000
def mw167 : ℤ := 171032693739600
def mw168 : ℤ := 303687319615680
def mw169 : ℤ := -300350096323200
def mw170 : ℤ := 707491338005760
def mw171 : ℤ := 1064574230301120
def mw172 : ℤ := 840980269704960
def mw173 : ℤ := 463874037654720
def mw174 : ℤ := 550641843259200
def mw175 : ℤ := 353745669002880
def mw176 : ℤ := 1418319899304000
def mw177 : ℤ := 144930840130560
def mw178 : ℤ := 936329506632960
def mw179 : ℤ := 481990392671040
def mw180 : ℤ := 284498285683920
def mw181 : ℤ := 853181992368090
def mw182 : ℤ := -1997745293460840
def mw183 : ℤ := 65701583570700
def mw184 : ℤ := 38325923749575
def mw185 : ℤ := 918883575938790
def mw186 : ℤ := 5475131964225
def mw187 : ℤ := 2108012713083200
def mw188 : ℤ := 367650766054880
def mw189 : ℤ := 364313542762400
def mw190 : ℤ := -2269311838886400
def mw191 : ℤ := 200233397548800
def mw192 : ℤ := 834305823120000
def mw193 : ℤ := 954445861649280
def mw194 : ℤ := 2356079644490880
def mw195 : ℤ := 204404926664400
def mw196 : ℤ := 1007841434328960
def mw197 : ℤ := 450525144484800
def mw198 : ℤ := 558984901490400
def mw199 : ℤ := 3813969477120
def mw200 : ℤ := 1907938230929280
def mw201 : ℤ := 464350783839360
def mw202 : ℤ := 780910250440320
def mw203 : ℤ := 427164581437440
def mw204 : ℤ := -1855496150618880
def mw205 : ℤ := 136826154991680
def mw206 : ℤ := 180210057793920
def mw207 : ℤ := 196896174256320
def mw208 : ℤ := 367928867995920
def mw209 : ℤ := 745869405869280
def mw210 : ℤ := -1953944237747040
def mw211 : ℤ := 2596359721549440
def mw212 : ℤ := 120140038529280
def mw213 : ℤ := 134865106252800
def mw214 : ℤ := 75586387356480
def mw215 : ℤ := 834477844939200
def mw216 : ℤ := -2225274253171200
def mw217 : ℤ := 27523491072000
def mw218 : ℤ := 921073628724480
def mw219 : ℤ := -1988985082318080
def mw220 : ℤ := 2548303706137728
def mw221 : ℤ := 96112030823424
def mw222 : ℤ := 48056015411712
def mw223 : ℤ := 277292917211520
def mw224 : ℤ := 63710626492800
def mw225 : ℤ := 285332591507040
def mw226 : ℤ := 1842147257448960
def mw227 : ℤ := 497246270579520
def mw228 : ℤ := 17520422285520
def mw229 : ℤ := 46929702550500
def mw230 : ℤ := 796344908168040
def mw231 : ℤ := -1864256361761640
def mw232 : ℤ := 132446049420300
def mw233 : ℤ := 81205766783680
def mw234 : ℤ := -2180319217753600
def mw235 : ℤ := 55620388208000
def mw236 : ℤ := 3050222089326720
def mw237 : ℤ := 1455029355521280
def mw238 : ℤ := -2235939605961600
def mw239 : ℤ := -3710992301237760
def mw240 : ℤ := -5673279597216000
def mw241 : ℤ := 2335093651258368
def mw242 : ℤ := 1457110436418560
def mw243 : ℤ := 99345200071040
def mw244 : ℤ := 2164127572992
def mw245 : ℤ := 26697786339840
def mw246 : ℤ := 433839028022400
def mw247 : ℤ := 1656097058893200
def mw248 : ℤ := 1743699170320800
def mw249 : ℤ := 549807537436080
def mw250 : ℤ := -927748075309440
def mw251 : ℤ := 1908891723298560
def mw252 : ℤ := 927748075309440
def mw253 : ℤ := 60070019264640
def mw254 : ℤ := 43383902802240
def mw255 : ℤ := 10011669877440
def mw256 : ℤ := 367094562172800
def mw257 : ℤ := 126814485114240
def mw258 : ℤ := 56732795972160
def mw259 : ℤ := 66744465849600
def mw260 : ℤ := 52561266856560
def mw261 : ℤ := 20023339754880
def mw262 : ℤ := 40046679509760
def mw263 : ℤ := 116802815236800
def mw264 : ℤ := 19189033931760
def mw265 : ℤ := 33372232924800
def mw266 : ℤ := 50058349387200
def mw267 : ℤ := 133488931699200
def mw268 : ℤ := 23360563047360
def mw269 : ℤ := 75087524080800
def mw270 : ℤ := 20857645578000
def mw271 : ℤ := 71750300788320
def mw272 : ℤ := 138494766637920
def wb0 : Weights := [(3,mw0),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
def wb0q : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(32,mw13),(35,mw14),(37,mw15),(39,mw14),(40,mw16),(41,mw17),(42,mw18),(43,mw19),(44,mw20),(48,mw21),(49,mw22),(50,mw23),(54,mw14),(55,mw3),(57,mw24),(63,mw25)]
def wb1q : List (ℤ × Form) := [(mw13,RowTable.r32.form),(mw14,RowTable.r35.form),(mw15,RowTable.r37.form),(mw14,RowTable.r39.form),(mw16,RowTable.r40.form),(mw17,RowTable.r41.form),(mw18,RowTable.r42.form),(mw19,RowTable.r43.form),(mw20,RowTable.r44.form),(mw21,RowTable.r48.form),(mw22,RowTable.r49.form),(mw23,RowTable.r50.form),(mw14,RowTable.r54.form),(mw3,RowTable.r55.form),(mw24,RowTable.r57.form),(mw25,RowTable.r63.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(65,mw26),(67,mw27),(69,mw28),(70,mw29),(75,mw30),(76,mw31),(77,mw32),(79,mw18),(80,mw33),(81,mw34),(82,mw35),(83,mw36),(84,mw37),(86,mw38),(88,mw39),(90,mw40),(91,mw29),(93,mw41),(94,mw42)]
def wb2q : List (ℤ × Form) := [(mw26,RowTable.r65.form),(mw27,RowTable.r67.form),(mw28,RowTable.r69.form),(mw29,RowTable.r70.form),(mw30,RowTable.r75.form),(mw31,RowTable.r76.form),(mw32,RowTable.r77.form),(mw18,RowTable.r79.form),(mw33,RowTable.r80.form),(mw34,RowTable.r81.form),(mw35,RowTable.r82.form),(mw36,RowTable.r83.form),(mw37,RowTable.r84.form),(mw38,RowTable.r86.form),(mw39,RowTable.r88.form),(mw40,RowTable.r90.form),(mw29,RowTable.r91.form),(mw41,RowTable.r93.form),(mw42,RowTable.r94.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(96,mw43),(97,mw44),(99,mw45),(102,mw46),(103,mw47),(104,mw48),(105,mw49),(108,mw50),(110,mw51),(111,mw52),(118,mw53),(119,mw33),(120,mw54),(122,mw14),(125,mw55),(126,mw3)]
def wb3q : List (ℤ × Form) := [(mw43,RowTable.r96.form),(mw44,RowTable.r97.form),(mw45,RowTable.r99.form),(mw46,RowTable.r102.form),(mw47,RowTable.r103.form),(mw48,RowTable.r104.form),(mw49,RowTable.r105.form),(mw50,RowTable.r108.form),(mw51,RowTable.r110.form),(mw52,RowTable.r111.form),(mw53,RowTable.r118.form),(mw33,RowTable.r119.form),(mw54,RowTable.r120.form),(mw14,RowTable.r122.form),(mw55,RowTable.r125.form),(mw3,RowTable.r126.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(129,mw55),(134,mw56),(135,mw14),(140,mw57),(142,mw58),(143,mw54),(144,mw59),(146,mw60),(147,mw61),(148,mw55),(149,mw62),(150,mw63),(151,mw64),(152,mw65),(158,mw29),(159,mw55)]
def wb4q : List (ℤ × Form) := [(mw55,RowTable.r129.form),(mw56,RowTable.r134.form),(mw14,RowTable.r135.form),(mw57,RowTable.r140.form),(mw58,RowTable.r142.form),(mw54,RowTable.r143.form),(mw59,RowTable.r144.form),(mw60,RowTable.r146.form),(mw61,RowTable.r147.form),(mw55,RowTable.r148.form),(mw62,RowTable.r149.form),(mw63,RowTable.r150.form),(mw64,RowTable.r151.form),(mw65,RowTable.r152.form),(mw29,RowTable.r158.form),(mw55,RowTable.r159.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(160,mw66),(161,mw38),(166,mw67),(167,mw68),(170,mw69),(175,mw20),(178,mw56),(180,mw70),(181,mw3),(183,mw71),(185,mw4),(186,mw38),(187,mw72),(189,mw55),(190,mw14),(191,mw73)]
def wb5q : List (ℤ × Form) := [(mw66,RowTable.r160.form),(mw38,RowTable.r161.form),(mw67,RowTable.r166.form),(mw68,RowTable.r167.form),(mw69,RowTable.r170.form),(mw20,RowTable.r175.form),(mw56,RowTable.r178.form),(mw70,RowTable.r180.form),(mw3,RowTable.r181.form),(mw71,RowTable.r183.form),(mw4,RowTable.r185.form),(mw38,RowTable.r186.form),(mw72,RowTable.r187.form),(mw55,RowTable.r189.form),(mw14,RowTable.r190.form),(mw73,RowTable.r191.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(224,mw84),(226,mw45),(227,mw53),(228,mw85),(231,mw86),(232,mw48),(233,mw87),(234,mw22),(238,mw88),(241,mw89),(245,mw6),(246,mw90),(248,mw4),(251,mw91),(252,mw92),(253,mw14),(255,mw93)]
def wb6q : List (ℤ × Form) := [(mw84,RowTable.r224.form),(mw45,RowTable.r226.form),(mw53,RowTable.r227.form),(mw85,RowTable.r228.form),(mw86,RowTable.r231.form),(mw48,RowTable.r232.form),(mw87,RowTable.r233.form),(mw22,RowTable.r234.form),(mw88,RowTable.r238.form),(mw89,RowTable.r241.form),(mw6,RowTable.r245.form),(mw90,RowTable.r246.form),(mw4,RowTable.r248.form),(mw91,RowTable.r251.form),(mw92,RowTable.r252.form),(mw14,RowTable.r253.form),(mw93,RowTable.r255.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(256,mw48),(257,mw94),(259,mw14),(260,mw95),(261,mw55),(262,mw96),(265,mw97),(266,mw78),(267,mw40),(268,mw98),(271,mw99),(273,mw13),(274,mw99),(275,mw4),(276,mw13),(277,mw55),(278,mw14),(279,mw4),(280,mw100),(281,mw91),(282,mw101),(284,mw14),(285,mw30),(286,mw102),(287,mw103)]
def wb7q : List (ℤ × Form) := [(mw48,RowTable.r256.form),(mw94,RowTable.r257.form),(mw14,RowTable.r259.form),(mw95,RowTable.r260.form),(mw55,RowTable.r261.form),(mw96,RowTable.r262.form),(mw97,RowTable.r265.form),(mw78,RowTable.r266.form),(mw40,RowTable.r267.form),(mw98,RowTable.r268.form),(mw99,RowTable.r271.form),(mw13,RowTable.r273.form),(mw99,RowTable.r274.form),(mw4,RowTable.r275.form),(mw13,RowTable.r276.form),(mw55,RowTable.r277.form),(mw14,RowTable.r278.form),(mw4,RowTable.r279.form),(mw100,RowTable.r280.form),(mw91,RowTable.r281.form),(mw101,RowTable.r282.form),(mw14,RowTable.r284.form),(mw30,RowTable.r285.form),(mw102,RowTable.r286.form),(mw103,RowTable.r287.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(290,mw33),(292,mw6),(294,mw104),(296,mw105),(297,mw106),(300,mw13),(301,mw55),(303,mw107),(304,mw108),(306,mw109),(307,mw110),(309,mw6),(316,mw71)]
def wb8q : List (ℤ × Form) := [(mw33,RowTable.r290.form),(mw6,RowTable.r292.form),(mw104,RowTable.r294.form),(mw105,RowTable.r296.form),(mw106,RowTable.r297.form),(mw13,RowTable.r300.form),(mw55,RowTable.r301.form),(mw107,RowTable.r303.form),(mw108,RowTable.r304.form),(mw109,RowTable.r306.form),(mw110,RowTable.r307.form),(mw6,RowTable.r309.form),(mw71,RowTable.r316.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(353,mw29),(354,mw6),(356,mw121),(359,mw18),(362,mw38),(363,mw4),(365,mw17),(366,mw122),(369,mw6),(370,mw38),(373,mw121),(375,mw31),(376,mw14),(377,mw123),(379,mw13),(382,mw48),(383,mw124)]
def wb9q : List (ℤ × Form) := [(mw29,RowTable.r353.form),(mw6,RowTable.r354.form),(mw121,RowTable.r356.form),(mw18,RowTable.r359.form),(mw38,RowTable.r362.form),(mw4,RowTable.r363.form),(mw17,RowTable.r365.form),(mw122,RowTable.r366.form),(mw6,RowTable.r369.form),(mw38,RowTable.r370.form),(mw121,RowTable.r373.form),(mw31,RowTable.r375.form),(mw14,RowTable.r376.form),(mw123,RowTable.r377.form),(mw13,RowTable.r379.form),(mw48,RowTable.r382.form),(mw124,RowTable.r383.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(385,mw104),(387,mw125),(388,mw20),(389,mw4),(392,mw108),(393,mw91),(398,mw3),(400,mw126),(401,mw127),(403,mw71),(404,mw42),(407,mw128),(408,mw129),(410,mw52),(413,mw92),(415,mw73)]
def wb10q : List (ℤ × Form) := [(mw104,RowTable.r385.form),(mw125,RowTable.r387.form),(mw20,RowTable.r388.form),(mw4,RowTable.r389.form),(mw108,RowTable.r392.form),(mw91,RowTable.r393.form),(mw3,RowTable.r398.form),(mw126,RowTable.r400.form),(mw127,RowTable.r401.form),(mw71,RowTable.r403.form),(mw42,RowTable.r404.form),(mw128,RowTable.r407.form),(mw129,RowTable.r408.form),(mw52,RowTable.r410.form),(mw92,RowTable.r413.form),(mw73,RowTable.r415.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(416,mw130),(419,mw74),(420,mw131),(425,mw17),(426,mw132),(427,mw133),(431,mw76),(432,mw30),(435,mw18),(438,mw134),(439,mw135),(440,mw136),(445,mw8),(446,mw36)]
def wb11q : List (ℤ × Form) := [(mw130,RowTable.r416.form),(mw74,RowTable.r419.form),(mw131,RowTable.r420.form),(mw17,RowTable.r425.form),(mw132,RowTable.r426.form),(mw133,RowTable.r427.form),(mw76,RowTable.r431.form),(mw30,RowTable.r432.form),(mw18,RowTable.r435.form),(mw134,RowTable.r438.form),(mw135,RowTable.r439.form),(mw136,RowTable.r440.form),(mw8,RowTable.r445.form),(mw36,RowTable.r446.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(448,mw137),(451,mw138),(452,mw139),(453,mw25),(454,mw140),(459,mw4),(460,mw33),(461,mw141),(462,mw38),(464,mw142),(465,mw4),(466,mw4),(467,mw4),(470,mw91),(472,mw14),(473,mw143),(475,mw104),(477,mw135),(479,mw144)]
def wb12q : List (ℤ × Form) := [(mw137,RowTable.r448.form),(mw138,RowTable.r451.form),(mw139,RowTable.r452.form),(mw25,RowTable.r453.form),(mw140,RowTable.r454.form),(mw4,RowTable.r459.form),(mw33,RowTable.r460.form),(mw141,RowTable.r461.form),(mw38,RowTable.r462.form),(mw142,RowTable.r464.form),(mw4,RowTable.r465.form),(mw4,RowTable.r466.form),(mw4,RowTable.r467.form),(mw91,RowTable.r470.form),(mw14,RowTable.r472.form),(mw143,RowTable.r473.form),(mw104,RowTable.r475.form),(mw135,RowTable.r477.form),(mw144,RowTable.r479.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(482,mw4),(484,mw145),(486,mw146),(487,mw14),(488,mw147),(491,mw148),(492,mw149),(493,mw150),(495,mw151),(498,mw152),(499,mw153),(500,mw154),(501,mw155),(502,mw151),(504,mw152),(508,mw156),(509,mw157),(511,mw158)]
def wb13q : List (ℤ × Form) := [(mw4,RowTable.r482.form),(mw145,RowTable.r4457.form),(mw146,RowTable.r486.form),(mw14,RowTable.r487.form),(mw147,RowTable.r488.form),(mw148,RowTable.r491.form),(mw149,RowTable.r492.form),(mw150,RowTable.r493.form),(mw151,RowTable.r495.form),(mw152,RowTable.r498.form),(mw153,RowTable.r499.form),(mw154,RowTable.r500.form),(mw155,RowTable.r4460.form),(mw151,RowTable.r502.form),(mw152,RowTable.r504.form),(mw156,RowTable.r508.form),(mw157,RowTable.r509.form),(mw158,RowTable.r511.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(513,mw159),(515,mw160),(516,mw161),(519,mw162),(520,mw163),(521,mw55),(528,mw164),(529,mw165),(530,mw92),(531,mw166),(533,mw159),(535,mw160),(536,mw161),(538,mw167),(539,mw163),(540,mw168),(543,mw169)]
def wb14q : List (ℤ × Form) := [(mw159,RowTable.r513.form),(mw160,RowTable.r515.form),(mw161,RowTable.r516.form),(mw162,RowTable.r4463.form),(mw163,RowTable.r520.form),(mw55,RowTable.r521.form),(mw164,RowTable.r528.form),(mw165,RowTable.r529.form),(mw92,RowTable.r530.form),(mw166,RowTable.r531.form),(mw159,RowTable.r533.form),(mw160,RowTable.r535.form),(mw161,RowTable.r536.form),(mw167,RowTable.r4466.form),(mw163,RowTable.r539.form),(mw168,RowTable.r540.form),(mw169,RowTable.r543.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(544,mw155),(545,mw170),(549,mw171),(552,mw172),(554,mw91),(556,mw173),(558,mw162),(559,mw163),(560,mw55),(565,mw174),(567,mw175),(570,mw176),(571,mw177),(574,mw178)]
def wb15q : List (ℤ × Form) := [(mw155,RowTable.r4467.form),(mw170,RowTable.r545.form),(mw171,RowTable.r549.form),(mw172,RowTable.r552.form),(mw91,RowTable.r554.form),(mw173,RowTable.r556.form),(mw162,RowTable.r4469.form),(mw163,RowTable.r559.form),(mw55,RowTable.r560.form),(mw174,RowTable.r4470.form),(mw175,RowTable.r567.form),(mw176,RowTable.r570.form),(mw177,RowTable.r4471.form),(mw178,RowTable.r574.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(576,mw179),(577,mw162),(578,mw163),(579,mw55),(583,mw180),(586,mw181),(587,mw182),(588,mw183),(589,mw184),(590,mw180),(593,mw185),(594,mw182),(596,mw186),(598,mw187),(599,mw188),(602,mw189),(604,mw145),(606,mw14),(607,mw146)]
def wb16q : List (ℤ × Form) := [(mw179,RowTable.r576.form),(mw162,RowTable.r4472.form),(mw163,RowTable.r578.form),(mw55,RowTable.r579.form),(mw180,RowTable.r4473.form),(mw181,RowTable.r586.form),(mw182,RowTable.r587.form),(mw183,RowTable.r588.form),(mw184,RowTable.r589.form),(mw180,RowTable.r4474.form),(mw185,RowTable.r593.form),(mw182,RowTable.r594.form),(mw186,RowTable.r596.form),(mw187,RowTable.r598.form),(mw188,RowTable.r599.form),(mw189,RowTable.r602.form),(mw145,RowTable.r4476.form),(mw14,RowTable.r606.form),(mw146,RowTable.r607.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(608,mw190),(611,mw145),(613,mw14),(614,mw146),(615,mw190),(618,mw162),(619,mw163),(620,mw55),(626,mw191),(627,mw192),(629,mw151),(631,mw152),(635,mw156),(636,mw157),(638,mw158)]
def wb17q : List (ℤ × Form) := [(mw190,RowTable.r608.form),(mw145,RowTable.r4477.form),(mw14,RowTable.r613.form),(mw146,RowTable.r614.form),(mw190,RowTable.r615.form),(mw162,RowTable.r4478.form),(mw163,RowTable.r619.form),(mw55,RowTable.r620.form),(mw191,RowTable.r626.form),(mw192,RowTable.r627.form),(mw151,RowTable.r629.form),(mw152,RowTable.r631.form),(mw156,RowTable.r635.form),(mw157,RowTable.r636.form),(mw158,RowTable.r638.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(672,mw170),(676,mw171),(679,mw196),(681,mw197),(683,mw173),(686,mw194),(688,mw53),(692,mw198),(694,mw175),(697,mw176),(698,mw199),(699,mw200),(703,mw201)]
def wb18q : List (ℤ × Form) := [(mw170,RowTable.r672.form),(mw171,RowTable.r676.form),(mw196,RowTable.r679.form),(mw197,RowTable.r681.form),(mw173,RowTable.r683.form),(mw194,RowTable.r686.form),(mw53,RowTable.r688.form),(mw198,RowTable.r4489.form),(mw175,RowTable.r694.form),(mw176,RowTable.r697.form),(mw199,RowTable.r4490.form),(mw200,RowTable.r699.form),(mw201,RowTable.r703.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(705,mw194),(707,mw53),(711,mw202),(713,mw203),(714,mw204),(715,mw205),(716,mw206),(717,mw207),(718,mw208),(720,mw209),(721,mw210),(723,mw14),(725,mw211),(729,mw212),(731,mw213),(733,mw214),(734,mw215),(735,mw216)]
def wb19q : List (ℤ × Form) := [(mw194,RowTable.r705.form),(mw53,RowTable.r707.form),(mw202,RowTable.r711.form),(mw203,RowTable.r713.form),(mw204,RowTable.r714.form),(mw205,RowTable.r715.form),(mw206,RowTable.r716.form),(mw207,RowTable.r4493.form),(mw208,RowTable.r718.form),(mw209,RowTable.r720.form),(mw210,RowTable.r721.form),(mw14,RowTable.r723.form),(mw211,RowTable.r725.form),(mw212,RowTable.r729.form),(mw213,RowTable.r4495.form),(mw214,RowTable.r733.form),(mw215,RowTable.r734.form),(mw216,RowTable.r735.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(737,mw217),(738,mw145),(741,mw218),(742,mw219),(746,mw220),(748,mw221),(751,mw222),(753,mw223),(754,mw224),(755,mw29),(756,mw151),(758,mw152),(762,mw156),(763,mw157),(765,mw158),(767,mw159)]
def wb20q : List (ℤ × Form) := [(mw217,RowTable.r737.form),(mw145,RowTable.r4496.form),(mw218,RowTable.r741.form),(mw219,RowTable.r742.form),(mw220,RowTable.r746.form),(mw221,RowTable.r748.form),(mw222,RowTable.r751.form),(mw223,RowTable.r753.form),(mw224,RowTable.r754.form),(mw29,RowTable.r4498.form),(mw151,RowTable.r756.form),(mw152,RowTable.r758.form),(mw156,RowTable.r762.form),(mw157,RowTable.r763.form),(mw158,RowTable.r765.form),(mw159,RowTable.r767.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(769,mw160),(770,mw161),(773,mw225),(774,mw163),(782,mw164),(783,mw165),(784,mw92),(785,mw166),(787,mw159),(789,mw160),(790,mw161),(792,mw225),(793,mw163),(798,mw155),(799,mw170)]
def wb21q : List (ℤ × Form) := [(mw160,RowTable.r769.form),(mw161,RowTable.r770.form),(mw225,RowTable.r4501.form),(mw163,RowTable.r774.form),(mw164,RowTable.r782.form),(mw165,RowTable.r783.form),(mw92,RowTable.r784.form),(mw166,RowTable.r785.form),(mw159,RowTable.r787.form),(mw160,RowTable.r789.form),(mw161,RowTable.r790.form),(mw225,RowTable.r4504.form),(mw163,RowTable.r793.form),(mw155,RowTable.r4505.form),(mw170,RowTable.r799.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(803,mw171),(805,mw145),(806,mw226),(810,mw227),(812,mw225),(813,mw163),(819,mw155),(821,mw175),(824,mw176),(825,mw145),(826,mw226),(830,mw227),(831,mw225)]
def wb22q : List (ℤ × Form) := [(mw171,RowTable.r803.form),(mw145,RowTable.r4506.form),(mw226,RowTable.r806.form),(mw227,RowTable.r810.form),(mw225,RowTable.r4507.form),(mw163,RowTable.r813.form),(mw155,RowTable.r4508.form),(mw175,RowTable.r821.form),(mw176,RowTable.r824.form),(mw145,RowTable.r4509.form),(mw226,RowTable.r826.form),(mw227,RowTable.r830.form),(mw225,RowTable.r4510.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(832,mw163),(837,mw228),(838,mw229),(840,mw230),(841,mw231),(842,mw232),(844,mw145),(847,mw218),(848,mw219),(851,mw225),(852,mw163),(860,mw233),(861,mw68),(862,mw234)]
def wb23q : List (ℤ × Form) := [(mw163,RowTable.r832.form),(mw228,RowTable.r4511.form),(mw229,RowTable.r838.form),(mw230,RowTable.r840.form),(mw231,RowTable.r841.form),(mw232,RowTable.r842.form),(mw145,RowTable.r4512.form),(mw218,RowTable.r847.form),(mw219,RowTable.r848.form),(mw225,RowTable.r4513.form),(mw163,RowTable.r852.form),(mw233,RowTable.r860.form),(mw68,RowTable.r861.form),(mw234,RowTable.r862.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(864,mw235),(865,mw145),(868,mw218),(869,mw219),(872,mw225),(873,mw163),(880,mw155),(882,mw236),(883,mw237),(885,mw91),(886,1421657122596480),(887,mw4),(888,mw193),(889,mw4),(890,mw238),(894,mw239),(895,mw14)]
def wb24q : List (ℤ × Form) := [(mw235,RowTable.r864.form),(mw145,RowTable.r4515.form),(mw218,RowTable.r868.form),(mw219,RowTable.r869.form),(mw225,RowTable.r4516.form),(mw163,RowTable.r873.form),(mw155,RowTable.r880.form),(mw236,RowTable.r882.form),(mw237,RowTable.r883.form),(mw91,RowTable.r885.form),(1421657122596480,RowTable.r886.form),(mw4,RowTable.r887.form),(mw193,RowTable.r4324.form),(mw4,RowTable.r889.form),(mw238,RowTable.r890.form),(mw239,RowTable.r894.form),(mw14,RowTable.r895.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(896,mw240),(897,mw91),(902,mw241),(906,mw242),(908,mw243),(912,mw244)]
def wb25q : List (ℤ × Form) := [(mw240,RowTable.r896.form),(mw91,RowTable.r4517.form),(mw241,RowTable.r902.form),(mw242,RowTable.r906.form),(mw243,RowTable.r908.form),(mw244,RowTable.r912.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(1028,mw176)]
def wb26q : List (ℤ × Form) := [(mw176,RowTable.r1028.form)]
theorem wb26_scan_active0_0 : scanOk active0_0 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active0_0 : valid rows active0_0 wb26 = true := (scan_valid_pairs rows active0_0 wb26 wb26q wb26_scan_active0_0).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows active0_0 wb26 wb26q wb26_scan_active0_0).2
theorem wb26_scan_active0_1 : scanOk active0_1 rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_active0_1 : valid rows active0_1 wb26 = true := (scan_valid_pairs rows active0_1 wb26 wb26q wb26_scan_active0_1).1
def wb27 : Weights := [(65,mw26),(67,mw27),(69,mw28),(70,mw29),(75,mw30),(76,mw31),(77,mw32),(79,mw246),(80,mw33),(81,mw34),(82,mw35),(83,mw36),(84,mw37),(86,mw38),(88,mw39),(90,mw40),(91,mw29),(93,mw41),(94,mw42)]
def wb27q : List (ℤ × Form) := [(mw26,RowTable.r65.form),(mw27,RowTable.r67.form),(mw28,RowTable.r69.form),(mw29,RowTable.r70.form),(mw30,RowTable.r75.form),(mw31,RowTable.r76.form),(mw32,RowTable.r77.form),(mw246,RowTable.r79.form),(mw33,RowTable.r80.form),(mw34,RowTable.r81.form),(mw35,RowTable.r82.form),(mw36,RowTable.r83.form),(mw37,RowTable.r84.form),(mw38,RowTable.r86.form),(mw39,RowTable.r88.form),(mw40,RowTable.r90.form),(mw29,RowTable.r91.form),(mw41,RowTable.r93.form),(mw42,RowTable.r94.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(96,mw43),(97,mw44),(99,mw45),(102,mw46),(103,mw47),(104,mw48),(105,mw49),(108,mw50),(110,mw51),(111,mw52),(119,mw33),(120,mw54),(122,mw14),(125,mw55),(126,mw3)]
def wb28q : List (ℤ × Form) := [(mw43,RowTable.r96.form),(mw44,RowTable.r97.form),(mw45,RowTable.r99.form),(mw46,RowTable.r102.form),(mw47,RowTable.r103.form),(mw48,RowTable.r104.form),(mw49,RowTable.r105.form),(mw50,RowTable.r108.form),(mw51,RowTable.r110.form),(mw52,RowTable.r111.form),(mw33,RowTable.r119.form),(mw54,RowTable.r120.form),(mw14,RowTable.r122.form),(mw55,RowTable.r125.form),(mw3,RowTable.r126.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(224,mw84),(226,mw45),(231,mw86),(232,mw48),(233,mw87),(234,mw22),(238,mw88),(241,mw89),(245,mw6),(246,mw90),(248,mw4),(251,mw91),(252,mw92),(253,mw14),(255,mw93)]
def wb29q : List (ℤ × Form) := [(mw84,RowTable.r224.form),(mw45,RowTable.r226.form),(mw86,RowTable.r231.form),(mw48,RowTable.r232.form),(mw87,RowTable.r233.form),(mw22,RowTable.r234.form),(mw88,RowTable.r238.form),(mw89,RowTable.r241.form),(mw6,RowTable.r245.form),(mw90,RowTable.r246.form),(mw4,RowTable.r248.form),(mw91,RowTable.r251.form),(mw92,RowTable.r252.form),(mw14,RowTable.r253.form),(mw93,RowTable.r255.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(290,mw33),(292,mw6),(294,mw104),(296,mw105),(297,mw106),(300,mw13),(301,mw55),(303,mw107),(304,mw108),(306,mw109),(307,mw110),(308,mw53),(309,mw6),(316,mw71)]
def wb30q : List (ℤ × Form) := [(mw33,RowTable.r290.form),(mw6,RowTable.r292.form),(mw104,RowTable.r294.form),(mw105,RowTable.r296.form),(mw106,RowTable.r297.form),(mw13,RowTable.r300.form),(mw55,RowTable.r301.form),(mw107,RowTable.r303.form),(mw108,RowTable.r304.form),(mw109,RowTable.r306.form),(mw110,RowTable.r307.form),(mw53,RowTable.r308.form),(mw6,RowTable.r309.form),(mw71,RowTable.r316.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(321,mw111),(322,mw13),(323,mw45),(324,mw4),(325,mw33),(326,mw112),(328,mw113),(330,mw114),(332,mw115),(333,mw116),(334,mw117),(335,mw60),(337,mw43),(343,mw118),(344,mw53),(345,mw4),(349,mw119),(350,mw120)]
def wb31q : List (ℤ × Form) := [(mw111,RowTable.r321.form),(mw13,RowTable.r322.form),(mw45,RowTable.r323.form),(mw4,RowTable.r324.form),(mw33,RowTable.r325.form),(mw112,RowTable.r326.form),(mw113,RowTable.r328.form),(mw114,RowTable.r330.form),(mw115,RowTable.r332.form),(mw116,RowTable.r333.form),(mw117,RowTable.r334.form),(mw60,RowTable.r335.form),(mw43,RowTable.r337.form),(mw118,RowTable.r343.form),(mw53,RowTable.r344.form),(mw4,RowTable.r345.form),(mw119,RowTable.r349.form),(mw120,RowTable.r350.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(353,mw247),(354,mw6),(356,mw121),(359,mw18),(362,mw38),(363,mw4),(365,mw17),(366,mw83),(369,mw6),(370,mw38),(373,mw121),(375,mw31),(376,mw14),(377,mw123),(379,mw13),(382,mw48),(383,mw124)]
def wb32q : List (ℤ × Form) := [(mw247,RowTable.r353.form),(mw6,RowTable.r354.form),(mw121,RowTable.r356.form),(mw18,RowTable.r359.form),(mw38,RowTable.r362.form),(mw4,RowTable.r363.form),(mw17,RowTable.r365.form),(mw83,RowTable.r366.form),(mw6,RowTable.r369.form),(mw38,RowTable.r370.form),(mw121,RowTable.r373.form),(mw31,RowTable.r375.form),(mw14,RowTable.r376.form),(mw123,RowTable.r377.form),(mw13,RowTable.r379.form),(mw48,RowTable.r382.form),(mw124,RowTable.r383.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(416,mw130),(419,mw74),(420,mw131),(425,mw17),(426,mw132),(427,mw133),(431,mw76),(432,mw30),(435,mw18),(438,mw134),(439,mw135),(440,mw136),(442,mw53),(445,mw8),(446,mw36)]
def wb33q : List (ℤ × Form) := [(mw130,RowTable.r416.form),(mw74,RowTable.r419.form),(mw131,RowTable.r420.form),(mw17,RowTable.r425.form),(mw132,RowTable.r426.form),(mw133,RowTable.r427.form),(mw76,RowTable.r431.form),(mw30,RowTable.r432.form),(mw18,RowTable.r435.form),(mw134,RowTable.r438.form),(mw135,RowTable.r439.form),(mw136,RowTable.r440.form),(mw53,RowTable.r442.form),(mw8,RowTable.r445.form),(mw36,RowTable.r446.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(448,mw137),(451,mw138),(452,mw139),(453,mw55),(454,mw140),(459,mw4),(460,mw33),(461,mw141),(462,mw38),(464,mw142),(465,mw4),(466,mw4),(467,mw4),(470,mw91),(472,mw14),(473,mw143),(475,mw104),(477,mw135),(479,mw144)]
def wb34q : List (ℤ × Form) := [(mw137,RowTable.r448.form),(mw138,RowTable.r451.form),(mw139,RowTable.r452.form),(mw55,RowTable.r453.form),(mw140,RowTable.r454.form),(mw4,RowTable.r459.form),(mw33,RowTable.r460.form),(mw141,RowTable.r461.form),(mw38,RowTable.r462.form),(mw142,RowTable.r464.form),(mw4,RowTable.r465.form),(mw4,RowTable.r466.form),(mw4,RowTable.r467.form),(mw91,RowTable.r470.form),(mw14,RowTable.r472.form),(mw143,RowTable.r473.form),(mw104,RowTable.r475.form),(mw135,RowTable.r477.form),(mw144,RowTable.r479.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(608,mw190),(611,mw145),(613,mw14),(614,mw146),(615,mw190),(619,mw248),(620,mw249),(624,mw162),(626,mw191),(627,mw192),(629,mw151),(631,mw152),(635,mw156),(636,mw157),(638,mw158)]
def wb35q : List (ℤ × Form) := [(mw190,RowTable.r608.form),(mw145,RowTable.r4477.form),(mw14,RowTable.r613.form),(mw146,RowTable.r614.form),(mw190,RowTable.r615.form),(mw248,RowTable.r619.form),(mw249,RowTable.r620.form),(mw162,RowTable.r624.form),(mw191,RowTable.r626.form),(mw192,RowTable.r627.form),(mw151,RowTable.r629.form),(mw152,RowTable.r631.form),(mw156,RowTable.r635.form),(mw157,RowTable.r636.form),(mw158,RowTable.r638.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(672,mw170),(676,mw171),(679,mw196),(681,mw197),(683,mw173),(686,mw163),(692,mw198),(694,mw175),(697,mw176),(698,mw199),(699,mw200),(703,mw201)]
def wb36q : List (ℤ × Form) := [(mw170,RowTable.r672.form),(mw171,RowTable.r676.form),(mw196,RowTable.r679.form),(mw197,RowTable.r681.form),(mw173,RowTable.r683.form),(mw163,RowTable.r686.form),(mw198,RowTable.r4489.form),(mw175,RowTable.r694.form),(mw176,RowTable.r697.form),(mw199,RowTable.r4490.form),(mw200,RowTable.r699.form),(mw201,RowTable.r703.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(705,mw163),(711,mw202),(713,mw203),(714,mw204),(715,mw205),(716,mw206),(717,mw207),(718,mw208),(720,mw209),(721,mw210),(723,mw14),(725,mw211),(729,mw212),(731,mw213),(733,mw214),(734,mw215),(735,mw216)]
def wb37q : List (ℤ × Form) := [(mw163,RowTable.r705.form),(mw202,RowTable.r711.form),(mw203,RowTable.r713.form),(mw204,RowTable.r714.form),(mw205,RowTable.r715.form),(mw206,RowTable.r716.form),(mw207,RowTable.r4493.form),(mw208,RowTable.r718.form),(mw209,RowTable.r720.form),(mw210,RowTable.r721.form),(mw14,RowTable.r723.form),(mw211,RowTable.r725.form),(mw212,RowTable.r729.form),(mw213,RowTable.r4495.form),(mw214,RowTable.r733.form),(mw215,RowTable.r734.form),(mw216,RowTable.r735.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(3,mw0),(4,mw245),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(14,mw245),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
def wb38q : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw245,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw245,RowTable.r14.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
theorem wb38_scan_common : scanOk common rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_common : valid rows common wb38 = true := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).2
def wb39 : Weights := [(160,mw66),(161,mw38),(166,mw67),(167,mw38),(170,mw69),(175,mw20),(178,mw56),(180,mw70),(181,mw3),(183,mw71),(185,mw4),(186,mw38),(187,mw72),(189,mw55),(190,mw14),(191,mw73)]
def wb39q : List (ℤ × Form) := [(mw66,RowTable.r160.form),(mw38,RowTable.r161.form),(mw67,RowTable.r166.form),(mw38,RowTable.r167.form),(mw69,RowTable.r170.form),(mw20,RowTable.r175.form),(mw56,RowTable.r178.form),(mw70,RowTable.r180.form),(mw3,RowTable.r181.form),(mw71,RowTable.r183.form),(mw4,RowTable.r185.form),(mw38,RowTable.r186.form),(mw72,RowTable.r187.form),(mw55,RowTable.r189.form),(mw14,RowTable.r190.form),(mw73,RowTable.r191.form)]
theorem wb39_scan_common : scanOk common rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_common : valid rows common wb39 = true := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).2
def wb40 : Weights := [(193,mw8),(195,mw75),(197,mw48),(199,mw76),(200,mw77),(201,mw78),(202,mw79),(203,mw80),(205,mw24),(207,mw14),(208,mw14),(210,mw81),(211,mw38),(212,mw14),(213,mw40),(216,mw70),(218,mw82),(219,mw83),(220,mw4),(221,1001166987744000),(223,mw55)]
def wb40q : List (ℤ × Form) := [(mw8,RowTable.r193.form),(mw75,RowTable.r195.form),(mw48,RowTable.r197.form),(mw76,RowTable.r199.form),(mw77,RowTable.r200.form),(mw78,RowTable.r201.form),(mw79,RowTable.r202.form),(mw80,RowTable.r203.form),(mw24,RowTable.r205.form),(mw14,RowTable.r207.form),(mw14,RowTable.r208.form),(mw81,RowTable.r210.form),(mw38,RowTable.r211.form),(mw14,RowTable.r212.form),(mw40,RowTable.r213.form),(mw70,RowTable.r216.form),(mw82,RowTable.r218.form),(mw83,RowTable.r219.form),(mw4,RowTable.r220.form),(1001166987744000,RowTable.r221.form),(mw55,RowTable.r223.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(224,mw84),(226,mw45),(228,mw85),(231,mw86),(232,mw48),(233,mw87),(234,mw22),(238,mw88),(241,mw89),(245,mw6),(246,mw90),(248,mw4),(251,mw91),(252,mw92),(253,mw14),(255,mw93)]
def wb41q : List (ℤ × Form) := [(mw84,RowTable.r224.form),(mw45,RowTable.r226.form),(mw85,RowTable.r228.form),(mw86,RowTable.r231.form),(mw48,RowTable.r232.form),(mw87,RowTable.r233.form),(mw22,RowTable.r234.form),(mw88,RowTable.r238.form),(mw89,RowTable.r241.form),(mw6,RowTable.r245.form),(mw90,RowTable.r246.form),(mw4,RowTable.r248.form),(mw91,RowTable.r251.form),(mw92,RowTable.r252.form),(mw14,RowTable.r253.form),(mw93,RowTable.r255.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(321,mw111),(322,mw13),(323,mw45),(324,483897377409600),(325,mw33),(326,mw112),(328,mw113),(330,mw114),(332,mw115),(333,mw116),(334,mw117),(335,mw60),(337,mw43),(338,mw53),(343,mw118),(345,mw4),(349,mw119),(350,mw120)]
def wb42q : List (ℤ × Form) := [(mw111,RowTable.r321.form),(mw13,RowTable.r322.form),(mw45,RowTable.r323.form),(483897377409600,RowTable.r324.form),(mw33,RowTable.r325.form),(mw112,RowTable.r326.form),(mw113,RowTable.r328.form),(mw114,RowTable.r330.form),(mw115,RowTable.r332.form),(mw116,RowTable.r333.form),(mw117,RowTable.r334.form),(mw60,RowTable.r335.form),(mw43,RowTable.r337.form),(mw53,RowTable.r338.form),(mw118,RowTable.r343.form),(mw4,RowTable.r345.form),(mw119,RowTable.r349.form),(mw120,RowTable.r350.form)]
theorem wb42_scan_common : scanOk common rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_common : valid rows common wb42 = true := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).2
def wb43 : Weights := [(642,mw193),(643,mw161),(647,mw194),(649,mw53),(655,mw164),(656,mw165),(657,mw92),(658,mw166),(662,mw193),(663,mw161),(664,-70081689142080),(666,mw194),(668,mw53),(670,-120140038529280),(671,mw195)]
def wb43q : List (ℤ × Form) := [(mw193,RowTable.r642.form),(mw161,RowTable.r643.form),(mw194,RowTable.r647.form),(mw53,RowTable.r649.form),(mw164,RowTable.r655.form),(mw165,RowTable.r656.form),(mw92,RowTable.r657.form),(mw166,RowTable.r658.form),(mw193,RowTable.r662.form),(mw161,RowTable.r663.form),(-70081689142080,RowTable.r664.form),(mw194,RowTable.r666.form),(mw53,RowTable.r668.form),(-120140038529280,RowTable.r670.form),(mw195,RowTable.r4486.form)]
theorem wb43_scan_common : scanOk common rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_common : valid rows common wb43 = true := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).1
theorem wb43q_eq : pairs rows wb43 = wb43q := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).2
def wb44 : Weights := [(864,mw235),(865,mw145),(868,mw218),(869,mw219),(872,mw225),(873,mw163),(880,mw191),(881,mw192),(882,mw236),(883,mw237),(885,mw91),(886,mw33),(887,mw38),(889,mw38),(890,mw238),(894,mw239),(895,mw14)]
def wb44q : List (ℤ × Form) := [(mw235,RowTable.r864.form),(mw145,RowTable.r4515.form),(mw218,RowTable.r868.form),(mw219,RowTable.r869.form),(mw225,RowTable.r4516.form),(mw163,RowTable.r873.form),(mw191,RowTable.r880.form),(mw192,RowTable.r881.form),(mw236,RowTable.r882.form),(mw237,RowTable.r883.form),(mw91,RowTable.r885.form),(mw33,RowTable.r886.form),(mw38,RowTable.r887.form),(mw38,RowTable.r889.form),(mw238,RowTable.r890.form),(mw239,RowTable.r894.form),(mw14,RowTable.r895.form)]
theorem wb44_scan_common : scanOk common rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_common : valid rows common wb44 = true := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).1
theorem wb44q_eq : pairs rows wb44 = wb44q := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).2
def wb45 : Weights := [(1025,mw193),(1034,mw250)]
def wb45q : List (ℤ × Form) := [(mw193,RowTable.r1025.form),(mw250,RowTable.r1034.form)]
theorem wb45_scan_active1_0 : scanOk active1_0 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active1_0 : valid rows active1_0 wb45 = true := (scan_valid_pairs rows active1_0 wb45 wb45q wb45_scan_active1_0).1
theorem wb45q_eq : pairs rows wb45 = wb45q := (scan_valid_pairs rows active1_0 wb45 wb45q wb45_scan_active1_0).2
theorem wb45_scan_active1_1 : scanOk active1_1 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active1_1 : valid rows active1_1 wb45 = true := (scan_valid_pairs rows active1_1 wb45 wb45q wb45_scan_active1_1).1
theorem wb45_scan_active2_0 : scanOk active2_0 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active2_0 : valid rows active2_0 wb45 = true := (scan_valid_pairs rows active2_0 wb45 wb45q wb45_scan_active2_0).1
theorem wb45_scan_active2_1 : scanOk active2_1 rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_active2_1 : valid rows active2_1 wb45 = true := (scan_valid_pairs rows active2_1 wb45 wb45q wb45_scan_active2_1).1
def wb46 : Weights := [(3,mw0),(4,mw245),(6,mw1),(7,mw2),(9,mw3),(12,mw4),(16,mw5),(17,mw6),(18,mw7),(23,mw8),(24,mw9),(25,mw10),(29,mw11),(30,mw12)]
def wb46q : List (ℤ × Form) := [(mw0,RowTable.r3.form),(mw245,RowTable.r4.form),(mw1,RowTable.r6.form),(mw2,RowTable.r7.form),(mw3,RowTable.r9.form),(mw4,RowTable.r12.form),(mw5,RowTable.r16.form),(mw6,RowTable.r17.form),(mw7,RowTable.r18.form),(mw8,RowTable.r23.form),(mw9,RowTable.r24.form),(mw10,RowTable.r25.form),(mw11,RowTable.r29.form),(mw12,RowTable.r30.form)]
theorem wb46_scan_common : scanOk common rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_common : valid rows common wb46 = true := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).1
theorem wb46q_eq : pairs rows wb46 = wb46q := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).2
def wb47 : Weights := [(193,mw8),(195,mw75),(196,mw14),(197,mw48),(199,mw76),(200,mw77),(201,mw78),(202,mw79),(203,mw80),(205,mw24),(207,mw14),(208,mw14),(210,mw81),(211,mw38),(212,mw14),(213,mw40),(216,mw70),(218,mw82),(219,mw122),(220,mw4),(221,mw48),(223,mw55)]
def wb47q : List (ℤ × Form) := [(mw8,RowTable.r193.form),(mw75,RowTable.r195.form),(mw14,RowTable.r196.form),(mw48,RowTable.r197.form),(mw76,RowTable.r199.form),(mw77,RowTable.r200.form),(mw78,RowTable.r201.form),(mw79,RowTable.r202.form),(mw80,RowTable.r203.form),(mw24,RowTable.r205.form),(mw14,RowTable.r207.form),(mw14,RowTable.r208.form),(mw81,RowTable.r210.form),(mw38,RowTable.r211.form),(mw14,RowTable.r212.form),(mw40,RowTable.r213.form),(mw70,RowTable.r216.form),(mw82,RowTable.r218.form),(mw122,RowTable.r219.form),(mw4,RowTable.r220.form),(mw48,RowTable.r221.form),(mw55,RowTable.r223.form)]
theorem wb47_scan_common : scanOk common rows.toList 0 wb47 wb47q = true := by decide +kernel
theorem wb47_valid_common : valid rows common wb47 = true := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).1
theorem wb47q_eq : pairs rows wb47 = wb47q := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).2
def wb48 : Weights := [(640,mw159),(642,mw160),(643,mw161),(647,mw163),(655,mw164),(656,mw165),(657,mw92),(658,mw166),(660,mw159),(662,mw160),(663,mw161),(666,mw163),(671,mw195)]
def wb48q : List (ℤ × Form) := [(mw159,RowTable.r640.form),(mw160,RowTable.r642.form),(mw161,RowTable.r643.form),(mw163,RowTable.r647.form),(mw164,RowTable.r655.form),(mw165,RowTable.r656.form),(mw92,RowTable.r657.form),(mw166,RowTable.r658.form),(mw159,RowTable.r660.form),(mw160,RowTable.r662.form),(mw161,RowTable.r663.form),(mw163,RowTable.r666.form),(mw195,RowTable.r4486.form)]
theorem wb48_scan_common : scanOk common rows.toList 0 wb48 wb48q = true := by decide +kernel
theorem wb48_valid_common : valid rows common wb48 = true := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).1
theorem wb48q_eq : pairs rows wb48 = wb48q := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).2
def wb49 : Weights := [(224,mw84),(226,mw45),(227,mw53),(231,mw86),(232,mw48),(233,mw87),(234,mw22),(238,mw88),(241,mw89),(245,mw6),(246,mw90),(248,mw4),(251,mw91),(252,mw92),(253,mw14),(255,mw93)]
def wb49q : List (ℤ × Form) := [(mw84,RowTable.r224.form),(mw45,RowTable.r226.form),(mw53,RowTable.r227.form),(mw86,RowTable.r231.form),(mw48,RowTable.r232.form),(mw87,RowTable.r233.form),(mw22,RowTable.r234.form),(mw88,RowTable.r238.form),(mw89,RowTable.r241.form),(mw6,RowTable.r245.form),(mw90,RowTable.r246.form),(mw4,RowTable.r248.form),(mw91,RowTable.r251.form),(mw92,RowTable.r252.form),(mw14,RowTable.r253.form),(mw93,RowTable.r255.form)]
theorem wb49_scan_common : scanOk common rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_common : valid rows common wb49 = true := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).1
theorem wb49q_eq : pairs rows wb49 = wb49q := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).2
def wb50 : Weights := [(385,mw104),(387,mw125),(388,mw20),(389,mw4),(392,mw108),(393,mw91),(394,mw197),(398,mw3),(400,mw126),(401,mw127),(403,mw71),(404,mw42),(407,mw128),(408,mw129),(410,mw52),(413,mw92),(415,mw73)]
def wb50q : List (ℤ × Form) := [(mw104,RowTable.r385.form),(mw125,RowTable.r387.form),(mw20,RowTable.r388.form),(mw4,RowTable.r389.form),(mw108,RowTable.r392.form),(mw91,RowTable.r393.form),(mw197,RowTable.r394.form),(mw3,RowTable.r398.form),(mw126,RowTable.r400.form),(mw127,RowTable.r401.form),(mw71,RowTable.r403.form),(mw42,RowTable.r404.form),(mw128,RowTable.r407.form),(mw129,RowTable.r408.form),(mw52,RowTable.r410.form),(mw92,RowTable.r413.form),(mw73,RowTable.r415.form)]
theorem wb50_scan_common : scanOk common rows.toList 0 wb50 wb50q = true := by decide +kernel
theorem wb50_valid_common : valid rows common wb50 = true := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).1
theorem wb50q_eq : pairs rows wb50 = wb50q := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).2
def wb51 : Weights := [(448,mw137),(451,mw138),(452,mw139),(453,mw55),(454,mw140),(459,mw4),(460,mw33),(461,mw141),(462,mw38),(464,mw142),(465,mw4),(466,mw4),(467,mw4),(470,mw91),(472,mw14),(473,mw143),(475,mw104),(477,mw135),(479,mw38)]
def wb51q : List (ℤ × Form) := [(mw137,RowTable.r448.form),(mw138,RowTable.r451.form),(mw139,RowTable.r452.form),(mw55,RowTable.r453.form),(mw140,RowTable.r454.form),(mw4,RowTable.r459.form),(mw33,RowTable.r460.form),(mw141,RowTable.r461.form),(mw38,RowTable.r462.form),(mw142,RowTable.r464.form),(mw4,RowTable.r465.form),(mw4,RowTable.r466.form),(mw4,RowTable.r467.form),(mw91,RowTable.r470.form),(mw14,RowTable.r472.form),(mw143,RowTable.r473.form),(mw104,RowTable.r475.form),(mw135,RowTable.r477.form),(mw38,RowTable.r479.form)]
theorem wb51_scan_common : scanOk common rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_common : valid rows common wb51 = true := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).1
theorem wb51q_eq : pairs rows wb51 = wb51q := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).2
def wb52 : Weights := [(672,mw170),(676,mw171),(679,mw251),(683,mw173),(686,mw163),(692,mw198),(694,mw175),(697,mw176),(698,mw199),(699,mw200),(703,mw201)]
def wb52q : List (ℤ × Form) := [(mw170,RowTable.r672.form),(mw171,RowTable.r676.form),(mw251,RowTable.r679.form),(mw173,RowTable.r683.form),(mw163,RowTable.r686.form),(mw198,RowTable.r4489.form),(mw175,RowTable.r694.form),(mw176,RowTable.r697.form),(mw199,RowTable.r4490.form),(mw200,RowTable.r699.form),(mw201,RowTable.r703.form)]
theorem wb52_scan_common : scanOk common rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_common : valid rows common wb52 = true := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).1
theorem wb52q_eq : pairs rows wb52 = wb52q := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).2
def wb53 : Weights := [(193,mw8),(195,mw75),(196,mw14),(197,mw48),(199,mw76),(200,mw77),(201,mw78),(202,mw79),(203,mw80),(205,mw24),(207,mw14),(208,mw14),(210,mw81),(211,mw38),(212,mw14),(213,mw40),(216,mw70),(218,mw82),(219,mw83),(220,mw4),(221,mw48),(223,mw55)]
def wb53q : List (ℤ × Form) := [(mw8,RowTable.r193.form),(mw75,RowTable.r195.form),(mw14,RowTable.r196.form),(mw48,RowTable.r197.form),(mw76,RowTable.r199.form),(mw77,RowTable.r200.form),(mw78,RowTable.r201.form),(mw79,RowTable.r202.form),(mw80,RowTable.r203.form),(mw24,RowTable.r205.form),(mw14,RowTable.r207.form),(mw14,RowTable.r208.form),(mw81,RowTable.r210.form),(mw38,RowTable.r211.form),(mw14,RowTable.r212.form),(mw40,RowTable.r213.form),(mw70,RowTable.r216.form),(mw82,RowTable.r218.form),(mw83,RowTable.r219.form),(mw4,RowTable.r220.form),(mw48,RowTable.r221.form),(mw55,RowTable.r223.form)]
theorem wb53_scan_common : scanOk common rows.toList 0 wb53 wb53q = true := by decide +kernel
theorem wb53_valid_common : valid rows common wb53 = true := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).1
theorem wb53q_eq : pairs rows wb53 = wb53q := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).2
def wb54 : Weights := [(321,mw111),(322,mw13),(323,mw45),(324,mw4),(325,mw33),(326,mw112),(328,mw113),(330,mw114),(332,mw115),(333,mw116),(334,mw117),(335,mw60),(337,mw43),(338,mw53),(339,mw53),(343,mw118),(345,mw4),(349,mw119),(350,mw120)]
def wb54q : List (ℤ × Form) := [(mw111,RowTable.r321.form),(mw13,RowTable.r322.form),(mw45,RowTable.r323.form),(mw4,RowTable.r324.form),(mw33,RowTable.r325.form),(mw112,RowTable.r326.form),(mw113,RowTable.r328.form),(mw114,RowTable.r330.form),(mw115,RowTable.r332.form),(mw116,RowTable.r333.form),(mw117,RowTable.r334.form),(mw60,RowTable.r335.form),(mw43,RowTable.r337.form),(mw53,RowTable.r338.form),(mw53,RowTable.r339.form),(mw118,RowTable.r343.form),(mw4,RowTable.r345.form),(mw119,RowTable.r349.form),(mw120,RowTable.r350.form)]
theorem wb54_scan_common : scanOk common rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_common : valid rows common wb54 = true := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).1
theorem wb54q_eq : pairs rows wb54 = wb54q := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).2
def wb55 : Weights := [(1025,mw193),(1040,mw252)]
def wb55q : List (ℤ × Form) := [(mw193,RowTable.r1025.form),(mw252,RowTable.r1040.form)]
theorem wb55_scan_active3_0 : scanOk active3_0 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active3_0 : valid rows active3_0 wb55 = true := (scan_valid_pairs rows active3_0 wb55 wb55q wb55_scan_active3_0).1
theorem wb55q_eq : pairs rows wb55 = wb55q := (scan_valid_pairs rows active3_0 wb55 wb55q wb55_scan_active3_0).2
theorem wb55_scan_active3_1 : scanOk active3_1 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active3_1 : valid rows active3_1 wb55 = true := (scan_valid_pairs rows active3_1 wb55 wb55q wb55_scan_active3_1).1
theorem wb55_scan_active4_0 : scanOk active4_0 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active4_0 : valid rows active4_0 wb55 = true := (scan_valid_pairs rows active4_0 wb55 wb55q wb55_scan_active4_0).1
theorem wb55_scan_active4_1 : scanOk active4_1 rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_active4_1 : valid rows active4_1 wb55 = true := (scan_valid_pairs rows active4_1 wb55 wb55q wb55_scan_active4_1).1
def wb56 : Weights := [(321,mw111),(322,mw13),(323,mw45),(324,mw4),(325,mw33),(326,mw112),(328,mw113),(330,mw114),(332,mw115),(333,mw116),(334,mw117),(335,mw60),(337,mw43),(339,mw53),(343,mw118),(344,mw53),(345,mw4),(349,mw119),(350,mw120)]
def wb56q : List (ℤ × Form) := [(mw111,RowTable.r321.form),(mw13,RowTable.r322.form),(mw45,RowTable.r323.form),(mw4,RowTable.r324.form),(mw33,RowTable.r325.form),(mw112,RowTable.r326.form),(mw113,RowTable.r328.form),(mw114,RowTable.r330.form),(mw115,RowTable.r332.form),(mw116,RowTable.r333.form),(mw117,RowTable.r334.form),(mw60,RowTable.r335.form),(mw43,RowTable.r337.form),(mw53,RowTable.r339.form),(mw118,RowTable.r343.form),(mw53,RowTable.r344.form),(mw4,RowTable.r345.form),(mw119,RowTable.r349.form),(mw120,RowTable.r350.form)]
theorem wb56_scan_common : scanOk common rows.toList 0 wb56 wb56q = true := by decide +kernel
theorem wb56_valid_common : valid rows common wb56 = true := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).1
theorem wb56q_eq : pairs rows wb56 = wb56q := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).2
def wb57 : Weights := [(642,mw193),(643,mw161),(647,mw163),(655,mw164),(656,mw165),(657,mw92),(658,mw166),(660,mw159),(662,mw160),(663,mw161),(666,mw194),(668,mw53),(671,mw195)]
def wb57q : List (ℤ × Form) := [(mw193,RowTable.r642.form),(mw161,RowTable.r643.form),(mw163,RowTable.r647.form),(mw164,RowTable.r655.form),(mw165,RowTable.r656.form),(mw92,RowTable.r657.form),(mw166,RowTable.r658.form),(mw159,RowTable.r660.form),(mw160,RowTable.r662.form),(mw161,RowTable.r663.form),(mw194,RowTable.r666.form),(mw53,RowTable.r668.form),(mw195,RowTable.r4486.form)]
theorem wb57_scan_common : scanOk common rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_common : valid rows common wb57 = true := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).1
theorem wb57q_eq : pairs rows wb57 = wb57q := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).2
def wb58 : Weights := [(672,mw170),(676,mw171),(679,mw251),(683,mw173),(686,mw194),(688,mw53),(692,mw198),(694,mw175),(697,mw176),(698,mw199),(699,mw200),(703,mw201)]
def wb58q : List (ℤ × Form) := [(mw170,RowTable.r672.form),(mw171,RowTable.r676.form),(mw251,RowTable.r679.form),(mw173,RowTable.r683.form),(mw194,RowTable.r686.form),(mw53,RowTable.r688.form),(mw198,RowTable.r4489.form),(mw175,RowTable.r694.form),(mw176,RowTable.r697.form),(mw199,RowTable.r4490.form),(mw200,RowTable.r699.form),(mw201,RowTable.r703.form)]
theorem wb58_scan_common : scanOk common rows.toList 0 wb58 wb58q = true := by decide +kernel
theorem wb58_valid_common : valid rows common wb58 = true := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).1
theorem wb58q_eq : pairs rows wb58 = wb58q := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).2
def wb59 : Weights := [(864,mw235),(865,mw145),(868,mw218),(869,mw219),(872,mw225),(873,mw163),(880,mw191),(881,mw192),(882,mw236),(883,mw237),(885,mw91),(886,mw33),(887,mw4),(889,mw38),(890,mw238),(894,mw239),(895,mw14)]
def wb59q : List (ℤ × Form) := [(mw235,RowTable.r864.form),(mw145,RowTable.r4515.form),(mw218,RowTable.r868.form),(mw219,RowTable.r869.form),(mw225,RowTable.r4516.form),(mw163,RowTable.r873.form),(mw191,RowTable.r880.form),(mw192,RowTable.r881.form),(mw236,RowTable.r882.form),(mw237,RowTable.r883.form),(mw91,RowTable.r885.form),(mw33,RowTable.r886.form),(mw4,RowTable.r887.form),(mw38,RowTable.r889.form),(mw238,RowTable.r890.form),(mw239,RowTable.r894.form),(mw14,RowTable.r895.form)]
theorem wb59_scan_common : scanOk common rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_common : valid rows common wb59 = true := (scan_valid_pairs rows common wb59 wb59q wb59_scan_common).1
theorem wb59q_eq : pairs rows wb59 = wb59q := (scan_valid_pairs rows common wb59 wb59q wb59_scan_common).2
def wb60 : Weights := [(1025,mw193),(1033,mw173),(1041,mw250)]
def wb60q : List (ℤ × Form) := [(mw193,RowTable.r1025.form),(mw173,RowTable.r1033.form),(mw250,RowTable.r1041.form)]
theorem wb60_scan_active5_0 : scanOk active5_0 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active5_0 : valid rows active5_0 wb60 = true := (scan_valid_pairs rows active5_0 wb60 wb60q wb60_scan_active5_0).1
theorem wb60q_eq : pairs rows wb60 = wb60q := (scan_valid_pairs rows active5_0 wb60 wb60q wb60_scan_active5_0).2
theorem wb60_scan_active5_1 : scanOk active5_1 rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_active5_1 : valid rows active5_1 wb60 = true := (scan_valid_pairs rows active5_1 wb60 wb60q wb60_scan_active5_1).1
end j2_P3
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernel_j2_P3
