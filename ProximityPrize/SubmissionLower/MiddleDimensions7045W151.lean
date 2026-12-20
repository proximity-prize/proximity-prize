import ProximityPrize.SubmissionLower.MiddleSharedDimension7045W15OpeningPartBundle000
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704651 : WindowCert :=
  { lo := 2341, hi := 2466
    ones := ![
    ⟨203,276,89,89,42,1,4327⟩,
    ⟨203,276,89,89,42,1,4327⟩,
    ⟨203,276,89,89,42,1,4327⟩,
    ⟨203,276,89,89,42,1,4327⟩,
    ⟨208,283,91,91,43,2,33073⟩,
    ⟨208,283,91,91,43,2,33073⟩,
    ⟨330,449,145,145,68,8,5439⟩,
    ⟨330,449,146,146,68,9,9976⟩,
    ⟨330,449,146,146,68,10,87019⟩,
    ⟨304,413,136,136,64,3,1615⟩]
    h0 := ⟨59,80,25,25,11,3,129⟩
    h1 := ⟨59,80,25,25,11,3,129⟩
    mI := 0
    skI := ⟨61,227,73,73,35,6,2⟩
    mT := 0
    skT := ⟨61,265,86,86,42,7,2⟩
    mU := 0
    skU := ⟨61,265,86,86,42,7,2⟩
  }

private theorem stats_w151_7045_row0 : triStatsFast 276 89 89 42 = (479880, 76543784, 27638938) := by decide +kernel
private theorem rank_w151_7045_row0 : triRankFastB 203 276 89 89 42 = 28224355 := w15OpeningGeometryArithmetic7045_0
private theorem ug_w151_7045_row0 : pluckerUGFast 276 89 89 42 365 1 = (75164180, 4746174016) := w15OpeningGeometryArithmetic7045_1
private theorem w151_7045_row0 : rowCheck 2341 2466 1 ⟨203,276,89,89,42,1,4327⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row0 rank_w151_7045_row0 ug_w151_7045_row0 (by decide +kernel)

private theorem stats_w151_7045_row4 : triStatsFast 283 91 91 43 = (514206, 84068908, 30288632) := by decide +kernel
private theorem rank_w151_7045_row4 : triRankFastB 208 283 91 91 43 = 30970105 := w15OpeningGeometryArithmetic7045_2
private theorem ug_w151_7045_row4 : pluckerUGFast 283 91 91 43 374 2 = (81173395, 5346086935) := w15OpeningGeometryArithmetic7045_3
private theorem w151_7045_row4 : rowCheck 2341 2466 1 ⟨208,283,91,91,43,2,33073⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row4 rank_w151_7045_row4 ug_w151_7045_row4 (by decide +kernel)

private theorem stats_w151_7045_row6 : triStatsFast 449 145 145 68 = (2031705, 527335536, 190849147) := by decide +kernel
private theorem rank_w151_7045_row6 : triRankFastB 330 449 145 145 68 = 193654080 := w15OpeningGeometryArithmetic7045_4
private theorem ug_w151_7045_row6 : pluckerUGFast 449 145 145 68 594 8 = (484046212, 52812628998) := w15OpeningGeometryArithmetic7045_5
private theorem w151_7045_row6 : rowCheck 2341 2466 1 ⟨330,449,145,145,68,8,5439⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row6 rank_w151_7045_row6 ug_w151_7045_row6 (by decide +kernel)

private theorem stats_w151_7045_row7 : triStatsFast 449 146 146 68 = (2055027, 533863672, 194254159) := by decide +kernel
private theorem rank_w151_7045_row7 : triRankFastB 330 449 146 146 68 = 195635718 := w15OpeningGeometryArithmetic7045_6
private theorem ug_w151_7045_row7 : pluckerUGFast 449 146 146 68 595 9 = (485185718, 53325496412) := w15OpeningGeometryArithmetic7045_7
private theorem w151_7045_row7 : rowCheck 2341 2466 1 ⟨330,449,146,146,68,9,9976⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row7 rank_w151_7045_row7 ug_w151_7045_row7 (by decide +kernel)

private theorem stats_w151_7045_row8 : triStatsFast 449 146 146 68 = (2055027, 533863672, 194254159) := by decide +kernel
private theorem rank_w151_7045_row8 : triRankFastB 330 449 146 146 68 = 195635718 := w15OpeningGeometryArithmetic7045_6
private theorem ug_w151_7045_row8 : pluckerUGFast 449 146 146 68 595 10 = (480453223, 53294434646) := w15OpeningGeometryArithmetic7045_8
private theorem w151_7045_row8 : rowCheck 2341 2466 1 ⟨330,449,146,146,68,10,87019⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row8 rank_w151_7045_row8 ug_w151_7045_row8 (by decide +kernel)

private theorem stats_w151_7045_row9 : triStatsFast 413 136 136 64 = (1641770, 392957175, 144567020) := by decide +kernel
private theorem rank_w151_7045_row9 : triRankFastB 304 413 136 136 64 = 143985410 := w15OpeningGeometryArithmetic7045_9
private theorem ug_w151_7045_row9 : pluckerUGFast 413 136 136 64 549 3 = (378994951, 36071041510) := w15OpeningGeometryArithmetic7045_10
private theorem w151_7045_row9 : rowCheck 2341 2466 1 ⟨304,413,136,136,64,3,1615⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row9 rank_w151_7045_row9 ug_w151_7045_row9 (by decide +kernel)

private theorem stats_w151_7045_row10 : triStatsFast 80 25 25 11 = (12330, 567510, 196844) := by decide +kernel
private theorem rank_w151_7045_row10 : triRankFastB 59 80 25 25 11 = 215114 := w15OpeningGeometryArithmetic7045_11
private theorem ug_w151_7045_row10 : pluckerUGFast 80 25 25 11 105 3 = (483723, 10493389) := w15OpeningGeometryArithmetic7045_12
private theorem w151_7045_row10 : rowCheck 2341 2466 2 ⟨59,80,25,25,11,3,129⟩ = true :=
  rowCheck_of_vals stats_w151_7045_row10 rank_w151_7045_row10 ug_w151_7045_row10 (by decide +kernel)

private theorem stats_w151_7045_stage0 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w151_7045_stage0 : triRankFastB 146 199 63 63 29 = 7497069 := w15OpeningGeometryArithmetic7045_13
private theorem ug_w151_7045_stage0 : pluckerUGFast 199 63 63 29 262 48 = (9484978, 785142480) := w15OpeningGeometryArithmetic7045_14
private theorem other_w151_7045_stage0 : pluckerUGFast 199 63 63 29 262 8 = (17019805, 908081186) := w15OpeningGeometryArithmetic7045_15
theorem w151_7045_stage0 : skewCheck 2341 2466 25000 8 ⟨146,199,63,63,29,48,146⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage0 rank_w151_7045_stage0 other_w151_7045_stage0 ug_w151_7045_stage0 (by decide +kernel)

private theorem stats_w151_7045_stage1 : triStatsFast 185 59 59 28 = (145232, 15504096, 5538130) := by decide +kernel
private theorem rank_w151_7045_stage1 : triRankFastB 136 185 59 59 28 = 5743219 := w15OpeningGeometryArithmetic7045_16
private theorem ug_w151_7045_stage1 : pluckerUGFast 185 59 59 28 244 36 = (8268108, 586658242) := w15OpeningGeometryArithmetic7045_17
private theorem other_w151_7045_stage1 : pluckerUGFast 185 59 59 28 244 11 = (12134917, 638992658) := w15OpeningGeometryArithmetic7045_18
theorem w151_7045_stage1 : skewCheck 2341 2466 25000 11 ⟨136,185,59,59,28,36,147⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage1 rank_w151_7045_stage1 other_w151_7045_stage1 ug_w151_7045_stage1 (by decide +kernel)

private theorem stats_w151_7045_stage2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem rank_w151_7045_stage2 : triRankFastB 134 183 57 57 26 = 5229525 := w15OpeningGeometryArithmetic7045_19
private theorem ug_w151_7045_stage2 : pluckerUGFast 183 57 57 26 240 26 = (8728647, 557043068) := w15OpeningGeometryArithmetic7045_20
private theorem other_w151_7045_stage2 : pluckerUGFast 183 57 57 26 240 18 = (9835529, 570997830) := w15OpeningGeometryArithmetic7045_21
theorem w151_7045_stage2 : skewCheck 2341 2466 25000 18 ⟨134,183,57,57,26,26,161⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage2 rank_w151_7045_stage2 other_w151_7045_stage2 ug_w151_7045_stage2 (by decide +kernel)

private theorem stats_w151_7045_stage3 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem rank_w151_7045_stage3 : triRankFastB 124 169 52 52 21 = 3673109 := w15OpeningGeometryArithmetic7045_22
private theorem ug_w151_7045_stage3 : pluckerUGFast 169 52 52 21 221 16 = (6933498, 369831612) := w15OpeningGeometryArithmetic7045_23
private theorem other_w151_7045_stage3 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := w15OpeningGeometryArithmetic7045_24
theorem w151_7045_stage3 : skewCheck 2341 2466 25000 21 ⟨124,169,52,52,21,16,152⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage3 rank_w151_7045_stage3 other_w151_7045_stage3 ug_w151_7045_stage3 (by decide +kernel)

private theorem stats_w151_7045_stage4 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w151_7045_stage4 : triRankFastB 85 116 35 35 15 = 834270 := w15OpeningGeometryArithmetic7045_25
private theorem ug_w151_7045_stage4 : pluckerUGFast 116 35 35 15 151 6 = (1795497, 59190610) := w15OpeningGeometryArithmetic7045_26
private theorem other_w151_7045_stage4 : pluckerUGFast 116 35 35 15 151 17 = (1368151, 56441540) := w15OpeningGeometryArithmetic7045_27
theorem w151_7045_stage4 : skewCheck 2341 2466 25000 17 ⟨85,116,35,35,15,6,145⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage4 rank_w151_7045_stage4 other_w151_7045_stage4 ug_w151_7045_stage4 (by decide +kernel)

private theorem stats_w151_7045_stage5 : triStatsFast 198 62 62 27 = (169344, 19302612, 6747384) := by decide +kernel
private theorem rank_w151_7045_stage5 : triRankFastB 145 198 62 62 27 = 7124049 := w15OpeningGeometryArithmetic7045_28
private theorem ug_w151_7045_stage5 : pluckerUGFast 198 62 62 27 260 44 = (9562129, 763884807) := w15OpeningGeometryArithmetic7045_29
private theorem other_w151_7045_stage5 : pluckerUGFast 198 62 62 27 260 7 = (16492251, 863993998) := w15OpeningGeometryArithmetic7045_30
theorem w151_7045_stage5 : skewCheck 2341 2466 25000 7 ⟨145,198,62,62,27,44,131⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage5 rank_w151_7045_stage5 other_w151_7045_stage5 ug_w151_7045_stage5 (by decide +kernel)

private theorem stats_w151_7045_stage6 : triStatsFast 180 57 57 27 = (132370, 13736534, 4876228) := by decide +kernel
private theorem rank_w151_7045_stage6 : triRankFastB 132 180 57 57 27 = 5071187 := w15OpeningGeometryArithmetic7045_31
private theorem ug_w151_7045_stage6 : pluckerUGFast 180 57 57 27 237 33 = (7566592, 512536328) := w15OpeningGeometryArithmetic7045_32
private theorem other_w151_7045_stage6 : pluckerUGFast 180 57 57 27 237 10 = (10901137, 553253200) := w15OpeningGeometryArithmetic7045_33
theorem w151_7045_stage6 : skewCheck 2341 2466 25000 10 ⟨132,180,57,57,27,33,135⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage6 rank_w151_7045_stage6 other_w151_7045_stage6 ug_w151_7045_stage6 (by decide +kernel)

private theorem stats_w151_7045_stage7 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem rank_w151_7045_stage7 : triRankFastB 136 185 59 59 27 = 5718685 := w15OpeningGeometryArithmetic7045_34
private theorem ug_w151_7045_stage7 : pluckerUGFast 185 59 59 27 244 30 = (8994312, 600857685) := w15OpeningGeometryArithmetic7045_35
private theorem other_w151_7045_stage7 : pluckerUGFast 185 59 59 27 244 15 = (11272178, 630186403) := w15OpeningGeometryArithmetic7045_36
theorem w151_7045_stage7 : skewCheck 2341 2466 25000 15 ⟨136,185,59,59,27,30,154⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage7 rank_w151_7045_stage7 other_w151_7045_stage7 ug_w151_7045_stage7 (by decide +kernel)

private theorem stats_w151_7045_stage8 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w151_7045_stage8 : triRankFastB 135 184 57 57 26 = 5321541 := w15OpeningGeometryArithmetic7045_37
private theorem ug_w151_7045_stage8 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w15OpeningGeometryArithmetic7045_38
private theorem other_w151_7045_stage8 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := w15OpeningGeometryArithmetic7045_38
theorem w151_7045_stage8 : skewCheck 2341 2466 25000 21 ⟨135,184,57,57,26,21,153⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage8 rank_w151_7045_stage8 other_w151_7045_stage8 ug_w151_7045_stage8 (by decide +kernel)

private theorem stats_w151_7045_stage9 : triStatsFast 156 47 47 18 = (76095, 6799625, 2261095) := by decide +kernel
private theorem rank_w151_7045_stage9 : triRankFastB 114 156 47 47 18 = 2532869 := w15OpeningGeometryArithmetic7045_39
private theorem ug_w151_7045_stage9 : pluckerUGFast 156 47 47 18 203 15 = (4785040, 237812043) := w15OpeningGeometryArithmetic7045_40
private theorem other_w151_7045_stage9 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := w15OpeningGeometryArithmetic7045_41
theorem w151_7045_stage9 : skewCheck 2341 2466 25000 18 ⟨114,156,47,47,18,15,159⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage9 rank_w151_7045_stage9 other_w151_7045_stage9 ug_w151_7045_stage9 (by decide +kernel)

private theorem stats_w151_7045_stage10 : triStatsFast 116 35 35 15 = (33432, 2221856, 748680) := by decide +kernel
private theorem rank_w151_7045_stage10 : triRankFastB 85 116 35 35 15 = 834270 := w15OpeningGeometryArithmetic7045_25
private theorem ug_w151_7045_stage10 : pluckerUGFast 116 35 35 15 151 7 = (1744470, 58985303) := w15OpeningGeometryArithmetic7045_42
private theorem other_w151_7045_stage10 : pluckerUGFast 116 35 35 15 151 15 = (1431502, 57053578) := w15OpeningGeometryArithmetic7045_43
theorem w151_7045_stage10 : skewCheck 2341 2466 25000 15 ⟨85,116,35,35,15,7,140⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage10 rank_w151_7045_stage10 other_w151_7045_stage10 ug_w151_7045_stage10 (by decide +kernel)

private theorem stats_w151_7045_stage11 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem rank_w151_7045_stage11 : triRankFastB 80 109 33 33 15 = 668974 := w15OpeningGeometryArithmetic7045_44
private theorem ug_w151_7045_stage11 : pluckerUGFast 109 33 33 15 142 5 = (1465296, 44573955) := w15OpeningGeometryArithmetic7045_45
private theorem other_w151_7045_stage11 : pluckerUGFast 109 33 33 15 142 17 = (1066081, 42100925) := w15OpeningGeometryArithmetic7045_46
theorem w151_7045_stage11 : skewCheck 2341 2466 25000 17 ⟨80,109,33,33,15,5,154⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage11 rank_w151_7045_stage11 other_w151_7045_stage11 ug_w151_7045_stage11 (by decide +kernel)

private theorem stats_w151_7045_stage12 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w151_7045_stage12 : triRankFastB 135 184 58 58 27 = 5483949 := w15OpeningGeometryArithmetic7045_47
private theorem ug_w151_7045_stage12 : pluckerUGFast 184 58 58 27 242 43 = (7088827, 536447650) := w15OpeningGeometryArithmetic7045_48
private theorem other_w151_7045_stage12 : pluckerUGFast 184 58 58 27 242 6 = (12802595, 616228262) := w15OpeningGeometryArithmetic7045_49
theorem w151_7045_stage12 : skewCheck 2341 2466 25000 6 ⟨135,184,58,58,27,43,130⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage12 rank_w151_7045_stage12 other_w151_7045_stage12 ug_w151_7045_stage12 (by decide +kernel)

private theorem stats_w151_7045_stage13 : triStatsFast 176 55 55 26 = (121095, 12266505, 4304763) := by decide +kernel
private theorem rank_w151_7045_stage13 : triRankFastB 129 176 55 55 26 = 4542024 := w15OpeningGeometryArithmetic7045_50
private theorem ug_w151_7045_stage13 : pluckerUGFast 176 55 55 26 231 28 = (7229818, 458741316) := w15OpeningGeometryArithmetic7045_51
private theorem other_w151_7045_stage13 : pluckerUGFast 176 55 55 26 231 13 = (9173766, 481453951) := w15OpeningGeometryArithmetic7045_52
theorem w151_7045_stage13 : skewCheck 2341 2466 25000 13 ⟨129,176,55,55,26,28,144⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage13 rank_w151_7045_stage13 other_w151_7045_stage13 ug_w151_7045_stage13 (by decide +kernel)

private theorem stats_w151_7045_stage14 : triStatsFast 175 54 54 25 = (116220, 11687065, 4052555) := by decide +kernel
private theorem rank_w151_7045_stage14 : triRankFastB 128 175 54 54 25 = 4323214 := w15OpeningGeometryArithmetic7045_53
private theorem ug_w151_7045_stage14 : pluckerUGFast 175 54 54 25 229 22 = (7545461, 446291866) := w15OpeningGeometryArithmetic7045_54
private theorem other_w151_7045_stage14 : pluckerUGFast 175 54 54 25 229 19 = (7906264, 450520540) := w15OpeningGeometryArithmetic7045_55
theorem w151_7045_stage14 : skewCheck 2341 2466 25000 19 ⟨128,175,54,54,25,22,160⟩ = true :=
  skewCheck_of_vals stats_w151_7045_stage14 rank_w151_7045_stage14 other_w151_7045_stage14 ug_w151_7045_stage14 (by decide +kernel)

theorem w151_7045_window_dimensions : windowCheck win704651 = true :=
  windowCheck_of_rows (W := win704651) (by decide) (by decide) (by decide) w151_7045_row0 w151_7045_row0 w151_7045_row0 w151_7045_row0 w151_7045_row4 w151_7045_row4 w151_7045_row6 w151_7045_row7 w151_7045_row8 w151_7045_row9 w151_7045_row10 w151_7045_row10

#print axioms w151_7045_window_dimensions

end Koala7000.MiddleBanks
