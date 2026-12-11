import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_W0
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_W1
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_W2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bTables24k_W

open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Subcase2bTables24k_W0 Koala6978.Jet4.Subcase2bTables24k_W1 Koala6978.Jet4.Subcase2bTables24k_W2

def wSub24k : WSubTable := #[
  wr_0, wr_1, wr_2, wr_3, wr_4, wr_5, wr_6, wr_7, wr_8, wr_9, wr_10, wr_11, wr_12, wr_13, wr_14, wr_15,
  wr_16, wr_17, wr_18, wr_19, wr_20, wr_21, wr_22, wr_23, wr_24, wr_25, wr_26, wr_27, wr_28, wr_29, wr_30, wr_31,
  wr_32, wr_33, wr_34, wr_35, wr_36, wr_37, wr_38, wr_39, wr_40, wr_41, wr_42, wr_43, wr_44, wr_45, wr_46, wr_47,
  wr_48, wr_49, wr_50, wr_51, wr_52, wr_53, wr_54, wr_55, wr_56, wr_57, wr_58, wr_59, wr_60, wr_61, wr_62, wr_63,
  wr_64, wr_65, wr_66, wr_67, wr_68, wr_69, wr_70, wr_71, wr_72, wr_73, wr_74, wr_75, wr_76, wr_77, wr_78, wr_79,
  wr_80, wr_81, wr_82, wr_83, wr_84, wr_85, wr_86, wr_87, wr_88, wr_89, wr_90, wr_91, wr_92, wr_93, wr_94, wr_95,
  wr_96, wr_97, wr_98, wr_99, wr_100, wr_101, wr_102, wr_103, wr_104, wr_105, wr_106, wr_107, wr_108, wr_109, wr_110, wr_111,
  wr_112, wr_113, wr_114, wr_115, wr_116, wr_117, wr_118, wr_119, wr_120, wr_121, wr_122, wr_123, wr_124, wr_125, wr_126, wr_127,
  wr_128, wr_129, wr_130, wr_131, wr_132, wr_133, wr_134, wr_135, wr_136, wr_137, wr_138, wr_139, wr_140, wr_141, wr_142, wr_143,
  wr_144, wr_145, wr_146, wr_147, wr_148, wr_149, wr_150, wr_151, wr_152, wr_153, wr_154, wr_155, wr_156, wr_157, wr_158, wr_159,
  wr_160, wr_161, wr_162, wr_163, wr_164, wr_165, wr_166, wr_167, wr_168, wr_169, wr_170, wr_171, wr_172, wr_173, wr_174, wr_175,
  wr_176, wr_177, wr_178, wr_179, wr_180, wr_181, wr_182, wr_183
]

private theorem wSub24k_toList_eq :
    wSub24k.toList = wSub24k_W0.toList ++ (wSub24k_W1.toList ++ wSub24k_W2.toList) := rfl

theorem wSub24k_valid : WSubValid24k wSub24k := by
  intro idx hidx
  have hr : idx >>> 6 < 184 := by omega
  have hc : idx &&& 63 < 64 := by
    have : idx &&& 63 = idx % 64 := Nat.and_two_pow_sub_one_eq_mod idx 6
    omega
  set r := idx >>> 6
  set c := idx &&& 63
  have hsz : wSub24k.size = 184 := rfl
  have hsz0 : wSub24k_W0.toList.length = 64 := rfl
  have hsz1 : wSub24k_W1.toList.length = 64 := rfl
  have hsz2 : wSub24k_W2.toList.length = 56 := rfl
  unfold wSubGet; dsimp only
  change (wSub24k[r]!)[c]!.2.2.2 ≤ ambCount24000 (wSub24k[r]!)[c]!.1 (wSub24k[r]!)[c]!.2.1 (wSub24k[r]!)[c]!.2.2.1
  have hget : wSub24k[r]! = wSub24k.toList[r]'(by rw [Array.length_toList, hsz]; exact hr) := by
    rw [getElem!_pos wSub24k r (by omega)]; rfl
  by_cases h0 : r < 64
  · have heq : wSub24k[r]! = wSub24k_W0[r]! := by
      rw [hget, getElem!_pos wSub24k_W0 r (by rw [← Array.length_toList, hsz0]; omega)]
      change wSub24k.toList[r]'_ = wSub24k_W0.toList[r]'_
      simp only [wSub24k_toList_eq, List.getElem_append_left (by omega : r < wSub24k_W0.toList.length)]
    rw [heq]; exact wSub24k_W0_valid r h0 c hc
  · by_cases h1 : r < 128
    · have heq : wSub24k[r]! = wSub24k_W1[r - 64]! := by
        rw [hget, getElem!_pos wSub24k_W1 (r - 64) (by rw [← Array.length_toList, hsz1]; omega)]
        change wSub24k.toList[r]'_ = wSub24k_W1.toList[r - 64]'_
        simp only [wSub24k_toList_eq, List.getElem_append_right (by omega : wSub24k_W0.toList.length ≤ r),
          hsz0, List.getElem_append_left (by omega : r - 64 < wSub24k_W1.toList.length)]
      rw [heq]; exact wSub24k_W1_valid (r - 64) (by omega) c hc
    · have heq : wSub24k[r]! = wSub24k_W2[r - 128]! := by
        rw [hget, getElem!_pos wSub24k_W2 (r - 128) (by rw [← Array.length_toList, hsz2]; omega)]
        change wSub24k.toList[r]'_ = wSub24k_W2.toList[r - 128]'_
        simp only [wSub24k_toList_eq, List.getElem_append_right (by omega : wSub24k_W0.toList.length ≤ r),
          hsz0, List.getElem_append_right (by omega : wSub24k_W1.toList.length ≤ r - 64), hsz1, Nat.sub_sub]
      rw [heq]; exact wSub24k_W2_valid (r - 128) (by omega) c hc

end Koala6978.Jet4.Subcase2bTables24k_W
