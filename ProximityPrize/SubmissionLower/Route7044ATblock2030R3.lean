import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG10
import ProximityPrize.SubmissionLower.RouteStats7044AG11
import ProximityPrize.SubmissionLower.RouteStats7044AG12
import ProximityPrize.SubmissionLower.RouteStats7044AG5
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8
import ProximityPrize.SubmissionLower.RouteStats7044AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2030_5_3_1
def book : Nat → BankSpec
  | 0 => ⟨269, 77, 38, 2350000, 2346⟩
  | 1 => ⟨259, 70, 34, 2350000, 2329⟩
  | 2 => ⟨274, 79, 36, 2350000, 2353⟩
  | 3 => ⟨259, 74, 36, 2350000, 2333⟩
  | 4 => ⟨267, 84, 38, 2350000, 2351⟩
  | 5 => ⟨191, 60, 27, 2350000, 2251⟩
  | 6 => ⟨191, 71, 32, 2350000, 2262⟩
  | 7 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 77, 38, 2350000, 2346⟩
theorem valid : ∀ i : Fin 8, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 238, 10, 655352, 763107, 21328234035, 19591059072, 0⟩, ⟨1, 229, 9, 763108, 840908, 4788959881, 3612814253, 0⟩, ⟨2, 248, 10, 840909, 894098, 17963167180, 17681239135, 0⟩, ⟨3, 234, 9, 894099, 935654, 0, 0, 0⟩, ⟨0, 244, 9, 935655, 1001773, 11502339368, 9984682458, 0⟩, ⟨0, 248, 9, 1001774, 1072403, 14846123172, 14510546851, 0⟩, ⟨4, 249, 9, 1072404, 1139004, 11002222363, 9259895414, 0⟩, ⟨4, 254, 9, 1139005, 1241270, 19404380570, 17649795298, 0⟩, ⟨5, 182, 6, 1241271, 1377631, 0, 0, 0⟩, ⟨6, 162, 3, 1377632, 1880794, 148701754323, 148451551172, 0⟩, ⟨7, 258, 3, 1880795, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_77_38,tailRank_77_38)
  | 1 => (baseRank_70_34,tailRank_70_34)
  | 2 => (baseRank_79_36,tailRank_79_36)
  | 3 => (baseRank_74_36,tailRank_74_36)
  | 4 => (baseRank_84_38,tailRank_84_38)
  | 5 => (baseRank_60_27,tailRank_60_27)
  | 6 => (baseRank_71_32,tailRank_71_32)
  | 7 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_77_38,tailRank_77_38)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_77_38.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_79_36.symm
  | 3, _ => rank_eq_74_36.symm
  | 4, _ => rank_eq_84_38.symm
  | 5, _ => rank_eq_60_27.symm
  | 6, _ => rank_eq_71_32.symm
  | 7, _ => rank_eq_88_43.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (361140, 55322540, 18072860, 10134431840)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (383394, 59872956, 19610370, 11174625374)
  | 3 => (321789, 47451131, 15469885, 8369284079)
  | 4 => (414258, 63718135, 22467406, 11627995379)
  | 5 => (154224, 16964878, 5963048, 2215853066)
  | 6 => (206580, 23247400, 9406804, 3060776620)
  | 7 => (487784, 79655026, 27846962, 15450598174)
  | _ => (361140, 55322540, 18072860, 10134431840)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_77_38.symm
  | 1, _ => scalarA_259_70_34.symm
  | 2, _ => scalarA_274_79_36.symm
  | 3, _ => scalarA_259_74_36.symm
  | 4, _ => scalarA_267_84_38.symm
  | 5, _ => scalarA_191_60_27.symm
  | 6, _ => scalarA_191_71_32.symm
  | 7, _ => scalarA_284_88_43.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_37,tailRank_74_37)
  | 1 => (baseRank_67_33,tailRank_67_33)
  | 2 => (baseRank_76_35,tailRank_76_35)
  | 3 => (baseRank_71_35,tailRank_71_35)
  | 4 => (baseRank_81_37,tailRank_81_37)
  | 5 => (baseRank_57_26,tailRank_57_26)
  | 6 => (baseRank_68_31,tailRank_68_31)
  | 7 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_74_37,tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_74_37.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_76_35.symm
  | 3, _ => rank_eq_71_35.symm
  | 4, _ => rank_eq_81_37.symm
  | 5, _ => rank_eq_57_26.symm
  | 6, _ => rank_eq_68_31.symm
  | 7, _ => rank_eq_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (329232, 49375775, 15841402, 8870716903)
  | 1 => (263585, 37772385, 11493615, 6516602435)
  | 2 => (350784, 53652690, 17280564, 9824165190)
  | 3 => (292374, 42173340, 13494714, 7289502090)
  | 4 => (380475, 57299820, 19920550, 10253824050)
  | 5 => (136944, 14624208, 5037858, 1858360608)
  | 6 => (186048, 20340336, 8124720, 2605727184)
  | 7 => (449350, 71934786, 24791822, 13698547324)
  | _ => (329232, 49375775, 15841402, 8870716903)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_264_74_37.symm
  | 1, _ => scalarA_254_67_33.symm
  | 2, _ => scalarA_269_76_35.symm
  | 3, _ => scalarA_254_71_35.symm
  | 4, _ => scalarA_262_81_37.symm
  | 5, _ => scalarA_186_57_26.symm
  | 6, _ => scalarA_186_68_31.symm
  | 7, _ => scalarA_279_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 8 book 151 2030 hMaxLo (383, 122, 58, 2350000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_5_3_1

namespace block2030_6_3_1
def book : Nat → BankSpec
  | 0 => ⟨377, 112, 54, 2350000, 2089⟩
  | 1 => ⟨377, 118, 57, 2350000, 2095⟩
  | 2 => ⟨300, 92, 43, 2350000, 2947⟩
  | 3 => ⟨259, 84, 41, 2350000, 2343⟩
  | 4 => ⟨306, 99, 47, 2350000, 2405⟩
  | 5 => ⟨191, 71, 32, 2350000, 2262⟩
  | 6 => ⟨275, 118, 57, 2350000, 1993⟩
  | 7 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨377, 112, 54, 2350000, 2089⟩
theorem valid : ∀ i : Fin 8, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 348, 14, 786423, 934495, 67255797515, 59971959158, 0⟩, ⟨1, 352, 14, 934496, 1017698, 7246922393, 0, 0⟩, ⟨2, 283, 11, 1017699, 1085215, 0, 0, 0⟩, ⟨2, 280, 10, 1085216, 1161360, 14314684503, 11665213395, 0⟩, ⟨3, 249, 9, 1161361, 1249678, 6039008619, 4407204348, 0⟩, ⟨4, 295, 10, 1249679, 1357155, 3302088903, 210145300, 0⟩, ⟨5, 186, 6, 1357156, 1511961, 13593007151, 12616127221, 0⟩, ⟨6, 244, 5, 1511962, 1880361, 503062614327, 501684772994, 0⟩, ⟨7, 260, 3, 1880362, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_112_54,tailRank_112_54)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_92_43,tailRank_92_43)
  | 3 => (baseRank_84_41,tailRank_84_41)
  | 4 => (baseRank_99_47,tailRank_99_47)
  | 5 => (baseRank_71_32,tailRank_71_32)
  | 6 => (baseRank_118_57,tailRank_118_57)
  | 7 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_112_54,tailRank_112_54)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_112_54.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_92_43.symm
  | 3, _ => rank_eq_84_41.symm
  | 4, _ => rank_eq_99_47.symm
  | 5, _ => rank_eq_71_32.symm
  | 6, _ => rank_eq_118_57.symm
  | 7, _ => rank_eq_88_43.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1044890, 225339290, 76041240, 57906843280)
  | 1 => (1147124, 248993333, 87843581, 64117207713)
  | 2 => (561000, 96646550, 33436150, 19793054050)
  | 3 => (402864, 60346286, 21919170, 10696778554)
  | 4 => (655080, 115898704, 41993128, 24263804072)
  | 5 => (206580, 23247400, 9406804, 3060776620)
  | 6 => (780332, 129235745, 59065199, 24698377133)
  | 7 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1044890, 225339290, 76041240, 57906843280)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_377_112_54.symm
  | 1, _ => scalarA_377_118_57.symm
  | 2, _ => scalarA_300_92_43.symm
  | 3, _ => scalarA_259_84_41.symm
  | 4, _ => scalarA_306_99_47.symm
  | 5, _ => scalarA_191_71_32.symm
  | 6, _ => scalarA_275_118_57.symm
  | 7, _ => scalarA_284_88_43.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_53,tailRank_109_53)
  | 1 => (baseRank_115_56,tailRank_115_56)
  | 2 => (baseRank_89_42,tailRank_89_42)
  | 3 => (baseRank_81_40,tailRank_81_40)
  | 4 => (baseRank_96_46,tailRank_96_46)
  | 5 => (baseRank_68_31,tailRank_68_31)
  | 6 => (baseRank_115_56,tailRank_115_56)
  | 7 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_109_53,tailRank_109_53)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_109_53.symm
  | 1, _ => rank_eq_115_56.symm
  | 2, _ => rank_eq_89_42.symm
  | 3, _ => rank_eq_81_40.symm
  | 4, _ => rank_eq_96_46.symm
  | 5, _ => rank_eq_68_31.symm
  | 6, _ => rank_eq_115_56.symm
  | 7, _ => rank_eq_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (977265, 207122724, 69248043, 52357607982)
  | 1 => (1075590, 229469460, 80307338, 58127128830)
  | 2 => (517032, 87150680, 29834002, 17482871888)
  | 3 => (367647, 53705162, 19297593, 9294206278)
  | 4 => (606441, 105040535, 37721025, 21549745105)
  | 5 => (184832, 20114160, 8069984, 2563658448)
  | 6 => (726750, 117666240, 53628830, 21991781610)
  | 7 => (447458, 71406918, 24684924, 13551272152)
  | _ => (977265, 207122724, 69248043, 52357607982)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_371_109_53.symm
  | 1, _ => scalarA_371_115_56.symm
  | 2, _ => scalarA_294_89_42.symm
  | 3, _ => scalarA_253_81_40.symm
  | 4, _ => scalarA_300_96_46.symm
  | 5, _ => scalarA_185_68_31.symm
  | 6, _ => scalarA_269_115_56.symm
  | 7, _ => scalarA_278_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 8 book 151 2030 hMaxLo (383, 122, 58, 2350000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_6_3_1

namespace block2030_7_3_1
def book : Nat → BankSpec
  | 0 => ⟨378, 116, 56, 2350000, 1594⟩
  | 1 => ⟨377, 118, 57, 2350000, 2095⟩
  | 2 => ⟨373, 118, 58, 2350000, 1591⟩
  | 3 => ⟨355, 122, 55, 2350000, 2477⟩
  | 4 => ⟨269, 93, 45, 2350000, 2362⟩
  | 5 => ⟨191, 71, 32, 2350000, 2262⟩
  | 6 => ⟨275, 118, 57, 2350000, 1993⟩
  | 7 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨378, 116, 56, 2350000, 1594⟩
theorem valid : ∀ i : Fin 8, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 359, 14, 917494, 1071573, 0, 0, 0⟩, ⟨1, 354, 13, 1071574, 1120935, 0, 0, 0⟩, ⟨2, 357, 13, 1120936, 1199274, 3662970425, 0, 0⟩, ⟨3, 349, 13, 1199275, 1274542, 28709893099, 21285944190, 0⟩, ⟨4, 262, 9, 1274543, 1381620, 6759361643, 4720441308, 0⟩, ⟨5, 187, 6, 1381621, 1520591, 23073805011, 21898026793, 0⟩, ⟨6, 282, 9, 1520592, 1723517, 63793627530, 60959469713, 0⟩, ⟨5, 149, 1, 1723518, 4570233, 225409879958, 225321080027, 0⟩, ⟨7, 348, 5, 4570234, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56,tailRank_116_56)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_118_58,tailRank_118_58)
  | 3 => (baseRank_122_55,tailRank_122_55)
  | 4 => (baseRank_93_45,tailRank_93_45)
  | 5 => (baseRank_71_32,tailRank_71_32)
  | 6 => (baseRank_118_57,tailRank_118_57)
  | 7 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_116_56,tailRank_116_56)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_118_58.symm
  | 3, _ => rank_eq_122_55.symm
  | 4, _ => rank_eq_93_45.symm
  | 5, _ => rank_eq_71_32.symm
  | 6, _ => rank_eq_118_57.symm
  | 7, _ => rank_eq_88_43.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1116117, 242304017, 84062308, 62509977713)
  | 1 => (1147124, 248993333, 87843581, 64117207713)
  | 2 => (1133685, 243796260, 86825580, 62140945830)
  | 3 => (1123360, 232427944, 88323788, 56598710504)
  | 4 => (503769, 79045526, 30287941, 14594302884)
  | 5 => (206580, 23247400, 9406804, 3060776620)
  | 6 => (780332, 129235745, 59065199, 24698377133)
  | 7 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1116117, 242304017, 84062308, 62509977713)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_378_116_56.symm
  | 1, _ => scalarA_377_118_57.symm
  | 2, _ => scalarA_373_118_58.symm
  | 3, _ => scalarA_355_122_55.symm
  | 4, _ => scalarA_269_93_45.symm
  | 5, _ => scalarA_191_71_32.symm
  | 6, _ => scalarA_275_118_57.symm
  | 7, _ => scalarA_284_88_43.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_113_55,tailRank_113_55)
  | 1 => (baseRank_115_56,tailRank_115_56)
  | 2 => (baseRank_115_57,tailRank_115_57)
  | 3 => (baseRank_119_54,tailRank_119_54)
  | 4 => (baseRank_90_44,tailRank_90_44)
  | 5 => (baseRank_68_31,tailRank_68_31)
  | 6 => (baseRank_115_56,tailRank_115_56)
  | 7 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_113_55,tailRank_113_55)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_113_55.symm
  | 1, _ => rank_eq_115_56.symm
  | 2, _ => rank_eq_115_57.symm
  | 3, _ => rank_eq_119_54.symm
  | 4, _ => rank_eq_90_44.symm
  | 5, _ => rank_eq_68_31.symm
  | 6, _ => rank_eq_115_56.symm
  | 7, _ => rank_eq_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1042412, 221904900, 76509748, 56171574928)
  | 1 => (1072170, 228200640, 80045784, 57656396610)
  | 2 => (1059109, 223290633, 79070443, 55831437391)
  | 3 => (1050885, 213001745, 80644465, 50834299175)
  | 4 => (461070, 70401300, 26836560, 12656606970)
  | 5 => (183616, 19889200, 8015248, 2522040848)
  | 6 => (723330, 116746260, 53367276, 21744306990)
  | 7 => (445566, 70880942, 24578026, 13405050824)
  | _ => (1042412, 221904900, 76509748, 56171574928)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_371_113_55.symm
  | 1, _ => scalarA_370_115_56.symm
  | 2, _ => scalarA_366_115_57.symm
  | 3, _ => scalarA_348_119_54.symm
  | 4, _ => scalarA_262_90_44.symm
  | 5, _ => scalarA_184_68_31.symm
  | 6, _ => scalarA_268_115_56.symm
  | 7, _ => scalarA_277_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 8 book 151 2030 hMaxLo (383, 122, 58, 2350000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_7_3_1

namespace block2030_8_3_1
def book : Nat → BankSpec
  | 0 => ⟨378, 118, 58, 2350000, 1596⟩
  | 1 => ⟨373, 118, 58, 2350000, 1591⟩
  | 2 => ⟨355, 122, 55, 2350000, 2477⟩
  | 3 => ⟨360, 118, 57, 2350000, 2078⟩
  | 4 => ⟨259, 101, 48, 2350000, 2360⟩
  | 5 => ⟨272, 101, 46, 2350000, 2373⟩
  | 6 => ⟨275, 118, 57, 2350000, 1993⟩
  | 7 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨378, 118, 58, 2350000, 1596⟩
theorem valid : ∀ i : Fin 8, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 356, 13, 1048565, 1101521, 110242828708, 101999321092, 0⟩, ⟨1, 357, 13, 1101522, 1194309, 496282316, 0, 0⟩, ⟨2, 349, 13, 1194310, 1265921, 34584825346, 27183076286, 0⟩, ⟨3, 350, 12, 1265922, 1348862, 0, 0, 0⟩, ⟨4, 259, 9, 1348863, 1458116, 30264831449, 28032103578, 0⟩, ⟨5, 275, 9, 1458117, 1613932, 0, 0, 0⟩, ⟨6, 288, 9, 1613933, 1855160, 0, 0, 0⟩, ⟨6, 223, 2, 1855161, 3785973, 792731077437, 792290098055, 0⟩, ⟨7, 306, 4, 3785974, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_58,tailRank_118_58)
  | 1 => (baseRank_118_58,tailRank_118_58)
  | 2 => (baseRank_122_55,tailRank_122_55)
  | 3 => (baseRank_118_57,tailRank_118_57)
  | 4 => (baseRank_101_48,tailRank_101_48)
  | 5 => (baseRank_101_46,tailRank_101_46)
  | 6 => (baseRank_118_57,tailRank_118_57)
  | 7 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_118_58,tailRank_118_58)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_118_58.symm
  | 1, _ => rank_eq_118_58.symm
  | 2, _ => rank_eq_122_55.symm
  | 3, _ => rank_eq_118_57.symm
  | 4, _ => rank_eq_101_48.symm
  | 5, _ => rank_eq_101_46.symm
  | 6, _ => rank_eq_118_57.symm
  | 7, _ => rank_eq_88_43.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1151680, 250562380, 88238040, 64685042940)
  | 1 => (1133685, 243796260, 86825580, 62140945830)
  | 2 => (1123360, 232427944, 88323788, 56598710504)
  | 3 => (1085992, 226435625, 83047184, 55791946293)
  | 4 => (554337, 85197672, 36019949, 15243875010)
  | 5 => (585620, 93845276, 38022812, 17584378840)
  | 6 => (780332, 129235745, 59065199, 24698377133)
  | 7 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1151680, 250562380, 88238040, 64685042940)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_378_118_58.symm
  | 1, _ => scalarA_373_118_58.symm
  | 2, _ => scalarA_355_122_55.symm
  | 3, _ => scalarA_360_118_57.symm
  | 4, _ => scalarA_259_101_48.symm
  | 5, _ => scalarA_272_101_46.symm
  | 6, _ => scalarA_275_118_57.symm
  | 7, _ => scalarA_284_88_43.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_57,tailRank_115_57)
  | 1 => (baseRank_115_57,tailRank_115_57)
  | 2 => (baseRank_119_54,tailRank_119_54)
  | 3 => (baseRank_115_56,tailRank_115_56)
  | 4 => (baseRank_98_47,tailRank_98_47)
  | 5 => (baseRank_98_45,tailRank_98_45)
  | 6 => (baseRank_115_56,tailRank_115_56)
  | 7 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_115_57,tailRank_115_57)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_115_57.symm
  | 1, _ => rank_eq_115_57.symm
  | 2, _ => rank_eq_119_54.symm
  | 3, _ => rank_eq_115_56.symm
  | 4, _ => rank_eq_98_47.symm
  | 5, _ => rank_eq_98_45.symm
  | 6, _ => rank_eq_115_56.symm
  | 7, _ => rank_eq_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1072797, 228334661, 80117575, 57690178819)
  | 1 => (1055687, 222038181, 78808660, 55373039959)
  | 2 => (1047255, 211738505, 80358190, 50394691655)
  | 3 => (1010610, 205946700, 75337812, 49609940310)
  | 4 => (506688, 75482576, 31953560, 13089946064)
  | 5 => (536544, 83448531, 33819246, 15176709459)
  | 6 => (719910, 115829700, 53105722, 21498668910)
  | 7 => (443674, 70356858, 24471128, 13259879556)
  | _ => (1072797, 228334661, 80117575, 57690178819)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_370_115_57.symm
  | 1, _ => scalarA_365_115_57.symm
  | 2, _ => scalarA_347_119_54.symm
  | 3, _ => scalarA_352_115_56.symm
  | 4, _ => scalarA_251_98_47.symm
  | 5, _ => scalarA_264_98_45.symm
  | 6, _ => scalarA_267_115_56.symm
  | 7, _ => scalarA_276_85_42.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 8 book 151 2030 hMaxLo (383, 122, 58, 2350000) 8 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_8_3_1

namespace block2030_9_3_1
def book : Nat → BankSpec
  | 0 => ⟨368, 122, 58, 2350000, 1590⟩
  | 1 => ⟨360, 118, 57, 2350000, 2078⟩
  | 2 => ⟨336, 122, 55, 2350000, 2458⟩
  | 3 => ⟨275, 112, 54, 2350000, 1987⟩
  | 4 => ⟨275, 118, 57, 2350000, 1993⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨368, 122, 58, 2350000, 1590⟩
theorem valid : ∀ i : Fin 6, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 362, 13, 1179636, 1281229, 39546320632, 31689157662, 0⟩, ⟨1, 352, 12, 1281230, 1374686, 0, 0, 0⟩, ⟨2, 342, 12, 1374687, 1483319, 2319005777, 0, 0⟩, ⟨3, 279, 9, 1483320, 1642753, 40602896293, 37755101029, 0⟩, ⟨4, 279, 8, 1642754, 1887523, 115467944581, 111742624315, 0⟩, ⟨4, 267, 6, 1887524, 2237831, 219791150090, 217773726489, 0⟩, ⟨5, 225, 2, 2237832, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_58,tailRank_122_58)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_122_55,tailRank_122_55)
  | 3 => (baseRank_112_54,tailRank_112_54)
  | 4 => (baseRank_118_57,tailRank_118_57)
  | 5 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_122_58,tailRank_122_58)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_58.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_122_55.symm
  | 3, _ => rank_eq_112_54.symm
  | 4, _ => rank_eq_118_57.symm
  | 5, _ => rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1181180, 252132075, 93304370, 63534955055)
  | 1 => (1085992, 226435625, 83047184, 55791946293)
  | 2 => (1051008, 207394152, 82476576, 47934847912)
  | 3 => (713900, 117271055, 51396510, 22335623805)
  | 4 => (780332, 129235745, 59065199, 24698377133)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1181180, 252132075, 93304370, 63534955055)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_368_122_58.symm
  | 1, _ => scalarA_360_118_57.symm
  | 2, _ => scalarA_336_122_55.symm
  | 3, _ => scalarA_275_112_54.symm
  | 4, _ => scalarA_275_118_57.symm
  | 5, _ => scalarA_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_119_57,tailRank_119_57)
  | 1 => (baseRank_115_56,tailRank_115_56)
  | 2 => (baseRank_119_54,tailRank_119_54)
  | 3 => (baseRank_109_53,tailRank_109_53)
  | 4 => (baseRank_115_56,tailRank_115_56)
  | 5 => (baseRank_85_42,tailRank_85_42)
  | _ => (baseRank_119_57,tailRank_119_57)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_119_57.symm
  | 1, _ => rank_eq_115_56.symm
  | 2, _ => rank_eq_119_54.symm
  | 3, _ => rank_eq_109_53.symm
  | 4, _ => rank_eq_115_56.symm
  | 5, _ => rank_eq_85_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098027, 228646005, 84625132, 56208609303)
  | 1 => (1007190, 204742860, 75076258, 49186188630)
  | 2 => (974655, 187236005, 74632690, 42122683955)
  | 3 => (654075, 104025114, 45824328, 19172566512)
  | 4 => (716490, 114916560, 52844168, 21254860530)
  | 5 => (441782, 69834666, 24364230, 13115754564)
  | _ => (1098027, 228646005, 84625132, 56208609303)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_359_119_57.symm
  | 1, _ => scalarA_351_115_56.symm
  | 2, _ => scalarA_327_119_54.symm
  | 3, _ => scalarA_266_109_53.symm
  | 4, _ => scalarA_266_115_56.symm
  | 5, _ => scalarA_275_85_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 6 book 151 2030 hMaxLo (383, 122, 58, 2350000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_9_3_1

end Koala7000.Anchor25QCert
