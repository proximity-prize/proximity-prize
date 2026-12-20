import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG10
import ProximityPrize.SubmissionLower.RouteStats7044AG11
import ProximityPrize.SubmissionLower.RouteStats7044AG12
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8
import ProximityPrize.SubmissionLower.RouteStats7044AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block1760_4_2_1
def book : Nat → BankSpec
  | 0 => ⟨379, 113, 56, 2350000, 492⟩
  | 1 => ⟨355, 103, 47, 2350000, 2458⟩
  | 2 => ⟨300, 92, 43, 2350000, 2947⟩
  | 3 => ⟨306, 99, 47, 2350000, 2405⟩
  | 4 => ⟨223, 77, 35, 2350000, 2300⟩
  | 5 => ⟨239, 88, 40, 2350000, 2327⟩
  | 6 => ⟨223, 83, 38, 2350000, 2306⟩
  | 7 => ⟨275, 118, 57, 2350000, 1993⟩
  | 8 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨379, 113, 56, 2350000, 492⟩
theorem valid : ∀ i : Fin 9, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 347, 21, 526042, 588395, 0, 0, 1⟩, ⟨1, 326, 19, 588396, 655782, 0, 0, 2⟩, ⟨2, 277, 15, 655783, 731917, 0, 0, 2⟩, ⟨3, 291, 16, 731918, 775309, 0, 0, 2⟩, ⟨4, 216, 12, 775310, 837732, 960909670, 0, 0⟩, ⟨5, 237, 13, 837733, 896966, 26148108619, 23765196477, 0⟩, ⟨6, 219, 11, 896967, 981165, 4412791437, 2896415889, 0⟩, ⟨7, 288, 15, 981166, 1093721, 23432859953, 18428235906, 0⟩, ⟨8, 214, 2, 1093722, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_113_56,tailRank_113_56)
  | 1 => (baseRank_103_47,tailRank_103_47)
  | 2 => (baseRank_92_43,tailRank_92_43)
  | 3 => (baseRank_99_47,tailRank_99_47)
  | 4 => (baseRank_77_35,tailRank_77_35)
  | 5 => (baseRank_88_40,tailRank_88_40)
  | 6 => (baseRank_83_38,tailRank_83_38)
  | 7 => (baseRank_118_57,tailRank_118_57)
  | 8 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_113_56,tailRank_113_56)
private theorem hyT : ∀ i, i < 9 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_113_56.symm
  | 1, _ => rank_eq_103_47.symm
  | 2, _ => rank_eq_92_43.symm
  | 3, _ => rank_eq_99_47.symm
  | 4, _ => rank_eq_77_35.symm
  | 5, _ => rank_eq_88_40.symm
  | 6, _ => rank_eq_83_38.symm
  | 7, _ => rank_eq_118_57.symm
  | 8, _ => rank_eq_88_43.symm
  | k + 9, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1069491, 231971000, 78568743, 59934952268)
  | 1 => (833112, 168697200, 55607664, 40788904968)
  | 2 => (561000, 96646550, 33436150, 19793054050)
  | 3 => (655080, 115898704, 41993128, 24263804072)
  | 4 => (287154, 37342662, 14233842, 5717048316)
  | 5 => (393764, 55376076, 22267756, 9114865144)
  | 6 => (327405, 43027595, 17461470, 6612745295)
  | 7 => (780332, 129235745, 59065199, 24698377133)
  | 8 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1069491, 231971000, 78568743, 59934952268)
private theorem hyS : ∀ i, i < 9 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_379_113_56.symm
  | 1, _ => scalarA_355_103_47.symm
  | 2, _ => scalarA_300_92_43.symm
  | 3, _ => scalarA_306_99_47.symm
  | 4, _ => scalarA_223_77_35.symm
  | 5, _ => scalarA_239_88_40.symm
  | 6, _ => scalarA_223_83_38.symm
  | 7, _ => scalarA_275_118_57.symm
  | 8, _ => scalarA_284_88_43.symm
  | k + 9, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_111_55,tailRank_111_55)
  | 1 => (baseRank_101_46,tailRank_101_46)
  | 2 => (baseRank_90_42,tailRank_90_42)
  | 3 => (baseRank_97_46,tailRank_97_46)
  | 4 => (baseRank_75_34,tailRank_75_34)
  | 5 => (baseRank_86_39,tailRank_86_39)
  | 6 => (baseRank_81_37,tailRank_81_37)
  | 7 => (baseRank_116_56,tailRank_116_56)
  | 8 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_111_55,tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 9) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_111_55.symm
  | 1, _ => rank_eq_101_46.symm
  | 2, _ => rank_eq_90_42.symm
  | 3, _ => rank_eq_97_46.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_86_39.symm
  | 6, _ => rank_eq_81_37.symm
  | 7, _ => rank_eq_116_56.symm
  | 8, _ => rank_eq_86_42.symm
  | k + 9, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023036, 219359560, 73836280, 56063620340)
  | 1 => (793548, 158718812, 51939136, 37933044632)
  | 2 => (530964, 90156423, 30960258, 18211881891)
  | 3 => (621998, 108505046, 39070818, 22412337844)
  | 4 => (268275, 34223315, 12952030, 5143645885)
  | 5 => (370560, 51195680, 20478300, 8283274400)
  | 6 => (306945, 39579090, 15975257, 5971804500)
  | 7 => (744078, 121391342, 55368546, 22858433132)
  | 8 => (460530, 74063415, 25697488, 14158940025)
  | _ => (1023036, 219359560, 73836280, 56063620340)
private theorem hpS : ∀ i, decide (i < 9) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_375_111_55.symm
  | 1, _ => scalarA_351_101_46.symm
  | 2, _ => scalarA_296_90_42.symm
  | 3, _ => scalarA_302_97_46.symm
  | 4, _ => scalarA_219_75_34.symm
  | 5, _ => scalarA_235_86_39.symm
  | 6, _ => scalarA_219_81_37.symm
  | 7, _ => scalarA_271_116_56.symm
  | 8, _ => scalarA_280_86_42.symm
  | k + 9, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 9 book 151 1760 hMaxLo (383, 122, 58, 2350000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 9)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block1760_4_2_1

namespace block1760_5_2_1
def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨223, 83, 38, 2350000, 2306⟩
  | 2 => ⟨191, 71, 32, 2350000, 2262⟩
  | 3 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 290, 16, 657113, 754148, 0, 0, 2⟩, ⟨0, 291, 16, 754149, 781223, 1079938172, 0, 0⟩, ⟨0, 294, 16, 781224, 817866, 8455228833, 3394580778, 0⟩, ⟨0, 298, 16, 817867, 859144, 17489102734, 12269849757, 0⟩, ⟨0, 301, 16, 859145, 884428, 24296283472, 18558677413, 0⟩, ⟨1, 217, 11, 884429, 911240, 49922645295, 48673141898, 0⟩, ⟨1, 219, 11, 911241, 972707, 3002130767, 1465555294, 0⟩, ⟨1, 225, 11, 972708, 1072477, 15048557744, 14615591590, 0⟩, ⟨1, 225, 10, 1072478, 1203029, 4681359532, 3427502271, 0⟩, ⟨2, 152, 2, 1203030, 2344370, 220293538795, 220136813438, 0⟩, ⟨3, 253, 3, 2344371, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47,tailRank_100_47)
  | 1 => (baseRank_83_38,tailRank_83_38)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | 3 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_100_47,tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_83_38.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_88_43.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (327405, 43027595, 17461470, 6612745295)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | 3 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_100_47.symm
  | 1, _ => scalarA_223_83_38.symm
  | 2, _ => scalarA_191_71_32.symm
  | 3, _ => scalarA_284_88_43.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_46,tailRank_98_46)
  | 1 => (baseRank_81_37,tailRank_81_37)
  | 2 => (baseRank_69_31,tailRank_69_31)
  | 3 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_98_46,tailRank_98_46)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_98_46.symm
  | 1, _ => rank_eq_81_37.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_86_42.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (627732, 109018615, 39796874, 22386001723)
  | 1 => (305235, 39204600, 15883506, 5889791190)
  | 2 => (190320, 20850544, 8419488, 2673187712)
  | 3 => (458595, 73521615, 25586892, 14007236025)
  | _ => (627732, 109018615, 39796874, 22386001723)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_300_98_46.symm
  | 1, _ => scalarA_218_81_37.symm
  | 2, _ => scalarA_186_69_31.symm
  | 3, _ => scalarA_279_86_42.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 151 1760 hMaxLo (383, 122, 58, 2350000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block1760_5_2_1

namespace block1760_6_2_1
def book : Nat → BankSpec
  | 0 => ⟨346, 118, 57, 2350000, 2064⟩
  | 1 => ⟨355, 122, 55, 2350000, 2477⟩
  | 2 => ⟨320, 118, 54, 2350000, 2438⟩
  | 3 => ⟨336, 122, 55, 2350000, 2458⟩
  | 4 => ⟨275, 118, 57, 2350000, 1993⟩
  | 5 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨346, 118, 57, 2350000, 2064⟩
theorem valid : ∀ i : Fin 6, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 347, 19, 788184, 892188, 2002892568, 0, 0⟩, ⟨1, 349, 18, 892189, 905144, 88849934644, 73108360443, 0⟩, ⟨2, 315, 16, 905145, 946690, 0, 0, 0⟩, ⟨3, 340, 17, 946691, 1038550, 0, 0, 0⟩, ⟨4, 280, 13, 1038551, 1142275, 150797681387, 140005257251, 0⟩, ⟨4, 290, 13, 1142276, 1301014, 46450985547, 42048642554, 0⟩, ⟨4, 245, 6, 1301015, 1588581, 546728814947, 544875025490, 0⟩, ⟨5, 255, 3, 1588582, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_57,tailRank_118_57)
  | 1 => (baseRank_122_55,tailRank_122_55)
  | 2 => (baseRank_118_54,tailRank_118_54)
  | 3 => (baseRank_122_55,tailRank_122_55)
  | 4 => (baseRank_118_57,tailRank_118_57)
  | 5 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_118_57,tailRank_118_57)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => rank_eq_122_55.symm
  | 2, _ => rank_eq_118_54.symm
  | 3, _ => rank_eq_122_55.symm
  | 4, _ => rank_eq_118_57.symm
  | 5, _ => rank_eq_88_43.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035648, 208639021, 79097210, 49500028689)
  | 1 => (1123360, 232427944, 88323788, 56598710504)
  | 2 => (936650, 176415525, 71129960, 38866888775)
  | 3 => (1051008, 207394152, 82476576, 47934847912)
  | 4 => (780332, 129235745, 59065199, 24698377133)
  | 5 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1035648, 208639021, 79097210, 49500028689)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_346_118_57.symm
  | 1, _ => scalarA_355_122_55.symm
  | 2, _ => scalarA_320_118_54.symm
  | 3, _ => scalarA_336_122_55.symm
  | 4, _ => scalarA_275_118_57.symm
  | 5, _ => scalarA_284_88_43.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56,tailRank_116_56)
  | 1 => (baseRank_120_54,tailRank_120_54)
  | 2 => (baseRank_116_53,tailRank_116_53)
  | 3 => (baseRank_120_54,tailRank_120_54)
  | 4 => (baseRank_116_56,tailRank_116_56)
  | 5 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_116_56,tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => rank_eq_120_54.symm
  | 2, _ => rank_eq_116_53.symm
  | 3, _ => rank_eq_120_54.symm
  | 4, _ => rank_eq_116_56.symm
  | 5, _ => rank_eq_86_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (983991, 194804720, 73872000, 45418092290)
  | 1 => (1068650, 217385520, 82626940, 52043321330)
  | 2 => (888192, 164194272, 66290949, 35500413600)
  | 3 => (998635, 193580420, 77062315, 43947486880)
  | 4 => (737124, 119510285, 54832214, 22349605475)
  | 5 => (456660, 72981750, 25476296, 13856613690)
  | _ => (983991, 194804720, 73872000, 45418092290)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_340_116_56.symm
  | 1, _ => scalarA_349_120_54.symm
  | 2, _ => scalarA_314_116_53.symm
  | 3, _ => scalarA_330_120_54.symm
  | 4, _ => scalarA_269_116_56.symm
  | 5, _ => scalarA_278_86_42.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 6 book 151 1760 hMaxLo (383, 122, 58, 2350000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block1760_6_2_1

namespace block1760_7_2_1
def book : Nat → BankSpec
  | 0 => ⟨336, 122, 55, 2350000, 2458⟩
  | 1 => ⟨275, 118, 57, 2350000, 1993⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨336, 122, 55, 2350000, 2458⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 340, 17, 919255, 1030414, 0, 0, 0⟩, ⟨1, 293, 15, 1030415, 1124541, 0, 0, 0⟩, ⟨1, 289, 13, 1124542, 1282920, 32770460262, 28326366535, 0⟩, ⟨1, 294, 12, 1282921, 1485688, 5294480928, 1165307215, 0⟩, ⟨1, 226, 3, 1485689, 2481602, 793853018109, 793044832070, 0⟩, ⟨2, 257, 3, 2481603, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_55,tailRank_122_55)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_122_55,tailRank_122_55)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_55.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1051008, 207394152, 82476576, 47934847912)
  | 1 => (780332, 129235745, 59065199, 24698377133)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (1051008, 207394152, 82476576, 47934847912)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_336_122_55.symm
  | 1, _ => scalarA_275_118_57.symm
  | 2, _ => scalarA_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_120_54,tailRank_120_54)
  | 1 => (baseRank_116_56,tailRank_116_56)
  | 2 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_120_54,tailRank_120_54)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_120_54.symm
  | 1, _ => rank_eq_116_56.symm
  | 2, _ => rank_eq_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (994950, 192364370, 76769440, 43546190380)
  | 1 => (733647, 118574972, 54564048, 22098006278)
  | 2 => (454725, 72443820, 25365700, 13707069150)
  | _ => (994950, 192364370, 76769440, 43546190380)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_329_120_54.symm
  | 1, _ => scalarA_268_116_56.symm
  | 2, _ => scalarA_277_86_42.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 151 1760 hMaxLo (383, 122, 58, 2350000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block1760_7_2_1

end Koala7000.Anchor25QCert
