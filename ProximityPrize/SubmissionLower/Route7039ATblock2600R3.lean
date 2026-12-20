import ProximityPrize.SubmissionLower.AnchorRankGroup9
import ProximityPrize.SubmissionLower.AnchorRankGroup7
import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup45
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup38
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup34
import ProximityPrize.SubmissionLower.AnchorRankGroup32
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup25
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup21
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.RouteStats7039AG5
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2600_5_3
def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨259, 70, 34, 3200000, 2329⟩
  | 2 => ⟨191, 55, 25, 3200000, 2246⟩
  | 3 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 234, 10, 655352, 729619, 0, 0, 0⟩, ⟨1, 225, 9, 729620, 825144, 3358251750, 2663779650, 0⟩, ⟨0, 238, 9, 825145, 934511, 33815556418, 33000058868, 0⟩, ⟨0, 243, 9, 934512, 1043158, 0, 0, 0⟩, ⟨2, 173, 6, 1043159, 1220660, 0, 0, 0⟩, ⟨3, 181, 6, 1220661, 1452393, 49682448567, 49377965844, 0⟩, ⟨3, 138, 1, 1452394, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36,tailRank_73_36)
  | 1 => (baseRank_70_34,tailRank_70_34)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | 3 => (baseRank_66_30,tailRank_66_30)
  | _ => (baseRank_73_36,tailRank_73_36)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_70_34.symm
  | 2, _ => rank_eq_55_25.symm
  | 3, _ => rank_eq_66_30.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (291375, 42692265, 13265280, 7515886035)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | 3 => (182373, 20314517, 7742746, 2664654197)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_73_36.symm
  | 1, _ => scalarA_259_70_34.symm
  | 2, _ => scalarA_191_55_25.symm
  | 3, _ => scalarA_191_66_30.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_35,tailRank_70_35)
  | 1 => (baseRank_67_33,tailRank_67_33)
  | 2 => (baseRank_52_24,tailRank_52_24)
  | 3 => (baseRank_63_29,tailRank_63_29)
  | _ => (baseRank_70_35,tailRank_70_35)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_70_35.symm
  | 1, _ => rank_eq_67_33.symm
  | 2, _ => rank_eq_52_24.symm
  | 3, _ => rank_eq_63_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (298080, 44423100, 13582380, 7966523340)
  | 1 => (263585, 37772385, 11493615, 6516602435)
  | 2 => (116725, 12328625, 3928500, 1561392625)
  | 3 => (163275, 17663275, 6625915, 2254212275)
  | _ => (298080, 44423100, 13582380, 7966523340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_264_70_35.symm
  | 1, _ => scalarA_254_67_33.symm
  | 2, _ => scalarA_186_52_24.symm
  | 3, _ => scalarA_186_63_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 391 2600 hMaxLo (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_5_3
namespace block2600_6_3
def book : Nat → BankSpec
  | 0 => ⟨309, 84, 41, 3200000, 2393⟩
  | 1 => ⟨274, 79, 36, 3200000, 2353⟩
  | 2 => ⟨259, 74, 36, 3200000, 2333⟩
  | 3 => ⟨269, 77, 38, 3200000, 2346⟩
  | 4 => ⟨217, 63, 28, 3200000, 2280⟩
  | 5 => ⟨191, 60, 27, 3200000, 2251⟩
  | 6 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨309, 84, 41, 3200000, 2393⟩
theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 276, 11, 786423, 888090, 620239386, 0, 0⟩, ⟨0, 278, 11, 888091, 908141, 0, 0, 0⟩, ⟨0, 273, 10, 908142, 935545, 18476738280, 17179542765, 0⟩, ⟨3, 242, 9, 935546, 1022738, 12980230841, 12117464089, 0⟩, ⟨1, 251, 9, 1022739, 1125783, 50349619374, 49398264057, 0⟩, ⟨5, 176, 6, 1125784, 1295678, 19186586115, 18940493358, 0⟩, ⟨5, 183, 6, 1295679, 1528876, 0, 0, 0⟩, ⟨6, 157, 2, 1528877, 2997654, 258313323899, 258171664771, 0⟩, ⟨6, 219, 3, 2997655, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_41,tailRank_84_41)
  | 1 => (baseRank_79_36,tailRank_79_36)
  | 2 => (baseRank_74_36,tailRank_74_36)
  | 3 => (baseRank_77_38,tailRank_77_38)
  | 4 => (baseRank_63_28,tailRank_63_28)
  | 5 => (baseRank_60_27,tailRank_60_27)
  | 6 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_84_41,tailRank_84_41)
private theorem hyT : ∀ i, i < 7 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_41.symm
  | 1, _ => rank_eq_79_36.symm
  | 2, _ => rank_eq_74_36.symm
  | 3, _ => rank_eq_77_38.symm
  | 4, _ => rank_eq_63_28.symm
  | 5, _ => rank_eq_60_27.symm
  | 6, _ => rank_eq_71_32.symm
  | k + 7, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (495264, 86634086, 27077120, 18194899954)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (321789, 47451131, 15469885, 8369284079)
  | 3 => (361140, 55322540, 18072860, 10134431840)
  | 4 => (194706, 24099348, 7916188, 3564468474)
  | 5 => (154224, 16964878, 5963048, 2215853066)
  | 6 => (206580, 23247400, 9406804, 3060776620)
  | _ => (495264, 86634086, 27077120, 18194899954)
private theorem hyS : ∀ i, i < 7 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_309_84_41.symm
  | 1, _ => scalarA_274_79_36.symm
  | 2, _ => scalarA_259_74_36.symm
  | 3, _ => scalarA_269_77_38.symm
  | 4, _ => scalarA_217_63_28.symm
  | 5, _ => scalarA_191_60_27.symm
  | 6, _ => scalarA_191_71_32.symm
  | k + 7, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_81_40,tailRank_81_40)
  | 1 => (baseRank_76_35,tailRank_76_35)
  | 2 => (baseRank_71_35,tailRank_71_35)
  | 3 => (baseRank_74_37,tailRank_74_37)
  | 4 => (baseRank_60_27,tailRank_60_27)
  | 5 => (baseRank_57_26,tailRank_57_26)
  | 6 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_81_40,tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 7) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_81_40.symm
  | 1, _ => rank_eq_76_35.symm
  | 2, _ => rank_eq_71_35.symm
  | 3, _ => rank_eq_74_37.symm
  | 4, _ => rank_eq_60_27.symm
  | 5, _ => rank_eq_57_26.symm
  | 6, _ => rank_eq_68_31.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (453747, 77684012, 23932643, 15990246328)
  | 1 => (349272, 53245962, 17204418, 9714755358)
  | 2 => (291042, 41835012, 13431888, 7203566778)
  | 3 => (327788, 48994559, 15770399, 8770075879)
  | 4 => (173264, 20801438, 6718208, 2989552986)
  | 5 => (136080, 14463504, 5005278, 1828469664)
  | 6 => (184832, 20114160, 8069984, 2563658448)
  | _ => (453747, 77684012, 23932643, 15990246328)
private theorem hpS : ∀ i, decide (i < 7) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_303_81_40.symm
  | 1, _ => scalarA_268_76_35.symm
  | 2, _ => scalarA_253_71_35.symm
  | 3, _ => scalarA_263_74_37.symm
  | 4, _ => scalarA_211_60_27.symm
  | 5, _ => scalarA_185_57_26.symm
  | 6, _ => scalarA_185_68_31.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 7 book 391 2600 hMaxLo (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 7)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_6_3
namespace block2600_10_3
def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 322, 11, 1310707, 1430999, 0, 0, 0⟩, ⟨0, 316, 10, 1431000, 1519248, 0, 0, 0⟩, ⟨1, 191, 6, 1519249, 1735260, 8795971754, 8466066739, 0⟩, ⟨1, 189, 5, 1735261, 2062385, 51980100499, 51695949734, 0⟩, ⟨1, 174, 3, 2062386, 2760659, 148373987720, 148191904861, 0⟩, ⟨1, 174, 2, 2760660, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54,tailRank_109_54)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_109_54,tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_323_109_54.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53,tailRank_106_53)
  | 1 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_106_53,tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761076, 138568563, 52241517, 29733672699)
  | 1 => (179968, 19221616, 7851040, 2399870544)
  | _ => (761076, 138568563, 52241517, 29733672699)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_313_106_53.symm
  | 1, _ => scalarA_181_68_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2600 hMaxLo (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_10_3
namespace block2600_11_3
def book : Nat → BankSpec
  | 0 => ⟨305, 109, 50, 4200000, 1514⟩
  | 1 => ⟨259, 101, 48, 3200000, 2360⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 109, 50, 4200000, 1514⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 309, 10, 1441778, 1619426, 0, 0, 0⟩, ⟨1, 266, 8, 1619427, 1909908, 6304253379, 5133662355, 0⟩, ⟨2, 195, 5, 1909909, 2331906, 0, 0, 0⟩, ⟨2, 149, 1, 2331907, 5235398, 264563067610, 264477686408, 0⟩, ⟨2, 157, 1, 5235399, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_50,tailRank_109_50)
  | 1 => (baseRank_101_48,tailRank_101_48)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_109_50,tailRank_109_50)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_50.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (769590, 137543430, 54043510, 28836601560)
  | 1 => (554337, 85197672, 36019949, 15243875010)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (769590, 137543430, 54043510, 28836601560)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_109_50.symm
  | 1, _ => scalarA_259_101_48.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_49,tailRank_106_49)
  | 1 => (baseRank_98_47,tailRank_98_47)
  | 2 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_106_49,tailRank_106_49)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_49.symm
  | 1, _ => rank_eq_98_47.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701800, 121053975, 47933200, 24476344375)
  | 1 => (499200, 73610576, 31465952, 12621941072)
  | 2 => (178752, 19001520, 7796304, 2360033168)
  | _ => (701800, 121053975, 47933200, 24476344375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_294_106_49.symm
  | 1, _ => scalarA_248_98_47.symm
  | 2, _ => scalarA_180_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2600 hMaxLo (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2600_11_3

end Koala7000.Anchor25QCert
