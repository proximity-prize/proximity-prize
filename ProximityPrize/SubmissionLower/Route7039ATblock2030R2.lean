import ProximityPrize.SubmissionLower.AnchorRankGroup6
import ProximityPrize.SubmissionLower.AnchorRankGroup43
import ProximityPrize.SubmissionLower.AnchorRankGroup42
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorRankGroup40
import ProximityPrize.SubmissionLower.AnchorRankGroup2
import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7039AG10
import ProximityPrize.SubmissionLower.RouteStats7039AG6
import ProximityPrize.SubmissionLower.RouteStats7039AG7
import ProximityPrize.SubmissionLower.RouteStats7039AG8
import ProximityPrize.SubmissionLower.RouteStats7039AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2030_4_2
def book : Nat → BankSpec
  | 0 => ⟨323, 97, 48, 4200000, 1520⟩
  | 1 => ⟨287, 83, 38, 3200000, 2370⟩
  | 2 => ⟨239, 75, 34, 3200000, 2314⟩
  | 3 => ⟨217, 68, 31, 3200000, 2285⟩
  | 4 => ⟨191, 66, 30, 3200000, 2257⟩
  | _ => ⟨323, 97, 48, 4200000, 1520⟩
theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 293, 18, 526312, 576601, 0, 0, 1⟩, ⟨1, 257, 15, 576602, 633388, 0, 0, 2⟩, ⟨2, 217, 12, 633389, 723541, 0, 0, 2⟩, ⟨2, 223, 12, 723542, 804195, 0, 0, 2⟩, ⟨4, 185, 10, 804196, 933832, 10501169670, 10011425706, 0⟩, ⟨4, 181, 8, 933833, 1115725, 43816642278, 43430990523, 0⟩, ⟨4, 135, 1, 1115726, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_48,tailRank_97_48)
  | 1 => (baseRank_83_38,tailRank_83_38)
  | 2 => (baseRank_75_34,tailRank_75_34)
  | 3 => (baseRank_68_31,tailRank_68_31)
  | 4 => (baseRank_66_30,tailRank_66_30)
  | _ => (baseRank_97_48,tailRank_97_48)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_97_48.symm
  | 1, _ => rank_eq_83_38.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_68_31.symm
  | 4, _ => rank_eq_66_30.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674975, 124876500, 42535675, 27509869100)
  | 1 => (442221, 72363083, 23775518, 14147143439)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (223744, 27954928, 9821536, 4146890448)
  | 4 => (182373, 20314517, 7742746, 2664654197)
  | _ => (674975, 124876500, 42535675, 27509869100)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_323_97_48.symm
  | 1, _ => scalarA_287_83_38.symm
  | 2, _ => scalarA_239_75_34.symm
  | 3, _ => scalarA_217_68_31.symm
  | 4, _ => scalarA_191_66_30.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_95_47,tailRank_95_47)
  | 1 => (baseRank_81_37,tailRank_81_37)
  | 2 => (baseRank_73_33,tailRank_73_33)
  | 3 => (baseRank_66_30,tailRank_66_30)
  | 4 => (baseRank_64_29,tailRank_64_29)
  | _ => (baseRank_95_47,tailRank_95_47)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_95_47.symm
  | 1, _ => rank_eq_81_37.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_66_30.symm
  | 4, _ => rank_eq_64_29.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (640920, 116987696, 39562992, 25445102984)
  | 1 => (416385, 67103250, 21847321, 12931477140)
  | 2 => (278103, 37587816, 13104399, 6035401064)
  | 3 => (207607, 25424402, 8844858, 3700421578)
  | 4 => (168480, 18349830, 6935640, 2355560730)
  | _ => (640920, 116987696, 39562992, 25445102984)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_319_95_47.symm
  | 1, _ => scalarA_283_81_37.symm
  | 2, _ => scalarA_235_73_33.symm
  | 3, _ => scalarA_213_66_30.symm
  | 4, _ => scalarA_187_64_29.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 5 book 391 2030 hMaxLo (323, 109, 54, 4200000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_4_2

namespace block2030_5_2
def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 290, 16, 657383, 769844, 0, 0, 2⟩, ⟨0, 293, 16, 769845, 831078, 8460093261, 5637667416, 0⟩, ⟨1, 184, 10, 831079, 898630, 23656232234, 23110294111, 0⟩, ⟨1, 183, 9, 898631, 1014952, 11259631635, 10794393687, 0⟩, ⟨1, 192, 9, 1014953, 1188621, 30958730016, 30450705393, 0⟩, ⟨1, 140, 1, 1188622, 4034124, 326806270165, 326714181251, 0⟩, ⟨1, 148, 1, 4034125, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47,tailRank_100_47)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_100_47,tailRank_100_47)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_100_47.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_46,tailRank_98_46)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_98_46,tailRank_98_46)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_98_46.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (627732, 109018615, 39796874, 22386001723)
  | 1 => (190320, 20850544, 8419488, 2673187712)
  | _ => (627732, 109018615, 39796874, 22386001723)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_300_98_46.symm
  | 1, _ => scalarA_186_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2030 hMaxLo (323, 109, 54, 4200000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_5_2

namespace block2030_6_2
def book : Nat → BankSpec
  | 0 => ⟨306, 99, 47, 3200000, 2405⟩
  | 1 => ⟨289, 101, 45, 3200000, 2390⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨306, 99, 47, 3200000, 2405⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 299, 16, 788454, 894979, 15013564683, 12139280316, 0⟩, ⟨1, 279, 14, 894980, 951301, 0, 0, 0⟩, ⟨2, 187, 9, 951302, 1082450, 18373185891, 17888905044, 0⟩, ⟨2, 188, 8, 1082451, 1276501, 21637335921, 21212212044, 0⟩, ⟨2, 191, 7, 1276502, 1564780, 42235846841, 41852202715, 0⟩, ⟨2, 137, 1, 1564781, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_47,tailRank_99_47)
  | 1 => (baseRank_101_45,tailRank_101_45)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_99_47,tailRank_99_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_99_47.symm
  | 1, _ => rank_eq_101_45.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (655080, 115898704, 41993128, 24263804072)
  | 1 => (627969, 106011830, 40786429, 21038027780)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (655080, 115898704, 41993128, 24263804072)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_306_99_47.symm
  | 1, _ => scalarA_289_101_45.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_46,tailRank_97_46)
  | 1 => (baseRank_99_44,tailRank_99_44)
  | 2 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_97_46,tailRank_97_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_97_46.symm
  | 1, _ => rank_eq_99_44.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (617110, 107031314, 38755918, 21968006424)
  | 1 => (590940, 97702080, 37609110, 18987887100)
  | 2 => (189072, 20618416, 8362544, 2630011904)
  | _ => (617110, 107031314, 38755918, 21968006424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_300_97_46.symm
  | 1, _ => scalarA_283_99_44.symm
  | 2, _ => scalarA_185_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2030 hMaxLo (323, 109, 54, 4200000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_6_2

namespace block2030_7_2
def book : Nat → BankSpec
  | 0 => ⟨305, 106, 53, 4200000, 1500⟩
  | 1 => ⟨259, 101, 48, 3200000, 2360⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨305, 106, 53, 4200000, 1500⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 303, 15, 919525, 1007686, 0, 0, 0⟩, ⟨1, 266, 13, 1007687, 1141544, 45047870189, 43085145859, 0⟩, ⟨2, 192, 8, 1141545, 1347440, 29288495739, 28846470381, 0⟩, ⟨2, 195, 7, 1347441, 1641089, 51215012160, 50816485695, 0⟩, ⟨2, 152, 1, 1641090, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53,tailRank_106_53)
  | 1 => (baseRank_101_48,tailRank_101_48)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_106_53,tailRank_106_53)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (737748, 131348547, 50596821, 27498955275)
  | 1 => (554337, 85197672, 36019949, 15243875010)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (737748, 131348547, 50596821, 27498955275)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_305_106_53.symm
  | 1, _ => scalarA_259_101_48.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52,tailRank_104_52)
  | 1 => (baseRank_99_47,tailRank_99_47)
  | 2 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_104_52,tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_99_47.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693823, 120761719, 46676994, 24708022989)
  | 1 => (517704, 77502112, 32959576, 13498585688)
  | 2 => (187824, 20387536, 8305600, 2587299104)
  | _ => (693823, 120761719, 46676994, 24708022989)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_298_104_52.symm
  | 1, _ => scalarA_252_99_47.symm
  | 2, _ => scalarA_184_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2030 hMaxLo (323, 109, 54, 4200000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_7_2
namespace block2030_8_2
def book : Nat → BankSpec
  | 0 => ⟨289, 100, 48, 3200000, 2389⟩
  | 1 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨289, 100, 48, 3200000, 2389⟩
theorem valid : ∀ i : Fin 2, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 289, 13, 1050596, 1126291, 123795948497, 121536942670, 0⟩, ⟨1, 190, 8, 1126292, 1287767, 23214915726, 22781578713, 0⟩, ⟨1, 191, 7, 1287768, 1539098, 39583046841, 39199731828, 0⟩, ⟨1, 182, 5, 1539099, 1877947, 118655312890, 118367809460, 0⟩, ⟨1, 137, 1, 1877948, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_48,tailRank_100_48)
  | 1 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_100_48,tailRank_100_48)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_48.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (623280, 105082411, 40291622, 20842890929)
  | 1 => (206580, 23247400, 9406804, 3060776620)
  | _ => (623280, 105082411, 40291622, 20842890929)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_289_100_48.symm
  | 1, _ => scalarA_191_71_32.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_47,tailRank_98_47)
  | 1 => (baseRank_69_31,tailRank_69_31)
  | _ => (baseRank_98_47,tailRank_98_47)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_98_47.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (581568, 95438096, 36829640, 18413701904)
  | 1 => (186576, 20157904, 8248656, 2545046816)
  | _ => (581568, 95438096, 36829640, 18413701904)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_281_98_47.symm
  | 1, _ => scalarA_183_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 2 book 391 2030 hMaxLo (323, 109, 54, 4200000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_8_2

end Koala7000.Anchor25QCert
