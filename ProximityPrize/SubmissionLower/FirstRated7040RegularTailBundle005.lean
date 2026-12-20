import ProximityPrize.SubmissionLower.FirstRated7040RegularTailBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCore
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 11, 259538, 536010, 9766517922, 7271320518, 0⟩, ⟨1, 195, 8, 536011, 677822, 35950378059, 35302007187, 0⟩, ⟨2, 199, 8, 677823, 831704, 0, 0, 0⟩, ⟨1, 207, 8, 831705, 994054, 0, 0, 0⟩, ⟨2, 190, 5, 994055, 1333991, 103573436222, 102969701583, 0⟩, ⟨2, 216, 2, 1333992, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (523761, 89337094, 30189726, 18155662966)
  | 1 => (267300, 36271840, 12258620, 5865220900)
  | 2 => (267300, 36271840, 12258620, 5865220900)
  | _ => (523761, 89337094, 30189726, 18155662966)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_237_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268883⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 10, 390609, 658124, 87003900974, 85365793222, 0⟩, ⟨1, 198, 8, 658125, 796625, 0, 0, 0⟩, ⟨2, 205, 8, 796626, 949020, 0, 0, 0⟩, ⟨3, 207, 8, 949021, 1126400, 0, 0, 0⟩, ⟨1, 208, 7, 1126401, 1339042, 0, 0, 0⟩, ⟨1, 190, 2, 1339043, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (521703, 88723810, 30068297, 17972904334)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (265980, 35959000, 12196624, 5791077820)
  | 3 => (265980, 35959000, 12196624, 5791077820)
  | _ => (521703, 88723810, 30068297, 17972904334)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_297_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 16032⟩
  | 3 => ⟨239, 75, 34, 3200000, 35715⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 521680, 803075, 1725618600, 779988420, 0⟩, ⟨1, 206, 8, 803076, 942099, 0, 0, 0⟩, ⟨2, 206, 8, 942100, 1094852, 0, 0, 0⟩, ⟨3, 202, 8, 1094853, 1277191, 0, 0, 0⟩, ⟨1, 214, 7, 1277192, 1491291, 0, 0, 0⟩, ⟨1, 192, 2, 1491292, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264660, 35647480, 12134628, 5717559100)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (264660, 35647480, 12134628, 5717559100)
  | 3 => (264660, 35647480, 12134628, 5717559100)
  | _ => (264660, 35647480, 12134628, 5717559100)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268896⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 9, 652751, 894960, 16363609944, 14617508664, 0⟩, ⟨1, 210, 7, 894961, 1034711, 40046545614, 39464185917, 0⟩, ⟨2, 211, 7, 1034712, 1185808, 0, 0, 0⟩, ⟨1, 217, 7, 1185809, 1354703, 0, 0, 0⟩, ⟨3, 217, 7, 1354704, 1570192, 0, 0, 0⟩, ⟨2, 168, 1, 1570193, 5573316, 403727819925, 403606242645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439824, 70307006, 23982350, 13382421514)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (263340, 35337280, 12072632, 5644662100)
  | 3 => (263340, 35337280, 12072632, 5644662100)
  | _ => (439824, 70307006, 23982350, 13382421514)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 79940⟩
  | 2 => ⟨239, 75, 34, 3200000, 269490⟩
  | 3 => ⟨239, 75, 34, 3200000, 269504⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨300, 93, 43, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 264, 9, 783822, 1096166, 49300460118, 47253809988, 0⟩, ⟨1, 200, 7, 1096167, 1335474, 0, 0, 0⟩, ⟨2, 168, 4, 1335475, 1650490, 116543406120, 116293177020, 0⟩, ⟨3, 156, 2, 1650491, 2888269, 231359706000, 231214284900, 0⟩, ⟨4, 173, 2, 2888270, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (515529, 86896306, 29704010, 17431959034)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | 2 => (262020, 35028400, 12010636, 5572384180)
  | 3 => (262020, 35028400, 12010636, 5572384180)
  | 4 => (262020, 35028400, 12010636, 5572384180)
  | _ => (515529, 86896306, 29704010, 17431959034)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_294_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2308⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 269493⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 230, 7, 914893, 1208961, 5531269569, 4923002049, 0⟩, ⟨1, 206, 6, 1208962, 1422949, 41774853439, 41314485887, 0⟩, ⟨2, 199, 5, 1422950, 1727665, 87695084925, 87320920365, 0⟩, ⟨3, 167, 3, 1727666, 2317492, 155855552385, 155658513345, 0⟩, ⟨4, 174, 2, 2317493, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_34, tailRank_69_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_69_34, tailRank_69_34)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_69_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287910, 42550410, 12931380, 7571389560)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | 2 => (260700, 34720840, 11948640, 5500722700)
  | 3 => (260700, 34720840, 11948640, 5500722700)
  | 4 => (260700, 34720840, 11948640, 5500722700)
  | _ => (287910, 42550410, 12931380, 7571389560)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_262_69_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1286⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 2285⟩
  | 3 => ⟨239, 75, 34, 3200000, 269451⟩
  | 4 => ⟨239, 75, 34, 3200000, 269785⟩
  | _ => ⟨284, 88, 43, 2000000, 1286⟩
private def bonds : List AQInterval := [⟨0, 260, 8, 1045964, 1297430, 12492097728, 10940415288, 0⟩, ⟨1, 202, 6, 1297431, 1502709, 0, 0, 0⟩, ⟨2, 201, 5, 1502710, 1795320, 56879106975, 56517519375, 0⟩, ⟨3, 180, 4, 1795321, 2270063, 53183406120, 52941037620, 0⟩, ⟨4, 138, 1, 2270064, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_84_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434280, 68765774, 23672873, 12953955322)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (259380, 34414600, 11886644, 5429675020)
  | 3 => (259380, 34414600, 11886644, 5429675020)
  | 4 => (259380, 34414600, 11886644, 5429675020)
  | _ => (434280, 68765774, 23672873, 12953955322)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_276_84_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 2285⟩
  | 3 => ⟨239, 75, 34, 3200000, 269434⟩
  | 4 => ⟨239, 75, 34, 3200000, 269621⟩
  | _ => ⟨300, 93, 43, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 273, 8, 1177035, 1368568, 49310631216, 47490705801, 0⟩, ⟨1, 216, 6, 1368569, 1546541, 17842018341, 17370686046, 0⟩, ⟨2, 202, 5, 1546542, 1807506, 58703099625, 58338367785, 0⟩, ⟨3, 181, 4, 1807507, 2245026, 55487400240, 55242411540, 0⟩, ⟨4, 145, 1, 2245027, 5573316, 268847859615, 268758772815, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_89_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509355, 85087324, 29339723, 16901923192)
  | 1 => (258060, 34109680, 11824648, 5359238500)
  | 2 => (258060, 34109680, 11824648, 5359238500)
  | 3 => (258060, 34109680, 11824648, 5359238500)
  | 4 => (258060, 34109680, 11824648, 5359238500)
  | _ => (509355, 85087324, 29339723, 16901923192)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_291_89_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 23917⟩
  | 3 => ⟨239, 75, 34, 3200000, 269423⟩
  | 4 => ⟨239, 75, 34, 3200000, 269672⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 306, 9, 1308106, 1505895, 38563494669, 36533032611, 0⟩, ⟨1, 216, 6, 1505896, 1685051, 0, 0, 0⟩, ⟨2, 189, 4, 1685052, 1964788, 104255329680, 103976278380, 0⟩, ⟨3, 185, 4, 1964789, 2466532, 64703376720, 64447907220, 0⟩, ⟨4, 144, 1, 2466533, 5573316, 252911862555, 252825919995, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (748413, 136090008, 50899239, 29188978002)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | 3 => (256740, 33806080, 11762652, 5289410500)
  | 4 => (256740, 33806080, 11762652, 5289410500)
  | _ => (748413, 136090008, 50899239, 29188978002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 269471⟩
  | 3 => ⟨239, 75, 34, 3200000, 269469⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 8, 1439177, 1663416, 0, 0, 0⟩, ⟨1, 206, 5, 1663417, 1880413, 31535106975, 31176663615, 0⟩, ⟨2, 181, 4, 1880414, 2261907, 55487400240, 55242411540, 0⟩, ⟨3, 177, 3, 2261908, 2952427, 107951547975, 107758701255, 0⟩, ⟨4, 179, 2, 2952428, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (590824, 100550710, 36687599, 20234415370)
  | 1 => (255420, 33503800, 11700656, 5220188380)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | 3 => (255420, 33503800, 11700656, 5220188380)
  | 4 => (255420, 33503800, 11700656, 5220188380)
  | _ => (590824, 100550710, 36687599, 20234415370)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_294_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨306, 101, 47, 3200000, 812⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 2351⟩
  | 3 => ⟨239, 75, 34, 3200000, 269423⟩
  | 4 => ⟨239, 75, 34, 3200000, 269429⟩
  | 5 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨306, 101, 47, 3200000, 812⟩
private def bonds : List AQInterval := [⟨0, 296, 8, 1570248, 1648935, 0, 0, 0⟩, ⟨1, 311, 8, 1648936, 1787280, 40122345350, 38350056362, 0⟩, ⟨2, 210, 5, 1787281, 2009882, 38831077575, 38460057255, 0⟩, ⟨3, 186, 4, 2009883, 2456458, 36671394360, 36426405660, 0⟩, ⟨4, 182, 3, 2456459, 3251275, 96623539155, 96428596275, 0⟩, ⟨5, 181, 2, 3251276, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_101_47, tailRank_101_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_101_47, tailRank_101_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_101_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (677160, 120117800, 44212144, 25169450240)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (677160, 120117800, 44212144, 25169450240)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_306_101_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_45, tailRank_97_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (baseRank_97_45, tailRank_97_45)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_97_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (600967, 102415504, 37671470, 20619246034)
  | 1 => (742689, 134301258, 50499513, 28629992196)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | 3 => (254100, 33202840, 11638660, 5151569500)
  | 4 => (254100, 33202840, 11638660, 5151569500)
  | 5 => (254100, 33202840, 11638660, 5151569500)
  | _ => (600967, 102415504, 37671470, 20619246034)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_294_97_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_105_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2297⟩
  | 2 => ⟨239, 75, 34, 3200000, 269413⟩
  | 3 => ⟨239, 75, 34, 3200000, 269520⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1701319, 1863038, 59177626359, 57356296755, 0⟩, ⟨1, 220, 5, 1863039, 2125015, 22664640864, 22281051921, 0⟩, ⟨2, 189, 4, 2125016, 2607039, 43583376720, 43330527420, 0⟩, ⟨3, 166, 2, 2607040, 3608235, 167999706000, 167862145500, 0⟩, ⟨4, 182, 2, 3608236, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | 2 => (252780, 32903200, 11576664, 5083551220)
  | 3 => (252780, 32903200, 11576664, 5083551220)
  | 4 => (252780, 32903200, 11576664, 5083551220)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269080⟩
  | 4 => ⟨239, 75, 34, 3200000, 268799⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 291, 7, 1832390, 2088836, 12624152924, 11412897190, 0⟩, ⟨1, 233, 5, 2088837, 2248354, 12149382646, 11743985699, 0⟩, ⟨2, 235, 5, 2248355, 2505328, 0, 0, 0⟩, ⟨3, 212, 4, 2505329, 2818946, 35903288520, 35616376620, 0⟩, ⟨4, 247, 5, 2818947, 3240510, 0, 0, 0⟩, ⟨2, 204, 2, 3240511, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_96_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (583648, 98448142, 36230336, 19618358162)
  | 1 => (251460, 32604880, 11514668, 5016130900)
  | 2 => (251460, 32604880, 11514668, 5016130900)
  | 3 => (251460, 32604880, 11514668, 5016130900)
  | 4 => (251460, 32604880, 11514668, 5016130900)
  | _ => (583648, 98448142, 36230336, 19618358162)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_291_96_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2488⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179320⟩
  | 3 => ⟨239, 75, 34, 3200000, 269064⟩
  | 4 => ⟨239, 75, 34, 3200000, 269069⟩
  | _ => ⟨323, 109, 54, 4200000, 2488⟩
private def bonds : List AQInterval := [⟨0, 307, 7, 1963461, 2216556, 186190533655, 184637994886, 0⟩, ⟨1, 234, 5, 2216557, 2447772, 0, 0, 0⟩, ⟨1, 237, 5, 2447773, 2749782, 0, 0, 0⟩, ⟨2, 244, 5, 2749783, 3120729, 0, 0, 0⟩, ⟨3, 209, 3, 3120730, 3713395, 70799473005, 70581472365, 0⟩, ⟨4, 198, 2, 3713396, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734103, 131639598, 49899924, 27804871872)
  | 1 => (250140, 32307880, 11452672, 4949305900)
  | 2 => (250140, 32307880, 11452672, 4949305900)
  | 3 => (250140, 32307880, 11452672, 4949305900)
  | 4 => (250140, 32307880, 11452672, 4949305900)
  | _ => (734103, 131639598, 49899924, 27804871872)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_308_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 35668⟩
  | 3 => ⟨239, 75, 34, 3200000, 16029⟩
  | 4 => ⟨239, 75, 34, 3200000, 269122⟩
  | 5 => ⟨239, 75, 34, 3200000, 269176⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 322, 7, 2094532, 2186379, 130183367086, 128569994419, 0⟩, ⟨1, 323, 7, 2186380, 2378725, 7127691672, 5575411350, 0⟩, ⟨2, 235, 5, 2378726, 2663074, 0, 0, 0⟩, ⟨3, 241, 5, 2663075, 2970986, 0, 0, 0⟩, ⟨4, 204, 3, 2970987, 3426298, 82127481825, 81911577345, 0⟩, ⟨5, 171, 1, 3426299, 5573316, 280847831685, 280746167925, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (731241, 130758102, 49700061, 27533371104)
  | 1 => (731241, 130758102, 49700061, 27533371104)
  | 2 => (248820, 32012200, 11390676, 4883073580)
  | 3 => (248820, 32012200, 11390676, 4883073580)
  | 4 => (248820, 32012200, 11390676, 4883073580)
  | 5 => (248820, 32012200, 11390676, 4883073580)
  | _ => (731241, 130758102, 49700061, 27533371104)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_307_105_52.symm
  | 1, _ => groupStats_307_105_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269109⟩
  | 3 => ⟨239, 75, 34, 3200000, 268908⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 326, 7, 2225603, 2450219, 19269829106, 17691562355, 0⟩, ⟨0, 309, 6, 2450220, 2739742, 75809284920, 73824915747, 0⟩, ⟨1, 236, 4, 2739743, 3058053, 30943194780, 30619683450, 0⟩, ⟨2, 206, 3, 3058054, 3559390, 62447486235, 62235774075, 0⟩, ⟨1, 216, 2, 3559391, 5123487, 236002788735, 235810237383, 0⟩, ⟨3, 278, 4, 5123488, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728379, 129879468, 49500198, 27263630466)
  | 1 => (247500, 31717840, 11328680, 4817431300)
  | 2 => (247500, 31717840, 11328680, 4817431300)
  | 3 => (247500, 31717840, 11328680, 4817431300)
  | _ => (728379, 129879468, 49500198, 27263630466)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_306_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269059⟩
  | 3 => ⟨239, 75, 34, 3200000, 269040⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 308, 6, 2356674, 2687594, 160142804004, 158858855982, 0⟩, ⟨1, 233, 4, 2687595, 2947138, 23733612218, 23417918215, 0⟩, ⟨1, 237, 4, 2947139, 3345667, 2728812218, 2415724123, 0⟩, ⟨2, 213, 3, 3345668, 3958156, 56687468595, 56469467955, 0⟩, ⟨3, 202, 2, 3958157, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | 2 => (246180, 31424800, 11266684, 4752376420)
  | 3 => (246180, 31424800, 11266684, 4752376420)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269078⟩
  | 3 => ⟨239, 75, 34, 3200000, 269126⟩
  | 4 => ⟨239, 75, 34, 3200000, 269203⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 6, 2487745, 2863900, 108087887279, 106100467010, 0⟩, ⟨1, 234, 4, 2863901, 3216039, 25861606392, 25543335462, 0⟩, ⟨2, 210, 3, 3216040, 3757755, 73583468595, 73363371795, 0⟩, ⟨3, 196, 2, 3757756, 4685945, 150719653080, 150563227140, 0⟩, ⟨4, 203, 2, 4685946, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (244860, 31133080, 11204688, 4687906300)
  | 2 => (244860, 31133080, 11204688, 4687906300)
  | 3 => (244860, 31133080, 11204688, 4687906300)
  | 4 => (244860, 31133080, 11204688, 4687906300)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_304_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269068⟩
  | 3 => ⟨239, 75, 34, 3200000, 269111⟩
  | 4 => ⟨239, 75, 34, 3200000, 269183⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2618816, 2941440, 105084913069, 103770068125, 0⟩, ⟨1, 236, 4, 2941441, 3308661, 172018055, 0, 0⟩, ⟨2, 212, 3, 3308662, 3879385, 53903473005, 53687568525, 0⟩, ⟨3, 198, 2, 3879386, 4786924, 138047653080, 137892799260, 0⟩, ⟨4, 205, 2, 4786925, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (243540, 30842680, 11142692, 4624018300)
  | 2 => (243540, 30842680, 11142692, 4624018300)
  | 3 => (243540, 30842680, 11142692, 4624018300)
  | 4 => (243540, 30842680, 11142692, 4624018300)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_303_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269087⟩
  | 3 => ⟨239, 75, 34, 3200000, 269607⟩
  | 4 => ⟨239, 75, 34, 3200000, 269847⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 325, 6, 2749887, 2939527, 20942113069, 19635221623, 0⟩, ⟨1, 237, 4, 2939528, 3298609, 2264812218, 1951781688, 0⟩, ⟨2, 211, 3, 3298610, 3840811, 51119477415, 50905669095, 0⟩, ⟨3, 176, 2, 3840812, 4546044, 66239717760, 66119450580, 0⟩, ⟨4, 148, 1, 4546045, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716931, 126393552, 48700746, 26202154734)
  | 1 => (242220, 30553600, 11080696, 4560709780)
  | 2 => (242220, 30553600, 11080696, 4560709780)
  | 3 => (242220, 30553600, 11080696, 4560709780)
  | 4 => (242220, 30553600, 11080696, 4560709780)
  | _ => (716931, 126393552, 48700746, 26202154734)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_302_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269102⟩
  | 2 => ⟨239, 75, 34, 3200000, 269035⟩
  | 3 => ⟨239, 75, 34, 3200000, 269080⟩
  | 4 => ⟨239, 75, 34, 3200000, 269302⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 4, 2880958, 3219330, 0, 0, 0⟩, ⟨1, 209, 3, 3219331, 3701006, 70799473005, 70581472365, 0⟩, ⟨2, 220, 3, 3701007, 4295713, 25679464185, 25463559705, 0⟩, ⟨3, 204, 2, 4295714, 5428317, 119231647200, 119076793380, 0⟩, ⟨4, 207, 2, 5428318, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240900, 30265840, 11018700, 4497978100)
  | 1 => (240900, 30265840, 11018700, 4497978100)
  | 2 => (240900, 30265840, 11018700, 4497978100)
  | 3 => (240900, 30265840, 11018700, 4497978100)
  | 4 => (240900, 30265840, 11018700, 4497978100)
  | _ => (240900, 30265840, 11018700, 4497978100)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269056⟩
  | 2 => ⟨239, 75, 34, 3200000, 269608⟩
  | 3 => ⟨239, 75, 34, 3200000, 269810⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3012029, 3457969, 12088783229, 11763025276, 0⟩, ⟨1, 215, 3, 3457970, 4025292, 37007473005, 36793664685, 0⟩, ⟨2, 178, 2, 4025293, 4792807, 53567717760, 53449022700, 0⟩, ⟨3, 151, 1, 4792808, 5573316, 123865471375, 123799040174, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (239580, 29979400, 10956704, 4435820620)
  | 2 => (239580, 29979400, 10956704, 4435820620)
  | 3 => (239580, 29979400, 10956704, 4435820620)
  | _ => (239580, 29979400, 10956704, 4435820620)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 3416⟩
  | 1 => ⟨239, 75, 34, 3200000, 269047⟩
  | 2 => ⟨239, 75, 34, 3200000, 269154⟩
  | 3 => ⟨239, 75, 34, 3200000, 269095⟩
  | _ => ⟨239, 75, 34, 3200000, 3416⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3143100, 3553476, 0, 0, 0⟩, ⟨1, 217, 3, 3553477, 4134987, 42575464185, 42357463545, 0⟩, ⟨2, 199, 2, 4134988, 4799973, 102911661900, 102764668680, 0⟩, ⟨3, 209, 2, 4799974, 5573316, 77951650140, 77803084800, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238260, 29694280, 10894708, 4374234700)
  | 1 => (238260, 29694280, 10894708, 4374234700)
  | 2 => (238260, 29694280, 10894708, 4374234700)
  | 3 => (238260, 29694280, 10894708, 4374234700)
  | _ => (238260, 29694280, 10894708, 4374234700)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269028⟩
  | 2 => ⟨239, 75, 34, 3200000, 269118⟩
  | 3 => ⟨239, 75, 34, 3200000, 269214⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 212, 3, 3274171, 3802215, 38732322916, 38538115280, 0⟩, ⟨1, 222, 3, 3802216, 4351319, 5999468595, 5787756435, 0⟩, ⟨2, 203, 2, 4351320, 5263727, 96767656020, 96619090680, 0⟩, ⟨3, 209, 2, 5263728, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178425, 19375005, 7643060, 2467596105)
  | 1 => (236940, 29410480, 10832712, 4313217700)
  | 2 => (236940, 29410480, 10832712, 4313217700)
  | 3 => (236940, 29410480, 10832712, 4313217700)
  | _ => (178425, 19375005, 7643060, 2467596105)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269036⟩
  | 2 => ⟨239, 75, 34, 3200000, 269096⟩
  | 3 => ⟨239, 75, 34, 3200000, 269230⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 3405242, 4000953, 25711519170, 25517439765, 0⟩, ⟨1, 225, 3, 4000954, 4445042, 0, 0, 0⟩, ⟨2, 205, 2, 4445043, 5415339, 103295650140, 103143940560, 0⟩, ⟨3, 210, 2, 5415340, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (177255, 19158555, 7591395, 2427552855)
  | 1 => (235620, 29128000, 10770716, 4252766980)
  | 2 => (235620, 29128000, 10770716, 4252766980)
  | 3 => (235620, 29128000, 10770716, 4252766980)
  | _ => (177255, 19158555, 7591395, 2427552855)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_184_67_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 23907⟩
  | 1 => ⟨239, 75, 34, 3200000, 269165⟩
  | 2 => ⟨239, 75, 34, 3200000, 269082⟩
  | _ => ⟨323, 109, 54, 4200000, 23907⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 3536313, 4176865, 285333428801, 284523891809, 0⟩, ⟨1, 199, 2, 4176866, 4748168, 102911661900, 102764668680, 0⟩, ⟨2, 209, 2, 4748169, 5573316, 77951650140, 77803084800, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699759, 121250538, 47501568, 24661771956)
  | 1 => (234300, 28846840, 10708720, 4192879900)
  | 2 => (234300, 28846840, 10708720, 4192879900)
  | _ => (699759, 121250538, 47501568, 24661771956)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_105_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2101⟩
  | 1 => ⟨239, 75, 34, 3200000, 269130⟩
  | 2 => ⟨239, 75, 34, 3200000, 269146⟩
  | _ => ⟨239, 75, 34, 3200000, 2101⟩
private def bonds : List AQInterval := [⟨0, 222, 3, 3667384, 4310545, 31244255365, 31024158962, 0⟩, ⟨1, 202, 2, 4310546, 5087970, 93503658960, 93356665740, 0⟩, ⟨2, 210, 2, 5087971, 5573316, 42815658960, 42674954220, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | 1 => (232980, 28567000, 10646724, 4133553820)
  | 2 => (232980, 28567000, 10646724, 4133553820)
  | _ => (232980, 28567000, 10646724, 4133553820)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 35689⟩
  | 1 => ⟨239, 75, 34, 3200000, 269129⟩
  | 2 => ⟨239, 75, 34, 3200000, 269186⟩
  | _ => ⟨239, 75, 34, 3200000, 35689⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3798455, 4394356, 14348255365, 14130255122, 0⟩, ⟨1, 203, 2, 4394357, 5243481, 96767656020, 96619090680, 0⟩, ⟨2, 210, 2, 5243482, 5573316, 23615664840, 23479676460, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | 1 => (231660, 28288480, 10584728, 4074786100)
  | 2 => (231660, 28288480, 10584728, 4074786100)
  | _ => (231660, 28288480, 10584728, 4074786100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 53379⟩
  | 1 => ⟨239, 75, 34, 3200000, 269129⟩
  | 2 => ⟨239, 75, 34, 3200000, 269178⟩
  | _ => ⟨239, 75, 34, 3200000, 53379⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3929526, 4394064, 19852246545, 19630061922, 0⟩, ⟨1, 203, 2, 4394065, 5212555, 96767656020, 96619090680, 0⟩, ⟨2, 210, 2, 5212556, 5573316, 23615664840, 23479676460, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | 1 => (230340, 28011280, 10522732, 4016574100)
  | 2 => (230340, 28011280, 10522732, 4016574100)
  | _ => (230340, 28011280, 10522732, 4016574100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4060597, 4463386, 31695398255, 31452573205, 0⟩, ⟨0, 251, 3, 4463387, 4824182, 8962580955, 8715708093, 0⟩, ⟨0, 255, 3, 4824183, 5379797, 0, 0, 0⟩, ⟨0, 263, 3, 5379798, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | _ => (229020, 27735400, 10460736, 3958915180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4191668, 4613373, 19663389579, 19418612877, 0⟩, ⟨0, 253, 3, 4613374, 4857218, 0, 0, 0⟩, ⟨0, 255, 3, 4857219, 5407894, 0, 0, 0⟩, ⟨0, 263, 3, 5407895, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227700, 27460840, 10398740, 3901806700)
  | _ => (227700, 27460840, 10398740, 3901806700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4322739, 4727838, 2767389579, 2524709037, 0⟩, ⟨0, 255, 3, 4727839, 4860310, 0, 0, 0⟩, ⟨0, 255, 3, 4860311, 5365962, 0, 0, 0⟩, ⟨0, 263, 3, 5365963, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | _ => (226380, 27187600, 10336744, 3845246020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268906⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 253, 3, 4453810, 4802728, 11058572391, 10808039586, 0⟩, ⟨0, 252, 3, 4802729, 5156690, 0, 0, 0⟩, ⟨1, 250, 3, 5156691, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225060, 26915680, 10274748, 3789230500)
  | 1 => (225060, 26915680, 10274748, 3789230500)
  | _ => (225060, 26915680, 10274748, 3789230500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_205_71_32.symm
  | 1, _ => groupStats_205_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 79824⟩
  | 1 => ⟨239, 75, 34, 3200000, 269225⟩
  | _ => ⟨239, 75, 34, 3200000, 79824⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 4584881, 5486417, 0, 0, 0⟩, ⟨1, 211, 2, 5486418, 5573316, 7679667780, 7546823640, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223740, 26645080, 10212752, 3733757500)
  | 1 => (223740, 26645080, 10212752, 3733757500)
  | _ => (223740, 26645080, 10212752, 3733757500)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_204_71_32.symm
  | 1, _ => groupStats_204_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 79789⟩
  | _ => ⟨323, 109, 54, 4200000, 79789⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 4715952, 5573316, 124940301780, 124413098484, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_105_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_105_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674001, 113729202, 45702801, 22465370124)
  | _ => (674001, 113729202, 45702801, 22465370124)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_287_105_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 10797⟩
  | _ => ⟨239, 75, 34, 3200000, 10797⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 4847023, 5573316, 68543647200, 68395081860, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (221100, 26107840, 10088760, 3624428500)
  | _ => (221100, 26107840, 10088760, 3624428500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_202_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 4978094, 5339640, 94274823681, 94113729021, 0⟩, ⟨0, 232, 2, 5339641, 5573316, 94034800286, 93864447586, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219780, 25841200, 10026764, 3570567220)
  | _ => (219780, 25841200, 10026764, 3570567220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_201_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 5109165, 5573316, 87836417809, 87673790729, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218460, 25575880, 9964768, 3517237900)
  | _ => (218460, 25575880, 9964768, 3517237900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_200_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5240236, 5573316, 81295611949, 81131469917, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217140, 25311880, 9902772, 3464437900)
  | _ => (217140, 25311880, 9902772, 3464437900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_199_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 2, 5371307, 5573316, 86930806106, 86763645286, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215820, 25049200, 9840776, 3412164580)
  | _ => (215820, 25049200, 9840776, 3412164580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_198_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 4 2031 2600 ≤ 5573316) (hReg : Regular d 4 2) : HasBook d 4 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R4H2

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 8, 519079, 871632, 105701031216, 103874109867, 0⟩, ⟨1, 200, 6, 871633, 1102655, 40690000886, 40208904376, 0⟩, ⟨2, 208, 6, 1102656, 1326544, 0, 0, 0⟩, ⟨1, 210, 6, 1326545, 1609052, 0, 0, 0⟩, ⟨1, 196, 2, 1609053, 5573316, 211887464914, 211624823601, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511313, 86581661, 29201515, 17474574479)
  | 1 => (259692, 34918561, 11778875, 5597532829)
  | 2 => (259692, 34918561, 11778875, 5597532829)
  | _ => (511313, 86581661, 29201515, 17474574479)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268852⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 8, 650150, 1027217, 47496231216, 45676530900, 0⟩, ⟨1, 207, 6, 1027218, 1233385, 12734792189, 12253711162, 0⟩, ⟨2, 214, 6, 1233386, 1462945, 0, 0, 0⟩, ⟨3, 215, 6, 1462946, 1755418, 0, 0, 0⟩, ⟨1, 185, 1, 1755419, 5573316, 436214196525, 436079299101, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509292, 85983445, 29083394, 17297502543)
  | 1 => (258400, 34614941, 11718882, 5526182129)
  | 2 => (258400, 34614941, 11718882, 5526182129)
  | 3 => (258400, 34614941, 11718882, 5526182129)
  | _ => (509292, 85983445, 29083394, 17297502543)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268889⟩
  | 3 => ⟨239, 75, 34, 3200000, 268893⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | 5 => ⟨239, 75, 34, 3200000, 268444⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 249, 7, 781221, 1127729, 33820585512, 32458319712, 0⟩, ⟨1, 209, 6, 1127730, 1332458, 0, 0, 0⟩, ⟨2, 209, 6, 1332459, 1575671, 0, 0, 0⟩, ⟨3, 217, 6, 1575672, 1841828, 0, 0, 0⟩, ⟨4, 192, 3, 1841829, 2521103, 152837177899, 152463685500, 0⟩, ⟨5, 226, 3, 2521104, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428925, 68249041, 23118907, 12940046287)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (257108, 34312613, 11658889, 5455437377)
  | 3 => (257108, 34312613, 11658889, 5455437377)
  | 4 => (257108, 34312613, 11658889, 5455437377)
  | 5 => (257108, 34312613, 11658889, 5455437377)
  | _ => (428925, 68249041, 23118907, 12940046287)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_278_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 119669⟩
  | 3 => ⟨239, 75, 34, 3200000, 179481⟩
  | 4 => ⟨239, 75, 34, 3200000, 268497⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 210, 6, 912292, 1256273, 14916613950, 14205701286, 0⟩, ⟨1, 215, 6, 1256274, 1481027, 0, 0, 0⟩, ⟨2, 215, 6, 1481028, 1739890, 0, 0, 0⟩, ⟨3, 215, 6, 1739891, 2022239, 0, 0, 0⟩, ⟨0, 196, 3, 2022240, 2780390, 132369156680, 131998203596, 0⟩, ⟨4, 228, 3, 2780391, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255816, 34011577, 11598896, 5385295989)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | 3 => (255816, 34011577, 11598896, 5385295989)
  | 4 => (255816, 34011577, 11598896, 5385295989)
  | _ => (255816, 34011577, 11598896, 5385295989)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 7, 1043363, 1348165, 90063202314, 88464947010, 0⟩, ⟨1, 210, 5, 1348166, 1560331, 50978204361, 50576611071, 0⟩, ⟨1, 218, 5, 1560332, 1792650, 30818182646, 30410469601, 0⟩, ⟨2, 225, 5, 1792651, 2068662, 0, 0, 0⟩, ⟨1, 223, 5, 2068663, 2445117, 0, 0, 0⟩, ⟨1, 202, 2, 2445118, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503229, 84200923, 28729031, 16773437033)
  | 1 => (254524, 33711833, 11538903, 5315755381)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | _ => (503229, 84200923, 28729031, 16773437033)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 7, 1174434, 1506464, 38325602314, 36733765706, 0⟩, ⟨1, 216, 5, 1506465, 1738703, 27634197104, 27232618900, 0⟩, ⟨2, 223, 5, 1738704, 1987221, 6011782646, 5607147145, 0⟩, ⟨1, 220, 5, 1987222, 2312278, 0, 0, 0⟩, ⟨1, 216, 4, 2312279, 2795183, 0, 0, 0⟩, ⟨1, 203, 2, 2795184, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501208, 83610791, 28610910, 16601118489)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | 2 => (253232, 33413381, 11478910, 5246812969)
  | _ => (501208, 83610791, 28610910, 16601118489)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_291_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268852⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 6, 1305505, 1568069, 36926015131, 36130691930, 0⟩, ⟨1, 218, 5, 1568070, 1785864, 30341382646, 29933728754, 0⟩, ⟨2, 224, 5, 1785865, 2021435, 7310975449, 6903321557, 0⟩, ⟨1, 221, 5, 2021436, 2329395, 0, 0, 0⟩, ⟨3, 231, 5, 2329396, 2694110, 0, 0, 0⟩, ⟨1, 205, 2, 2694111, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421701, 66251605, 22720383, 12387746203)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (251940, 33116221, 11418917, 5178466169)
  | 3 => (251940, 33116221, 11418917, 5178466169)
  | _ => (421701, 66251605, 22720383, 12387746203)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_274_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268875⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 6, 1436576, 1747115, 17029955556, 16214930436, 0⟩, ⟨1, 223, 5, 1747116, 1960194, 5534982646, 5130406298, 0⟩, ⟨1, 226, 5, 1960195, 2222062, 0, 0, 0⟩, ⟨2, 227, 5, 2222063, 2557452, 0, 0, 0⟩, ⟨3, 221, 4, 2557453, 2981235, 0, 0, 0⟩, ⟨3, 206, 2, 2981236, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (419895, 65756761, 22620752, 12252158947)
  | 1 => (250648, 32820353, 11358924, 5110712397)
  | 2 => (250648, 32820353, 11358924, 5110712397)
  | 3 => (250648, 32820353, 11358924, 5110712397)
  | _ => (419895, 65756761, 22620752, 12252158947)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_273_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179327⟩
  | 3 => ⟨239, 75, 34, 3200000, 119669⟩
  | 4 => ⟨239, 75, 34, 3200000, 79912⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 6, 1567647, 1824556, 0, 0, 0⟩, ⟨1, 226, 5, 1824557, 2049931, 0, 0, 0⟩, ⟨2, 224, 5, 2049932, 2313024, 0, 0, 0⟩, ⟨3, 230, 5, 2313025, 2642351, 0, 0, 0⟩, ⟨4, 235, 5, 2642352, 3072410, 0, 0, 0⟩, ⟨1, 202, 2, 3072411, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (418089, 65263723, 22521121, 12117559573)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | 2 => (249356, 32525777, 11298931, 5043549069)
  | 3 => (249356, 32525777, 11298931, 5043549069)
  | 4 => (249356, 32525777, 11298931, 5043549069)
  | _ => (418089, 65263723, 22521121, 12117559573)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_272_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 178531⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 308, 7, 1698718, 1947442, 41271789580, 38961151124, 0⟩, ⟨1, 290, 6, 1947443, 2171807, 200273804004, 198986062647, 0⟩, ⟨2, 213, 4, 2171808, 2453585, 27135259120, 26837763200, 0⟩, ⟨3, 228, 4, 2453586, 2795068, 27759194780, 27436078465, 0⟩, ⟨3, 240, 4, 2795069, 3238711, 0, 0, 0⟩, ⟨3, 204, 2, 3238712, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727531, 131025805, 49008570, 27833838863)
  | 1 => (727531, 131025805, 49008570, 27833838863)
  | 2 => (248064, 32232493, 11238938, 4976973601)
  | 3 => (248064, 32232493, 11238938, 4976973601)
  | _ => (727531, 131025805, 49008570, 27833838863)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_310_104_53.symm
  | 1, _ => groupStats_310_104_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 269082⟩
  | 4 => ⟨239, 75, 34, 3200000, 268990⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 6, 1829789, 2118141, 7447324888, 6543181208, 0⟩, ⟨1, 217, 4, 2118142, 2357760, 62888812218, 62568260523, 0⟩, ⟨2, 219, 4, 2357761, 2648804, 10188047364, 9887986824, 0⟩, ⟨1, 235, 4, 2648805, 3047661, 13279177480, 12950989490, 0⟩, ⟨3, 207, 3, 3047662, 3584112, 36943481825, 36733182985, 0⟩, ⟨4, 200, 2, 3584113, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (491103, 80690446, 28020305, 15757118574)
  | 1 => (246772, 31940501, 11178945, 4910983409)
  | 2 => (246772, 31940501, 11178945, 4910983409)
  | 3 => (246772, 31940501, 11178945, 4910983409)
  | 4 => (246772, 31940501, 11178945, 4910983409)
  | _ => (491103, 80690446, 28020305, 15757118574)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_286_88_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269105⟩
  | 4 => ⟨239, 75, 34, 3200000, 268706⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 295, 6, 1960860, 2275508, 77637618688, 76047405413, 0⟩, ⟨1, 216, 4, 2275509, 2530615, 32732041490, 32426852107, 0⟩, ⟨2, 231, 4, 2530616, 2868497, 4972000579, 4654013504, 0⟩, ⟨3, 203, 3, 2868498, 3289898, 51055486235, 50845187395, 0⟩, ⟨2, 233, 3, 3289899, 3978380, 77788180955, 77532769417, 0⟩, ⟨4, 239, 3, 3978381, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (572225, 96102075, 35208499, 19079004925)
  | 1 => (245480, 31649801, 11118952, 4845575909)
  | 2 => (245480, 31649801, 11118952, 4845575909)
  | 3 => (245480, 31649801, 11118952, 4845575909)
  | 4 => (245480, 31649801, 11118952, 4845575909)
  | _ => (572225, 96102075, 35208499, 19079004925)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_95_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269098⟩
  | 3 => ⟨239, 75, 34, 3200000, 269109⟩
  | 4 => ⟨239, 75, 34, 3200000, 269141⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 310, 6, 2091931, 2422330, 182234552011, 180848474548, 0⟩, ⟨1, 226, 4, 2422331, 2660146, 23458406392, 23140433609, 0⟩, ⟨1, 235, 4, 2660147, 3028475, 12738377480, 12410256583, 0⟩, ⟨2, 206, 3, 3028476, 3511500, 58332273005, 58115819077, 0⟩, ⟨3, 194, 2, 3511501, 4440759, 142578853080, 142423437108, 0⟩, ⟨4, 203, 2, 4440760, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (244188, 31360393, 11058959, 4780748517)
  | 2 => (244188, 31360393, 11058959, 4780748517)
  | 3 => (244188, 31360393, 11058959, 4780748517)
  | 4 => (244188, 31360393, 11058959, 4780748517)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_307_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269088⟩
  | 3 => ⟨239, 75, 34, 3200000, 269114⟩
  | 4 => ⟨239, 75, 34, 3200000, 269121⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 6, 2223002, 2485117, 108642116796, 107249015212, 0⟩, ⟨1, 228, 4, 2485118, 2745758, 27051994780, 26728966202, 0⟩, ⟨1, 232, 4, 2745759, 3121270, 0, 0, 0⟩, ⟨2, 208, 3, 3121271, 3620549, 39369077415, 39156726879, 0⟩, ⟨3, 195, 2, 3620550, 4454121, 127180456020, 127028117592, 0⟩, ⟨4, 204, 2, 4454122, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716295, 127559499, 48231378, 26764469417)
  | 1 => (242896, 31072277, 10998966, 4716498649)
  | 2 => (242896, 31072277, 10998966, 4716498649)
  | 3 => (242896, 31072277, 10998966, 4716498649)
  | 4 => (242896, 31072277, 10998966, 4716498649)
  | _ => (716295, 127559499, 48231378, 26764469417)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_306_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269099⟩
  | 3 => ⟨239, 75, 34, 3200000, 268794⟩
  | 4 => ⟨239, 75, 34, 3200000, 269194⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 322, 6, 2354073, 2633461, 17065352011, 15694886970, 0⟩, ⟨1, 234, 4, 2633462, 2972372, 10107983229, 9782471019, 0⟩, ⟨2, 205, 3, 2972373, 3380523, 55906677415, 55692275183, 0⟩, ⟨3, 244, 4, 3380524, 3929611, 0, 0, 0⟩, ⟨4, 173, 1, 3929612, 5573316, 251062231685, 250964263201, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (713486, 126699945, 48037080, 26501445893)
  | 1 => (241604, 30785453, 10938973, 4652823721)
  | 2 => (241604, 30785453, 10938973, 4652823721)
  | 3 => (241604, 30785453, 10938973, 4652823721)
  | 4 => (241604, 30785453, 10938973, 4652823721)
  | _ => (713486, 126699945, 48037080, 26501445893)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269096⟩
  | 3 => ⟨239, 75, 34, 3200000, 119641⟩
  | 4 => ⟨239, 75, 34, 3200000, 269093⟩
  | 5 => ⟨239, 75, 34, 3200000, 269191⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2485144, 2666101, 0, 0, 0⟩, ⟨1, 230, 4, 2666102, 3023534, 2437606392, 2122241502, 0⟩, ⟨2, 206, 3, 3023535, 3439013, 58332273005, 58115819077, 0⟩, ⟨3, 245, 4, 3439014, 3986859, 0, 0, 0⟩, ⟨4, 200, 2, 3986860, 4994939, 105369253080, 105218453424, 0⟩, ⟨5, 207, 2, 4994940, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (710677, 125843200, 47842782, 26240138668)
  | 1 => (240312, 30499921, 10878980, 4589721149)
  | 2 => (240312, 30499921, 10878980, 4589721149)
  | 3 => (240312, 30499921, 10878980, 4589721149)
  | 4 => (240312, 30499921, 10878980, 4589721149)
  | 5 => (240312, 30499921, 10878980, 4589721149)
  | _ => (710677, 125843200, 47842782, 26240138668)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_304_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1045⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269060⟩
  | 3 => ⟨239, 75, 34, 3200000, 269611⟩
  | 4 => ⟨239, 75, 34, 3200000, 269849⟩
  | _ => ⟨239, 75, 34, 3200000, 1045⟩
private def bonds : List AQInterval := [⟨0, 233, 4, 2616215, 2980053, 7471188996, 7148293413, 0⟩, ⟨1, 237, 4, 2980054, 3348814, 0, 0, 0⟩, ⟨2, 213, 3, 3348815, 3858682, 27682668595, 27468266363, 0⟩, ⟨3, 176, 2, 3858683, 4561987, 51878117760, 51759632316, 0⟩, ⟨4, 148, 1, 4561988, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239020, 30215681, 10818987, 4527188349)
  | 1 => (239020, 30215681, 10818987, 4527188349)
  | 2 => (239020, 30215681, 10818987, 4527188349)
  | 3 => (239020, 30215681, 10818987, 4527188349)
  | 4 => (239020, 30215681, 10818987, 4527188349)
  | _ => (239020, 30215681, 10818987, 4527188349)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269088⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269080⟩
  | 4 => ⟨239, 75, 34, 3200000, 269190⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2747286, 3181861, 138866352798, 137205557129, 0⟩, ⟨1, 209, 3, 3181862, 3625660, 41794673005, 41580270773, 0⟩, ⟨2, 236, 3, 3625661, 4205892, 36453793911, 36208653954, 0⟩, ⟨3, 203, 2, 4205893, 5171159, 95961250140, 95810450484, 0⟩, ⟨4, 209, 2, 5171160, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (237728, 29932733, 10758994, 4465222737)
  | 2 => (237728, 29932733, 10758994, 4465222737)
  | 3 => (237728, 29932733, 10758994, 4465222737)
  | 4 => (237728, 29932733, 10758994, 4465222737)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_302_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269080⟩
  | 2 => ⟨239, 75, 34, 3200000, 269617⟩
  | 3 => ⟨239, 75, 34, 3200000, 269063⟩
  | 4 => ⟨239, 75, 34, 3200000, 269241⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 5, 2878357, 3340859, 78873298679, 77793418582, 0⟩, ⟨1, 212, 3, 3340860, 3791136, 25257073005, 25044722469, 0⟩, ⟨2, 175, 2, 3791137, 4408543, 48882920700, 48765974028, 0⟩, ⟨3, 206, 2, 4408544, 5460983, 86553247200, 86402447544, 0⟩, ⟨4, 210, 2, 5460984, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | 1 => (236436, 29651077, 10699001, 4403821729)
  | 2 => (236436, 29651077, 10699001, 4403821729)
  | 3 => (236436, 29651077, 10699001, 4403821729)
  | 4 => (236436, 29651077, 10699001, 4403821729)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269616⟩
  | 3 => ⟨239, 75, 34, 3200000, 269064⟩
  | 4 => ⟨239, 75, 34, 3200000, 269240⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 317, 5, 3009428, 3423801, 105400423276, 104288100736, 0⟩, ⟨1, 230, 3, 3423802, 3875854, 45183406975, 44942370410, 0⟩, ⟨2, 176, 2, 3875855, 4501019, 51878117760, 51759632316, 0⟩, ⟨3, 207, 2, 4501020, 5542827, 71154850140, 71007128028, 0⟩, ⟨4, 211, 2, 5542828, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699441, 122444310, 47065590, 25211960398)
  | 1 => (235144, 29370713, 10639008, 4342982741)
  | 2 => (235144, 29370713, 10639008, 4342982741)
  | 3 => (235144, 29370713, 10639008, 4342982741)
  | 4 => (235144, 29370713, 10639008, 4342982741)
  | _ => (699441, 122444310, 47065590, 25211960398)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269594⟩
  | 3 => ⟨239, 75, 34, 3200000, 269058⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3140499, 3554724, 30783522916, 30590301428, 0⟩, ⟨1, 234, 3, 3554725, 4059661, 54575389579, 54326281607, 0⟩, ⟨2, 179, 2, 4059662, 4745590, 42470114820, 42351629376, 0⟩, ⟨3, 210, 2, 4745591, 5573316, 61746847200, 61599125088, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | 1 => (233852, 29091641, 10579015, 4282703189)
  | 2 => (233852, 29091641, 10579015, 4282703189)
  | 3 => (233852, 29091641, 10579015, 4282703189)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269112⟩
  | 3 => ⟨239, 75, 34, 3200000, 269126⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3271570, 3763140, 17855519170, 17662414400, 0⟩, ⟨1, 237, 3, 3763141, 4330386, 14540202610, 14301234812, 0⟩, ⟨2, 203, 2, 4330387, 5189685, 77567656020, 77421472680, 0⟩, ⟨3, 212, 2, 5189686, 5573316, 30950053080, 30808486056, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175491, 19017260, 7442170, 2420101180)
  | 1 => (232560, 28813861, 10519022, 4222980489)
  | 2 => (232560, 28813861, 10519022, 4222980489)
  | 3 => (232560, 28813861, 10519022, 4222980489)
  | _ => (175491, 19017260, 7442170, 2420101180)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 3402641, 3813795, 220619718179, 219772381229, 0⟩, ⟨1, 238, 3, 3813796, 4384327, 16754598255, 16513626798, 0⟩, ⟨1, 240, 3, 4384328, 5041295, 0, 0, 0⟩, ⟨1, 253, 3, 5041296, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (691014, 119924637, 46482696, 24458572553)
  | 1 => (231268, 28537373, 10459029, 4163812057)
  | _ => (691014, 119924637, 46482696, 24458572553)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268796⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3533712, 4053064, 42117811349, 41878891588, 0⟩, ⟨0, 245, 3, 4053065, 4631477, 9660180955, 9413221547, 0⟩, ⟨1, 246, 3, 4631478, 5462387, 0, 0, 0⟩, ⟨0, 253, 3, 5462388, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229976, 28262177, 10399036, 4105195309)
  | 1 => (229976, 28262177, 10399036, 4105195309)
  | _ => (229976, 28262177, 10399036, 4105195309)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268785⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3664783, 4269661, 30124202610, 29883301422, 0⟩, ⟨0, 247, 3, 4269662, 4782454, 0, 0, 0⟩, ⟨1, 249, 3, 4782455, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228684, 27988273, 10339043, 4047127661)
  | 1 => (228684, 27988273, 10339043, 4047127661)
  | _ => (228684, 27988273, 10339043, 4047127661)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268860⟩
  | 2 => ⟨239, 75, 34, 3200000, 268771⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3795854, 4440357, 15826598255, 15585741928, 0⟩, ⟨1, 240, 3, 4440358, 5042735, 0, 0, 0⟩, ⟨2, 254, 3, 5042736, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227392, 27715661, 10279050, 3989606529)
  | 1 => (227392, 27715661, 10279050, 3989606529)
  | 2 => (227392, 27715661, 10279050, 3989606529)
  | _ => (227392, 27715661, 10279050, 3989606529)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268829⟩
  | 2 => ⟨239, 75, 34, 3200000, 268877⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 3926925, 4597575, 25900176665, 25649499352, 0⟩, ⟨1, 244, 3, 4597576, 5319879, 0, 0, 0⟩, ⟨2, 254, 3, 5319880, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226100, 27444341, 10219057, 3932629329)
  | 1 => (226100, 27444341, 10219057, 3932629329)
  | 2 => (226100, 27444341, 10219057, 3932629329)
  | _ => (226100, 27444341, 10219057, 3932629329)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 179315⟩
  | 2 => ⟨239, 75, 34, 3200000, 119712⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4057996, 4741821, 5253785260, 5009081606, 0⟩, ⟨1, 247, 3, 4741822, 5540477, 0, 0, 0⟩, ⟨2, 254, 3, 5540478, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224808, 27174313, 10159064, 3876193477)
  | 1 => (224808, 27174313, 10159064, 3876193477)
  | 2 => (224808, 27174313, 10159064, 3876193477)
  | _ => (224808, 27174313, 10159064, 3876193477)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 16026⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4189067, 4809087, 0, 0, 0⟩, ⟨1, 249, 3, 4809088, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223516, 26905577, 10099071, 3820296389)
  | 1 => (223516, 26905577, 10099071, 3820296389)
  | _ => (223516, 26905577, 10099071, 3820296389)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269069⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4320138, 4876351, 61609293327, 61479900705, 0⟩, ⟨1, 211, 2, 4876352, 5573316, 46348450140, 46203805572, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (166315, 17351816, 7041402, 2117774920)
  | 1 => (222224, 26638133, 10039078, 3764935481)
  | _ => (166315, 17351816, 7041402, 2117774920)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_177_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_206_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269104⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 4451209, 5192208, 69855683195, 69721245100, 0⟩, ⟨1, 213, 2, 5192209, 5573316, 33945250140, 33802144344, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (165168, 17148797, 6991306, 2081840557)
  | 1 => (220932, 26371981, 9979085, 3710108169)
  | _ => (165168, 17148797, 6991306, 2081840557)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_176_66_30.symm
  | 1, _ => groupStats_205_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 23919⟩
  | 1 => ⟨239, 75, 34, 3200000, 269171⟩
  | _ => ⟨323, 109, 54, 4200000, 23919⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 4582280, 5455962, 201422181660, 200840061354, 0⟩, ⟨1, 213, 2, 5455963, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665733, 112517304, 44734014, 22288055444)
  | 1 => (219640, 26107121, 9919092, 3655811869)
  | _ => (665733, 112517304, 44734014, 22288055444)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_288_104_53.symm
  | 1, _ => groupStats_204_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 178649⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 178649⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 4713351, 5014708, 229142098510, 228524347454, 0⟩, ⟨1, 228, 2, 5014709, 5573316, 78380406106, 78214306070, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (662924, 111708312, 44539716, 22055065748)
  | 1 => (218348, 25843553, 9859099, 3602043997)
  | _ => (662924, 111708312, 44539716, 22055065748)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_287_104_53.symm
  | 1, _ => groupStats_203_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 267717⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 267717⟩
private def bonds : List AQInterval := [⟨0, 300, 3, 4844422, 5289935, 190149289280, 189531559662, 0⟩, ⟨1, 234, 2, 5289936, 5573316, 77343594494, 77173013122, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (660115, 110902129, 44345418, 21823691227)
  | 1 => (217056, 25581277, 9799106, 3548801969)
  | _ => (660115, 110902129, 44345418, 21823691227)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_286_104_53.symm
  | 1, _ => groupStats_202_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 304, 3, 4975493, 5531969, 8003268554, 7013910359, 0⟩, ⟨1, 238, 2, 5531970, 5573316, 70498788735, 70326770223, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (657306, 110098755, 44151120, 21593926263)
  | 1 => (215764, 25320293, 9739113, 3496083201)
  | _ => (657306, 110098755, 44151120, 21593926263)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_285_104_53.symm
  | 1, _ => groupStats_201_70_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 2, 5106564, 5573316, 74857209025, 74692704929, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (214472, 25060601, 9679120, 3443885109)
  | _ => (214472, 25060601, 9679120, 3443885109)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_200_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5237635, 5573316, 67970803193, 67804838137, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (213180, 24802201, 9619127, 3392205109)
  | _ => (213180, 24802201, 9619127, 3392205109)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_199_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 2, 5368706, 5573316, 70252400286, 70084998090, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211888, 24545093, 9559134, 3341040617)
  | _ => (211888, 24545093, 9559134, 3341040617)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_198_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 5 2031 2600 ≤ 5573316) (hReg : Regular d 5 1) : HasBook d 5 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R5H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 8, 388008, 782904, 13626097728, 12074190189, 0⟩, ⟨1, 196, 6, 782905, 1000634, 22504435864, 22039481771, 0⟩, ⟨2, 204, 6, 1000635, 1228936, 0, 0, 0⟩, ⟨1, 206, 6, 1228937, 1512674, 0, 0, 0⟩, ⟨1, 194, 2, 1512675, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434343, 69766081, 23417800, 13364821099)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (259974, 35086623, 11770198, 5647514301)
  | _ => (434343, 69766081, 23417800, 13364821099)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_236_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268876⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 8, 519079, 908057, 69269031216, 67446629712, 0⟩, ⟨1, 202, 6, 908058, 1147488, 0, 0, 0⟩, ⟨2, 210, 6, 1147489, 1374775, 0, 0, 0⟩, ⟨3, 211, 6, 1374776, 1662514, 0, 0, 0⟩, ⟨1, 196, 2, 1662515, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510048, 86366616, 29092735, 17431268904)
  | 1 => (258687, 34782891, 11710545, 5575833549)
  | 2 => (258687, 34782891, 11710545, 5575833549)
  | 3 => (258687, 34782891, 11710545, 5575833549)
  | _ => (510048, 86366616, 29092735, 17431268904)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_235_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268901⟩
  | 3 => ⟨239, 75, 34, 3200000, 268851⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 264, 8, 650150, 1043230, 11208231216, 9393032880, 0⟩, ⟨1, 206, 6, 1043231, 1258363, 0, 0, 0⟩, ⟨2, 206, 6, 1258364, 1492300, 0, 0, 0⟩, ⟨3, 216, 6, 1492301, 1784080, 0, 0, 0⟩, ⟨4, 197, 2, 1784081, 5573316, 198449011751, 198188037647, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (508032, 85769880, 28975044, 17254635048)
  | 1 => (257400, 34480446, 11650892, 5504758974)
  | 2 => (257400, 34480446, 11650892, 5504758974)
  | 3 => (257400, 34480446, 11650892, 5504758974)
  | 4 => (257400, 34480446, 11650892, 5504758974)
  | _ => (508032, 85769880, 28975044, 17254635048)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_295_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_234_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268880⟩
  | 3 => ⟨239, 75, 34, 3200000, 53364⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 781221, 1127729, 21569413950, 20857675923, 0⟩, ⟨1, 210, 6, 1127730, 1350109, 0, 0, 0⟩, ⟨2, 210, 6, 1350110, 1600188, 0, 0, 0⟩, ⟨3, 218, 6, 1600189, 1874161, 0, 0, 0⟩, ⟨0, 182, 2, 1874162, 3396753, 253935528420, 253667670519, 0⟩, ⟨0, 271, 3, 3396754, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256113, 34179288, 11591239, 5434288002)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | 2 => (256113, 34179288, 11591239, 5434288002)
  | 3 => (256113, 34179288, 11591239, 5434288002)
  | _ => (256113, 34179288, 11591239, 5434288002)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 7, 912292, 1256273, 4924585512, 3568055568, 0⟩, ⟨1, 206, 5, 1256274, 1462338, 33189433540, 32801631236, 0⟩, ⟨1, 214, 5, 1462339, 1716632, 12485411635, 12091481636, 0⟩, ⟨2, 223, 5, 1716633, 2001933, 0, 0, 0⟩, ⟨1, 209, 4, 2001934, 2502273, 16902220083, 16427415104, 0⟩, ⟨1, 200, 2, 2502274, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (427119, 67746973, 23019276, 12800471383)
  | 1 => (254826, 33879417, 11531586, 5364418059)
  | 2 => (254826, 33879417, 11531586, 5364418059)
  | _ => (427119, 67746973, 23019276, 12800471383)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_277_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 7, 1043363, 1384168, 58191202314, 56596901130, 0⟩, ⟨1, 211, 5, 1384169, 1604101, 39816597104, 39413507521, 0⟩, ⟨2, 218, 5, 1604102, 1849597, 18098182646, 17692047676, 0⟩, ⟨1, 216, 5, 1849598, 2142267, 0, 0, 0⟩, ⟨1, 211, 4, 2142268, 2597678, 0, 0, 0⟩, ⟨1, 202, 2, 2597679, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | 2 => (253539, 33580833, 11471933, 5295146571)
  | _ => (501984, 83991768, 28621971, 16731866088)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268896⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 7, 1174434, 1497771, 6581602314, 4993703946, 0⟩, ⟨1, 215, 5, 1497772, 1721643, 13739804361, 13342830960, 0⟩, ⟨2, 223, 5, 1721644, 1967680, 0, 0, 0⟩, ⟨3, 219, 5, 1967681, 2281822, 0, 0, 0⟩, ⟨1, 214, 4, 2281823, 2714145, 0, 0, 0⟩, ⟨1, 203, 2, 2714146, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499968, 83403096, 28504280, 16559973864)
  | 1 => (252252, 33283536, 11412280, 5226470964)
  | 2 => (252252, 33283536, 11412280, 5226470964)
  | 3 => (252252, 33283536, 11412280, 5226470964)
  | _ => (499968, 83403096, 28504280, 16559973864)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_291_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 268897⟩
  | 4 => ⟨239, 75, 34, 3200000, 179305⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 6, 1305505, 1568069, 36926015131, 36130691930, 0⟩, ⟨1, 218, 5, 1568070, 1785864, 17621382646, 17215306829, 0⟩, ⟨2, 225, 5, 1785865, 2041597, 0, 0, 0⟩, ⟨3, 221, 5, 2041598, 2356537, 0, 0, 0⟩, ⟨4, 234, 5, 2356538, 2742019, 0, 0, 0⟩, ⟨2, 198, 2, 2742020, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421701, 66251605, 22720383, 12387746203)
  | 1 => (250965, 32987526, 11352627, 5158388664)
  | 2 => (250965, 32987526, 11352627, 5158388664)
  | 3 => (250965, 32987526, 11352627, 5158388664)
  | 4 => (250965, 32987526, 11352627, 5158388664)
  | _ => (421701, 66251605, 22720383, 12387746203)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_274_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 179350⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 6, 1436576, 1747115, 17029955556, 16214930436, 0⟩, ⟨1, 223, 5, 1747116, 1974410, 0, 0, 0⟩, ⟨1, 227, 5, 1974411, 2246763, 0, 0, 0⟩, ⟨2, 228, 5, 2246764, 2590057, 0, 0, 0⟩, ⟨3, 222, 4, 2590058, 3049485, 0, 0, 0⟩, ⟨3, 206, 2, 3049486, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (419895, 65756761, 22620752, 12252158947)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | 2 => (249678, 32692803, 11292974, 5090897097)
  | 3 => (249678, 32692803, 11292974, 5090897097)
  | _ => (419895, 65756761, 22620752, 12252158947)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_273_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 7297⟩
  | 2 => ⟨239, 75, 34, 3200000, 23886⟩
  | 3 => ⟨239, 75, 34, 3200000, 53414⟩
  | 4 => ⟨239, 75, 34, 3200000, 79971⟩
  | 5 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 6, 1567647, 1824556, 0, 0, 0⟩, ⟨1, 218, 5, 1824557, 2045698, 0, 0, 0⟩, ⟨2, 224, 5, 2045699, 2309613, 0, 0, 0⟩, ⟨3, 218, 5, 2309614, 2631595, 0, 0, 0⟩, ⟨4, 226, 5, 2631596, 3063279, 0, 0, 0⟩, ⟨5, 202, 2, 3063280, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (418089, 65263723, 22521121, 12117559573)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (248391, 32399367, 11233321, 5023993689)
  | 3 => (248391, 32399367, 11233321, 5023993689)
  | 4 => (248391, 32399367, 11233321, 5023993689)
  | 5 => (248391, 32399367, 11233321, 5023993689)
  | _ => (418089, 65263723, 22521121, 12117559573)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_272_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268574⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 309, 7, 1698718, 1989402, 41271789580, 38961151124, 0⟩, ⟨1, 213, 4, 1989403, 2249771, 45615235621, 45306117923, 0⟩, ⟨2, 215, 4, 2249772, 2534220, 21420047364, 21118593354, 0⟩, ⟨1, 231, 4, 2534221, 2919156, 0, 0, 0⟩, ⟨1, 233, 4, 2919157, 3455994, 0, 0, 0⟩, ⟨3, 236, 3, 3455995, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727531, 131025805, 49008570, 27833838863)
  | 1 => (247104, 32107218, 11173668, 4957675866)
  | 2 => (247104, 32107218, 11173668, 4957675866)
  | 3 => (247104, 32107218, 11173668, 4957675866)
  | _ => (727531, 131025805, 49008570, 27833838863)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269069⟩
  | 3 => ⟨239, 75, 34, 3200000, 268959⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 6, 1829789, 2116608, 8406173412, 7044774660, 0⟩, ⟨1, 220, 4, 2116609, 2343074, 58399194780, 58072277190, 0⟩, ⟨1, 221, 4, 2343075, 2619847, 4434435621, 4130426916, 0⟩, ⟨1, 234, 4, 2619848, 3012780, 1039183229, 714796117, 0⟩, ⟨2, 207, 3, 3012781, 3552190, 53941868595, 53724208581, 0⟩, ⟨3, 201, 2, 3552191, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489888, 80489976, 27915825, 15718062024)
  | 1 => (245817, 31816356, 11114015, 4891941054)
  | 2 => (245817, 31816356, 11114015, 4891941054)
  | 3 => (245817, 31816356, 11114015, 4891941054)
  | _ => (489888, 80489976, 27915825, 15718062024)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_286_88_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269089⟩
  | 4 => ⟨239, 75, 34, 3200000, 269113⟩
  | 5 => ⟨239, 75, 34, 3200000, 269116⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 6, 1960860, 2294136, 55820018688, 54232512159, 0⟩, ⟨1, 216, 4, 2294137, 2539956, 23212041490, 22908033182, 0⟩, ⟨2, 231, 4, 2539957, 2885585, 0, 0, 0⟩, ⟨3, 204, 3, 2885586, 3347519, 46857081825, 46645553079, 0⟩, ⟨4, 192, 2, 3347520, 4253683, 150086053080, 149929705746, 0⟩, ⟨5, 202, 2, 4253684, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 5 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_95_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571251, 95937715, 35117435, 19046456515)
  | 1 => (244530, 31526781, 11054362, 4826786679)
  | 2 => (244530, 31526781, 11054362, 4826786679)
  | 3 => (244530, 31526781, 11054362, 4826786679)
  | 4 => (244530, 31526781, 11054362, 4826786679)
  | 5 => (244530, 31526781, 11054362, 4826786679)
  | _ => (571251, 95937715, 35117435, 19046456515)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_95_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | 5, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269073⟩
  | 3 => ⟨239, 75, 34, 3200000, 269090⟩
  | 4 => ⟨239, 75, 34, 3200000, 269131⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 6, 2091931, 2396670, 144980694991, 143654901978, 0⟩, ⟨1, 226, 4, 2396671, 2649814, 13538406392, 13221664309, 0⟩, ⟨1, 235, 4, 2649815, 3022959, 2498377480, 2171526983, 0⟩, ⟨2, 207, 3, 3022960, 3526038, 53941868595, 53724208581, 0⟩, ⟨3, 195, 2, 3526039, 4493202, 140678050140, 140521702806, 0⟩, ⟨4, 204, 2, 4493203, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (243243, 31238493, 10994709, 4762210167)
  | 2 => (243243, 31238493, 10994709, 4762210167)
  | 3 => (243243, 31238493, 10994709, 4762210167)
  | 4 => (243243, 31238493, 10994709, 4762210167)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_307_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269056⟩
  | 3 => ⟨239, 75, 34, 3200000, 269105⟩
  | 4 => ⟨239, 75, 34, 3200000, 269148⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 6, 2223002, 2485117, 108642116796, 107249015212, 0⟩, ⟨1, 229, 4, 2485118, 2780975, 18757588996, 18433293194, 0⟩, ⟨1, 233, 4, 2780976, 3159433, 0, 0, 0⟩, ⟨2, 210, 3, 3159434, 3676071, 37468268595, 37252652337, 0⟩, ⟨3, 196, 2, 3676072, 4648764, 125375653080, 125222371380, 0⟩, ⟨4, 205, 2, 4648765, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716295, 127559499, 48231378, 26764469417)
  | 1 => (241956, 30951492, 10935056, 4698208944)
  | 2 => (241956, 30951492, 10935056, 4698208944)
  | 3 => (241956, 30951492, 10935056, 4698208944)
  | 4 => (241956, 30951492, 10935056, 4698208944)
  | _ => (716295, 127559499, 48231378, 26764469417)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_306_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269099⟩
  | 3 => ⟨239, 75, 34, 3200000, 79860⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 322, 6, 2354073, 2633461, 17065352011, 15694886970, 0⟩, ⟨1, 234, 4, 2633462, 2972574, 0, 0, 0⟩, ⟨2, 205, 3, 2972575, 3406882, 49218677415, 49005104913, 0⟩, ⟨3, 245, 4, 3406883, 3979751, 0, 0, 0⟩, ⟨1, 218, 2, 3979752, 5573316, 154118000286, 153940193514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (713486, 126699945, 48037080, 26501445893)
  | 1 => (240669, 30665778, 10875403, 4634780436)
  | 2 => (240669, 30665778, 10875403, 4634780436)
  | 3 => (240669, 30665778, 10875403, 4634780436)
  | _ => (713486, 126699945, 48037080, 26501445893)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269088⟩
  | 3 => ⟨239, 75, 34, 3200000, 79907⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 321, 6, 2485144, 2755461, 0, 0, 0⟩, ⟨1, 233, 4, 2755462, 3123531, 0, 0, 0⟩, ⟨2, 208, 3, 3123532, 3586097, 32745077415, 32533548669, 0⟩, ⟨3, 242, 4, 3586098, 4197199, 0, 0, 0⟩, ⟨1, 218, 2, 4197200, 5573316, 135676406106, 135503197785, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (710677, 125843200, 47842782, 26240138668)
  | 1 => (239382, 30381351, 10815750, 4571922069)
  | 2 => (239382, 30381351, 10815750, 4571922069)
  | 3 => (239382, 30381351, 10815750, 4571922069)
  | _ => (710677, 125843200, 47842782, 26240138668)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_304_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269111⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269119⟩
  | 4 => ⟨239, 75, 34, 3200000, 269056⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 5, 2616215, 3002876, 243517438290, 242398020963, 0⟩, ⟨1, 205, 3, 3002877, 3391974, 49218677415, 49005104913, 0⟩, ⟨2, 230, 3, 3391975, 3910601, 61615393911, 61367132343, 0⟩, ⟨3, 198, 2, 3910602, 4647959, 113020453080, 112868704197, 0⟩, ⟨4, 209, 2, 4647960, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (707868, 124989264, 47648484, 25980542124)
  | 1 => (238095, 30098211, 10756097, 4509631269)
  | 2 => (238095, 30098211, 10756097, 4509631269)
  | 3 => (238095, 30098211, 10756097, 4509631269)
  | 4 => (238095, 30098211, 10756097, 4509631269)
  | _ => (707868, 124989264, 47648484, 25980542124)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_303_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 269069⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 269067⟩
  | 4 => ⟨239, 75, 34, 3200000, 269189⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 308, 5, 2747286, 3191297, 155472883535, 154379750784, 0⟩, ⟨1, 210, 3, 3191298, 3651774, 37468268595, 37252652337, 0⟩, ⟨2, 237, 3, 3651775, 4243157, 31279389579, 31033171767, 0⟩, ⟨3, 204, 2, 4243158, 5256997, 94204447200, 94052698317, 0⟩, ⟨4, 210, 2, 5256998, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (236808, 29816358, 10696444, 4447905462)
  | 2 => (236808, 29816358, 10696444, 4447905462)
  | 3 => (236808, 29816358, 10696444, 4447905462)
  | 4 => (236808, 29816358, 10696444, 4447905462)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_302_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269616⟩
  | 3 => ⟨239, 75, 34, 3200000, 269066⟩
  | 4 => ⟨239, 75, 34, 3200000, 269225⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2878357, 3340464, 84686083535, 83599641822, 0⟩, ⟨1, 228, 3, 3340465, 3788412, 56505002610, 56260828554, 0⟩, ⟨2, 175, 2, 3788413, 4418665, 45234920700, 45118426608, 0⟩, ⟨3, 206, 2, 4418666, 5484520, 81849247200, 81699031134, 0⟩, ⟨4, 211, 2, 5484521, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | 1 => (235521, 29535792, 10636791, 4386742074)
  | 2 => (235521, 29535792, 10636791, 4386742074)
  | 3 => (235521, 29535792, 10636791, 4386742074)
  | 4 => (235521, 29535792, 10636791, 4386742074)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_301_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269609⟩
  | 3 => ⟨239, 75, 34, 3200000, 269061⟩
  | 4 => ⟨239, 75, 34, 3200000, 269238⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 3009428, 3393740, 35833122916, 35639274962, 0⟩, ⟨1, 230, 3, 3393741, 3851309, 60968993911, 60720812537, 0⟩, ⟨2, 176, 2, 3851310, 4488174, 48182117760, 48064090851, 0⟩, ⟨3, 207, 2, 4488175, 5535467, 66546850140, 66399699708, 0⟩, ⟨4, 211, 2, 5535468, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 4 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176700, 19325755, 7474035, 2484592475)
  | 1 => (234234, 29256513, 10577138, 4326138531)
  | 2 => (234234, 29256513, 10577138, 4326138531)
  | 3 => (234234, 29256513, 10577138, 4326138531)
  | 4 => (234234, 29256513, 10577138, 4326138531)
  | _ => (176700, 19325755, 7474035, 2484592475)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_187_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | 4, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269114⟩
  | 3 => ⟨239, 75, 34, 3200000, 269062⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 210, 3, 3140499, 3617207, 22905119170, 22711387934, 0⟩, ⟨1, 236, 3, 3617208, 4159009, 28280993911, 28036867892, 0⟩, ⟨2, 201, 2, 4159010, 4939810, 85362856020, 85215705588, 0⟩, ⟨3, 212, 2, 4939811, 5573316, 44783647200, 44638029585, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175560, 19112575, 7424380, 2444727815)
  | 1 => (232947, 28978521, 10517485, 4266092259)
  | 2 => (232947, 28978521, 10517485, 4266092259)
  | 3 => (232947, 28978521, 10517485, 4266092259)
  | _ => (175560, 19112575, 7424380, 2444727815)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_186_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 269093⟩
  | 3 => ⟨239, 75, 34, 3200000, 269143⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3271570, 3768205, 9948315444, 9754712439, 0⟩, ⟨1, 237, 3, 3768206, 4344055, 7084202610, 6846159822, 0⟩, ⟨2, 204, 2, 4344056, 5257382, 75954853080, 75807702648, 0⟩, ⟨3, 212, 2, 5257383, 5573316, 8284458960, 8148038247, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174420, 18900535, 7374725, 2405288375)
  | 1 => (231660, 28701816, 10457832, 4206600684)
  | 2 => (231660, 28701816, 10457832, 4206600684)
  | 3 => (231660, 28701816, 10457832, 4206600684)
  | _ => (174420, 18900535, 7374725, 2405288375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_185_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268838⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3402641, 3853734, 227654705940, 226801845132, 0⟩, ⟨1, 240, 3, 3853735, 4442271, 13852189579, 13608133829, 0⟩, ⟨2, 241, 3, 4442272, 5173483, 0, 0, 0⟩, ⟨1, 253, 3, 5173484, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (691014, 119924637, 46482696, 24458572553)
  | 1 => (230373, 28426398, 10398179, 4147661232)
  | 2 => (230373, 28426398, 10398179, 4147661232)
  | _ => (691014, 119924637, 46482696, 24458572553)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_297_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268802⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 3533712, 4082597, 36879406975, 36639400625, 0⟩, ⟨0, 243, 3, 4082598, 4645436, 0, 0, 0⟩, ⟨1, 246, 3, 4645437, 5491257, 0, 0, 0⟩, ⟨0, 254, 3, 5491258, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229086, 28152267, 10338526, 4089271329)
  | 1 => (229086, 28152267, 10338526, 4089271329)
  | _ => (229086, 28152267, 10338526, 4089271329)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268799⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 3664783, 4281609, 24780198255, 24538231122, 0⟩, ⟨0, 247, 3, 4281610, 4758358, 0, 0, 0⟩, ⟨1, 248, 3, 4758359, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227799, 27879423, 10278873, 4031428401)
  | 1 => (227799, 27879423, 10278873, 4031428401)
  | _ => (227799, 27879423, 10278873, 4031428401)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268840⟩
  | 2 => ⟨239, 75, 34, 3200000, 179295⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3795854, 4446717, 8306598255, 8066674878, 0⟩, ⟨1, 241, 3, 4446718, 5082191, 0, 0, 0⟩, ⟨2, 254, 3, 5082192, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | 1 => (226512, 27607866, 10219220, 3974129874)
  | 2 => (226512, 27607866, 10219220, 3974129874)
  | _ => (226512, 27607866, 10219220, 3974129874)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 179324⟩
  | 2 => ⟨239, 75, 34, 3200000, 119678⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 3926925, 4598434, 18060176665, 17810472002, 0⟩, ⟨1, 244, 3, 4598435, 5338733, 0, 0, 0⟩, ⟨2, 254, 3, 5338734, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225225, 27337596, 10159567, 3917373174)
  | 1 => (225225, 27337596, 10159567, 3917373174)
  | 2 => (225225, 27337596, 10159567, 3917373174)
  | _ => (225225, 27337596, 10159567, 3917373174)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 53347⟩
  | 2 => ⟨239, 75, 34, 3200000, 179523⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 4057996, 4709118, 0, 0, 0⟩, ⟨1, 247, 3, 4709119, 5496514, 0, 0, 0⟩, ⟨2, 246, 3, 5496515, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223938, 27068613, 10099914, 3861155727)
  | 1 => (223938, 27068613, 10099914, 3861155727)
  | 2 => (223938, 27068613, 10099914, 3861155727)
  | _ => (223938, 27068613, 10099914, 3861155727)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 80012⟩
  | 1 => ⟨239, 75, 34, 3200000, 269071⟩
  | 2 => ⟨239, 75, 34, 3200000, 269196⟩
  | _ => ⟨210, 71, 31, 3200000, 80012⟩
private def bonds : List AQInterval := [⟨0, 189, 2, 4189067, 4617880, 42486119241, 42369386949, 0⟩, ⟨1, 208, 2, 4617881, 5551145, 69494047200, 69345363951, 0⟩, ⟨2, 213, 2, 5551146, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (166440, 17448175, 7027140, 2140926935)
  | 1 => (222651, 26800917, 10040261, 3805474959)
  | 2 => (222651, 26800917, 10040261, 3805474959)
  | _ => (166440, 17448175, 7027140, 2140926935)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_178_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_207_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 119852⟩
  | 1 => ⟨239, 75, 34, 3200000, 269050⟩
  | _ => ⟨210, 71, 31, 3200000, 119852⟩
private def bonds : List AQInterval := [⟨0, 193, 2, 4320138, 4984170, 36441314013, 36323256138, 0⟩, ⟨1, 213, 2, 4984171, 5573316, 47730844260, 47583693828, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (165300, 17245255, 6977485, 2104807175)
  | 1 => (221364, 26534508, 9980608, 3750328296)
  | _ => (165300, 17245255, 6977485, 2104807175)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_177_66_29.symm
  | 1, _ => groupStats_206_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 269122⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 4451209, 5264617, 63202883195, 63069270463, 0⟩, ⟨1, 213, 2, 5264618, 5573316, 11231656020, 11093702490, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_71_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_71_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (164160, 17043475, 6927830, 2069092115)
  | 1 => (220077, 26269386, 9920955, 3695713164)
  | _ => (164160, 17043475, 6927830, 2069092115)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_176_66_29.symm
  | 1, _ => groupStats_205_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 23919⟩
  | 1 => ⟨239, 75, 34, 3200000, 269183⟩
  | _ => ⟨323, 109, 54, 4200000, 23919⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 4582280, 5502123, 201422181660, 200840061354, 0⟩, ⟨1, 213, 2, 5502124, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665733, 112517304, 44734014, 22288055444)
  | 1 => (218790, 26005551, 9861302, 3641626989)
  | _ => (665733, 112517304, 44734014, 22288055444)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_288_104_52.symm
  | 1, _ => groupStats_204_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 178634⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 178634⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 4713351, 5079967, 237340489280, 236718298970, 0⟩, ⟨1, 229, 2, 5079968, 5573316, 76018803193, 75851839682, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (662924, 111708312, 44539716, 22055065748)
  | 1 => (217503, 25743003, 9801649, 3588067197)
  | _ => (662924, 111708312, 44539716, 22055065748)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_287_104_52.symm
  | 1, _ => groupStats_203_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 301, 3, 4844422, 5337474, 54556535460, 53969956050, 0⟩, ⟨1, 235, 2, 5337475, 5573316, 74757991610, 74586586066, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (660115, 110902129, 44345418, 21823691227)
  | 1 => (216216, 25481742, 9741996, 3535031214)
  | _ => (660115, 110902129, 44345418, 21823691227)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_286_104_52.symm
  | 1, _ => groupStats_202_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 3, 4975493, 5563738, 48445863156, 47452682173, 0⟩, ⟨1, 238, 2, 5563739, 5573316, 47641194494, 47474298076, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_104_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_104_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (657306, 110098755, 44151120, 21593926263)
  | 1 => (214929, 25221768, 9682343, 3482516466)
  | _ => (657306, 110098755, 44151120, 21593926263)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_285_104_52.symm
  | 1, _ => groupStats_201_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 2, 5106564, 5573316, 72444406106, 72279042505, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (213642, 24963081, 9622690, 3430520379)
  | _ => (213642, 24963081, 9622690, 3430520379)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_200_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 231, 2, 5237635, 5573316, 62786803193, 62621481277, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (212355, 24705681, 9563037, 3379040379)
  | _ => (212355, 24705681, 9563037, 3379040379)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_199_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 5368706, 5573316, 67605997386, 67437772209, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_70_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (211068, 24449568, 9503384, 3328073892)
  | _ => (211068, 24449568, 9503384, 3328073892)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_198_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 5 2031 2600 ≤ 5573316) (hReg : Regular d 5 2) : HasBook d 5 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | 34 => exact p34.offer
  | 35 => exact p35.offer
  | 36 => exact p36.offer
  | 37 => exact p37.offer
  | 38 => exact p38.offer
  | 39 => exact p39.offer
  | 40 => exact p40.offer
  | 41 => exact p41.offer
  | _ + 42 => omega

end R5H2

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece2
