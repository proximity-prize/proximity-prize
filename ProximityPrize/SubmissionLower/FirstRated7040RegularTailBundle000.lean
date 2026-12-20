import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCore
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R10H1

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 35669⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1161429, 1967759, 0, 0, 0⟩, ⟨1, 201, 3, 1967760, 2705422, 0, 0, 0⟩, ⟨0, 205, 2, 2705423, 3490114, 74191597386, 74022555183, 0⟩, ⟨0, 215, 2, 3490115, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267524⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 1292500, 2048448, 4387745792, 3333480532, 0⟩, ⟨1, 273, 4, 2048449, 2776220, 0, 0, 0⟩, ⟨2, 207, 2, 2776221, 3547208, 77250791610, 77079076803, 0⟩, ⟨2, 216, 2, 3547209, 5573316, 14463408701, 14225260310, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221595, 28868686, 9355797, 4501860814)
  | _ => (531116, 89916775, 31034475, 18104419295)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_99_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 35692⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1423571, 2194119, 150511792531, 149179429990, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 86889238380, 86734895499, 0⟩, ⟨2, 205, 2, 2902283, 3663112, 60460403193, 60295369896, 0⟩, ⟨2, 219, 2, 3663113, 5573316, 26569185870, 26401479969, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220473, 28611748, 9307364, 4443022012)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_312_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1554642, 2406372, 85538378291, 84212157284, 0⟩, ⟨1, 193, 2, 2406373, 3104872, 84310020744, 84148996353, 0⟩, ⟨1, 209, 2, 3104873, 3877659, 52649197386, 52482827787, 0⟩, ⟨1, 220, 2, 3877660, 5573316, 14194788735, 14029755438, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 280, 4, 1685713, 2583672, 16514326616, 15194630025, 0⟩, ⟨1, 202, 2, 2583673, 3298944, 83471600286, 83302558083, 0⟩, ⟨1, 213, 2, 3298945, 4053781, 44937191610, 44769485709, 0⟩, ⟨1, 222, 2, 4053782, 5573316, 3423588735, 3259891740, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5059⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 5059⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1816784, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3438891, 74191597386, 74022555183, 0⟩, ⟨1, 216, 2, 3438892, 4164466, 35737188735, 35569482834, 0⟩, ⟨1, 223, 2, 4164467, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1947855, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 202, 2, 2871034, 3557932, 56166011949, 56004987558, 0⟩, ⟨1, 218, 2, 3557933, 4227688, 38972383015, 38802004907, 0⟩, ⟨1, 199, 1, 4227689, 5573316, 210575796525, 210468892365, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 2078926, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3667719, 61929200286, 61762830687, 0⟩, ⟨1, 219, 2, 3667720, 4250825, 26569185870, 26401479969, 0⟩, ⟨1, 228, 2, 4250826, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_268_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 2209997, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711930, 49689203193, 49525506198, 0⟩, ⟨1, 220, 2, 3711931, 4270236, 28191583015, 28022542400, 0⟩, ⟨2, 214, 2, 4270237, 5452070, 0, 0, 0⟩, ⟨2, 236, 2, 5452071, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | 2 => (213741, 27093682, 9016766, 4100678494)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_267_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 2341068, 3188968, 93489973434, 92991427980, 0⟩, ⟨1, 210, 2, 3188969, 3862392, 54153194494, 53985490181, 0⟩, ⟨2, 205, 2, 3862393, 4522918, 0, 0, 0⟩, ⟨1, 231, 2, 4522919, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436149, 70275373, 23517431, 13508441443)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | 2 => (212619, 26844598, 8968333, 4045381846)
  | _ => (436149, 70275373, 23517431, 13508441443)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 2472139, 3338880, 77047886706, 76358150022, 0⟩, ⟨1, 213, 2, 3338881, 3988512, 44905191610, 44737489679, 0⟩, ⟨2, 208, 2, 3988513, 4774581, 0, 0, 0⟩, ⟨2, 219, 2, 4774582, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434343, 69766081, 23417800, 13364821099)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | 2 => (211497, 26596636, 8919900, 3990582244)
  | _ => (434343, 69766081, 23417800, 13364821099)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 2603210, 3480435, 53931086706, 53244217950, 0⟩, ⟨1, 216, 2, 3480436, 4094275, 35673188735, 35505490774, 0⟩, ⟨2, 209, 2, 4094276, 4958947, 0, 0, 0⟩, ⟨2, 220, 2, 4958948, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432537, 69258595, 23318169, 13222217533)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | 2 => (210375, 26349796, 8871467, 3936277444)
  | _ => (432537, 69258595, 23318169, 13222217533)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_280_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 3, 2734281, 3593569, 30814286706, 30130285878, 0⟩, ⟨1, 218, 2, 3593570, 4149063, 24901988735, 24735627076, 0⟩, ⟨2, 210, 2, 4149064, 5022360, 0, 0, 0⟩, ⟨2, 220, 2, 5022361, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430731, 68752915, 23218538, 13080627133)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | 2 => (209253, 26104078, 8823034, 3882465202)
  | _ => (430731, 68752915, 23218538, 13080627133)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 925⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2865352, 3664173, 7697486706, 7016353806, 0⟩, ⟨1, 219, 2, 3664174, 4162791, 26389985870, 26222302201, 0⟩, ⟨2, 210, 2, 4162792, 5000368, 0, 0, 0⟩, ⟨2, 220, 2, 5000369, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428925, 68249041, 23118907, 12940046287)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | 2 => (208131, 25859482, 8774601, 3829143274)
  | _ => (428925, 68249041, 23118907, 12940046287)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_278_83_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 2996423, 3810038, 76081209344, 75281479840, 0⟩, ⟨1, 220, 2, 3810039, 4168945, 14082788735, 13917769333, 0⟩, ⟨2, 210, 2, 4168946, 4963066, 0, 0, 0⟩, ⟨2, 220, 2, 4963067, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503608, 81966963, 29388480, 15806538515)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | 2 => (207009, 25616008, 8726168, 3776309416)
  | _ => (503608, 81966963, 29388480, 15806538515)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268931⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3127494, 3961864, 48996409344, 48200040048, 0⟩, ⟨1, 222, 2, 3961865, 4162191, 3311588735, 3147905635, 0⟩, ⟨2, 209, 2, 4162192, 4877692, 0, 0, 0⟩, ⟨3, 221, 2, 4877693, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_46, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501492, 81370251, 29261865, 15638265731)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | 2 => (205887, 25373656, 8677735, 3723961384)
  | 3 => (205887, 25373656, 8677735, 3723961384)
  | _ => (501492, 81370251, 29261865, 15638265731)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_281_90_46.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268859⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3258565, 4075981, 144853853694, 143851559860, 0⟩, ⟨1, 221, 2, 4075982, 4122596, 1740391610, 1578044812, 0⟩, ⟨2, 208, 2, 4122597, 4684509, 0, 0, 0⟩, ⟨3, 218, 2, 4684510, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (636225, 110002325, 40801275, 22454320375)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | 2 => (204765, 25132426, 8629302, 3672096934)
  | 3 => (204765, 25132426, 8629302, 3672096934)
  | _ => (636225, 110002325, 40801275, 22454320375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_99_53.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_33.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1231⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1231⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3389636, 4094904, 44233191610, 44065573049, 0⟩, ⟨1, 214, 2, 4094905, 5022737, 0, 0, 0⟩, ⟨1, 226, 2, 5022738, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (203643, 24892318, 8580869, 3620713822)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3520707, 4223528, 36175585870, 36006688175, 0⟩, ⟨1, 216, 2, 4223529, 5203904, 0, 0, 0⟩, ⟨1, 226, 2, 5203905, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268932⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3651778, 4357669, 25404385870, 25236824477, 0⟩, ⟨1, 223, 2, 4357670, 5240624, 0, 0, 0⟩, ⟨2, 221, 2, 5240625, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 1 => (201399, 24415468, 8484003, 3519382636)
  | 2 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 119685⟩
  | 2 => ⟨239, 75, 34, 3200000, 268917⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3782849, 4487388, 14633185870, 14466960779, 0⟩, ⟨1, 214, 2, 4487389, 5270775, 0, 0, 0⟩, ⟨2, 222, 2, 5270776, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | 1 => (200277, 24178726, 8435570, 3469430074)
  | 2 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 53368⟩
  | 2 => ⟨239, 75, 34, 3200000, 119709⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3913920, 4600543, 6767404650, 6530211045, 0⟩, ⟨1, 215, 2, 4600544, 5421513, 0, 0, 0⟩, ⟨2, 222, 2, 5421514, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | 1 => (199155, 23943106, 8387137, 3419949874)
  | 2 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_33.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨323, 109, 54, 4200000, 10868⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 4044991, 4675037, 0, 0, 0⟩, ⟨1, 261, 2, 4675038, 5496675, 272936051360, 272533642235, 0⟩, ⟨2, 196, 1, 5496676, 5573316, 135161411106, 135069651702, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | 1 => (620925, 105481175, 39794025, 21118275925)
  | 2 => (198033, 23708608, 8338704, 3370939792)
  | _ => (198033, 23708608, 8338704, 3370939792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_65_33.symm
  | 1, _ => groupStats_292_99_53.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨323, 109, 54, 4200000, 267915⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4176062, 4903590, 0, 0, 0⟩, ⟨1, 265, 2, 4903591, 5573316, 253322039040, 252916592865, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_37, tailRank_73_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | _ => (baseRank_73_37, tailRank_73_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_73_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218633, 24704826, 10274345, 3257581084)
  | 1 => (618375, 104736575, 39626150, 20900852725)
  | _ => (218633, 24704826, 10274345, 3257581084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_191_73_37.symm
  | 1, _ => groupStats_291_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨269, 77, 38, 3200000, 2346⟩
  | 1 => ⟨323, 109, 54, 4200000, 35688⟩
  | _ => ⟨269, 77, 38, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 4307133, 4998745, 3327510169, 3132634382, 0⟩, ⟨1, 255, 2, 4998746, 5573316, 190742100640, 190367024965, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_77_38, Koala7000.Anchor25QCert.TailLow7040.tailRank_77_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_77_38, Koala7000.Anchor25QCert.TailLow7040.tailRank_77_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_77_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (361140, 55322540, 18072860, 10134431840)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (361140, 55322540, 18072860, 10134431840)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.groupStats_269_77_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_37, tailRank_67_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | _ => (baseRank_67_37, tailRank_67_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_67_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242165, 32513775, 10540425, 5225037125)
  | 1 => (615825, 103994525, 39458275, 20684916175)
  | _ => (242165, 32513775, 10540425, 5225037125)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_236_67_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 1266⟩
  | 1 => ⟨323, 109, 54, 4200000, 268223⟩
  | _ => ⟨267, 84, 38, 3200000, 1266⟩
private def bonds : List AQInterval := [⟨0, 248, 2, 4438204, 5299433, 64626623196, 64389614196, 0⟩, ⟨1, 256, 2, 5299434, 5573316, 107708119120, 107348228695, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284468, 38229539, 13640309, 6091723019)
  | 1 => (613275, 103255025, 39290400, 20470461175)
  | _ => (284468, 38229539, 13640309, 6091723019)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_233_74_37.symm
  | 1, _ => groupStats_289_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 35654⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 4569275, 5072064, 34348252026, 34126444950, 0⟩, ⟨1, 267, 2, 5072065, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_37, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_37.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (283024, 37893087, 13569306, 6013329703)
  | 1 => (610725, 102518075, 39122525, 20257482625)
  | _ => (283024, 37893087, 13569306, 6013329703)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_232_74_37.symm
  | 1, _ => groupStats_288_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267972⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 4700346, 5397219, 42271330391, 41997104626, 0⟩, ⟨1, 268, 2, 5397220, 5573316, 138158057520, 137770833645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_53, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_53)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (336000, 48002800, 16991000, 8137351600)
  | 1 => (608175, 101783675, 38954650, 20045975425)
  | _ => (336000, 48002800, 16991000, 8137351600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_248_78_42.symm
  | 1, _ => groupStats_287_99_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 4831417, 5573316, 46267318503, 45987579996, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334400, 47606000, 16908060, 8038945200)
  | _ => (334400, 47606000, 16908060, 8038945200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_247_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 2, 4962488, 5573316, 36667318503, 36389485596, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332800, 47210800, 16825120, 7941330800)
  | _ => (332800, 47210800, 16825120, 7941330800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_246_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 269, 2, 5093559, 5573316, 27067318503, 26791391196, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (331200, 46817200, 16742180, 7844505200)
  | _ => (331200, 46817200, 16742180, 7844505200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_245_78_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 2, 5224630, 5573316, 77941641621, 77630895429, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396417, 59488135, 21325549, 10578107113)
  | _ => (396417, 59488135, 21325549, 10578107113)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_260_83_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5355701, 5573316, 91948019423, 91626722956, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (394611, 59018575, 21225918, 10456021513)
  | _ => (394611, 59018575, 21225918, 10456021513)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_259_83_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2031 2600 ≤ 5573316) (hReg : Regular d 10 1) : HasBook d 10 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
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

end R10H1

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R10H2

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268820⟩
  | 2 => ⟨239, 75, 34, 3200000, 269006⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 1030358, 1827983, 7458306975, 7102850643, 0⟩, ⟨1, 198, 3, 1827984, 2550381, 0, 0, 0⟩, ⟨2, 202, 3, 2550382, 3358229, 0, 0, 0⟩, ⟨0, 214, 2, 3358230, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 29385928, 9452663, 4621085656)
  | 1 => (223839, 29385928, 9452663, 4621085656)
  | 2 => (223839, 29385928, 9452663, 4621085656)
  | _ => (223839, 29385928, 9452663, 4621085656)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 35669⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1161429, 1967759, 0, 0, 0⟩, ⟨1, 201, 3, 1967760, 2705422, 0, 0, 0⟩, ⟨0, 205, 2, 2705423, 3490114, 74191597386, 74022555183, 0⟩, ⟨0, 215, 2, 3490115, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267524⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 1292500, 2048448, 4387745792, 3333480532, 0⟩, ⟨1, 273, 4, 2048449, 2776220, 0, 0, 0⟩, ⟨2, 207, 2, 2776221, 3547208, 77250791610, 77079076803, 0⟩, ⟨2, 216, 2, 3547209, 5573316, 14463408701, 14225260310, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221595, 28868686, 9355797, 4501860814)
  | _ => (531116, 89916775, 31034475, 18104419295)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_99_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 35692⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1423571, 2194119, 150511792531, 149179429990, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 86889238380, 86734895499, 0⟩, ⟨2, 205, 2, 2902283, 3663112, 60460403193, 60295369896, 0⟩, ⟨2, 219, 2, 3663113, 5573316, 26569185870, 26401479969, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220473, 28611748, 9307364, 4443022012)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_312_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1554642, 2406372, 85538378291, 84212157284, 0⟩, ⟨1, 193, 2, 2406373, 3104872, 84310020744, 84148996353, 0⟩, ⟨1, 209, 2, 3104873, 3877659, 52649197386, 52482827787, 0⟩, ⟨1, 220, 2, 3877660, 5573316, 14194788735, 14029755438, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 280, 4, 1685713, 2583672, 16514326616, 15194630025, 0⟩, ⟨1, 202, 2, 2583673, 3298944, 83471600286, 83302558083, 0⟩, ⟨1, 213, 2, 3298945, 4053781, 44937191610, 44769485709, 0⟩, ⟨1, 222, 2, 4053782, 5573316, 3423588735, 3259891740, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5059⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 5059⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1816784, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3438891, 74191597386, 74022555183, 0⟩, ⟨1, 216, 2, 3438892, 4164466, 35737188735, 35569482834, 0⟩, ⟨1, 223, 2, 4164467, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1947855, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 202, 2, 2871034, 3557932, 56166011949, 56004987558, 0⟩, ⟨1, 218, 2, 3557933, 4227688, 38972383015, 38802004907, 0⟩, ⟨1, 199, 1, 4227689, 5573316, 210575796525, 210468892365, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 2078926, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3667719, 61929200286, 61762830687, 0⟩, ⟨1, 219, 2, 3667720, 4250825, 26569185870, 26401479969, 0⟩, ⟨1, 228, 2, 4250826, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_268_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 2209997, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711930, 49689203193, 49525506198, 0⟩, ⟨1, 220, 2, 3711931, 4270236, 28191583015, 28022542400, 0⟩, ⟨2, 214, 2, 4270237, 5452070, 0, 0, 0⟩, ⟨2, 236, 2, 5452071, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | 2 => (213741, 27093682, 9016766, 4100678494)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_267_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 2341068, 3188968, 93489973434, 92991427980, 0⟩, ⟨1, 210, 2, 3188969, 3862392, 54153194494, 53985490181, 0⟩, ⟨2, 205, 2, 3862393, 4522918, 0, 0, 0⟩, ⟨1, 231, 2, 4522919, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436149, 70275373, 23517431, 13508441443)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | 2 => (212619, 26844598, 8968333, 4045381846)
  | _ => (436149, 70275373, 23517431, 13508441443)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 3, 2472139, 3338880, 77047886706, 76358150022, 0⟩, ⟨1, 213, 2, 3338881, 3988512, 44905191610, 44737489679, 0⟩, ⟨2, 208, 2, 3988513, 4774581, 0, 0, 0⟩, ⟨2, 219, 2, 4774582, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434343, 69766081, 23417800, 13364821099)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | 2 => (211497, 26596636, 8919900, 3990582244)
  | _ => (434343, 69766081, 23417800, 13364821099)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 2603210, 3480435, 53931086706, 53244217950, 0⟩, ⟨1, 216, 2, 3480436, 4094275, 35673188735, 35505490774, 0⟩, ⟨2, 209, 2, 4094276, 4958947, 0, 0, 0⟩, ⟨2, 220, 2, 4958948, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432537, 69258595, 23318169, 13222217533)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | 2 => (210375, 26349796, 8871467, 3936277444)
  | _ => (432537, 69258595, 23318169, 13222217533)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_280_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 3, 2734281, 3593569, 30814286706, 30130285878, 0⟩, ⟨1, 218, 2, 3593570, 4149063, 24901988735, 24735627076, 0⟩, ⟨2, 210, 2, 4149064, 5022360, 0, 0, 0⟩, ⟨2, 220, 2, 5022361, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430731, 68752915, 23218538, 13080627133)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | 2 => (209253, 26104078, 8823034, 3882465202)
  | _ => (430731, 68752915, 23218538, 13080627133)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 925⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2865352, 3664173, 7697486706, 7016353806, 0⟩, ⟨1, 219, 2, 3664174, 4162791, 26389985870, 26222302201, 0⟩, ⟨2, 210, 2, 4162792, 5000368, 0, 0, 0⟩, ⟨2, 220, 2, 5000369, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428925, 68249041, 23118907, 12940046287)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | 2 => (208131, 25859482, 8774601, 3829143274)
  | _ => (428925, 68249041, 23118907, 12940046287)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_278_83_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 2996423, 3810038, 76081209344, 75281479840, 0⟩, ⟨1, 220, 2, 3810039, 4168945, 14082788735, 13917769333, 0⟩, ⟨2, 210, 2, 4168946, 4963066, 0, 0, 0⟩, ⟨2, 220, 2, 4963067, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503608, 81966963, 29388480, 15806538515)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | 2 => (207009, 25616008, 8726168, 3776309416)
  | _ => (503608, 81966963, 29388480, 15806538515)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268931⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3127494, 3961864, 48996409344, 48200040048, 0⟩, ⟨1, 222, 2, 3961865, 4162191, 3311588735, 3147905635, 0⟩, ⟨2, 209, 2, 4162192, 4877692, 0, 0, 0⟩, ⟨3, 221, 2, 4877693, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_45, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501492, 81370251, 29261865, 15638265731)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | 2 => (205887, 25373656, 8677735, 3723961384)
  | 3 => (205887, 25373656, 8677735, 3723961384)
  | _ => (501492, 81370251, 29261865, 15638265731)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_281_90_45.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268859⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3258565, 4075981, 144853853694, 143851559860, 0⟩, ⟨1, 221, 2, 4075982, 4122596, 1740391610, 1578044812, 0⟩, ⟨2, 208, 2, 4122597, 4684509, 0, 0, 0⟩, ⟨3, 218, 2, 4684510, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (636225, 110002325, 40801275, 22454320375)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | 2 => (204765, 25132426, 8629302, 3672096934)
  | 3 => (204765, 25132426, 8629302, 3672096934)
  | _ => (636225, 110002325, 40801275, 22454320375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_298_99_52.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_32.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1231⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1231⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3389636, 4094904, 44233191610, 44065573049, 0⟩, ⟨1, 214, 2, 4094905, 5025533, 0, 0, 0⟩, ⟨1, 226, 2, 5025534, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (203643, 24892318, 8580869, 3620713822)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3520707, 4223528, 36175585870, 36006688175, 0⟩, ⟨1, 216, 2, 4223529, 5205482, 0, 0, 0⟩, ⟨1, 226, 2, 5205483, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268932⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3651778, 4357669, 25404385870, 25236824477, 0⟩, ⟨1, 223, 2, 4357670, 5240624, 0, 0, 0⟩, ⟨2, 221, 2, 5240625, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 1 => (201399, 24415468, 8484003, 3519382636)
  | 2 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 119685⟩
  | 2 => ⟨239, 75, 34, 3200000, 268917⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3782849, 4487388, 14633185870, 14466960779, 0⟩, ⟨1, 214, 2, 4487389, 5270775, 0, 0, 0⟩, ⟨2, 222, 2, 5270776, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | 1 => (200277, 24178726, 8435570, 3469430074)
  | 2 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 53368⟩
  | 2 => ⟨239, 75, 34, 3200000, 119709⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3913920, 4600543, 6767404650, 6530211045, 0⟩, ⟨1, 215, 2, 4600544, 5421513, 0, 0, 0⟩, ⟨2, 222, 2, 5421514, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | 1 => (199155, 23943106, 8387137, 3419949874)
  | 2 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_32.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨323, 109, 54, 4200000, 10868⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 4044991, 4675037, 0, 0, 0⟩, ⟨1, 261, 2, 4675038, 5496675, 272936051360, 272533642235, 0⟩, ⟨2, 196, 1, 5496676, 5573316, 135161411106, 135069651702, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | 1 => (620925, 105481175, 39794025, 21118275925)
  | 2 => (198033, 23708608, 8338704, 3370939792)
  | _ => (198033, 23708608, 8338704, 3370939792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_65_32.symm
  | 1, _ => groupStats_292_99_52.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨323, 109, 54, 4200000, 267915⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4176062, 4903590, 0, 0, 0⟩, ⟨1, 265, 2, 4903591, 5573316, 253322039040, 252916592865, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_73_36, Koala7000.Anchor25QCert.UpperLow7040.tailRank_73_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_73_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218633, 24704826, 10274345, 3257581084)
  | 1 => (618375, 104736575, 39626150, 20900852725)
  | _ => (218633, 24704826, 10274345, 3257581084)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_191_73_36.symm
  | 1, _ => groupStats_291_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 53318⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 243, 2, 4307133, 5011320, 53394641149, 53166152960, 0⟩, ⟨1, 255, 2, 5011321, 5573316, 190742100640, 190367024965, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (285714, 38540606, 13696660, 6166508504)
  | 1 => (615825, 103994525, 39458275, 20684916175)
  | _ => (285714, 38540606, 13696660, 6166508504)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_234_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 268225⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 248, 2, 4438204, 5306597, 63301823196, 63064978554, 0⟩, ⟨1, 256, 2, 5306598, 5573316, 107708119120, 107348228695, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284271, 38202944, 13625731, 6087495596)
  | 1 => (613275, 103255025, 39290400, 20470461175)
  | _ => (284271, 38202944, 13625731, 6087495596)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_233_74_36.symm
  | 1, _ => groupStats_289_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 35654⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 4569275, 5072064, 33109852026, 32888198589, 0⟩, ⟨1, 267, 2, 5072065, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_74_36, Koala7000.Anchor25QCert.TailLow7040.tailRank_74_36)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_74_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282828, 37866725, 13554802, 6009156569)
  | 1 => (610725, 102518075, 39122525, 20257482625)
  | _ => (282828, 37866725, 13554802, 6009156569)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_232_74_36.symm
  | 1, _ => groupStats_288_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267972⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 4700346, 5397219, 42271330391, 41997104626, 0⟩, ⟨1, 268, 2, 5397220, 5573316, 138158057520, 137770833645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_52, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_52)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (336000, 48002800, 16991000, 8137351600)
  | 1 => (608175, 101783675, 38954650, 20045975425)
  | _ => (336000, 48002800, 16991000, 8137351600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_248_78_41.symm
  | 1, _ => groupStats_287_99_52.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 4831417, 5573316, 46267318503, 45987579996, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334400, 47606000, 16908060, 8038945200)
  | _ => (334400, 47606000, 16908060, 8038945200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_247_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 2, 4962488, 5573316, 36667318503, 36389485596, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332800, 47210800, 16825120, 7941330800)
  | _ => (332800, 47210800, 16825120, 7941330800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_246_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 269, 2, 5093559, 5573316, 27067318503, 26791391196, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (331200, 46817200, 16742180, 7844505200)
  | _ => (331200, 46817200, 16742180, 7844505200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_245_78_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 2, 5224630, 5573316, 77941641621, 77630895429, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396417, 59488135, 21325549, 10578107113)
  | _ => (396417, 59488135, 21325549, 10578107113)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_260_83_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5355701, 5573316, 91948019423, 91626722956, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (394611, 59018575, 21225918, 10456021513)
  | _ => (394611, 59018575, 21225918, 10456021513)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_259_83_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2031 2600 ≤ 5573316) (hReg : Regular d 10 2) : HasBook d 10 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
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

end R10H2

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R10H3

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268831⟩
  | 2 => ⟨239, 75, 34, 3200000, 179320⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 3, 899287, 1678695, 16687106975, 16330505695, 0⟩, ⟨1, 195, 3, 1678696, 2376732, 0, 0, 0⟩, ⟨2, 207, 3, 2376733, 3179574, 0, 0, 0⟩, ⟨0, 212, 2, 3179575, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224560, 29593200, 9475232, 4673119360)
  | 1 => (224560, 29593200, 9475232, 4673119360)
  | 2 => (224560, 29593200, 9475232, 4673119360)
  | _ => (224560, 29593200, 9475232, 4673119360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268823⟩
  | 2 => ⟨239, 75, 34, 3200000, 179428⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 1030358, 1835329, 2351106975, 1996284255, 0⟩, ⟨1, 198, 3, 1835330, 2557023, 0, 0, 0⟩, ⟨2, 203, 3, 2557024, 3359609, 0, 0, 0⟩, ⟨0, 214, 2, 3359610, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223440, 29333360, 9426928, 4612836480)
  | 1 => (223440, 29333360, 9426928, 4612836480)
  | 2 => (223440, 29333360, 9426928, 4612836480)
  | _ => (223440, 29333360, 9426928, 4612836480)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267507⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1161429, 1970684, 0, 0, 0⟩, ⟨1, 272, 4, 1970685, 2707606, 0, 0, 0⟩, ⟨0, 205, 2, 2707607, 3480384, 71762797386, 71594056506, 0⟩, ⟨0, 215, 2, 3480385, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222320, 29074640, 9378624, 4553072160)
  | 1 => (677025, 122507525, 43487275, 26288031175)
  | _ => (222320, 29074640, 9378624, 4553072160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_31.symm
  | 1, _ => groupStats_314_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267515⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 1292500, 2029726, 371745792, 0, 0⟩, ⟨1, 273, 4, 2029727, 2757556, 0, 0, 0⟩, ⟨2, 206, 2, 2757557, 3514312, 73260394494, 73090319694, 0⟩, ⟨2, 217, 2, 3514313, 5573316, 27241453940, 27001720274, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530865, 89874105, 31011885, 18095847645)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221200, 28817040, 9330320, 4493824160)
  | _ => (530865, 89874105, 31011885, 18095847645)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_99_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 53382⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1423571, 2194119, 150511792531, 149179429990, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 84671638380, 84517570620, 0⟩, ⟨2, 205, 2, 2902283, 3664164, 58089203193, 57924464073, 0⟩, ⟨2, 219, 2, 3664165, 5573316, 24159585870, 23992178910, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220080, 28560560, 9282016, 4435090240)
  | 2 => (220080, 28560560, 9282016, 4435090240)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_312_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1554642, 2406372, 85538378291, 84212157284, 0⟩, ⟨1, 199, 2, 2406373, 3108369, 90345203193, 90176462313, 0⟩, ⟨1, 209, 2, 3108370, 3873306, 50258797386, 50092724346, 0⟩, ⟨1, 220, 2, 3873307, 5573316, 11823588735, 11658849615, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (218960, 28305200, 9233712, 4376868160)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 280, 4, 1685713, 2583672, 16514326616, 15194630025, 0⟩, ⟨1, 202, 2, 2583673, 3301007, 81042800286, 80874059406, 0⟩, ⟨1, 213, 2, 3301008, 4047671, 42527591610, 42360184650, 0⟩, ⟨1, 222, 2, 4047672, 5573316, 1071588735, 908183535, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (217840, 28050960, 9185408, 4319155680)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5059⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 5059⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1816784, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3429409, 71762797386, 71594056506, 0⟩, ⟨1, 216, 2, 3429410, 4151938, 33327588735, 33160181775, 0⟩, ⟨1, 223, 2, 4151939, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (216720, 27797840, 9137104, 4261950560)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1947855, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 202, 2, 2871034, 3544426, 53852411949, 53691674589, 0⟩, ⟨1, 217, 2, 3544427, 4184944, 34911585870, 34742844990, 0⟩, ⟨1, 227, 2, 4184945, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215600, 27545840, 9088800, 4205250560)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 2078926, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3668101, 59538800286, 59372727246, 0⟩, ⟨1, 219, 2, 3668102, 4242705, 24159585870, 23992178910, 0⟩, ⟨1, 228, 2, 4242706, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214480, 27294960, 9040496, 4149053440)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_268_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 2209997, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711738, 47337203193, 47173797993, 0⟩, ⟨1, 220, 2, 3711739, 4261598, 25762783015, 25594043723, 0⟩, ⟨2, 213, 2, 4261599, 5439924, 0, 0, 0⟩, ⟨2, 236, 2, 5439925, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213360, 27045200, 8992192, 4093356960)
  | 2 => (213360, 27045200, 8992192, 4093356960)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_267_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 2341068, 3199535, 89035573434, 88537580604, 0⟩, ⟨1, 211, 2, 3199536, 3858376, 53247591610, 53078854700, 0⟩, ⟨2, 205, 2, 3858377, 4516728, 0, 0, 0⟩, ⟨1, 231, 2, 4516729, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435666, 70197248, 23477584, 13493457274)
  | 1 => (212240, 26796560, 8943888, 4038158880)
  | 2 => (212240, 26796560, 8943888, 4038158880)
  | _ => (435666, 70197248, 23477584, 13493457274)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 2472139, 3350595, 70891086706, 70202113850, 0⟩, ⟨1, 213, 2, 3350596, 3981982, 42495591610, 42328188620, 0⟩, ⟨2, 207, 2, 3981983, 4762071, 0, 0, 0⟩, ⟨2, 219, 2, 4762072, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433862, 69688520, 23378118, 13349995978)
  | 1 => (211120, 26549040, 8895584, 3983456960)
  | 2 => (211120, 26549040, 8895584, 3983456960)
  | _ => (433862, 69688520, 23378118, 13349995978)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 2603210, 3486094, 47799886706, 47113778602, 0⟩, ⟨1, 216, 2, 3486095, 4088067, 33263588735, 33096189715, 0⟩, ⟨2, 209, 2, 4088068, 4950974, 0, 0, 0⟩, ⟨2, 220, 2, 4950975, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432058, 69181596, 23278652, 13207550334)
  | 1 => (210000, 26302640, 8847280, 3929248960)
  | 2 => (210000, 26302640, 8847280, 3929248960)
  | _ => (432058, 69181596, 23278652, 13207550334)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_280_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 3, 2734281, 3592785, 24708686706, 24025443354, 0⟩, ⟨1, 218, 2, 3592786, 4141347, 22511588735, 22345523635, 0⟩, ⟨2, 210, 2, 4141348, 5009492, 0, 0, 0⟩, ⟨2, 220, 2, 5009493, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430254, 68676476, 23179186, 13066116734)
  | 1 => (208880, 26057360, 8798976, 3875532640)
  | 2 => (208880, 26057360, 8798976, 3875532640)
  | _ => (430254, 68676476, 23179186, 13066116734)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_83_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2865352, 3637281, 87214595820, 86646316125, 0⟩, ⟨1, 218, 2, 3637282, 4124520, 22463588735, 22297529590, 0⟩, ⟨2, 209, 2, 4124521, 4917270, 0, 0, 0⟩, ⟨2, 220, 2, 4917271, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (505485, 82526595, 29493585, 15968441055)
  | 1 => (207760, 25813200, 8750672, 3822305760)
  | 2 => (207760, 25813200, 8750672, 3822305760)
  | _ => (505485, 82526595, 29493585, 15968441055)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_283_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268930⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 2996423, 3812565, 73034809344, 72235457784, 0⟩, ⟨1, 220, 2, 3812566, 4157159, 11711588735, 11546863510, 0⟩, ⟨2, 209, 2, 4157160, 4916850, 0, 0, 0⟩, ⟨3, 220, 2, 4916851, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503370, 81928050, 29367060, 15799052820)
  | 1 => (206640, 25570160, 8702368, 3769566080)
  | 2 => (206640, 25570160, 8702368, 3769566080)
  | 3 => (206640, 25570160, 8702368, 3769566080)
  | _ => (503370, 81928050, 29367060, 15799052820)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3127494, 3964135, 45962809344, 45166816404, 0⟩, ⟨1, 221, 2, 3964136, 4144389, 0, 0, 0⟩, ⟨2, 209, 2, 4144390, 4830250, 0, 0, 0⟩, ⟨2, 220, 2, 4830251, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_44, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501255, 81331620, 29240535, 15630859560)
  | 1 => (205520, 25328240, 8654064, 3717311360)
  | 2 => (205520, 25328240, 8654064, 3717311360)
  | _ => (501255, 81331620, 29240535, 15630859560)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_281_90_44.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268962⟩
  | 3 => ⟨239, 75, 34, 3200000, 268860⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3258565, 4068498, 150950533951, 150274843921, 0⟩, ⟨1, 220, 2, 4068499, 4102213, 0, 0, 0⟩, ⟨2, 207, 2, 4102214, 4600732, 0, 0, 0⟩, ⟨3, 217, 2, 4600733, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (636225, 110002325, 40801275, 22454320375)
  | 1 => (204400, 25087440, 8605760, 3665539360)
  | 2 => (204400, 25087440, 8605760, 3665539360)
  | 3 => (204400, 25087440, 8605760, 3665539360)
  | _ => (636225, 110002325, 40801275, 22454320375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_298_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_31.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 3389636, 4061199, 43164388735, 42995761397, 0⟩, ⟨1, 214, 2, 4061200, 4977689, 0, 0, 0⟩, ⟨1, 226, 2, 4977690, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203280, 24847760, 8557456, 3614247840)
  | 1 => (203280, 24847760, 8557456, 3614247840)
  | _ => (203280, 24847760, 8557456, 3614247840)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3520707, 4223528, 33746785870, 33578189498, 0⟩, ⟨1, 216, 2, 4223529, 5209948, 0, 0, 0⟩, ⟨1, 226, 2, 5209949, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202160, 24609200, 8509152, 3563434560)
  | 1 => (202160, 24609200, 8509152, 3563434560)
  | _ => (202160, 24609200, 8509152, 3563434560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268936⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3651778, 4362950, 24319583015, 24151022770, 0⟩, ⟨1, 223, 2, 4362951, 5254285, 0, 0, 0⟩, ⟨2, 221, 2, 5254286, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201040, 24371760, 8460848, 3513097280)
  | 1 => (201040, 24371760, 8460848, 3513097280)
  | 2 => (201040, 24371760, 8460848, 3513097280)
  | _ => (201040, 24371760, 8460848, 3513097280)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 119685⟩
  | 2 => ⟨239, 75, 34, 3200000, 268922⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3782849, 4493230, 12242785870, 12076857338, 0⟩, ⟨1, 214, 2, 4493231, 5289387, 0, 0, 0⟩, ⟨2, 222, 2, 5289388, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199920, 24135440, 8412544, 3463233760)
  | 1 => (199920, 24135440, 8412544, 3463233760)
  | 2 => (199920, 24135440, 8412544, 3463233760)
  | _ => (199920, 24135440, 8412544, 3463233760)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 35683⟩
  | 2 => ⟨239, 75, 34, 3200000, 79910⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3913920, 4598855, 3359404650, 3122633850, 0⟩, ⟨1, 215, 2, 4598856, 5419934, 0, 0, 0⟩, ⟨2, 222, 2, 5419935, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198800, 23900240, 8364240, 3413841760)
  | 1 => (198800, 23900240, 8364240, 3413841760)
  | 2 => (198800, 23900240, 8364240, 3413841760)
  | _ => (198800, 23900240, 8364240, 3413841760)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_31.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_31.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2346⟩
  | 1 => ⟨323, 109, 54, 4200000, 16075⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4044991, 4657163, 0, 0, 0⟩, ⟨1, 270, 2, 4657164, 5472875, 329295795929, 328866053354, 0⟩, ⟨2, 196, 1, 5472876, 5573316, 133843011106, 133751415266, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (620925, 105481175, 39794025, 21118275925)
  | 1 => (620925, 105481175, 39794025, 21118275925)
  | 2 => (197680, 23666160, 8315936, 3364919040)
  | _ => (620925, 105481175, 39794025, 21118275925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_292_99_51.symm
  | 1, _ => groupStats_292_99_51.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_208_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 3200000, 2306⟩
  | 1 => ⟨323, 109, 54, 4200000, 178758⟩
  | _ => ⟨223, 83, 38, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4176062, 4843367, 0, 0, 0⟩, ⟨1, 264, 2, 4843368, 5573316, 247064045200, 246661636075, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_35, tailRank_73_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (baseRank_73_35, tailRank_73_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_73_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218322, 24669450, 10251798, 3252930408)
  | 1 => (618375, 104736575, 39626150, 20900852725)
  | _ => (218322, 24669450, 10251798, 3252930408)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_191_73_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_291_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 268172⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 4307133, 5101110, 45417048393, 45192425793, 0⟩, ⟨1, 256, 2, 5101111, 5573316, 152354106800, 151985105225, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_35, tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (baseRank_74_35, tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (285120, 38460120, 13653300, 6153662040)
  | 1 => (615825, 103994525, 39458275, 20684916175)
  | _ => (285120, 38460120, 13653300, 6153662040)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_234_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 268231⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 244, 2, 4438204, 5333161, 51375437539, 51145766687, 0⟩, ⟨1, 256, 2, 5333162, 5573316, 107708119120, 107348228695, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_35, tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (baseRank_74_35, tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (283680, 38123160, 13582590, 6074813400)
  | 1 => (613275, 103255025, 39290400, 20470461175)
  | _ => (283680, 38123160, 13582590, 6074813400)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_233_74_35.symm
  | 1, _ => groupStats_289_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨323, 109, 54, 4200000, 35654⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 4569275, 5072064, 17631479057, 17422477216, 0⟩, ⟨1, 267, 2, 5072065, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_36, tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_79_36, tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258519, 35220226, 11574977, 5735213194)
  | 1 => (610725, 102518075, 39122525, 20257482625)
  | _ => (258519, 35220226, 11574977, 5735213194)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_239_69_33.symm
  | 1, _ => groupStats_288_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267972⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 4700346, 5397219, 42271330391, 41997104626, 0⟩, ⟨1, 268, 2, 5397220, 5573316, 138158057520, 137770833645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (336000, 48002800, 16991000, 8137351600)
  | 1 => (608175, 101783675, 38954650, 20045975425)
  | _ => (336000, 48002800, 16991000, 8137351600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_248_78_40.symm
  | 1, _ => groupStats_287_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 4831417, 5573316, 46267318503, 45987579996, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334400, 47606000, 16908060, 8038945200)
  | _ => (334400, 47606000, 16908060, 8038945200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_247_78_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 2, 4962488, 5573316, 36667318503, 36389485596, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332800, 47210800, 16825120, 7941330800)
  | _ => (332800, 47210800, 16825120, 7941330800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_246_78_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 53234⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 2, 5093559, 5413691, 9739366505, 9485935600, 0⟩, ⟨1, 278, 2, 5413692, 5573316, 200758995929, 200341403142, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_51, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_51)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_40.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (331200, 46817200, 16742180, 7844505200)
  | 1 => (600525, 99595775, 38451025, 19420230925)
  | _ => (331200, 46817200, 16742180, 7844505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_245_78_40.symm
  | 1, _ => groupStats_284_99_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 2, 5224630, 5573316, 75167241621, 74856839628, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395978, 59421956, 21289332, 10566368054)
  | _ => (395978, 59421956, 21289332, 10566368054)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_260_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5355701, 5573316, 89077619423, 88756679065, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (394174, 58952916, 21189866, 10444417654)
  | _ => (394174, 58952916, 21189866, 10444417654)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_259_83_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2031 2600 ≤ 5573316) (hReg : Regular d 10 3) : HasBook d 10 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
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

end R10H3

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R10H4

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268848⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 3, 768216, 1622498, 20706306975, 20349207063, 0⟩, ⟨0, 202, 3, 1622499, 2019637, 0, 0, 0⟩, ⟨1, 200, 3, 2019638, 2744706, 0, 0, 0⟩, ⟨0, 184, 1, 2744707, 5573316, 245689406706, 245582188122, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224874, 29747166, 9472360, 4716992364)
  | 1 => (224874, 29747166, 9472360, 4716992364)
  | _ => (224874, 29747166, 9472360, 4716992364)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_233_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268837⟩
  | 2 => ⟨239, 75, 34, 3200000, 268991⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 3, 899287, 1693044, 6421506975, 6066179271, 0⟩, ⟨1, 195, 3, 1693045, 2392886, 0, 0, 0⟩, ⟨2, 200, 3, 2392887, 3194946, 0, 0, 0⟩, ⟨0, 213, 2, 3194947, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223758, 29487138, 9424310, 4656405840)
  | 1 => (223758, 29487138, 9424310, 4656405840)
  | 2 => (223758, 29487138, 9424310, 4656405840)
  | _ => (223758, 29487138, 9424310, 4656405840)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_232_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 35672⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 3, 1030358, 1845126, 0, 0, 0⟩, ⟨1, 198, 3, 1845127, 2566748, 0, 0, 0⟩, ⟨0, 203, 2, 2566749, 3379002, 77618797386, 77449329996, 0⟩, ⟨0, 214, 2, 3379003, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222642, 29228226, 9376260, 4596338256)
  | 1 => (222642, 29228226, 9376260, 4596338256)
  | _ => (222642, 29228226, 9376260, 4596338256)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_231_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 1161429, 1974454, 22115745792, 21059281152, 0⟩, ⟨1, 185, 2, 1974455, 2710445, 93561232500, 93403727514, 0⟩, ⟨2, 206, 2, 2710446, 3503855, 68364394494, 68194927104, 0⟩, ⟨2, 216, 2, 3503856, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (532224, 90371248, 31071128, 18255177776)
  | 1 => (221526, 28970430, 9328210, 4536787380)
  | 2 => (221526, 28970430, 9328210, 4536787380)
  | _ => (532224, 90371248, 31071128, 18255177776)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_230_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267513⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 4, 1292500, 1981559, 0, 0, 0⟩, ⟨1, 272, 4, 1981560, 2706298, 0, 0, 0⟩, ⟨2, 205, 2, 2706299, 3450473, 66905197386, 66737059152, 0⟩, ⟨2, 187, 1, 3450474, 5573316, 214665408171, 214562620107, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530112, 89746096, 30944870, 18070132784)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (220410, 28713750, 9280160, 4477750980)
  | _ => (530112, 89746096, 30944870, 18070132784)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_295_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_313_99_50.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_229_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1423571, 2194119, 150511792531, 149179429990, 0⟩, ⟨1, 193, 2, 2194120, 2902282, 90735614877, 90571464111, 0⟩, ⟨2, 205, 2, 2902283, 3668160, 53346803193, 53182652427, 0⟩, ⟨2, 219, 2, 3668161, 5573316, 19340385870, 19173576792, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (219294, 28458186, 9232110, 4419226824)
  | 2 => (219294, 28458186, 9232110, 4419226824)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_312_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_228_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1554642, 2406372, 85538378291, 84212157284, 0⟩, ⟨1, 199, 2, 2406373, 3116878, 85487603193, 85319464959, 0⟩, ⟨1, 210, 2, 3116879, 3892591, 46937194494, 46770385416, 0⟩, ⟨1, 221, 2, 3892592, 5573316, 8626785870, 8461305948, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (218178, 28203738, 9184060, 4361212680)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_311_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_227_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 280, 4, 1685713, 2583672, 16514326616, 15194630025, 0⟩, ⟨1, 203, 2, 2583673, 3301306, 77618797386, 77449329996, 0⟩, ⟨1, 213, 2, 3301307, 4029299, 37708391610, 37541582532, 0⟩, ⟨1, 222, 2, 4029300, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (217062, 27950406, 9136010, 4303706316)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_310_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_226_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5059⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 5059⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1816784, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 206, 2, 2735939, 3434328, 68364394494, 68194927104, 0⟩, ⟨1, 216, 2, 3434329, 4141421, 28508388735, 28341579657, 0⟩, ⟨1, 223, 2, 4141422, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (215946, 27698190, 9087960, 4246705500)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_309_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_225_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1947855, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 204, 2, 2871034, 3536576, 51954806106, 51791984496, 0⟩, ⟨1, 217, 2, 3536577, 4166128, 30053985870, 29885847636, 0⟩, ⟨1, 227, 2, 4166129, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (214830, 27447090, 9039910, 4190208000)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_269_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_224_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 2078926, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3668208, 54758000286, 54592520364, 0⟩, ⟨1, 219, 2, 3668209, 4219843, 19340385870, 19173576792, 0⟩, ⟨1, 228, 2, 4219844, 5529494, 0, 0, 0⟩, ⟨1, 226, 2, 5529495, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (213714, 27197106, 8991860, 4134211584)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_268_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_223_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 3, 2209997, 3058442, 104657486706, 103964324706, 0⟩, ⟨1, 208, 2, 3058443, 3723608, 44044400286, 43880249520, 0⟩, ⟨1, 220, 2, 3723609, 4235293, 20905183015, 20737046369, 0⟩, ⟨2, 213, 2, 4235294, 5400214, 0, 0, 0⟩, ⟨2, 236, 2, 5400215, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436500, 70550400, 23498000, 13607649300)
  | 1 => (212598, 26948238, 8943810, 4078714020)
  | 2 => (212598, 26948238, 8943810, 4078714020)
  | _ => (436500, 70550400, 23498000, 13607649300)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_283_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_222_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 2341068, 3220844, 81617486706, 80927183106, 0⟩, ⟨1, 211, 2, 3220845, 3887924, 48389991610, 48221857346, 0⟩, ⟨2, 206, 2, 3887925, 4604798, 0, 0, 0⟩, ⟨1, 232, 2, 4604799, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434700, 70041000, 23398860, 13463489100)
  | 1 => (211482, 26700486, 8895760, 4023713076)
  | 2 => (211482, 26700486, 8895760, 4023713076)
  | _ => (434700, 70041000, 23398860, 13463489100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_221_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 2472139, 3363222, 58577486706, 57890041506, 0⟩, ⟨1, 214, 2, 3363223, 4003229, 39157988735, 38989858441, 0⟩, ⟨2, 208, 2, 4003230, 4823556, 0, 0, 0⟩, ⟨2, 219, 2, 4823557, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432900, 69533400, 23299720, 13320345900)
  | 1 => (210366, 26453850, 8847710, 3969206520)
  | 2 => (210366, 26453850, 8847710, 3969206520)
  | _ => (432900, 69533400, 23299720, 13320345900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_281_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_220_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 3, 2603210, 3487200, 35537486706, 34852899906, 0⟩, ⟨1, 216, 2, 3487201, 4066883, 28444388735, 28277587597, 0⟩, ⟨2, 209, 2, 4066884, 4901763, 0, 0, 0⟩, ⟨2, 220, 2, 4901764, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431100, 69027600, 23200580, 13178216100)
  | 1 => (209250, 26208330, 8799660, 3915192120)
  | 2 => (209250, 26208330, 8799660, 3915192120)
  | _ => (431100, 69027600, 23200580, 13178216100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_280_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_219_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 3, 2734281, 3558906, 12497486706, 11815758306, 0⟩, ⟨1, 217, 2, 3558907, 4087203, 29874785870, 29706669868, 0⟩, ⟨2, 209, 2, 4087204, 4891382, 0, 0, 0⟩, ⟨2, 220, 2, 4891383, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429300, 68523600, 23101440, 13037096100)
  | 1 => (208134, 25963926, 8751610, 3861667644)
  | 2 => (208134, 25963926, 8751610, 3861667644)
  | _ => (429300, 68523600, 23101440, 13037096100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_279_83_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_218_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2865352, 3653848, 80705795820, 80138323623, 0⟩, ⟨1, 218, 2, 3653849, 4099803, 17682788735, 17517322708, 0⟩, ⟨2, 209, 2, 4099804, 4856827, 0, 0, 0⟩, ⟨2, 220, 2, 4856828, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (504768, 82409008, 29429774, 15945743792)
  | 1 => (207018, 25720638, 8703560, 3808630860)
  | 2 => (207018, 25720638, 8703560, 3808630860)
  | _ => (504768, 82409008, 29429774, 15945743792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_283_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_217_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 2996423, 3822127, 63895609344, 63097391616, 0⟩, ⟨1, 220, 2, 3822128, 4121158, 6969188735, 6805051864, 0⟩, ⟨2, 209, 2, 4121159, 4840798, 0, 0, 0⟩, ⟨2, 220, 2, 4840799, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502656, 81811312, 29303516, 15776595824)
  | 1 => (205902, 25478466, 8655510, 3756079536)
  | 2 => (205902, 25478466, 8655510, 3756079536)
  | _ => (502656, 81811312, 29303516, 15776595824)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_282_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_216_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 268959⟩
  | 3 => ⟨239, 75, 34, 3200000, 268851⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 3, 3127494, 3964408, 36862009344, 36067145472, 0⟩, ⟨1, 220, 2, 3964409, 4091604, 0, 0, 0⟩, ⟨2, 207, 2, 4091605, 4654730, 0, 0, 0⟩, ⟨3, 218, 2, 4654731, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500544, 81215728, 29177258, 15608641136)
  | 1 => (204786, 25237410, 8607460, 3704011440)
  | 2 => (204786, 25237410, 8607460, 3704011440)
  | 3 => (204786, 25237410, 8607460, 3704011440)
  | _ => (500544, 81215728, 29177258, 15608641136)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_281_90_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_30.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_215_65_30.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 4 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3258565, 4051215, 37180391610, 37013648037, 0⟩, ⟨1, 214, 2, 4051216, 5050681, 0, 0, 0⟩, ⟨1, 227, 2, 5050682, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203670, 24997470, 8559410, 3652424340)
  | 1 => (203670, 24997470, 8559410, 3652424340)
  | _ => (203670, 24997470, 8559410, 3652424340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_214_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 3389636, 4060614, 39397804650, 39156562836, 0⟩, ⟨1, 214, 2, 4060615, 5009262, 0, 0, 0⟩, ⟨1, 227, 2, 5009263, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 24758646, 8511360, 3601316004)
  | 1 => (202554, 24758646, 8511360, 3601316004)
  | _ => (202554, 24758646, 8511360, 3601316004)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_213_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268916⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3520707, 4263825, 28684204650, 28444291992, 0⟩, ⟨1, 222, 2, 4263826, 5175207, 0, 0, 0⟩, ⟨2, 221, 2, 5175208, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201438, 24520938, 8463310, 3550684200)
  | 1 => (201438, 24520938, 8463310, 3550684200)
  | 2 => (201438, 24520938, 8463310, 3550684200)
  | _ => (201438, 24520938, 8463310, 3550684200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_212_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268948⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3651778, 4397092, 17970604650, 17732021148, 0⟩, ⟨1, 224, 2, 4397093, 5300578, 0, 0, 0⟩, ⟨2, 221, 2, 5300579, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200322, 24284346, 8415260, 3500526696)
  | 1 => (200322, 24284346, 8415260, 3500526696)
  | 2 => (200322, 24284346, 8415260, 3500526696)
  | _ => (200322, 24284346, 8415260, 3500526696)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_211_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 79896⟩
  | 2 => ⟨239, 75, 34, 3200000, 119697⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 3782849, 4510917, 7257004650, 7019750304, 0⟩, ⟨1, 214, 2, 4510918, 5314397, 0, 0, 0⟩, ⟨2, 222, 2, 5314398, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199206, 24048870, 8367210, 3450841260)
  | 1 => (199206, 24048870, 8367210, 3450841260)
  | 2 => (199206, 24048870, 8367210, 3450841260)
  | _ => (199206, 24048870, 8367210, 3450841260)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_30.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_210_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨323, 109, 54, 4200000, 35659⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3913920, 4583879, 0, 0, 0⟩, ⟨1, 260, 2, 4583880, 5396755, 311324045200, 310915561975, 0⟩, ⟨2, 196, 1, 5396756, 5573316, 131206211106, 131114942394, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198090, 23814510, 8319160, 3401625660)
  | 1 => (623475, 106228325, 39961900, 21337190875)
  | 2 => (198090, 23814510, 8319160, 3401625660)
  | _ => (198090, 23814510, 8319160, 3401625660)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_30.symm
  | 1, _ => groupStats_293_99_50.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_209_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2346⟩
  | 1 => ⟨323, 109, 54, 4200000, 16075⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4044991, 4657163, 0, 0, 0⟩, ⟨1, 270, 2, 4657164, 5472875, 329295795929, 328866053354, 0⟩, ⟨2, 196, 1, 5472876, 5573316, 131206211106, 131114942394, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (620925, 105481175, 39794025, 21118275925)
  | 1 => (620925, 105481175, 39794025, 21118275925)
  | 2 => (196974, 23581266, 8271110, 3352877664)
  | _ => (620925, 105481175, 39794025, 21118275925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_99_50.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_292_99_50.symm
  | 2, _ => groupStats_208_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 4176062, 4877812, 58969037539, 58738424606, 0⟩, ⟨1, 279, 2, 4877813, 5573316, 341484152966, 341036201986, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_34, tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | _ => (baseRank_74_34, tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (285565, 38663205, 13652380, 6211499385)
  | 1 => (618375, 104736575, 39626150, 20900852725)
  | _ => (285565, 38663205, 13652380, 6211499385)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_235_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_291_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 268167⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 4307133, 5172212, 41157844767, 40932311052, 0⟩, ⟨1, 257, 2, 5172213, 5573316, 158612100640, 158240062015, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_34, tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | _ => (baseRank_74_34, tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284130, 38325980, 13582030, 6132251510)
  | 1 => (615825, 103994525, 39458275, 20684916175)
  | _ => (284130, 38325980, 13582030, 6132251510)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_234_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_290_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 249, 2, 4438204, 5384000, 54604219638, 54367041516, 0⟩, ⟨1, 187, 1, 5384001, 5573316, 109257424335, 109174130559, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_34, tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_30)
  | _ => (baseRank_74_34, tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282695, 37990190, 13511680, 6053676650)
  | 1 => (193626, 22888230, 8126960, 3209416980)
  | _ => (282695, 37990190, 13511680, 6053676650)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_233_74_34.symm
  | 1, _ => groupStats_205_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨323, 109, 54, 4200000, 35654⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 4569275, 5072064, 12274679057, 12066341794, 0⟩, ⟨1, 267, 2, 5072065, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_79_36, tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_79_36, tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_69_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_69_32.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257697, 35107820, 11519497, 5716948798)
  | 1 => (610725, 102518075, 39122525, 20257482625)
  | _ => (257697, 35107820, 11519497, 5716948798)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_239_69_32.symm
  | 1, _ => groupStats_288_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267972⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 4700346, 5397219, 42271330391, 41997104626, 0⟩, ⟨1, 268, 2, 5397220, 5573316, 138158057520, 137770833645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_99_50, Koala7000.Anchor25QCert.UpperLow7040.tailRank_99_50)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (336000, 48002800, 16991000, 8137351600)
  | 1 => (608175, 101783675, 38954650, 20045975425)
  | _ => (336000, 48002800, 16991000, 8137351600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_248_78_39.symm
  | 1, _ => groupStats_287_99_50.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 4831417, 5573316, 46267318503, 45987579996, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334400, 47606000, 16908060, 8038945200)
  | _ => (334400, 47606000, 16908060, 8038945200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_247_78_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 267, 2, 4962488, 5573316, 36667318503, 36389485596, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_78_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_78_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332800, 47210800, 16825120, 7941330800)
  | _ => (332800, 47210800, 16825120, 7941330800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_246_78_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 5093559, 5573316, 95404028278, 95085818486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (396900, 59759400, 21316920, 10665507900)
  | _ => (396900, 59759400, 21316920, 10665507900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_261_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 2, 5224630, 5573316, 58117659497, 57816469492, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395100, 59289600, 21217780, 10542890100)
  | _ => (395100, 59289600, 21217780, 10542890100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_260_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5355701, 5573316, 83336819423, 83016591283, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_83_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393300, 58821600, 21118640, 10421210100)
  | _ => (393300, 58821600, 21118640, 10421210100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_259_83_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 4 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2031 2600 ≤ 5573316) (hReg : Regular d 10 4) : HasBook d 10 4 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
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

end R10H4

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.RegularTail7040

namespace R10H5

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268833⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 3, 637145, 1529616, 19439106975, 19082164275, 0⟩, ⟨0, 201, 3, 1529617, 1982653, 0, 0, 0⟩, ⟨1, 200, 3, 1982654, 2744687, 0, 0, 0⟩, ⟨0, 211, 2, 2744688, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224775, 29846420, 9444490, 4752375830)
  | 1 => (224775, 29846420, 9444490, 4752375830)
  | _ => (224775, 29846420, 9444490, 4752375830)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_234_65_29.symm
  | 1, _ => groupStats_234_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 5 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 268827⟩
  | 2 => ⟨239, 75, 34, 3200000, 268994⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 3, 768216, 1548466, 5231106975, 4875926955, 0⟩, ⟨1, 193, 3, 1548467, 2222425, 0, 0, 0⟩, ⟨2, 197, 3, 2222426, 3026950, 0, 0, 0⟩, ⟨0, 212, 2, 3026951, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223665, 29586680, 9396815, 4691596670)
  | 1 => (223665, 29586680, 9396815, 4691596670)
  | 2 => (223665, 29586680, 9396815, 4691596670)
  | _ => (223665, 29586680, 9396815, 4691596670)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_233_65_29.symm
  | 1, _ => groupStats_233_65_29.symm
  | 2, _ => groupStats_233_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 6 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 23885⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 3, 899287, 1709405, 0, 0, 0⟩, ⟨1, 196, 3, 1709406, 2421386, 0, 0, 0⟩, ⟨0, 201, 2, 2421387, 3224378, 80930797386, 80760919101, 0⟩, ⟨0, 213, 2, 3224379, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222555, 29328050, 9349140, 4631335880)
  | 1 => (222555, 29328050, 9349140, 4631335880)
  | _ => (222555, 29328050, 9349140, 4631335880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_232_65_29.symm
  | 1, _ => groupStats_232_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 7 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 10793⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 4, 1030358, 1847126, 35667745792, 34609599857, 0⟩, ⟨1, 183, 2, 1847127, 2577249, 97391632500, 97233652305, 0⟩, ⟨2, 204, 2, 2577250, 3350929, 71676394494, 71506516209, 0⟩, ⟨2, 215, 2, 3350930, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (533071, 90782202, 31086076, 18397738254)
  | 1 => (221445, 29070530, 9301465, 4571591240)
  | 2 => (221445, 29070530, 9301465, 4571591240)
  | _ => (533071, 90782202, 31086076, 18397738254)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_297_90_42.symm
  | 1, _ => groupStats_231_65_29.symm
  | 2, _ => groupStats_231_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 8 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 267505⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 266, 4, 1161429, 1920612, 1955745792, 901782252, 0⟩, ⟨1, 271, 4, 1920613, 2651354, 25563245001, 24705293859, 0⟩, ⟨2, 205, 2, 2651355, 3423317, 73103591610, 72932391315, 0⟩, ⟨2, 216, 2, 3423318, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => rank_eq_99_49.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | 1 => (677025, 122507525, 43487275, 26288031175)
  | 2 => (220335, 28814120, 9253790, 4512360530)
  | _ => (530964, 90156423, 30960258, 18211881891)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_296_90_42.symm
  | 1, _ => groupStats_314_99_49.symm
  | 2, _ => groupStats_230_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 9 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267491⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 1292500, 1938426, 76516992608, 76101869161, 0⟩, ⟨1, 272, 4, 1938427, 2659456, 27919432874, 27056444596, 0⟩, ⟨2, 205, 2, 2659457, 3412977, 73103591610, 72932391315, 0⟩, ⟨2, 188, 1, 3412978, 5573316, 212627006706, 212523889926, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => rank_eq_99_49.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (377364, 58844266, 19129032, 10977517694)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (219225, 28558820, 9206115, 4453641530)
  | _ => (377364, 58844266, 19129032, 10977517694)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_274_78_38.symm
  | 1, _ => groupStats_313_99_49.symm
  | 2, _ => groupStats_229_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 10 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1423571, 2211633, 145772025042, 144440110521, 0⟩, ⟨1, 196, 2, 2211634, 2919189, 87522806106, 87355571841, 0⟩, ⟨1, 206, 2, 2919190, 3692533, 47586800286, 47422210041, 0⟩, ⟨1, 220, 2, 3692534, 5573316, 13631583015, 13464348750, 0⟩]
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
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (218115, 28304630, 9158440, 4395432020)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_312_99_49.symm
  | 1, _ => groupStats_228_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 11 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1554642, 2417469, 81744646489, 80418784080, 0⟩, ⟨1, 200, 2, 2417470, 3142780, 79554800286, 79386244011, 0⟩, ⟨1, 210, 2, 3142781, 3884274, 39708394494, 39542482239, 0⟩, ⟨1, 221, 2, 3884275, 5573316, 1455585870, 1290995625, 0⟩]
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
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (217005, 28051550, 9110765, 4337729780)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_311_99_49.symm
  | 1, _ => groupStats_227_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 12 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 280, 4, 1685713, 2589956, 14199804673, 12880326860, 0⟩, ⟨1, 203, 2, 2589957, 3297322, 70274797386, 70106241111, 0⟩, ⟨1, 213, 2, 3297323, 3999950, 30479591610, 30313679355, 0⟩, ⟨1, 222, 2, 3999951, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (215895, 27799580, 9063090, 4280532590)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_310_99_49.symm
  | 1, _ => groupStats_226_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 13 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 5059⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 5059⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1816784, 2741018, 4763679760, 3445093885, 0⟩, ⟨1, 206, 2, 2741019, 3409673, 61020394494, 60851838219, 0⟩, ⟨1, 215, 2, 3409674, 4067230, 19823591610, 19659001365, 0⟩, ⟨1, 197, 1, 4067231, 5573316, 205980597969, 205874837169, 0⟩]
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
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (214785, 27548720, 9015415, 4223838230)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_309_99_49.symm
  | 1, _ => groupStats_225_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 14 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1947855, 2873235, 28246536648, 27659978676, 0⟩, ⟨1, 204, 2, 2873236, 3541615, 44898806106, 44736859881, 0⟩, ⟨1, 217, 2, 3541616, 4127636, 22767585870, 22600351605, 0⟩, ⟨1, 227, 2, 4127637, 5540343, 0, 0, 0⟩, ⟨1, 225, 2, 5540344, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369369, 56669626, 18714722, 10385999624)
  | 1 => (213675, 27298970, 8967740, 4167644480)
  | _ => (369369, 56669626, 18714722, 10385999624)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_269_78_38.symm
  | 1, _ => groupStats_224_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 15 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 2078926, 2993789, 15454536648, 14870517888, 0⟩, ⟨1, 207, 2, 2993790, 3669554, 48962797386, 48796885131, 0⟩, ⟨1, 219, 2, 3669555, 4178520, 12111585870, 11945673615, 0⟩, ⟨1, 227, 2, 4178521, 5421518, 0, 0, 0⟩, ⟨1, 226, 2, 5421519, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (367770, 56239495, 18631860, 10270294385)
  | 1 => (212565, 27050330, 8920065, 4111949120)
  | _ => (367770, 56239495, 18631860, 10270294385)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_268_78_38.symm
  | 1, _ => groupStats_223_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 16 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 3, 2209997, 3098504, 86033486706, 85342635246, 0⟩, ⟨1, 209, 2, 3098505, 3780526, 38306797386, 38142207141, 0⟩, ⟨2, 222, 2, 3780527, 4398210, 2972383015, 2806471157, 0⟩, ⟨1, 218, 2, 4398211, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435045, 70314335, 23380890, 13562216915)
  | 1 => (211455, 26802800, 8872390, 4056749930)
  | 2 => (211455, 26802800, 8872390, 4056749930)
  | _ => (435045, 70314335, 23380890, 13562216915)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_283_83_38.symm
  | 1, _ => groupStats_222_65_29.symm
  | 2, _ => groupStats_222_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 17 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 3, 2341068, 3241414, 63070286706, 62382284118, 0⟩, ⟨1, 212, 2, 3241415, 3886144, 29049194494, 28884604646, 0⟩, ⟨2, 206, 2, 3886145, 4613804, 0, 0, 0⟩, ⟨1, 231, 2, 4613805, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433251, 69806633, 23282233, 13418537249)
  | 1 => (210345, 26556380, 8824715, 4002044690)
  | 2 => (210345, 26556380, 8824715, 4002044690)
  | _ => (433251, 69806633, 23282233, 13418537249)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_282_83_38.symm
  | 1, _ => groupStats_221_65_29.symm
  | 2, _ => groupStats_221_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 18 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 3, 2472139, 3370915, 40107086706, 39421932990, 0⟩, ⟨1, 214, 2, 3370916, 3968546, 31871588735, 31704362410, 0⟩, ⟨2, 207, 2, 3968547, 4750896, 0, 0, 0⟩, ⟨2, 220, 2, 4750897, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431457, 69300725, 23183576, 13275871193)
  | 1 => (209235, 26311070, 8777040, 3947831180)
  | 2 => (209235, 26311070, 8777040, 3947831180)
  | _ => (431457, 69300725, 23183576, 13275871193)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_281_83_38.symm
  | 1, _ => groupStats_220_65_29.symm
  | 2, _ => groupStats_220_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 19 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 3, 2603210, 3458052, 17143886706, 16461581862, 0⟩, ⟨1, 215, 2, 3458053, 3990243, 19791591610, 19627005335, 0⟩, ⟨2, 207, 2, 3990244, 4735730, 0, 0, 0⟩, ⟨1, 222, 2, 4735731, 5573316, 0, 0, 0⟩]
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
  | 0 => (baseRank_83_38, tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429663, 68796611, 23084919, 13134215159)
  | 1 => (208125, 26066870, 8729365, 3894107180)
  | 2 => (208125, 26066870, 8729365, 3894107180)
  | _ => (429663, 68796611, 23084919, 13134215159)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_280_83_38.symm
  | 1, _ => groupStats_219_65_29.symm
  | 2, _ => groupStats_219_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 20 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268843⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 3, 2734281, 3511457, 98993788422, 98421110364, 0⟩, ⟨1, 216, 2, 3511458, 4007740, 21167588735, 21001690375, 0⟩, ⟨2, 207, 2, 4007741, 4711684, 0, 0, 0⟩, ⟨3, 219, 2, 4711685, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (505680, 82811421, 29450442, 16077857509)
  | 1 => (207015, 25823780, 8681690, 3840870470)
  | 2 => (207015, 25823780, 8681690, 3840870470)
  | 3 => (207015, 25823780, 8681690, 3840870470)
  | _ => (505680, 82811421, 29450442, 16077857509)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_284_90_42.symm
  | 1, _ => groupStats_218_65_29.symm
  | 2, _ => groupStats_218_65_29.symm
  | 3, _ => groupStats_218_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 21 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 5 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268848⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 3, 2865352, 3684697, 72024188422, 71454856280, 0⟩, ⟨1, 218, 2, 3684698, 4044616, 10511588735, 10347012385, 0⟩, ⟨2, 208, 2, 4044617, 4733242, 0, 0, 0⟩, ⟨3, 219, 2, 4733243, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503573, 82213033, 29324624, 15907915317)
  | 1 => (205905, 25581800, 8634015, 3788118830)
  | 2 => (205905, 25581800, 8634015, 3788118830)
  | 3 => (205905, 25581800, 8634015, 3788118830)
  | _ => (503573, 82213033, 29324624, 15907915317)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_283_90_42.symm
  | 1, _ => groupStats_217_65_29.symm
  | 2, _ => groupStats_217_65_29.symm
  | 3, _ => groupStats_217_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 22 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 5 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 268863⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 284, 3, 2996423, 3836227, 48663609344, 47867281336, 0⟩, ⟨1, 219, 2, 3836228, 4034958, 0, 0, 0⟩, ⟨2, 207, 2, 4034959, 4610932, 0, 0, 0⟩, ⟨3, 217, 2, 4610933, 5573316, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 3 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_90_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_90_42.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 3, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501466, 81616752, 29198806, 15739167794)
  | 1 => (204795, 25340930, 8586340, 3735850040)
  | 2 => (204795, 25340930, 8586340, 3735850040)
  | 3 => (204795, 25340930, 8586340, 3735850040)
  | _ => (501466, 81616752, 29198806, 15739167794)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_282_90_42.symm
  | 1, _ => groupStats_216_65_29.symm
  | 2, _ => groupStats_216_65_29.symm
  | 3, _ => groupStats_216_65_29.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 2031 2600 5573316 (323, 109, 54, 4200000) 23 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 5 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 925⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 925⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3127494, 3948577, 43164385870, 42994621127, 0⟩, ⟨1, 213, 2, 3948578, 4969113, 0, 0, 0⟩, ⟨1, 227, 2, 4969114, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203685, 25101170, 8538665, 3684061880)
  | 1 => (203685, 25101170, 8538665, 3684061880)
  | _ => (203685, 25101170, 8538665, 3684061880)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_215_65_29.symm
  | 1, _ => groupStats_215_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 24 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3258565, 3983665, 32508385870, 32339943137, 0⟩, ⟨1, 214, 2, 3983666, 4970702, 0, 0, 0⟩, ⟨1, 228, 2, 4970703, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202575, 24862520, 8490990, 3632752130)
  | 1 => (202575, 24862520, 8490990, 3632752130)
  | _ => (202575, 24862520, 8490990, 3632752130)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_214_65_29.symm
  | 1, _ => groupStats_214_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 25 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268894⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3389636, 4154179, 28943404650, 28703459835, 0⟩, ⟨1, 221, 2, 4154180, 5091853, 0, 0, 0⟩, ⟨2, 221, 2, 5091854, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201465, 24624980, 8443315, 3581918570)
  | 1 => (201465, 24624980, 8443315, 3581918570)
  | 2 => (201465, 24624980, 8443315, 3581918570)
  | _ => (201465, 24624980, 8443315, 3581918570)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_213_65_29.symm
  | 1, _ => groupStats_213_65_29.symm
  | 2, _ => groupStats_213_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 26 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 268926⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3520707, 4297692, 18287404650, 18048781845, 0⟩, ⟨1, 223, 2, 4297693, 5216311, 0, 0, 0⟩, ⟨2, 221, 2, 5216312, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200355, 24388550, 8395640, 3531558980)
  | 1 => (200355, 24388550, 8395640, 3531558980)
  | 2 => (200355, 24388550, 8395640, 3531558980)
  | _ => (200355, 24388550, 8395640, 3531558980)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_212_65_29.symm
  | 1, _ => groupStats_212_65_29.symm
  | 2, _ => groupStats_212_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 27 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 119707⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3651778, 4424877, 7631404650, 7394103855, 0⟩, ⟨1, 218, 2, 4424878, 5310113, 0, 0, 0⟩, ⟨2, 221, 2, 5310114, 5573316, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199245, 24153230, 8347965, 3481671140)
  | 1 => (199245, 24153230, 8347965, 3481671140)
  | 2 => (199245, 24153230, 8347965, 3481671140)
  | _ => (199245, 24153230, 8347965, 3481671140)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_211_65_29.symm
  | 1, _ => groupStats_211_65_29.symm
  | 2, _ => groupStats_211_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 28 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨323, 109, 54, 4200000, 79695⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3782849, 4502961, 0, 0, 0⟩, ⟨1, 259, 2, 4502962, 5306353, 305066051360, 304660605185, 0⟩, ⟨2, 196, 1, 5306354, 5573316, 136761409638, 136668868938, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | 1, _ => rank_eq_99_49.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198135, 23919020, 8300290, 3432252830)
  | 1 => (626025, 106978025, 40129775, 21557602675)
  | 2 => (198135, 23919020, 8300290, 3432252830)
  | _ => (198135, 23919020, 8300290, 3432252830)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_210_65_29.symm
  | 1, _ => groupStats_294_99_49.symm
  | 2, _ => groupStats_210_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 29 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2333⟩
  | 1 => ⟨323, 109, 54, 4200000, 178497⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 300, 3, 3913920, 4539486, 15621509820, 14631431520, 0⟩, ⟨1, 303, 3, 4539487, 5316277, 0, 0, 0⟩, ⟨2, 196, 1, 5316278, 5573316, 136761409638, 136668868938, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_49, tailRank_99_49)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | 1, _ => rank_eq_99_49.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (623475, 106228325, 39961900, 21337190875)
  | 1 => (623475, 106228325, 39961900, 21337190875)
  | 2 => (197025, 23685920, 8252615, 3383301830)
  | _ => (623475, 106228325, 39961900, 21337190875)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_293_99_49.symm
  | 1, _ => groupStats_293_99_49.symm
  | 2, _ => groupStats_209_65_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2031 2600 5573316 (323, 109, 54, 4200000) 30 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 306, 3, 4044991, 4750873, 0, 0, 0⟩, ⟨0, 278, 2, 4750874, 5573316, 379985546854, 379531530111, 0⟩]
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
  | 0 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_99_49, tailRank_99_49)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_99_49.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (620925, 105481175, 39794025, 21118275925)
  | _ => (620925, 105481175, 39794025, 21118275925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_292_99_49.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 31 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 267909⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 245, 2, 4176062, 5060009, 55673026766, 55438545862, 0⟩, ⟨1, 267, 2, 5060010, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_33, tailRank_74_33)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_74_33, tailRank_74_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_74_33.symm
  | 1, _ => rank_eq_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (284172, 38473771, 13553505, 6181138579)
  | 1 => (618375, 104736575, 39626150, 20900852725)
  | _ => (284172, 38473771, 13553505, 6181138579)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_235_74_33.symm
  | 1, _ => groupStats_291_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 32 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨323, 109, 54, 4200000, 267960⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 247, 2, 4307133, 5258461, 41964226766, 41731446610, 0⟩, ⟨1, 267, 2, 5258462, 5573316, 176546051360, 176152753385, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_33, tailRank_74_33)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_74_33, tailRank_74_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_74_33.symm
  | 1, _ => rank_eq_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (282744, 38138191, 13483652, 6102277279)
  | 1 => (615825, 103994525, 39458275, 20684916175)
  | _ => (282744, 38138191, 13483652, 6102277279)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_234_74_33.symm
  | 1, _ => groupStats_290_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 33 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 3200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 23899⟩
  | _ => ⟨267, 84, 38, 3200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 250, 2, 4438204, 5431705, 47077816092, 46840163952, 0⟩, ⟨1, 191, 1, 5431706, 5573316, 115247818455, 115161447135, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_38, tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_84_38, tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_74_33, tailRank_74_33)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_65_29, Koala7000.Anchor25QCert.UpperLow7040.tailRank_65_29)
  | _ => (baseRank_74_33, tailRank_74_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_74_33.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (281316, 37804039, 13413799, 6024085711)
  | 1 => (192585, 22764620, 8061915, 3192126530)
  | _ => (281316, 37804039, 13413799, 6024085711)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_233_74_33.symm
  | 1, _ => groupStats_205_65_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 34 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 981⟩
  | 1 => ⟨323, 109, 54, 4200000, 79686⟩
  | _ => ⟨284, 88, 43, 2000000, 981⟩
private def bonds : List AQInterval := [⟨0, 258, 2, 4569275, 5097285, 48101338366, 47829121421, 0⟩, ⟨1, 267, 2, 5097286, 5573316, 221192039040, 220789629915, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => rank_eq_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (337389, 48370816, 17057482, 8231395094)
  | 1 => (610725, 102518075, 39122525, 20257482625)
  | _ => (337389, 48370816, 17057482, 8231395094)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_249_78_38.symm
  | 1, _ => groupStats_288_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 35 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 267976⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 4700346, 5412401, 41407330391, 41133276130, 0⟩, ⟨1, 268, 2, 5412402, 5573316, 138158057520, 137770833645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => rank_eq_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (335790, 47972665, 16974620, 8132255495)
  | 1 => (608175, 101783675, 38954650, 20045975425)
  | _ => (335790, 47972665, 16974620, 8132255495)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_248_78_38.symm
  | 1, _ => groupStats_287_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 36 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 4831417, 5573316, 45385318503, 45105755073, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (334191, 47576113, 16891758, 8033910599)
  | _ => (334191, 47576113, 16891758, 8033910599)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_247_78_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 37 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨323, 109, 54, 4200000, 35628⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 256, 2, 4962488, 5291285, 20015362469, 19758289486, 0⟩, ⟨1, 278, 2, 5291286, 5573316, 245421783629, 244995086044, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_109_54, Koala7000.Anchor25QCert.UpperLow7040.tailRank_109_54)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_284_88_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_38, tailRank_78_38)
  | 1 => (baseRank_99_49, tailRank_99_49)
  | _ => (baseRank_78_38, tailRank_78_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_78_38.symm
  | 1, _ => rank_eq_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332592, 47181160, 16808896, 7936357208)
  | 1 => (603075, 100322525, 38618900, 19627354675)
  | _ => (332592, 47181160, 16808896, 7936357208)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_246_78_38.symm
  | 1, _ => groupStats_285_99_49.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2031 2600 5573316 (323, 109, 54, 4200000) 38 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 10 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5093559, 5573316, 92332019423, 92010675316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395577, 59559305, 21210436, 10629882653)
  | _ => (395577, 59559305, 21210436, 10629882653)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_261_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 39 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 5224630, 5573316, 77826415010, 77505118543, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (393783, 59091071, 21111779, 10507673579)
  | _ => (393783, 59091071, 21111779, 10507673579)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_260_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 40 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5355701, 5573316, 74725619423, 74406459610, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_38, tailRank_83_38)
  | _ => (baseRank_83_38, tailRank_83_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 5)
  | 0, _ => rank_eq_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (391989, 58624631, 21013122, 10386399179)
  | _ => (391989, 58624631, 21013122, 10386399179)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 10) (b.u - 5)
  | 0, _ => groupStats_259_83_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2031 2600 5573316 (323, 109, 54, 4200000) 41 10 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 10 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 10 - 5 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 10 2031 2600 ≤ 5573316) (hReg : Regular d 10 5) : HasBook d 10 5 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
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

end R10H5

end Koala7000.Anchor25QCert.RegularTail7040

end BundlePiece4
