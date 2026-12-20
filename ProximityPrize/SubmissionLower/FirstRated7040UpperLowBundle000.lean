import ProximityPrize.SubmissionLower.FirstRated7040MidLowBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCore

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R10H1

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68282⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1165419, 1967759, 0, 0, 0⟩, ⟨1, 201, 3, 1967760, 2705422, 0, 0, 0⟩, ⟨0, 205, 2, 2705423, 3490114, 74191597386, 74022555183, 0⟩, ⟨0, 215, 2, 3490115, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_230_65_33.symm
  | 1, _ => groupStats_230_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342748⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 1296490, 2048448, 4387745792, 3333480532, 0⟩, ⟨1, 273, 4, 2048449, 2776220, 0, 0, 0⟩, ⟨2, 207, 2, 2776221, 3547208, 77250791610, 77079076803, 0⟩, ⟨2, 216, 2, 3547209, 4434613, 35737188735, 35569482834, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_46, tailRank_90_46)
  | 1 => (baseRank_99_53, tailRank_99_53)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_90_46, tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_90_46.symm
  | 1, _ => rank_eq_99_53.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221595, 28868686, 9355797, 4501860814)
  | _ => (531116, 89916775, 31034475, 18104419295)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_295_90_46.symm
  | 1, _ => groupStats_313_99_53.symm
  | 2, _ => groupStats_229_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45455⟩
  | 1 => ⟨239, 75, 34, 3200000, 68326⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45455⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1427561, 2194119, 165413679760, 164079908635, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 86889238380, 86734895499, 0⟩, ⟨2, 205, 2, 2902283, 3663112, 60460403193, 60295369896, 0⟩, ⟨2, 219, 2, 3663113, 4434613, 26569185870, 26401479969, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220473, 28611748, 9307364, 4443022012)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_312_99_53.symm
  | 1, _ => groupStats_228_65_33.symm
  | 2, _ => groupStats_228_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 101728⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 101728⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1558632, 2406372, 111863679760, 110534970385, 0⟩, ⟨1, 199, 2, 2406373, 3104872, 92774003193, 92604960990, 0⟩, ⟨1, 209, 2, 3104873, 3877659, 52649197386, 52482827787, 0⟩, ⟨1, 220, 2, 3877660, 4434613, 14194788735, 14029755438, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_311_99_53.symm
  | 1, _ => groupStats_227_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13778⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13778⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1689703, 2583672, 58313679760, 56990032135, 0⟩, ⟨1, 202, 2, 2583673, 3298944, 83471600286, 83302558083, 0⟩, ⟨1, 213, 2, 3298945, 4053781, 44937191610, 44769485709, 0⟩, ⟨1, 222, 2, 4053782, 4434613, 3423588735, 3259891740, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_310_99_53.symm
  | 1, _ => groupStats_226_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45478⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45478⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1820774, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3438891, 74191597386, 74022555183, 0⟩, ⟨1, 216, 2, 3438892, 4164466, 35737188735, 35569482834, 0⟩, ⟨1, 223, 2, 4164467, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_309_99_53.symm
  | 1, _ => groupStats_225_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 252, 3, 1951845, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 208, 2, 2871034, 3557932, 64937194494, 64768152291, 0⟩, ⟨1, 218, 2, 3557933, 4227688, 38972383015, 38802004907, 0⟩, ⟨1, 199, 1, 4227689, 4434613, 210575796525, 210468892365, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_42, tailRank_78_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_78_42, tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_78_42.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_269_78_42.symm
  | 1, _ => groupStats_224_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 255, 3, 2082916, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3667719, 61929200286, 61762830687, 0⟩, ⟨1, 219, 2, 3667720, 4250825, 26569185870, 26401479969, 0⟩, ⟨1, 228, 2, 4250826, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_42, tailRank_78_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_78_42, tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_78_42.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_268_78_42.symm
  | 1, _ => groupStats_223_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 258, 3, 2213987, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711930, 49689203193, 49525506198, 0⟩, ⟨1, 220, 2, 3711931, 4270236, 28191583015, 28022542400, 0⟩, ⟨2, 214, 2, 4270237, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_42, tailRank_78_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_78_42, tailRank_78_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_78_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | 2 => (213741, 27093682, 9016766, 4100678494)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_267_78_42.symm
  | 1, _ => groupStats_222_65_33.symm
  | 2, _ => groupStats_222_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 269, 3, 2345058, 3188968, 93489973434, 92991427980, 0⟩, ⟨1, 210, 2, 3188969, 3862392, 54153194494, 53985490181, 0⟩, ⟨2, 223, 2, 3862393, 4434613, 19071580171, 18902541938, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436149, 70275373, 23517431, 13508441443)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | 2 => (212619, 26844598, 8968333, 4045381846)
  | _ => (436149, 70275373, 23517431, 13508441443)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_282_83_42.symm
  | 1, _ => groupStats_221_65_33.symm
  | 2, _ => groupStats_221_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 271, 3, 2476129, 3338880, 77047886706, 76358150022, 0⟩, ⟨1, 213, 2, 3338881, 3988512, 44905191610, 44737489679, 0⟩, ⟨2, 208, 2, 3988513, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434343, 69766081, 23417800, 13364821099)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | 2 => (211497, 26596636, 8919900, 3990582244)
  | _ => (434343, 69766081, 23417800, 13364821099)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_281_83_42.symm
  | 1, _ => groupStats_220_65_33.symm
  | 2, _ => groupStats_220_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 274, 3, 2607200, 3480435, 53931086706, 53244217950, 0⟩, ⟨1, 216, 2, 3480436, 4094275, 35673188735, 35505490774, 0⟩, ⟨2, 209, 2, 4094276, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432537, 69258595, 23318169, 13222217533)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | 2 => (210375, 26349796, 8871467, 3936277444)
  | _ => (432537, 69258595, 23318169, 13222217533)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_280_83_42.symm
  | 1, _ => groupStats_219_65_33.symm
  | 2, _ => groupStats_219_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 277, 3, 2738271, 3593569, 30814286706, 30130285878, 0⟩, ⟨1, 218, 2, 3593570, 4149063, 24901988735, 24735627076, 0⟩, ⟨2, 210, 2, 4149064, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430731, 68752915, 23218538, 13080627133)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | 2 => (209253, 26104078, 8823034, 3882465202)
  | _ => (430731, 68752915, 23218538, 13080627133)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_279_83_42.symm
  | 1, _ => groupStats_218_65_33.symm
  | 2, _ => groupStats_218_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2869342, 3664173, 7697486706, 7016353806, 0⟩, ⟨1, 219, 2, 3664174, 4162791, 26389985870, 26222302201, 0⟩, ⟨2, 210, 2, 4162792, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428925, 68249041, 23118907, 12940046287)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | 2 => (208131, 25859482, 8774601, 3829143274)
  | _ => (428925, 68249041, 23118907, 12940046287)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_278_83_42.symm
  | 1, _ => groupStats_217_65_33.symm
  | 2, _ => groupStats_217_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 283, 3, 3000413, 3810038, 76081209344, 75281479840, 0⟩, ⟨1, 220, 2, 3810039, 4168945, 14082788735, 13917769333, 0⟩, ⟨2, 210, 2, 4168946, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_46, tailRank_90_46)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_90_46, tailRank_90_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_90_46.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503608, 81966963, 29388480, 15806538515)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | 2 => (207009, 25616008, 8726168, 3776309416)
  | _ => (503608, 81966963, 29388480, 15806538515)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_282_90_46.symm
  | 1, _ => groupStats_216_65_33.symm
  | 2, _ => groupStats_216_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4384⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 4384⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3131484, 3961864, 205999907060, 205308337824, 0⟩, ⟨1, 222, 2, 3961865, 4162191, 3311588735, 3147905635, 0⟩, ⟨2, 209, 2, 4162192, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (638775, 110764775, 40969150, 22682292925)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | 2 => (205887, 25373656, 8677735, 3723961384)
  | _ => (638775, 110764775, 40969150, 22682292925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_299_99_53.symm
  | 1, _ => groupStats_215_65_33.symm
  | 2, _ => groupStats_215_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30465⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344589⟩
  | _ => ⟨323, 109, 54, 4200000, 30465⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3262555, 4075981, 146855542960, 146183816578, 0⟩, ⟨1, 221, 2, 4075982, 4122596, 1740391610, 1578044812, 0⟩, ⟨2, 208, 2, 4122597, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | 2 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | 1, _ => rank_eq_65_33.symm
  | 2, _ => rank_eq_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (636225, 110002325, 40801275, 22454320375)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | 2 => (204765, 25132426, 8629302, 3672096934)
  | _ => (636225, 110002325, 40801275, 22454320375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_298_99_53.symm
  | 1, _ => groupStats_214_65_33.symm
  | 2, _ => groupStats_214_65_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2308⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2308⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 3393626, 4094904, 42866794494, 42700490400, 0⟩, ⟨1, 214, 2, 4094905, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (203643, 24892318, 8580869, 3620713822)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_213_65_33.symm
  | 1, _ => groupStats_213_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 10 1 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 217, 2, 3524697, 4223528, 36175585870, 36006688175, 0⟩, ⟨1, 216, 2, 4223529, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_212_65_33.symm
  | 1, _ => groupStats_212_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 3655768, 4357669, 15814006106, 15655668214, 0⟩, ⟨1, 223, 2, 4357670, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | 1 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | 1, _ => rank_eq_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 1 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_211_65_33.symm
  | 1, _ => groupStats_211_65_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3786839, 4434613, 14633185870, 14466960779, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_210_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3917910, 4434613, 6767404650, 6530211045, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_209_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 225, 2, 4048981, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | _ => (198033, 23708608, 8338704, 3370939792)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_208_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨239, 75, 34, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4180052, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_33, tailRank_65_33)
  | _ => (baseRank_65_33, tailRank_65_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (196911, 23475232, 8290271, 3322397584)
  | _ => (196911, 23475232, 8290271, 3322397584)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_207_65_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 308, 3, 4311123, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_53, tailRank_99_53)
  | _ => (baseRank_99_53, tailRank_99_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 1)
  | 0, _ => rank_eq_99_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (615825, 103994525, 39458275, 20684916175)
  | _ => (615825, 103994525, 39458275, 20684916175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 1)
  | 0, _ => groupStats_290_99_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 10 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 10 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 10 1481 2030 ≤ 4434613) : HasBook d 10 1 := by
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
  | _ + 34 => omega

end R10H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R10H2

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344430⟩
  | 2 => ⟨239, 75, 34, 3200000, 344668⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 3, 1034348, 1827983, 7458306975, 7102850643, 0⟩, ⟨1, 198, 3, 1827984, 2550381, 0, 0, 0⟩, ⟨2, 202, 3, 2550382, 3358229, 0, 0, 0⟩, ⟨0, 214, 2, 3358230, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 29385928, 9452663, 4621085656)
  | 1 => (223839, 29385928, 9452663, 4621085656)
  | 2 => (223839, 29385928, 9452663, 4621085656)
  | _ => (223839, 29385928, 9452663, 4621085656)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_231_65_32.symm
  | 1, _ => groupStats_231_65_32.symm
  | 2, _ => groupStats_231_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68282⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1165419, 1967759, 0, 0, 0⟩, ⟨1, 201, 3, 1967760, 2705422, 0, 0, 0⟩, ⟨0, 205, 2, 2705423, 3490114, 74191597386, 74022555183, 0⟩, ⟨0, 215, 2, 3490115, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222717, 29126746, 9404230, 4561214614)
  | 1 => (222717, 29126746, 9404230, 4561214614)
  | _ => (222717, 29126746, 9404230, 4561214614)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_230_65_32.symm
  | 1, _ => groupStats_230_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342748⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 4, 1296490, 2048448, 4387745792, 3333480532, 0⟩, ⟨1, 273, 4, 2048449, 2776220, 0, 0, 0⟩, ⟨2, 207, 2, 2776221, 3547208, 77250791610, 77079076803, 0⟩, ⟨2, 216, 2, 3547209, 4434613, 35737188735, 35569482834, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_45, tailRank_90_45)
  | 1 => (baseRank_99_52, tailRank_99_52)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_90_45, tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_90_45.symm
  | 1, _ => rank_eq_99_52.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (531116, 89916775, 31034475, 18104419295)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221595, 28868686, 9355797, 4501860814)
  | _ => (531116, 89916775, 31034475, 18104419295)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_295_90_45.symm
  | 1, _ => groupStats_313_99_52.symm
  | 2, _ => groupStats_229_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45455⟩
  | 1 => ⟨239, 75, 34, 3200000, 68326⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45455⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1427561, 2194119, 165413679760, 164079908635, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 86889238380, 86734895499, 0⟩, ⟨2, 205, 2, 2902283, 3663112, 60460403193, 60295369896, 0⟩, ⟨2, 219, 2, 3663113, 4434613, 26569185870, 26401479969, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220473, 28611748, 9307364, 4443022012)
  | 2 => (220473, 28611748, 9307364, 4443022012)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_312_99_52.symm
  | 1, _ => groupStats_228_65_32.symm
  | 2, _ => groupStats_228_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 101728⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 101728⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1558632, 2406372, 111863679760, 110534970385, 0⟩, ⟨1, 199, 2, 2406373, 3104872, 92774003193, 92604960990, 0⟩, ⟨1, 209, 2, 3104873, 3877659, 52649197386, 52482827787, 0⟩, ⟨1, 220, 2, 3877660, 4434613, 14194788735, 14029755438, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (219351, 28355932, 9258931, 4384695964)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_311_99_52.symm
  | 1, _ => groupStats_227_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13778⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13778⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1689703, 2583672, 58313679760, 56990032135, 0⟩, ⟨1, 202, 2, 2583673, 3298944, 83471600286, 83302558083, 0⟩, ⟨1, 213, 2, 3298945, 4053781, 44937191610, 44769485709, 0⟩, ⟨1, 222, 2, 4053782, 4434613, 3423588735, 3259891740, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (218229, 28101238, 9210498, 4326880426)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_310_99_52.symm
  | 1, _ => groupStats_226_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45478⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45478⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1820774, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3438891, 74191597386, 74022555183, 0⟩, ⟨1, 216, 2, 3438892, 4164466, 35737188735, 35569482834, 0⟩, ⟨1, 223, 2, 4164467, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (217107, 27847666, 9162065, 4269573154)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_309_99_52.symm
  | 1, _ => groupStats_225_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 252, 3, 1951845, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 208, 2, 2871034, 3557932, 64937194494, 64768152291, 0⟩, ⟨1, 218, 2, 3557933, 4227688, 38972383015, 38802004907, 0⟩, ⟨1, 199, 1, 4227689, 4434613, 210575796525, 210468892365, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_41, tailRank_78_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_78_41, tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_78_41.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215985, 27595216, 9113632, 4212771904)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_269_78_41.symm
  | 1, _ => groupStats_224_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 255, 3, 2082916, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3667719, 61929200286, 61762830687, 0⟩, ⟨1, 219, 2, 3667720, 4250825, 26569185870, 26401479969, 0⟩, ⟨1, 228, 2, 4250826, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_41, tailRank_78_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_78_41, tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_78_41.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214863, 27343888, 9065199, 4156474432)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_268_78_41.symm
  | 1, _ => groupStats_223_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 258, 3, 2213987, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711930, 49689203193, 49525506198, 0⟩, ⟨1, 220, 2, 3711931, 4270236, 28191583015, 28022542400, 0⟩, ⟨2, 214, 2, 4270237, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_41, tailRank_78_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_78_41, tailRank_78_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_78_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213741, 27093682, 9016766, 4100678494)
  | 2 => (213741, 27093682, 9016766, 4100678494)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_267_78_41.symm
  | 1, _ => groupStats_222_65_32.symm
  | 2, _ => groupStats_222_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 269, 3, 2345058, 3188968, 93489973434, 92991427980, 0⟩, ⟨1, 210, 2, 3188969, 3862392, 54153194494, 53985490181, 0⟩, ⟨2, 223, 2, 3862393, 4434613, 19071580171, 18902541938, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436149, 70275373, 23517431, 13508441443)
  | 1 => (212619, 26844598, 8968333, 4045381846)
  | 2 => (212619, 26844598, 8968333, 4045381846)
  | _ => (436149, 70275373, 23517431, 13508441443)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_282_83_41.symm
  | 1, _ => groupStats_221_65_32.symm
  | 2, _ => groupStats_221_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 271, 3, 2476129, 3338880, 77047886706, 76358150022, 0⟩, ⟨1, 213, 2, 3338881, 3988512, 44905191610, 44737489679, 0⟩, ⟨2, 208, 2, 3988513, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434343, 69766081, 23417800, 13364821099)
  | 1 => (211497, 26596636, 8919900, 3990582244)
  | 2 => (211497, 26596636, 8919900, 3990582244)
  | _ => (434343, 69766081, 23417800, 13364821099)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_281_83_41.symm
  | 1, _ => groupStats_220_65_32.symm
  | 2, _ => groupStats_220_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 274, 3, 2607200, 3480435, 53931086706, 53244217950, 0⟩, ⟨1, 216, 2, 3480436, 4094275, 35673188735, 35505490774, 0⟩, ⟨2, 209, 2, 4094276, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432537, 69258595, 23318169, 13222217533)
  | 1 => (210375, 26349796, 8871467, 3936277444)
  | 2 => (210375, 26349796, 8871467, 3936277444)
  | _ => (432537, 69258595, 23318169, 13222217533)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_280_83_41.symm
  | 1, _ => groupStats_219_65_32.symm
  | 2, _ => groupStats_219_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 277, 3, 2738271, 3593569, 30814286706, 30130285878, 0⟩, ⟨1, 218, 2, 3593570, 4149063, 24901988735, 24735627076, 0⟩, ⟨2, 210, 2, 4149064, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430731, 68752915, 23218538, 13080627133)
  | 1 => (209253, 26104078, 8823034, 3882465202)
  | 2 => (209253, 26104078, 8823034, 3882465202)
  | _ => (430731, 68752915, 23218538, 13080627133)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_279_83_41.symm
  | 1, _ => groupStats_218_65_32.symm
  | 2, _ => groupStats_218_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 3, 2869342, 3664173, 7697486706, 7016353806, 0⟩, ⟨1, 219, 2, 3664174, 4162791, 26389985870, 26222302201, 0⟩, ⟨2, 210, 2, 4162792, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428925, 68249041, 23118907, 12940046287)
  | 1 => (208131, 25859482, 8774601, 3829143274)
  | 2 => (208131, 25859482, 8774601, 3829143274)
  | _ => (428925, 68249041, 23118907, 12940046287)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_278_83_41.symm
  | 1, _ => groupStats_217_65_32.symm
  | 2, _ => groupStats_217_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 283, 3, 3000413, 3810038, 76081209344, 75281479840, 0⟩, ⟨1, 220, 2, 3810039, 4168945, 14082788735, 13917769333, 0⟩, ⟨2, 210, 2, 4168946, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_45, tailRank_90_45)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_90_45, tailRank_90_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_90_45.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503608, 81966963, 29388480, 15806538515)
  | 1 => (207009, 25616008, 8726168, 3776309416)
  | 2 => (207009, 25616008, 8726168, 3776309416)
  | _ => (503608, 81966963, 29388480, 15806538515)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_282_90_45.symm
  | 1, _ => groupStats_216_65_32.symm
  | 2, _ => groupStats_216_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4384⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 4384⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3131484, 3961864, 205999907060, 205308337824, 0⟩, ⟨1, 222, 2, 3961865, 4162191, 3311588735, 3147905635, 0⟩, ⟨2, 209, 2, 4162192, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (638775, 110764775, 40969150, 22682292925)
  | 1 => (205887, 25373656, 8677735, 3723961384)
  | 2 => (205887, 25373656, 8677735, 3723961384)
  | _ => (638775, 110764775, 40969150, 22682292925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_299_99_52.symm
  | 1, _ => groupStats_215_65_32.symm
  | 2, _ => groupStats_215_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30465⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344589⟩
  | _ => ⟨323, 109, 54, 4200000, 30465⟩
private def bonds : List AQInterval := [⟨0, 289, 3, 3262555, 4075981, 146855542960, 146183816578, 0⟩, ⟨1, 221, 2, 4075982, 4122596, 1740391610, 1578044812, 0⟩, ⟨2, 208, 2, 4122597, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | 2 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | 1, _ => rank_eq_65_32.symm
  | 2, _ => rank_eq_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (636225, 110002325, 40801275, 22454320375)
  | 1 => (204765, 25132426, 8629302, 3672096934)
  | 2 => (204765, 25132426, 8629302, 3672096934)
  | _ => (636225, 110002325, 40801275, 22454320375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_298_99_52.symm
  | 1, _ => groupStats_214_65_32.symm
  | 2, _ => groupStats_214_65_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2308⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 2308⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 3393626, 4094904, 42866794494, 42700490400, 0⟩, ⟨1, 214, 2, 4094905, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 24892318, 8580869, 3620713822)
  | 1 => (203643, 24892318, 8580869, 3620713822)
  | _ => (203643, 24892318, 8580869, 3620713822)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_213_65_32.symm
  | 1, _ => groupStats_213_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 10 2 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 217, 2, 3524697, 4223528, 36175585870, 36006688175, 0⟩, ⟨1, 216, 2, 4223529, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202521, 24653332, 8532436, 3569809804)
  | 1 => (202521, 24653332, 8532436, 3569809804)
  | _ => (202521, 24653332, 8532436, 3569809804)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_212_65_32.symm
  | 1, _ => groupStats_212_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2333⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 2333⟩
private def bonds : List AQInterval := [⟨0, 212, 2, 3655768, 4357669, 15814006106, 15655668214, 0⟩, ⟨1, 223, 2, 4357670, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | 1 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | 1, _ => rank_eq_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201399, 24415468, 8484003, 3519382636)
  | 1 => (201399, 24415468, 8484003, 3519382636)
  | _ => (201399, 24415468, 8484003, 3519382636)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_211_65_32.symm
  | 1, _ => groupStats_211_65_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3786839, 4434613, 14633185870, 14466960779, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200277, 24178726, 8435570, 3469430074)
  | _ => (200277, 24178726, 8435570, 3469430074)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_210_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3917910, 4434613, 6767404650, 6530211045, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199155, 23943106, 8387137, 3419949874)
  | _ => (199155, 23943106, 8387137, 3419949874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_209_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 225, 2, 4048981, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198033, 23708608, 8338704, 3370939792)
  | _ => (198033, 23708608, 8338704, 3370939792)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_208_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨239, 75, 34, 3200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4180052, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_32, tailRank_65_32)
  | _ => (baseRank_65_32, tailRank_65_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (196911, 23475232, 8290271, 3322397584)
  | _ => (196911, 23475232, 8290271, 3322397584)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_207_65_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 308, 3, 4311123, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_52, tailRank_99_52)
  | _ => (baseRank_99_52, tailRank_99_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 2)
  | 0, _ => rank_eq_99_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (615825, 103994525, 39458275, 20684916175)
  | _ => (615825, 103994525, 39458275, 20684916175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 2)
  | 0, _ => groupStats_290_99_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 10 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 10 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 10 1481 2030 ≤ 4434613) : HasBook d 10 2 := by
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
  | _ + 34 => omega

end R10H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R10H3

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344444⟩
  | 2 => ⟨239, 75, 34, 3200000, 229728⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 3, 903277, 1678695, 16687106975, 16330505695, 0⟩, ⟨1, 195, 3, 1678696, 2376732, 0, 0, 0⟩, ⟨2, 207, 3, 2376733, 3179574, 0, 0, 0⟩, ⟨0, 212, 2, 3179575, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224560, 29593200, 9475232, 4673119360)
  | 1 => (224560, 29593200, 9475232, 4673119360)
  | 2 => (224560, 29593200, 9475232, 4673119360)
  | _ => (224560, 29593200, 9475232, 4673119360)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_232_65_31.symm
  | 1, _ => groupStats_232_65_31.symm
  | 2, _ => groupStats_232_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344433⟩
  | 2 => ⟨239, 75, 34, 3200000, 229865⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 1034348, 1835329, 2351106975, 1996284255, 0⟩, ⟨1, 198, 3, 1835330, 2557023, 0, 0, 0⟩, ⟨2, 203, 3, 2557024, 3359609, 0, 0, 0⟩, ⟨0, 214, 2, 3359610, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223440, 29333360, 9426928, 4612836480)
  | 1 => (223440, 29333360, 9426928, 4612836480)
  | 2 => (223440, 29333360, 9426928, 4612836480)
  | _ => (223440, 29333360, 9426928, 4612836480)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_231_65_31.symm
  | 1, _ => groupStats_231_65_31.symm
  | 2, _ => groupStats_231_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2430⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 3, 1165419, 1970684, 0, 0, 0⟩, ⟨1, 184, 2, 1970685, 2707606, 96767635440, 96610899840, 0⟩, ⟨0, 205, 2, 2707607, 3480384, 71762797386, 71594056506, 0⟩, ⟨0, 215, 2, 3480385, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222320, 29074640, 9378624, 4553072160)
  | 1 => (222320, 29074640, 9378624, 4553072160)
  | _ => (222320, 29074640, 9378624, 4553072160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_230_65_31.symm
  | 1, _ => groupStats_230_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342736⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 4, 1296490, 2029726, 371745792, 0, 0⟩, ⟨1, 273, 4, 2029727, 2757556, 0, 0, 0⟩, ⟨2, 206, 2, 2757557, 3514312, 73260394494, 73090319694, 0⟩, ⟨2, 217, 2, 3514313, 4434613, 34911585870, 34742844990, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_44, tailRank_90_44)
  | 1 => (baseRank_99_51, tailRank_99_51)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_90_44, tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_90_44.symm
  | 1, _ => rank_eq_99_51.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530865, 89874105, 31011885, 18095847645)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (221200, 28817040, 9330320, 4493824160)
  | _ => (530865, 89874105, 31011885, 18095847645)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_295_90_44.symm
  | 1, _ => groupStats_313_99_51.symm
  | 2, _ => groupStats_229_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45455⟩
  | 1 => ⟨239, 75, 34, 3200000, 102333⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45455⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1427561, 2194119, 165413679760, 164079908635, 0⟩, ⟨1, 185, 2, 2194120, 2902282, 84671638380, 84517570620, 0⟩, ⟨2, 205, 2, 2902283, 3664164, 58089203193, 57924464073, 0⟩, ⟨2, 219, 2, 3664165, 4434613, 24159585870, 23992178910, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (220080, 28560560, 9282016, 4435090240)
  | 2 => (220080, 28560560, 9282016, 4435090240)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_312_99_51.symm
  | 1, _ => groupStats_228_65_31.symm
  | 2, _ => groupStats_228_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 101728⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 101728⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1558632, 2406372, 111863679760, 110534970385, 0⟩, ⟨1, 199, 2, 2406373, 3108369, 90345203193, 90176462313, 0⟩, ⟨1, 209, 2, 3108370, 3873306, 50258797386, 50092724346, 0⟩, ⟨1, 220, 2, 3873307, 4434613, 11823588735, 11658849615, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (218960, 28305200, 9233712, 4376868160)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_311_99_51.symm
  | 1, _ => groupStats_227_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13778⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13778⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1689703, 2583672, 58313679760, 56990032135, 0⟩, ⟨1, 202, 2, 2583673, 3301007, 81042800286, 80874059406, 0⟩, ⟨1, 213, 2, 3301008, 4047671, 42527591610, 42360184650, 0⟩, ⟨1, 222, 2, 4047672, 4434613, 1071588735, 908183535, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (217840, 28050960, 9185408, 4319155680)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_310_99_51.symm
  | 1, _ => groupStats_226_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45478⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45478⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1820774, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 205, 2, 2735939, 3429409, 71762797386, 71594056506, 0⟩, ⟨1, 216, 2, 3429410, 4151938, 33327588735, 33160181775, 0⟩, ⟨1, 223, 2, 4151939, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (216720, 27797840, 9137104, 4261950560)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_309_99_51.symm
  | 1, _ => groupStats_225_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 252, 3, 1951845, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 208, 2, 2871034, 3544426, 62508394494, 62339653614, 0⟩, ⟨1, 217, 2, 3544427, 4184944, 34911585870, 34742844990, 0⟩, ⟨1, 227, 2, 4184945, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_40, tailRank_78_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_78_40, tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_78_40.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (215600, 27545840, 9088800, 4205250560)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_269_78_40.symm
  | 1, _ => groupStats_224_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 255, 3, 2082916, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3668101, 59538800286, 59372727246, 0⟩, ⟨1, 219, 2, 3668102, 4242705, 24159585870, 23992178910, 0⟩, ⟨1, 228, 2, 4242706, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_40, tailRank_78_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_78_40, tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_78_40.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (214480, 27294960, 9040496, 4149053440)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_268_78_40.symm
  | 1, _ => groupStats_223_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 258, 3, 2213987, 3047590, 4494536648, 3912693448, 0⟩, ⟨1, 207, 2, 3047591, 3711738, 47337203193, 47173797993, 0⟩, ⟨1, 220, 2, 3711739, 4261598, 25762783015, 25594043723, 0⟩, ⟨2, 213, 2, 4261599, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_40, tailRank_78_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_78_40, tailRank_78_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_78_40.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366400, 55846000, 18566860, 10161809200)
  | 1 => (213360, 27045200, 8992192, 4093356960)
  | 2 => (213360, 27045200, 8992192, 4093356960)
  | _ => (366400, 55846000, 18566860, 10161809200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_267_78_40.symm
  | 1, _ => groupStats_222_65_31.symm
  | 2, _ => groupStats_222_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1097⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 269, 3, 2345058, 3199535, 89035573434, 88537580604, 0⟩, ⟨1, 211, 2, 3199536, 3858376, 53247591610, 53078854700, 0⟩, ⟨2, 223, 2, 3858377, 4434613, 16642780171, 16474043261, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_40, tailRank_83_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_83_40, tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_83_40.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435666, 70197248, 23477584, 13493457274)
  | 1 => (212240, 26796560, 8943888, 4038158880)
  | 2 => (212240, 26796560, 8943888, 4038158880)
  | _ => (435666, 70197248, 23477584, 13493457274)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_282_83_40.symm
  | 1, _ => groupStats_221_65_31.symm
  | 2, _ => groupStats_221_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 272, 3, 2476129, 3350595, 70891086706, 70202113850, 0⟩, ⟨1, 213, 2, 3350596, 3981982, 42495591610, 42328188620, 0⟩, ⟨2, 207, 2, 3981983, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_40, tailRank_83_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_83_40, tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_83_40.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433862, 69688520, 23378118, 13349995978)
  | 1 => (211120, 26549040, 8895584, 3983456960)
  | 2 => (211120, 26549040, 8895584, 3983456960)
  | _ => (433862, 69688520, 23378118, 13349995978)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_281_83_40.symm
  | 1, _ => groupStats_220_65_31.symm
  | 2, _ => groupStats_220_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 274, 3, 2607200, 3486094, 47799886706, 47113778602, 0⟩, ⟨1, 216, 2, 3486095, 4088067, 33263588735, 33096189715, 0⟩, ⟨2, 209, 2, 4088068, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_40, tailRank_83_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_83_40, tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_83_40.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432058, 69181596, 23278652, 13207550334)
  | 1 => (210000, 26302640, 8847280, 3929248960)
  | 2 => (210000, 26302640, 8847280, 3929248960)
  | _ => (432058, 69181596, 23278652, 13207550334)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_280_83_40.symm
  | 1, _ => groupStats_219_65_31.symm
  | 2, _ => groupStats_219_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 277, 3, 2738271, 3592785, 24708686706, 24025443354, 0⟩, ⟨1, 218, 2, 3592786, 4141347, 22511588735, 22345523635, 0⟩, ⟨2, 210, 2, 4141348, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_40, tailRank_83_40)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_83_40, tailRank_83_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_83_40.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430254, 68676476, 23179186, 13066116734)
  | 1 => (208880, 26057360, 8798976, 3875532640)
  | 2 => (208880, 26057360, 8798976, 3875532640)
  | _ => (430254, 68676476, 23179186, 13066116734)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_279_83_40.symm
  | 1, _ => groupStats_218_65_31.symm
  | 2, _ => groupStats_218_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 280, 3, 2869342, 3637281, 87214595820, 86646316125, 0⟩, ⟨1, 218, 2, 3637282, 4124520, 22463588735, 22297529590, 0⟩, ⟨2, 209, 2, 4124521, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_44, tailRank_90_44)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_90_44, tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_90_44.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (505485, 82526595, 29493585, 15968441055)
  | 1 => (207760, 25813200, 8750672, 3822305760)
  | 2 => (207760, 25813200, 8750672, 3822305760)
  | _ => (505485, 82526595, 29493585, 15968441055)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_283_90_44.symm
  | 1, _ => groupStats_217_65_31.symm
  | 2, _ => groupStats_217_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 3000413, 3812565, 73034809344, 72235457784, 0⟩, ⟨1, 220, 2, 3812566, 4157159, 11711588735, 11546863510, 0⟩, ⟨2, 209, 2, 4157160, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_44, tailRank_90_44)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_90_44, tailRank_90_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_90_44.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503370, 81928050, 29367060, 15799052820)
  | 1 => (206640, 25570160, 8702368, 3769566080)
  | 2 => (206640, 25570160, 8702368, 3769566080)
  | _ => (503370, 81928050, 29367060, 15799052820)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_282_90_44.symm
  | 1, _ => groupStats_216_65_31.symm
  | 2, _ => groupStats_216_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4384⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 4384⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3131484, 3964135, 205999907060, 205308337824, 0⟩, ⟨1, 221, 2, 3964136, 4144389, 0, 0, 0⟩, ⟨2, 209, 2, 4144390, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | 2 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | 1, _ => rank_eq_65_31.symm
  | 2, _ => rank_eq_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (638775, 110764775, 40969150, 22682292925)
  | 1 => (205520, 25328240, 8654064, 3717311360)
  | 2 => (205520, 25328240, 8654064, 3717311360)
  | _ => (638775, 110764775, 40969150, 22682292925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_299_99_51.symm
  | 1, _ => groupStats_215_65_31.symm
  | 2, _ => groupStats_215_65_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344612⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3262555, 4068498, 41999591610, 41832250155, 0⟩, ⟨0, 220, 2, 4068499, 4102213, 0, 0, 0⟩, ⟨1, 207, 2, 4102214, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204400, 25087440, 8605760, 3665539360)
  | 1 => (204400, 25087440, 8605760, 3665539360)
  | _ => (204400, 25087440, 8605760, 3665539360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_214_65_31.symm
  | 1, _ => groupStats_214_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 214, 2, 3393626, 4061199, 43164388735, 42995761397, 0⟩, ⟨1, 214, 2, 4061200, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203280, 24847760, 8557456, 3614247840)
  | 1 => (203280, 24847760, 8557456, 3614247840)
  | _ => (203280, 24847760, 8557456, 3614247840)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_213_65_31.symm
  | 1, _ => groupStats_213_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 10 3 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 217, 2, 3524697, 4223528, 33746785870, 33578189498, 0⟩, ⟨1, 216, 2, 4223529, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202160, 24609200, 8509152, 3563434560)
  | 1 => (202160, 24609200, 8509152, 3563434560)
  | _ => (202160, 24609200, 8509152, 3563434560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_212_65_31.symm
  | 1, _ => groupStats_212_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3655768, 4362950, 24319583015, 24151022770, 0⟩, ⟨1, 223, 2, 4362951, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | 1 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | 1, _ => rank_eq_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201040, 24371760, 8460848, 3513097280)
  | 1 => (201040, 24371760, 8460848, 3513097280)
  | _ => (201040, 24371760, 8460848, 3513097280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_211_65_31.symm
  | 1, _ => groupStats_211_65_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 3786839, 4434613, 12242785870, 12076857338, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199920, 24135440, 8412544, 3463233760)
  | _ => (199920, 24135440, 8412544, 3463233760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_210_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 223, 2, 3917910, 4434613, 3359404650, 3122633850, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198800, 23900240, 8364240, 3413841760)
  | _ => (198800, 23900240, 8364240, 3413841760)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_209_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2346⟩
  | _ => ⟨239, 75, 34, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 4048981, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_31, tailRank_65_31)
  | _ => (baseRank_65_31, tailRank_65_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (197680, 23666160, 8315936, 3364919040)
  | _ => (197680, 23666160, 8315936, 3364919040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_208_65_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2306⟩
  | _ => ⟨323, 109, 54, 4200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 304, 3, 4180052, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (618375, 104736575, 39626150, 20900852725)
  | _ => (618375, 104736575, 39626150, 20900852725)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_291_99_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 310, 3, 4311123, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_51, tailRank_99_51)
  | _ => (baseRank_99_51, tailRank_99_51)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 3)
  | 0, _ => rank_eq_99_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (615825, 103994525, 39458275, 20684916175)
  | _ => (615825, 103994525, 39458275, 20684916175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 3)
  | 0, _ => groupStats_290_99_51.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 10 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 10 - 3 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 10 1481 2030 ≤ 4434613) : HasBook d 10 3 := by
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
  | _ + 34 => omega

end R10H3

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R10H4

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344465⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 198, 3, 772206, 1622498, 20706306975, 20349207063, 0⟩, ⟨0, 202, 3, 1622499, 2019637, 0, 0, 0⟩, ⟨1, 200, 3, 2019638, 2744706, 0, 0, 0⟩, ⟨0, 184, 1, 2744707, 4434613, 245689406706, 245582188122, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224874, 29747166, 9472360, 4716992364)
  | 1 => (224874, 29747166, 9472360, 4716992364)
  | _ => (224874, 29747166, 9472360, 4716992364)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_233_65_30.symm
  | 1, _ => groupStats_233_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344451⟩
  | 2 => ⟨239, 75, 34, 3200000, 344649⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 3, 903277, 1693044, 6421506975, 6066179271, 0⟩, ⟨1, 195, 3, 1693045, 2392886, 0, 0, 0⟩, ⟨2, 200, 3, 2392887, 3194946, 0, 0, 0⟩, ⟨0, 213, 2, 3194947, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223758, 29487138, 9424310, 4656405840)
  | 1 => (223758, 29487138, 9424310, 4656405840)
  | 2 => (223758, 29487138, 9424310, 4656405840)
  | _ => (223758, 29487138, 9424310, 4656405840)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_232_65_30.symm
  | 1, _ => groupStats_232_65_30.symm
  | 2, _ => groupStats_232_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68288⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 3, 1034348, 1845126, 0, 0, 0⟩, ⟨1, 198, 3, 1845127, 2566748, 0, 0, 0⟩, ⟨0, 203, 2, 2566749, 3379002, 77618797386, 77449329996, 0⟩, ⟨0, 214, 2, 3379003, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222642, 29228226, 9376260, 4596338256)
  | 1 => (222642, 29228226, 9376260, 4596338256)
  | _ => (222642, 29228226, 9376260, 4596338256)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_231_65_30.symm
  | 1, _ => groupStats_231_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 20467⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 265, 4, 1165419, 1974454, 22115745792, 21059281152, 0⟩, ⟨1, 181, 2, 1974455, 2710445, 88338844260, 88186655898, 0⟩, ⟨2, 206, 2, 2710446, 3503855, 68364394494, 68194927104, 0⟩, ⟨2, 216, 2, 3503856, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_43, tailRank_90_43)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_90_43, tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_90_43.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (532224, 90371248, 31071128, 18255177776)
  | 1 => (221526, 28970430, 9328210, 4536787380)
  | 2 => (221526, 28970430, 9328210, 4536787380)
  | _ => (532224, 90371248, 31071128, 18255177776)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_296_90_43.symm
  | 1, _ => groupStats_230_65_30.symm
  | 2, _ => groupStats_230_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342734⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 267, 4, 1296490, 1981559, 0, 0, 0⟩, ⟨1, 272, 4, 1981560, 2706298, 0, 0, 0⟩, ⟨2, 205, 2, 2706299, 3450473, 66905197386, 66737059152, 0⟩, ⟨2, 187, 1, 3450474, 4434613, 214665408171, 214562620107, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_43, tailRank_90_43)
  | 1 => (baseRank_99_50, tailRank_99_50)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_90_43, tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_90_43.symm
  | 1, _ => rank_eq_99_50.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530112, 89746096, 30944870, 18070132784)
  | 1 => (674475, 121706825, 43319400, 26036611375)
  | 2 => (220410, 28713750, 9280160, 4477750980)
  | _ => (530112, 89746096, 30944870, 18070132784)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_295_90_43.symm
  | 1, _ => groupStats_313_99_50.symm
  | 2, _ => groupStats_229_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45455⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45455⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1427561, 2194119, 165413679760, 164079908635, 0⟩, ⟨1, 193, 2, 2194120, 2902282, 90735614877, 90571464111, 0⟩, ⟨2, 205, 2, 2902283, 3668160, 53346803193, 53182652427, 0⟩, ⟨2, 219, 2, 3668161, 4434613, 19340385870, 19173576792, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671925, 120908675, 43151525, 25786790425)
  | 1 => (219294, 28458186, 9232110, 4419226824)
  | 2 => (219294, 28458186, 9232110, 4419226824)
  | _ => (671925, 120908675, 43151525, 25786790425)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_312_99_50.symm
  | 1, _ => groupStats_228_65_30.symm
  | 2, _ => groupStats_228_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 101728⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 101728⟩
private def bonds : List AQInterval := [⟨0, 277, 4, 1558632, 2406372, 111863679760, 110534970385, 0⟩, ⟨1, 199, 2, 2406373, 3116878, 85487603193, 85319464959, 0⟩, ⟨1, 210, 2, 3116879, 3892591, 46937194494, 46770385416, 0⟩, ⟨1, 221, 2, 3892592, 4434613, 8626785870, 8461305948, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (669375, 120113075, 42983650, 25538563225)
  | 1 => (218178, 28203738, 9184060, 4361212680)
  | _ => (669375, 120113075, 42983650, 25538563225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_311_99_50.symm
  | 1, _ => groupStats_227_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13778⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 13778⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 1689703, 2583672, 58313679760, 56990032135, 0⟩, ⟨1, 203, 2, 2583673, 3301306, 77618797386, 77449329996, 0⟩, ⟨1, 213, 2, 3301307, 4029299, 37708391610, 37541582532, 0⟩, ⟨1, 222, 2, 4029300, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (666825, 119320025, 42815775, 25291924675)
  | 1 => (217062, 27950406, 9136010, 4303706316)
  | _ => (666825, 119320025, 42815775, 25291924675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_310_99_50.symm
  | 1, _ => groupStats_226_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45478⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45478⟩
private def bonds : List AQInterval := [⟨0, 276, 4, 1820774, 2735938, 4763679760, 3445093885, 0⟩, ⟨1, 206, 2, 2735939, 3434328, 68364394494, 68194927104, 0⟩, ⟨1, 216, 2, 3434329, 4141421, 28508388735, 28341579657, 0⟩, ⟨1, 223, 2, 4141422, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (664275, 118529525, 42647900, 25046869675)
  | 1 => (215946, 27698190, 9087960, 4246705500)
  | _ => (664275, 118529525, 42647900, 25046869675)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_309_99_50.symm
  | 1, _ => groupStats_225_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 252, 3, 1951845, 2871033, 30094536648, 29507611848, 0⟩, ⟨1, 204, 2, 2871034, 3536576, 51954806106, 51791984496, 0⟩, ⟨1, 217, 2, 3536577, 4166128, 30053985870, 29885847636, 0⟩, ⟨1, 227, 2, 4166129, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_39, tailRank_78_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_78_39, tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_78_39.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369600, 56705200, 18732740, 10392505200)
  | 1 => (214830, 27447090, 9039910, 4190208000)
  | _ => (369600, 56705200, 18732740, 10392505200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_269_78_39.symm
  | 1, _ => groupStats_224_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 255, 3, 2082916, 2994235, 17294536648, 16710152648, 0⟩, ⟨1, 206, 2, 2994236, 3668208, 54758000286, 54592520364, 0⟩, ⟨1, 219, 2, 3668209, 4219843, 19340385870, 19173576792, 0⟩, ⟨1, 228, 2, 4219844, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_78_39, tailRank_78_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_78_39, tailRank_78_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_78_39.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368000, 56274800, 18649800, 10276727600)
  | 1 => (213714, 27197106, 8991860, 4134211584)
  | _ => (368000, 56274800, 18649800, 10276727600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_268_78_39.symm
  | 1, _ => groupStats_223_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 267, 3, 2213987, 3058442, 104657486706, 103964324706, 0⟩, ⟨1, 208, 2, 3058443, 3723608, 44044400286, 43880249520, 0⟩, ⟨1, 220, 2, 3723609, 4235293, 20905183015, 20737046369, 0⟩, ⟨2, 213, 2, 4235294, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_39, tailRank_83_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_83_39, tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_83_39.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436500, 70550400, 23498000, 13607649300)
  | 1 => (212598, 26948238, 8943810, 4078714020)
  | 2 => (212598, 26948238, 8943810, 4078714020)
  | _ => (436500, 70550400, 23498000, 13607649300)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_283_83_39.symm
  | 1, _ => groupStats_222_65_30.symm
  | 2, _ => groupStats_222_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 270, 3, 2345058, 3220844, 81617486706, 80927183106, 0⟩, ⟨1, 211, 2, 3220845, 3887924, 48389991610, 48221857346, 0⟩, ⟨2, 206, 2, 3887925, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_39, tailRank_83_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_83_39, tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_83_39.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434700, 70041000, 23398860, 13463489100)
  | 1 => (211482, 26700486, 8895760, 4023713076)
  | 2 => (211482, 26700486, 8895760, 4023713076)
  | _ => (434700, 70041000, 23398860, 13463489100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_282_83_39.symm
  | 1, _ => groupStats_221_65_30.symm
  | 2, _ => groupStats_221_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 272, 3, 2476129, 3363222, 58577486706, 57890041506, 0⟩, ⟨1, 214, 2, 3363223, 4003229, 39157988735, 38989858441, 0⟩, ⟨2, 208, 2, 4003230, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_39, tailRank_83_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_83_39, tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_83_39.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432900, 69533400, 23299720, 13320345900)
  | 1 => (210366, 26453850, 8847710, 3969206520)
  | 2 => (210366, 26453850, 8847710, 3969206520)
  | _ => (432900, 69533400, 23299720, 13320345900)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_281_83_39.symm
  | 1, _ => groupStats_220_65_30.symm
  | 2, _ => groupStats_220_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 274, 3, 2607200, 3487200, 35537486706, 34852899906, 0⟩, ⟨1, 216, 2, 3487201, 4066883, 28444388735, 28277587597, 0⟩, ⟨2, 209, 2, 4066884, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_39, tailRank_83_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_83_39, tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_83_39.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431100, 69027600, 23200580, 13178216100)
  | 1 => (209250, 26208330, 8799660, 3915192120)
  | 2 => (209250, 26208330, 8799660, 3915192120)
  | _ => (431100, 69027600, 23200580, 13178216100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_280_83_39.symm
  | 1, _ => groupStats_219_65_30.symm
  | 2, _ => groupStats_219_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 278, 3, 2738271, 3558906, 12497486706, 11815758306, 0⟩, ⟨1, 217, 2, 3558907, 4087203, 29874785870, 29706669868, 0⟩, ⟨2, 209, 2, 4087204, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_39, tailRank_83_39)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_83_39, tailRank_83_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_83_39.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429300, 68523600, 23101440, 13037096100)
  | 1 => (208134, 25963926, 8751610, 3861667644)
  | 2 => (208134, 25963926, 8751610, 3861667644)
  | _ => (429300, 68523600, 23101440, 13037096100)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_279_83_39.symm
  | 1, _ => groupStats_218_65_30.symm
  | 2, _ => groupStats_218_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 280, 3, 2869342, 3653848, 80705795820, 80138323623, 0⟩, ⟨1, 218, 2, 3653849, 4099803, 17682788735, 17517322708, 0⟩, ⟨2, 209, 2, 4099804, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_43, tailRank_90_43)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_90_43, tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_90_43.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (504768, 82409008, 29429774, 15945743792)
  | 1 => (207018, 25720638, 8703560, 3808630860)
  | 2 => (207018, 25720638, 8703560, 3808630860)
  | _ => (504768, 82409008, 29429774, 15945743792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_283_90_43.symm
  | 1, _ => groupStats_217_65_30.symm
  | 2, _ => groupStats_217_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 283, 3, 3000413, 3822127, 63895609344, 63097391616, 0⟩, ⟨1, 220, 2, 3822128, 4121158, 6969188735, 6805051864, 0⟩, ⟨2, 209, 2, 4121159, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_43, tailRank_90_43)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_90_43, tailRank_90_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_90_43.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502656, 81811312, 29303516, 15776595824)
  | 1 => (205902, 25478466, 8655510, 3756079536)
  | 2 => (205902, 25478466, 8655510, 3756079536)
  | _ => (502656, 81811312, 29303516, 15776595824)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_282_90_43.symm
  | 1, _ => groupStats_216_65_30.symm
  | 2, _ => groupStats_216_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4384⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344608⟩
  | _ => ⟨323, 109, 54, 4200000, 4384⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3131484, 3964408, 205999907060, 205308337824, 0⟩, ⟨1, 220, 2, 3964409, 4091604, 0, 0, 0⟩, ⟨2, 207, 2, 4091605, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | 2 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | 1, _ => rank_eq_65_30.symm
  | 2, _ => rank_eq_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (638775, 110764775, 40969150, 22682292925)
  | 1 => (204786, 25237410, 8607460, 3704011440)
  | 2 => (204786, 25237410, 8607460, 3704011440)
  | _ => (638775, 110764775, 40969150, 22682292925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_299_99_50.symm
  | 1, _ => groupStats_215_65_30.symm
  | 2, _ => groupStats_215_65_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 10 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 213, 2, 3262555, 4051215, 37180391610, 37013648037, 0⟩, ⟨1, 214, 2, 4051216, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203670, 24997470, 8559410, 3652424340)
  | 1 => (203670, 24997470, 8559410, 3652424340)
  | _ => (203670, 24997470, 8559410, 3652424340)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_214_65_30.symm
  | 1, _ => groupStats_214_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 10 4 bonds = true :=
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
private def bonds : List AQInterval := [⟨0, 216, 2, 3393626, 4060614, 39397804650, 39156562836, 0⟩, ⟨1, 214, 2, 4060615, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 24758646, 8511360, 3601316004)
  | 1 => (202554, 24758646, 8511360, 3601316004)
  | _ => (202554, 24758646, 8511360, 3601316004)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_213_65_30.symm
  | 1, _ => groupStats_213_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 3524697, 4263825, 28684204650, 28444291992, 0⟩, ⟨1, 222, 2, 4263826, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201438, 24520938, 8463310, 3550684200)
  | 1 => (201438, 24520938, 8463310, 3550684200)
  | _ => (201438, 24520938, 8463310, 3550684200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_212_65_30.symm
  | 1, _ => groupStats_212_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 3655768, 4397092, 17970604650, 17732021148, 0⟩, ⟨1, 224, 2, 4397093, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | 1 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | 1, _ => rank_eq_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200322, 24284346, 8415260, 3500526696)
  | 1 => (200322, 24284346, 8415260, 3500526696)
  | _ => (200322, 24284346, 8415260, 3500526696)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_211_65_30.symm
  | 1, _ => groupStats_211_65_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 10 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 222, 2, 3786839, 4434613, 7257004650, 7019750304, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199206, 24048870, 8367210, 3450841260)
  | _ => (199206, 24048870, 8367210, 3450841260)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_210_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 224, 2, 3917910, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198090, 23814510, 8319160, 3401625660)
  | _ => (198090, 23814510, 8319160, 3401625660)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_209_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2346⟩
  | _ => ⟨323, 109, 54, 4200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 299, 3, 4048981, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (620925, 105481175, 39794025, 21118275925)
  | _ => (620925, 105481175, 39794025, 21118275925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_292_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 307, 3, 4180052, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (618375, 104736575, 39626150, 20900852725)
  | _ => (618375, 104736575, 39626150, 20900852725)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_291_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 4311123, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_99_50, tailRank_99_50)
  | _ => (baseRank_99_50, tailRank_99_50)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 10) (b.u - 4)
  | 0, _ => rank_eq_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (615825, 103994525, 39458275, 20684916175)
  | _ => (615825, 103994525, 39458275, 20684916175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 10) (b.u - 4)
  | 0, _ => groupStats_290_99_50.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 10 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 10 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 10 - 4 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 10 1481 2030 ≤ 4434613) : HasBook d 10 4 := by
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
  | _ + 34 => omega

end R10H4

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R2H1

namespace p1
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 218, 17, 133099, 267171, 55287218883, 53064655671, 0⟩, ⟨1, 199, 17, 267172, 371472, 6639790839, 5285529750, 0⟩, ⟨1, 201, 15, 371473, 462378, 0, 0, 1⟩, ⟨1, 163, 0, 462379, 4434613, 0, 0, 1⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36, tailRank_73_36)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_73_36, tailRank_73_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_269_73_36.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35, tailRank_71_35)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_71_35, tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (311022, 47049792, 14374278, 8564997318)
  | 1 => (282285, 38578950, 13306410, 6270302610)
  | _ => (311022, 47049792, 14374278, 8564997318)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 1) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_268_71_35.symm
  | 1, _ => groupStats_238_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 1 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 1 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 3200000, 2342⟩
  | 1 => ⟨300, 93, 43, 3200000, 2342⟩
  | 2 => ⟨239, 75, 34, 3200000, 2329⟩
  | 3 => ⟨239, 75, 34, 3200000, 102542⟩
  | 4 => ⟨239, 75, 34, 3200000, 345246⟩
  | 5 => ⟨239, 75, 34, 3200000, 345503⟩
  | _ => ⟨269, 73, 36, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 226, 16, 264170, 370483, 38119547184, 36029449374, 0⟩, ⟨1, 247, 18, 370484, 423773, 0, 0, 1⟩, ⟨2, 196, 14, 423774, 513133, 0, 0, 1⟩, ⟨3, 168, 11, 513134, 615727, 0, 0, 1⟩, ⟨4, 174, 10, 615728, 739006, 84264100600, 83658384599, 0⟩, ⟨5, 135, 1, 739007, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36, tailRank_73_36)
  | 1 => (baseRank_93_43, tailRank_93_43)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_73_36, tailRank_73_36)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_93_43.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_269_73_36.symm
  | 1, _ => groupStats_300_93_43.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35, tailRank_71_35)
  | 1 => (baseRank_91_42, tailRank_91_42)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_71_35, tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_91_42.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309690, 46692816, 14311452, 8469327750)
  | 1 => (545025, 93218625, 32107971, 18960799475)
  | 2 => (280891, 38247178, 13239073, 6191340874)
  | 3 => (280891, 38247178, 13239073, 6191340874)
  | 4 => (280891, 38247178, 13239073, 6191340874)
  | 5 => (280891, 38247178, 13239073, 6191340874)
  | _ => (309690, 46692816, 14311452, 8469327750)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_267_71_35.symm
  | 1, _ => groupStats_298_91_42.symm
  | 2, _ => groupStats_237_73_33.symm
  | 3, _ => groupStats_237_73_33.symm
  | 4, _ => groupStats_237_73_33.symm
  | 5, _ => groupStats_237_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2380⟩
  | 1 => ⟨239, 75, 34, 3200000, 2384⟩
  | 2 => ⟨239, 75, 34, 3200000, 2246⟩
  | 3 => ⟨239, 75, 34, 3200000, 345274⟩
  | 4 => ⟨239, 75, 34, 3200000, 345265⟩
  | 5 => ⟨239, 75, 34, 3200000, 345381⟩
  | _ => ⟨300, 93, 43, 3200000, 2380⟩
private def bonds : List AQInterval := [⟨0, 268, 19, 395241, 507080, 0, 0, 0⟩, ⟨1, 208, 15, 507081, 578256, 0, 0, 1⟩, ⟨2, 196, 11, 578257, 650707, 81338851515, 80555211627, 0⟩, ⟨3, 175, 10, 650708, 737333, 86292885900, 85681082301, 0⟩, ⟨4, 176, 9, 737334, 869058, 67662696845, 67136949745, 0⟩, ⟨5, 135, 0, 869059, 4434613, 421545600000, 421493301999, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_91_42, tailRank_91_42)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_91_42, tailRank_91_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_91_42.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (542875, 92577925, 31978240, 18769870875)
  | 1 => (279497, 37916800, 13171736, 6113041288)
  | 2 => (279497, 37916800, 13171736, 6113041288)
  | 3 => (279497, 37916800, 13171736, 6113041288)
  | 4 => (279497, 37916800, 13171736, 6113041288)
  | 5 => (279497, 37916800, 13171736, 6113041288)
  | _ => (542875, 92577925, 31978240, 18769870875)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_297_91_42.symm
  | 1, _ => groupStats_236_73_33.symm
  | 2, _ => groupStats_236_73_33.symm
  | 3, _ => groupStats_236_73_33.symm
  | 4, _ => groupStats_236_73_33.symm
  | 5, _ => groupStats_236_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨323, 98, 48, 4200000, 1520⟩
  | 1 => ⟨284, 88, 43, 2000000, 2133⟩
  | 2 => ⟨239, 75, 34, 3200000, 2314⟩
  | 3 => ⟨239, 75, 34, 3200000, 344680⟩
  | 4 => ⟨239, 75, 34, 3200000, 345248⟩
  | 5 => ⟨239, 75, 34, 3200000, 345436⟩
  | _ => ⟨323, 98, 48, 4200000, 1520⟩
private def bonds : List AQInterval := [⟨0, 293, 18, 526312, 581007, 0, 0, 1⟩, ⟨1, 258, 16, 581008, 659738, 0, 0, 2⟩, ⟨2, 210, 12, 659739, 767522, 0, 0, 2⟩, ⟨3, 206, 11, 767523, 884918, 26023667685, 25253309829, 0⟩, ⟨4, 184, 9, 884919, 1050795, 85838591005, 85268570465, 0⟩, ⟨5, 139, 1, 1050796, 4434613, 366851058145, 366749229233, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_98_48, tailRank_98_48)
  | 1 => (baseRank_88_43, tailRank_88_43)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_98_48, tailRank_98_48)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_98_48.symm
  | 1, _ => rank_eq_88_43.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (687225, 127303225, 43736175, 28055627425)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (687225, 127303225, 43736175, 28055627425)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_98_48.symm
  | 1, _ => groupStats_284_88_43.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_96_47, tailRank_96_47)
  | 1 => (baseRank_86_42, tailRank_86_42)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_96_47, tailRank_96_47)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_96_47.symm
  | 1, _ => rank_eq_86_42.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (652800, 119308600, 40703472, 25960301000)
  | 1 => (460530, 74063415, 25697488, 14158940025)
  | 2 => (278103, 37587816, 13104399, 6035401064)
  | 3 => (278103, 37587816, 13104399, 6035401064)
  | 4 => (278103, 37587816, 13104399, 6035401064)
  | 5 => (278103, 37587816, 13104399, 6035401064)
  | _ => (652800, 119308600, 40703472, 25960301000)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_319_96_47.symm
  | 1, _ => groupStats_280_86_42.symm
  | 2, _ => groupStats_235_73_33.symm
  | 3, _ => groupStats_235_73_33.symm
  | 4, _ => groupStats_235_73_33.symm
  | 5, _ => groupStats_235_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 2262⟩
  | 3 => ⟨239, 75, 34, 3200000, 345267⟩
  | 4 => ⟨239, 75, 34, 3200000, 345244⟩
  | 5 => ⟨239, 75, 34, 3200000, 345531⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 299, 17, 657383, 772453, 0, 0, 2⟩, ⟨1, 222, 12, 772454, 832031, 0, 0, 0⟩, ⟨2, 211, 10, 832032, 917635, 90058903766, 89294925700, 0⟩, ⟨3, 185, 9, 917636, 1059305, 23054696845, 22534483925, 0⟩, ⟨4, 187, 8, 1059306, 1268478, 85947553440, 85442006097, 0⟩, ⟨5, 137, 1, 1268479, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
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
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (788535, 145735425, 54647505, 31760904285)
  | 1 => (276709, 37260226, 13037062, 5958417414)
  | 2 => (276709, 37260226, 13037062, 5958417414)
  | 3 => (276709, 37260226, 13037062, 5958417414)
  | 4 => (276709, 37260226, 13037062, 5958417414)
  | 5 => (276709, 37260226, 13037062, 5958417414)
  | _ => (788535, 145735425, 54647505, 31760904285)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_318_107_53.symm
  | 1, _ => groupStats_234_73_33.symm
  | 2, _ => groupStats_234_73_33.symm
  | 3, _ => groupStats_234_73_33.symm
  | 4, _ => groupStats_234_73_33.symm
  | 5, _ => groupStats_234_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2405⟩
  | 1 => ⟨239, 75, 34, 3200000, 2390⟩
  | 2 => ⟨239, 75, 34, 3200000, 345213⟩
  | 3 => ⟨239, 75, 34, 3200000, 345197⟩
  | 4 => ⟨239, 75, 34, 3200000, 345433⟩
  | _ => ⟨323, 109, 54, 4200000, 2405⟩
private def bonds : List AQInterval := [⟨0, 313, 17, 788454, 904845, 56501458920, 52708308525, 0⟩, ⟨1, 225, 12, 904846, 1000269, 0, 0, 0⟩, ⟨2, 191, 9, 1000270, 1158204, 36686617465, 36133199465, 0⟩, ⟨3, 193, 8, 1158205, 1388671, 40769976960, 40279371903, 0⟩, ⟨4, 141, 1, 1388672, 4434613, 349007858145, 348908242905, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (785565, 144790965, 54436140, 31460566005)
  | 1 => (275315, 36934030, 12969725, 5882087550)
  | 2 => (275315, 36934030, 12969725, 5882087550)
  | 3 => (275315, 36934030, 12969725, 5882087550)
  | 4 => (275315, 36934030, 12969725, 5882087550)
  | _ => (785565, 144790965, 54436140, 31460566005)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_317_107_53.symm
  | 1, _ => groupStats_233_73_33.symm
  | 2, _ => groupStats_233_73_33.symm
  | 3, _ => groupStats_233_73_33.symm
  | 4, _ => groupStats_233_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨306, 106, 52, 4200000, 4365⟩
  | 1 => ⟨239, 75, 34, 3200000, 2360⟩
  | 2 => ⟨239, 75, 34, 3200000, 345195⟩
  | 3 => ⟨239, 75, 34, 3200000, 345192⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨306, 106, 52, 4200000, 4365⟩
private def bonds : List AQInterval := [⟨0, 303, 15, 919525, 1019778, 0, 0, 0⟩, ⟨1, 233, 11, 1019779, 1156481, 1053809741, 184145908, 0⟩, ⟨2, 193, 8, 1156482, 1370146, 40769976960, 40279371903, 0⟩, ⟨3, 195, 7, 1370147, 1683570, 59048514405, 58610207349, 0⟩, ⟨4, 166, 2, 1683571, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_52, tailRank_106_52)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_106_52, tailRank_106_52)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_106_52.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (740410, 132195250, 50775484, 27762448340)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (740410, 132195250, 50775484, 27762448340)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_306_106_52.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_51, tailRank_104_51)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_104_51, tailRank_104_51)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_104_51.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (696384, 121558086, 46845500, 24950240874)
  | 1 => (273921, 36609228, 12902388, 5806408684)
  | 2 => (273921, 36609228, 12902388, 5806408684)
  | 3 => (273921, 36609228, 12902388, 5806408684)
  | 4 => (273921, 36609228, 12902388, 5806408684)
  | _ => (696384, 121558086, 46845500, 24950240874)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_299_104_51.symm
  | 1, _ => groupStats_232_73_33.symm
  | 2, _ => groupStats_232_73_33.symm
  | 3, _ => groupStats_232_73_33.symm
  | 4, _ => groupStats_232_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1575⟩
  | 1 => ⟨323, 109, 54, 4200000, 2306⟩
  | 2 => ⟨239, 75, 34, 3200000, 153593⟩
  | 3 => ⟨239, 75, 34, 3200000, 345236⟩
  | 4 => ⟨239, 75, 34, 3200000, 345492⟩
  | _ => ⟨323, 109, 54, 4200000, 1575⟩
private def bonds : List AQInterval := [⟨0, 316, 14, 1050596, 1077562, 259959438217, 256774037257, 0⟩, ⟨1, 316, 14, 1077563, 1222669, 0, 0, 0⟩, ⟨2, 196, 8, 1222670, 1433783, 48315541680, 47809994337, 0⟩, ⟨3, 188, 6, 1433784, 1747743, 65967118000, 65608779845, 0⟩, ⟨4, 141, 1, 1747744, 4434613, 322729461085, 322634273189, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_107_53, tailRank_107_53)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_107_53.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (779625, 142910955, 54013410, 30865541355)
  | 1 => (779625, 142910955, 54013410, 30865541355)
  | 2 => (272527, 36285820, 12835051, 5731378028)
  | 3 => (272527, 36285820, 12835051, 5731378028)
  | 4 => (272527, 36285820, 12835051, 5731378028)
  | _ => (779625, 142910955, 54013410, 30865541355)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_315_107_53.symm
  | 1, _ => groupStats_315_107_53.symm
  | 2, _ => groupStats_231_73_33.symm
  | 3, _ => groupStats_231_73_33.symm
  | 4, _ => groupStats_231_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 965⟩
  | 1 => ⟨323, 109, 54, 4200000, 13799⟩
  | 2 => ⟨239, 75, 34, 3200000, 345189⟩
  | 3 => ⟨239, 75, 34, 3200000, 345184⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 965⟩
private def bonds : List AQInterval := [⟨0, 325, 13, 1181667, 1225882, 235797349183, 232817085666, 0⟩, ⟨1, 299, 12, 1225883, 1367723, 264635828275, 262160638480, 0⟩, ⟨2, 195, 7, 1367724, 1620210, 59048514405, 58610207349, 0⟩, ⟨3, 196, 6, 1620211, 1995215, 40744700360, 40382488279, 0⟩, ⟨4, 169, 2, 1995216, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_107_53, tailRank_107_53)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_107_53.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (776655, 141975405, 53802045, 30570843105)
  | 1 => (776655, 141975405, 53802045, 30570843105)
  | 2 => (271133, 35963806, 12767714, 5656992794)
  | 3 => (271133, 35963806, 12767714, 5656992794)
  | 4 => (271133, 35963806, 12767714, 5656992794)
  | _ => (776655, 141975405, 53802045, 30570843105)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_314_107_53.symm
  | 1, _ => groupStats_314_107_53.symm
  | 2, _ => groupStats_230_73_33.symm
  | 3, _ => groupStats_230_73_33.symm
  | 4, _ => groupStats_230_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4390⟩
  | 1 => ⟨239, 75, 34, 3200000, 345146⟩
  | 2 => ⟨239, 75, 34, 3200000, 345290⟩
  | 3 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 4390⟩
private def bonds : List AQInterval := [⟨0, 309, 12, 1312738, 1534782, 88886901925, 86457563645, 0⟩, ⟨1, 203, 7, 1534783, 1830260, 26120504115, 25682197059, 0⟩, ⟨2, 179, 4, 1830261, 2317342, 136911412000, 136660990355, 0⟩, ⟨3, 170, 2, 2317343, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (773685, 141042825, 53590680, 30278012985)
  | 1 => (269739, 35643186, 12700377, 5583250194)
  | 2 => (269739, 35643186, 12700377, 5583250194)
  | 3 => (269739, 35643186, 12700377, 5583250194)
  | _ => (773685, 141042825, 53590680, 30278012985)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_313_107_53.symm
  | 1, _ => groupStats_229_73_33.symm
  | 2, _ => groupStats_229_73_33.symm
  | 3, _ => groupStats_229_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 4390⟩
  | 1 => ⟨239, 75, 34, 3200000, 345156⟩
  | 2 => ⟨239, 75, 34, 3200000, 345321⟩
  | _ => ⟨323, 109, 54, 4200000, 4390⟩
private def bonds : List AQInterval := [⟨0, 310, 11, 1443809, 1741198, 78307694605, 76114650328, 0⟩, ⟨1, 201, 6, 1741199, 2137599, 55752656260, 55371074549, 0⟩, ⟨2, 149, 1, 2137600, 4434613, 330191852265, 330092237025, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (770715, 140113215, 53379315, 29987045055)
  | 1 => (268345, 35323960, 12633040, 5510147440)
  | 2 => (268345, 35323960, 12633040, 5510147440)
  | _ => (770715, 140113215, 53379315, 29987045055)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_312_107_53.symm
  | 1, _ => groupStats_228_73_33.symm
  | 2, _ => groupStats_228_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228662⟩
  | 1 => ⟨239, 75, 34, 3200000, 229953⟩
  | 2 => ⟨239, 75, 34, 3200000, 344824⟩
  | 3 => ⟨239, 75, 34, 3200000, 344774⟩
  | 4 => ⟨239, 75, 34, 3200000, 344782⟩
  | 5 => ⟨239, 75, 34, 3200000, 344996⟩
  | _ => ⟨323, 109, 54, 4200000, 228662⟩
private def bonds : List AQInterval := [⟨0, 323, 11, 1574880, 1670643, 168993657343, 166618448028, 0⟩, ⟨1, 221, 7, 1670644, 1821622, 20776390925, 20293810429, 0⟩, ⟨2, 215, 6, 1821623, 1980137, 48539785700, 48131086507, 0⟩, ⟨3, 222, 6, 1980138, 2206119, 20315776880, 19907077687, 0⟩, ⟨4, 217, 5, 2206120, 2488815, 73467936375, 73115962527, 0⟩, ⟨5, 162, 1, 2488816, 4434613, 358742236095, 358632659331, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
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
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | 5 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | 5, _ => rank_eq_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (767745, 139186575, 53167950, 29697933375)
  | 1 => (266951, 35006128, 12565703, 5437681744)
  | 2 => (266951, 35006128, 12565703, 5437681744)
  | 3 => (266951, 35006128, 12565703, 5437681744)
  | 4 => (266951, 35006128, 12565703, 5437681744)
  | 5 => (266951, 35006128, 12565703, 5437681744)
  | _ => (767745, 139186575, 53167950, 29697933375)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_311_107_53.symm
  | 1, _ => groupStats_227_73_33.symm
  | 2, _ => groupStats_227_73_33.symm
  | 3, _ => groupStats_227_73_33.symm
  | 4, _ => groupStats_227_73_33.symm
  | 5, _ => groupStats_227_73_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 2 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9259⟩
  | 1 => ⟨239, 75, 34, 3200000, 344784⟩
  | 2 => ⟨239, 75, 34, 3200000, 344758⟩
  | 3 => ⟨239, 75, 34, 3200000, 344782⟩
  | 4 => ⟨239, 75, 34, 3200000, 344865⟩
  | _ => ⟨239, 75, 34, 3200000, 9259⟩
private def bonds : List AQInterval := [⟨0, 250, 8, 1705951, 1870991, 1831989621, 1192441677, 0⟩, ⟨1, 218, 6, 1870992, 2053248, 57544559240, 57124238269, 0⟩, ⟨2, 225, 6, 2053249, 2278575, 29320550420, 28900229449, 0⟩, ⟨3, 219, 5, 2278576, 2584642, 79957521675, 79598906811, 0⟩, ⟨4, 167, 1, 2584643, 4434613, 366691030215, 366578132943, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265557, 34689690, 12498366, 5365850318)
  | 1 => (265557, 34689690, 12498366, 5365850318)
  | 2 => (265557, 34689690, 12498366, 5365850318)
  | 3 => (265557, 34689690, 12498366, 5365850318)
  | 4 => (265557, 34689690, 12498366, 5365850318)
  | _ => (265557, 34689690, 12498366, 5365850318)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_226_73_33.symm
  | 1, _ => groupStats_226_73_33.symm
  | 2, _ => groupStats_226_73_33.symm
  | 3, _ => groupStats_226_73_33.symm
  | 4, _ => groupStats_226_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 342684⟩
  | 1 => ⟨239, 75, 34, 3200000, 344770⟩
  | 2 => ⟨239, 75, 34, 3200000, 344788⟩
  | 3 => ⟨239, 75, 34, 3200000, 344742⟩
  | 4 => ⟨239, 75, 34, 3200000, 344765⟩
  | _ => ⟨323, 109, 54, 4200000, 342684⟩
private def bonds : List AQInterval := [⟨0, 332, 10, 1837022, 2035150, 51432073469, 49312578603, 0⟩, ⟨1, 224, 6, 2035151, 2249887, 26318959240, 25902512195, 0⟩, ⟨2, 218, 5, 2249888, 2516302, 76712729025, 76357434669, 0⟩, ⟨3, 227, 5, 2516303, 2868954, 19938336375, 19593003543, 0⟩, ⟨4, 188, 2, 2868955, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_107_53, tailRank_107_53)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_107_53, tailRank_107_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_107_53.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761805, 137342205, 52745220, 29125255005)
  | 1 => (264163, 34374646, 12431029, 5294650374)
  | 2 => (264163, 34374646, 12431029, 5294650374)
  | 3 => (264163, 34374646, 12431029, 5294650374)
  | 4 => (264163, 34374646, 12431029, 5294650374)
  | _ => (761805, 137342205, 52745220, 29125255005)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_309_107_53.symm
  | 1, _ => groupStats_225_73_33.symm
  | 2, _ => groupStats_225_73_33.symm
  | 3, _ => groupStats_225_73_33.symm
  | 4, _ => groupStats_225_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 9261⟩
  | 1 => ⟨239, 75, 34, 3200000, 344740⟩
  | 2 => ⟨239, 75, 34, 3200000, 344765⟩
  | 3 => ⟨239, 75, 34, 3200000, 344785⟩
  | 4 => ⟨239, 75, 34, 3200000, 344796⟩
  | _ => ⟨239, 75, 34, 3200000, 9261⟩
private def bonds : List AQInterval := [⟨0, 248, 7, 1968093, 2184145, 37944185839, 37378056296, 0⟩, ⟨1, 230, 6, 2184146, 2400901, 0, 0, 0⟩, ⟨2, 223, 5, 2400902, 2717476, 49947929025, 49595955177, 0⟩, ⟨3, 216, 4, 2717477, 3140806, 84687312040, 84403685315, 0⟩, ⟨4, 190, 2, 3140807, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262769, 34060996, 12363692, 5224079124)
  | 1 => (262769, 34060996, 12363692, 5224079124)
  | 2 => (262769, 34060996, 12363692, 5224079124)
  | 3 => (262769, 34060996, 12363692, 5224079124)
  | 4 => (262769, 34060996, 12363692, 5224079124)
  | _ => (262769, 34060996, 12363692, 5224079124)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_224_73_33.symm
  | 1, _ => groupStats_224_73_33.symm
  | 2, _ => groupStats_224_73_33.symm
  | 3, _ => groupStats_224_73_33.symm
  | 4, _ => groupStats_224_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 30535⟩
  | 1 => ⟨239, 75, 34, 3200000, 344780⟩
  | 2 => ⟨239, 75, 34, 3200000, 344819⟩
  | 3 => ⟨239, 75, 34, 3200000, 344793⟩
  | 4 => ⟨239, 75, 34, 3200000, 344930⟩
  | _ => ⟨239, 75, 34, 3200000, 30535⟩
private def bonds : List AQInterval := [⟨0, 233, 6, 2099164, 2346830, 53221279864, 52769982968, 0⟩, ⟨1, 221, 5, 2346831, 2636087, 43458343725, 43113010893, 0⟩, ⟨2, 213, 4, 2636088, 2983233, 110479306160, 110190145255, 0⟩, ⟨3, 205, 3, 2983234, 3639890, 165577077415, 165349069199, 0⟩, ⟨4, 191, 2, 3639891, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261375, 33748740, 12296355, 5154133780)
  | 1 => (261375, 33748740, 12296355, 5154133780)
  | 2 => (261375, 33748740, 12296355, 5154133780)
  | 3 => (261375, 33748740, 12296355, 5154133780)
  | 4 => (261375, 33748740, 12296355, 5154133780)
  | _ => (261375, 33748740, 12296355, 5154133780)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_223_73_33.symm
  | 1, _ => groupStats_223_73_33.symm
  | 2, _ => groupStats_223_73_33.symm
  | 3, _ => groupStats_223_73_33.symm
  | 4, _ => groupStats_223_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68333⟩
  | 1 => ⟨239, 75, 34, 3200000, 344756⟩
  | 2 => ⟨239, 75, 34, 3200000, 344800⟩
  | 3 => ⟨239, 75, 34, 3200000, 344842⟩
  | 4 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 68333⟩
private def bonds : List AQInterval := [⟨0, 234, 6, 2230235, 2461291, 7099723960, 6671655137, 0⟩, ⟨1, 225, 5, 2461292, 2785465, 56437514325, 56078899461, 0⟩, ⟨2, 217, 4, 2785466, 3191876, 88175306160, 87888912345, 0⟩, ⟨3, 189, 2, 3191877, 4330857, 244194856020, 244028000493, 0⟩, ⟨4, 237, 3, 4330858, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | 4 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | 4, _ => rank_eq_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259981, 33437878, 12229018, 5084811554)
  | 1 => (259981, 33437878, 12229018, 5084811554)
  | 2 => (259981, 33437878, 12229018, 5084811554)
  | 3 => (259981, 33437878, 12229018, 5084811554)
  | 4 => (259981, 33437878, 12229018, 5084811554)
  | _ => (259981, 33437878, 12229018, 5084811554)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_222_73_33.symm
  | 1, _ => groupStats_222_73_33.symm
  | 2, _ => groupStats_222_73_33.symm
  | 3, _ => groupStats_222_73_33.symm
  | 4, _ => groupStats_222_73_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 2 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 102251⟩
  | 1 => ⟨239, 75, 34, 3200000, 344818⟩
  | 2 => ⟨239, 75, 34, 3200000, 344741⟩
  | 3 => ⟨239, 75, 34, 3200000, 345015⟩
  | _ => ⟨239, 75, 34, 3200000, 102251⟩
private def bonds : List AQInterval := [⟨0, 249, 6, 2361306, 2678396, 2373244646, 1914274534, 0⟩, ⟨1, 214, 4, 2678397, 3009146, 113967300280, 113675372285, 0⟩, ⟨2, 224, 4, 3009147, 3497048, 76335288520, 76043360525, 0⟩, ⟨3, 167, 1, 3497049, 4434613, 300995037565, 300893208653, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258587, 33128410, 12161681, 5016109658)
  | 1 => (258587, 33128410, 12161681, 5016109658)
  | 2 => (258587, 33128410, 12161681, 5016109658)
  | 3 => (258587, 33128410, 12161681, 5016109658)
  | _ => (258587, 33128410, 12161681, 5016109658)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_221_73_33.symm
  | 1, _ => groupStats_221_73_33.symm
  | 2, _ => groupStats_221_73_33.symm
  | 3, _ => groupStats_221_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 45663⟩
  | 1 => ⟨239, 75, 34, 3200000, 344789⟩
  | 2 => ⟨239, 75, 34, 3200000, 344707⟩
  | 3 => ⟨239, 75, 34, 3200000, 344866⟩
  | _ => ⟨239, 75, 34, 3200000, 45663⟩
private def bonds : List AQInterval := [⟨0, 228, 5, 2492377, 2859034, 66159092275, 65790517475, 0⟩, ⟨1, 219, 4, 2859035, 3270166, 95151294400, 94859366405, 0⟩, ⟨2, 231, 4, 3270167, 3801742, 28239294400, 27955667675, 0⟩, ⟨3, 195, 2, 3801743, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257193, 32820336, 12094344, 4948025304)
  | 1 => (257193, 32820336, 12094344, 4948025304)
  | 2 => (257193, 32820336, 12094344, 4948025304)
  | 3 => (257193, 32820336, 12094344, 4948025304)
  | _ => (257193, 32820336, 12094344, 4948025304)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_220_73_33.symm
  | 1, _ => groupStats_220_73_33.symm
  | 2, _ => groupStats_220_73_33.symm
  | 3, _ => groupStats_220_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153353⟩
  | 1 => ⟨239, 75, 34, 3200000, 344741⟩
  | 2 => ⟨239, 75, 34, 3200000, 344774⟩
  | 3 => ⟨239, 75, 34, 3200000, 344922⟩
  | _ => ⟨239, 75, 34, 3200000, 153353⟩
private def bonds : List AQInterval := [⟨0, 233, 5, 2623448, 3009260, 39394292275, 39029037983, 0⟩, ⟨1, 224, 4, 3009261, 3481943, 76335288520, 76043360525, 0⟩, ⟨2, 214, 3, 3481944, 4151718, 112047477415, 111826110215, 0⟩, ⟨3, 197, 2, 4151719, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255799, 32513656, 12027007, 4880555704)
  | 1 => (255799, 32513656, 12027007, 4880555704)
  | 2 => (255799, 32513656, 12027007, 4880555704)
  | 3 => (255799, 32513656, 12027007, 4880555704)
  | _ => (255799, 32513656, 12027007, 4880555704)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_219_73_33.symm
  | 1, _ => groupStats_219_73_33.symm
  | 2, _ => groupStats_219_73_33.symm
  | 3, _ => groupStats_219_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229847⟩
  | 1 => ⟨239, 75, 34, 3200000, 344730⟩
  | 2 => ⟨239, 75, 34, 3200000, 344757⟩
  | 3 => ⟨239, 75, 34, 3200000, 344955⟩
  | _ => ⟨239, 75, 34, 3200000, 229847⟩
private def bonds : List AQInterval := [⟨0, 238, 5, 2754519, 3126133, 12629492275, 12267558491, 0⟩, ⟨1, 227, 4, 3126134, 3627262, 50543294400, 50256900585, 0⟩, ⟨2, 217, 3, 3627263, 4340762, 94204277415, 93985123887, 0⟩, ⟨3, 198, 2, 4340763, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | 3 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | 3, _ => rank_eq_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254405, 32208370, 11959670, 4813698070)
  | 1 => (254405, 32208370, 11959670, 4813698070)
  | 2 => (254405, 32208370, 11959670, 4813698070)
  | 3 => (254405, 32208370, 11959670, 4813698070)
  | _ => (254405, 32208370, 11959670, 4813698070)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_218_73_33.symm
  | 1, _ => groupStats_218_73_33.symm
  | 2, _ => groupStats_218_73_33.symm
  | 3, _ => groupStats_218_73_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 2 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 30551⟩
  | 1 => ⟨239, 75, 34, 3200000, 344706⟩
  | 2 => ⟨239, 75, 34, 3200000, 344736⟩
  | _ => ⟨239, 75, 34, 3200000, 30551⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 2885590, 3314480, 65871306160, 65587679435, 0⟩, ⟨1, 232, 4, 3314481, 3823727, 31727288520, 31440894705, 0⟩, ⟨2, 221, 3, 3823728, 4434613, 80092273005, 79873119477, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (253011, 31904478, 11892333, 4747449614)
  | 1 => (253011, 31904478, 11892333, 4747449614)
  | 2 => (253011, 31904478, 11892333, 4747449614)
  | _ => (253011, 31904478, 11892333, 4747449614)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_217_73_33.symm
  | 1, _ => groupStats_217_73_33.symm
  | 2, _ => groupStats_217_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 102349⟩
  | 1 => ⟨239, 75, 34, 3200000, 344796⟩
  | 2 => ⟨239, 75, 34, 3200000, 344798⟩
  | _ => ⟨239, 75, 34, 3200000, 102349⟩
private def bonds : List AQInterval := [⟨0, 226, 4, 3016661, 3526042, 83298476760, 83001016173, 0⟩, ⟨1, 214, 3, 3526043, 4132104, 112047477415, 111826110215, 0⟩, ⟨2, 201, 2, 4132105, 4434613, 163900456020, 163743562017, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251617, 31601980, 11824996, 4681807548)
  | 1 => (251617, 31601980, 11824996, 4681807548)
  | 2 => (251617, 31601980, 11824996, 4681807548)
  | _ => (251617, 31601980, 11824996, 4681807548)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_216_73_33.symm
  | 1, _ => groupStats_216_73_33.symm
  | 2, _ => groupStats_216_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229875⟩
  | 1 => ⟨239, 75, 34, 3200000, 344767⟩
  | 2 => ⟨239, 75, 34, 3200000, 345045⟩
  | _ => ⟨239, 75, 34, 3200000, 229875⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 3147732, 3706225, 60994476760, 60699783263, 0⟩, ⟨1, 218, 3, 3706226, 4398083, 97935473005, 97714105805, 0⟩, ⟨2, 171, 1, 4398084, 4434613, 252169439035, 252074251139, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | 2 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | 2, _ => rank_eq_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250223, 31300876, 11757659, 4616769084)
  | 1 => (250223, 31300876, 11757659, 4616769084)
  | 2 => (250223, 31300876, 11757659, 4616769084)
  | _ => (250223, 31300876, 11757659, 4616769084)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_215_73_33.symm
  | 1, _ => groupStats_215_73_33.symm
  | 2, _ => groupStats_215_73_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 2 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229853⟩
  | 1 => ⟨239, 75, 34, 3200000, 344758⟩
  | _ => ⟨239, 75, 34, 3200000, 229853⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3278803, 3868380, 38690476760, 38398550353, 0⟩, ⟨1, 221, 3, 3868381, 4434613, 80092273005, 79873119477, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248829, 31001166, 11690322, 4552331434)
  | 1 => (248829, 31001166, 11690322, 4552331434)
  | _ => (248829, 31001166, 11690322, 4552331434)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_214_73_33.symm
  | 1, _ => groupStats_214_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 344593⟩
  | 1 => ⟨239, 75, 34, 3200000, 344729⟩
  | _ => ⟨239, 75, 34, 3200000, 344593⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 3409874, 3988429, 16386476760, 16097317443, 0⟩, ⟨1, 224, 3, 3988430, 4434613, 62249073005, 62032133149, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247435, 30702850, 11622985, 4488491810)
  | 1 => (247435, 30702850, 11622985, 4488491810)
  | _ => (247435, 30702850, 11622985, 4488491810)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_213_73_33.symm
  | 1, _ => groupStats_213_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 45677⟩
  | 1 => ⟨239, 75, 34, 3200000, 344723⟩
  | _ => ⟨239, 75, 34, 3200000, 45677⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3540945, 4094445, 112047477415, 111826110215, 0⟩, ⟨1, 226, 3, 4094446, 4434613, 69711464185, 69490096985, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246041, 30405928, 11555648, 4425247424)
  | 1 => (246041, 30405928, 11555648, 4425247424)
  | _ => (246041, 30405928, 11555648, 4425247424)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_212_73_33.symm
  | 1, _ => groupStats_212_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153396⟩
  | 1 => ⟨239, 75, 34, 3200000, 344664⟩
  | _ => ⟨239, 75, 34, 3200000, 153396⟩
private def bonds : List AQInterval := [⟨0, 218, 3, 3672016, 4332634, 97935473005, 97714105805, 0⟩, ⟨1, 232, 3, 4332635, 4434613, 34025064185, 33808124329, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | 1 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | 1, _ => rank_eq_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244647, 30110400, 11488311, 4362595488)
  | 1 => (244647, 30110400, 11488311, 4362595488)
  | _ => (244647, 30110400, 11488311, 4362595488)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_211_73_33.symm
  | 1, _ => groupStats_211_73_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 2 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229922⟩
  | _ => ⟨239, 75, 34, 3200000, 229922⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 3803087, 4434613, 80092273005, 79873119477, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243253, 29816266, 11420974, 4300533214)
  | _ => (243253, 29816266, 11420974, 4300533214)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_210_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229886⟩
  | _ => ⟨239, 75, 34, 3200000, 229886⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3934158, 4434613, 94949855365, 94721855486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241859, 29523526, 11353637, 4239057814)
  | _ => (241859, 29523526, 11353637, 4239057814)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_209_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 4, 4065229, 4425679, 13291954690, 12954717482, 0⟩, ⟨0, 273, 4, 4425680, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240465, 29232180, 11286300, 4178166500)
  | _ => (240465, 29232180, 11286300, 4178166500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_208_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 4, 4196300, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239071, 28942228, 11218963, 4117856484)
  | _ => (239071, 28942228, 11218963, 4117856484)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_207_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 4, 4327371, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_33, tailRank_73_33)
  | _ => (baseRank_73_33, tailRank_73_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (237677, 28653670, 11151626, 4058124978)
  | _ => (237677, 28653670, 11151626, 4058124978)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 2) (b.u - 1)
  | 0, _ => groupStats_206_73_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 2 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 2 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 2 1481 2030 ≤ 4434613) : HasBook d 2 1 := by
  match d with
  | 0 => omega
  | 1 => exact p1.offer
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
  | _ + 34 => omega

end R2H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R3H1

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 68046⟩
  | 1 => ⟨239, 75, 34, 3200000, 2342⟩
  | 2 => ⟨239, 75, 34, 3200000, 345237⟩
  | 3 => ⟨239, 75, 34, 3200000, 345533⟩
  | _ => ⟨300, 93, 43, 3200000, 68046⟩
private def bonds : List AQInterval := [⟨0, 242, 14, 262139, 539939, 103345604628, 100158619638, 0⟩, ⟨1, 202, 10, 539940, 718835, 12718089105, 11957885715, 0⟩, ⟨2, 168, 7, 718836, 925206, 83406976145, 82990157905, 0⟩, ⟨3, 135, 1, 925207, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (535178, 91410088, 31211894, 18584848282)
  | 1 => (274720, 37343220, 12788590, 6041688140)
  | 2 => (274720, 37343220, 12788590, 6041688140)
  | 3 => (274720, 37343220, 12788590, 6041688140)
  | _ => (535178, 91410088, 31211894, 18584848282)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_298_90_42.symm
  | 1, _ => groupStats_237_72_33.symm
  | 2, _ => groupStats_237_72_33.symm
  | 3, _ => groupStats_237_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 2 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 345220⟩
  | 2 => ⟨239, 75, 34, 3200000, 345327⟩
  | 3 => ⟨239, 75, 34, 3200000, 2251⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 202, 11, 393210, 650424, 15293777879, 14409698182, 0⟩, ⟨0, 196, 9, 650425, 806392, 63982313196, 63304713993, 0⟩, ⟨1, 172, 7, 806393, 999984, 90958934985, 90524839305, 0⟩, ⟨2, 148, 2, 999985, 2225910, 312575706000, 312420209040, 0⟩, ⟨3, 164, 2, 2225911, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (273360, 37020900, 12723735, 5965298300)
  | 1 => (273360, 37020900, 12723735, 5965298300)
  | 2 => (273360, 37020900, 12723735, 5965298300)
  | 3 => (273360, 37020900, 12723735, 5965298300)
  | _ => (273360, 37020900, 12723735, 5965298300)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_236_72_33.symm
  | 1, _ => groupStats_236_72_33.symm
  | 2, _ => groupStats_236_72_33.symm
  | 3, _ => groupStats_236_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 345254⟩
  | 3 => ⟨239, 75, 34, 3200000, 345237⟩
  | 4 => ⟨239, 75, 34, 3200000, 345564⟩
  | _ => ⟨300, 93, 43, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 268, 13, 524281, 738623, 29502975726, 26551877814, 0⟩, ⟨1, 200, 9, 738624, 886834, 14478379325, 13833174925, 0⟩, ⟨2, 174, 7, 886835, 1046833, 94734914405, 94292180005, 0⟩, ⟨3, 175, 6, 1046834, 1289577, 113343073900, 112961350460, 0⟩, ⟨4, 136, 1, 1289578, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (530964, 90156423, 30960258, 18211881891)
  | 1 => (272000, 36699940, 12658880, 5889551740)
  | 2 => (272000, 36699940, 12658880, 5889551740)
  | 3 => (272000, 36699940, 12658880, 5889551740)
  | 4 => (272000, 36699940, 12658880, 5889551740)
  | _ => (530964, 90156423, 30960258, 18211881891)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_296_90_42.symm
  | 1, _ => groupStats_235_72_33.symm
  | 2, _ => groupStats_235_72_33.symm
  | 3, _ => groupStats_235_72_33.symm
  | 4, _ => groupStats_235_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2346⟩
  | 1 => ⟨300, 93, 43, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 2346⟩
  | 3 => ⟨239, 75, 34, 3200000, 345273⟩
  | 4 => ⟨239, 75, 34, 3200000, 345251⟩
  | 5 => ⟨239, 75, 34, 3200000, 345564⟩
  | _ => ⟨300, 93, 43, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 264, 12, 655352, 770624, 70281146824, 67551715847, 0⟩, ⟨1, 260, 11, 770625, 903902, 73407139641, 71786069541, 0⟩, ⟨2, 214, 9, 903903, 1024569, 0, 0, 0⟩, ⟨3, 173, 6, 1024570, 1210378, 108863091540, 108488926980, 0⟩, ⟨4, 180, 6, 1210379, 1472963, 80639082720, 80264918160, 0⟩, ⟨5, 137, 1, 1472964, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_93_43, tailRank_93_43)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_93_43.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_300_93_43.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_90_42, tailRank_90_42)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_90_42.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (528857, 89532751, 30834440, 18027274979)
  | 1 => (528857, 89532751, 30834440, 18027274979)
  | 2 => (270640, 36380340, 12594025, 5814445740)
  | 3 => (270640, 36380340, 12594025, 5814445740)
  | 4 => (270640, 36380340, 12594025, 5814445740)
  | 5 => (270640, 36380340, 12594025, 5814445740)
  | _ => (528857, 89532751, 30834440, 18027274979)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_295_90_42.symm
  | 1, _ => groupStats_295_90_42.symm
  | 2, _ => groupStats_234_72_33.symm
  | 3, _ => groupStats_234_72_33.symm
  | 4, _ => groupStats_234_72_33.symm
  | 5, _ => groupStats_234_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨300, 93, 43, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2333⟩
  | 3 => ⟨239, 75, 34, 3200000, 2346⟩
  | 4 => ⟨239, 75, 34, 3200000, 344716⟩
  | 5 => ⟨239, 75, 34, 3200000, 345248⟩
  | 6 => ⟨239, 75, 34, 3200000, 345284⟩
  | 7 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 12, 786423, 854070, 1032037699, 0, 0⟩, ⟨1, 265, 11, 854071, 902563, 83288616838, 81617568011, 0⟩, ⟨2, 215, 9, 902564, 918326, 0, 0, 0⟩, ⟨3, 213, 9, 918327, 979471, 0, 0, 0⟩, ⟨3, 218, 9, 979472, 1083991, 0, 0, 0⟩, ⟨4, 200, 7, 1083992, 1237018, 47758790925, 47272862925, 0⟩, ⟨5, 181, 6, 1237019, 1472697, 82879073900, 82501129900, 0⟩, ⟨6, 163, 3, 1472698, 2199436, 209391556795, 209189626715, 0⟩, ⟨7, 210, 3, 2199437, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_93_43, tailRank_93_43)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | 6 => (baseRank_75_34, tailRank_75_34)
  | 7 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 8 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_93_43.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | 6, _ => rank_eq_75_34.symm
  | 7, _ => rank_eq_75_34.symm
  | k + 8, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (571098, 98518706, 34375264, 20185283404)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | 6 => (297675, 40970615, 14411530, 6693128785)
  | 7 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 8 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_300_93_43.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | 6, _ => groupStats_239_75_34.symm
  | 7, _ => groupStats_239_75_34.symm
  | k + 8, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_90_42, tailRank_90_42)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | 6 => (baseRank_72_33, tailRank_72_33)
  | 7 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 8) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_90_42.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | 6, _ => rank_eq_72_33.symm
  | 7, _ => rank_eq_72_33.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (526750, 88911186, 30708622, 17843913304)
  | 1 => (526750, 88911186, 30708622, 17843913304)
  | 2 => (269280, 36062100, 12529170, 5739977580)
  | 3 => (269280, 36062100, 12529170, 5739977580)
  | 4 => (269280, 36062100, 12529170, 5739977580)
  | 5 => (269280, 36062100, 12529170, 5739977580)
  | 6 => (269280, 36062100, 12529170, 5739977580)
  | 7 => (269280, 36062100, 12529170, 5739977580)
  | _ => (526750, 88911186, 30708622, 17843913304)
private theorem hpS : ∀ i, decide (i < 8) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_294_90_42.symm
  | 1, _ => groupStats_294_90_42.symm
  | 2, _ => groupStats_233_72_33.symm
  | 3, _ => groupStats_233_72_33.symm
  | 4, _ => groupStats_233_72_33.symm
  | 5, _ => groupStats_233_72_33.symm
  | 6, _ => groupStats_233_72_33.symm
  | 7, _ => groupStats_233_72_33.symm
  | k + 8, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 8 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 8)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 3 1 :=
  ⟨8, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 153509⟩
  | 3 => ⟨239, 75, 34, 3200000, 345214⟩
  | 4 => ⟨239, 75, 34, 3200000, 345356⟩
  | 5 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 11, 917494, 1077768, 4411792373, 2740816594, 0⟩, ⟨1, 209, 8, 1077769, 1198815, 0, 0, 0⟩, ⟨2, 188, 6, 1198816, 1352265, 98559012160, 98154612080, 0⟩, ⟨3, 186, 6, 1352266, 1624805, 50175082720, 49804697600, 0⟩, ⟨4, 154, 2, 1624806, 2756996, 253055711880, 252909933480, 0⟩, ⟨5, 212, 3, 2756997, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42, tailRank_90_42)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_90_42, tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (524643, 88291728, 30582804, 17661792652)
  | 1 => (267920, 35745220, 12464315, 5666144540)
  | 2 => (267920, 35745220, 12464315, 5666144540)
  | 3 => (267920, 35745220, 12464315, 5666144540)
  | 4 => (267920, 35745220, 12464315, 5666144540)
  | 5 => (267920, 35745220, 12464315, 5666144540)
  | _ => (524643, 88291728, 30582804, 17661792652)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_293_90_42.symm
  | 1, _ => groupStats_232_72_33.symm
  | 2, _ => groupStats_232_72_33.symm
  | 3, _ => groupStats_232_72_33.symm
  | 4, _ => groupStats_232_72_33.symm
  | 5, _ => groupStats_232_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 97, 48, 4200000, 1520⟩
  | 1 => ⟨239, 75, 34, 3200000, 2410⟩
  | 2 => ⟨239, 75, 34, 3200000, 2257⟩
  | 3 => ⟨239, 75, 34, 3200000, 345262⟩
  | 4 => ⟨239, 75, 34, 3200000, 345425⟩
  | _ => ⟨323, 97, 48, 4200000, 1520⟩
private def bonds : List AQInterval := [⟨0, 300, 11, 1048565, 1157055, 52857975275, 49905362411, 0⟩, ⟨1, 224, 8, 1157056, 1320355, 11873612835, 11242035063, 0⟩, ⟨2, 210, 6, 1320356, 1537866, 103963671050, 103502579767, 0⟩, ⟨3, 182, 5, 1537867, 1877795, 82895246625, 82585872465, 0⟩, ⟨4, 144, 1, 1877796, 4434613, 307663858145, 307569372145, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_48, tailRank_97_48)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_97_48, tailRank_97_48)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_97_48.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674975, 124876500, 42535675, 27509869100)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (674975, 124876500, 42535675, 27509869100)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_97_48.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_47, tailRank_94_47)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_94_47, tailRank_94_47)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_94_47.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (619776, 111737280, 37853800, 24000608448)
  | 1 => (266560, 35429700, 12399460, 5592943900)
  | 2 => (266560, 35429700, 12399460, 5592943900)
  | 3 => (266560, 35429700, 12399460, 5592943900)
  | 4 => (266560, 35429700, 12399460, 5592943900)
  | _ => (619776, 111737280, 37853800, 24000608448)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_315_94_47.symm
  | 1, _ => groupStats_231_72_33.symm
  | 2, _ => groupStats_231_72_33.symm
  | 3, _ => groupStats_231_72_33.symm
  | 4, _ => groupStats_231_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 101876⟩
  | 2 => ⟨239, 75, 34, 3200000, 2262⟩
  | 3 => ⟨239, 75, 34, 3200000, 345232⟩
  | 4 => ⟨239, 75, 34, 3200000, 345411⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 11, 1179636, 1286476, 146573598457, 144018330586, 0⟩, ⟨1, 297, 10, 1286477, 1413196, 92638426191, 90575666992, 0⟩, ⟨2, 213, 6, 1413197, 1644870, 110741244646, 110268830129, 0⟩, ⟨3, 186, 5, 1644871, 2013262, 54191253975, 53888358855, 0⟩, ⟨4, 134, 0, 2013263, 4434613, 378624000000, 378577026960, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_106_53, tailRank_106_53)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_106_53.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (763992, 139484187, 52447104, 30021178635)
  | 1 => (763992, 139484187, 52447104, 30021178635)
  | 2 => (265200, 35115540, 12334605, 5520372940)
  | 3 => (265200, 35115540, 12334605, 5520372940)
  | 4 => (265200, 35115540, 12334605, 5520372940)
  | _ => (763992, 139484187, 52447104, 30021178635)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_314_106_53.symm
  | 1, _ => groupStats_314_106_53.symm
  | 2, _ => groupStats_230_72_33.symm
  | 3, _ => groupStats_230_72_33.symm
  | 4, _ => groupStats_230_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 45670⟩
  | 3 => ⟨239, 75, 34, 3200000, 345241⟩
  | 4 => ⟨239, 75, 34, 3200000, 345239⟩
  | 5 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 324, 11, 1310707, 1405323, 0, 0, 0⟩, ⟨1, 225, 7, 1405324, 1469594, 46891406129, 46332221704, 0⟩, ⟨2, 214, 7, 1469595, 1655419, 0, 0, 0⟩, ⟨3, 186, 5, 1655420, 1977313, 54191253975, 53888358855, 0⟩, ⟨4, 184, 4, 1977314, 2513015, 79743406120, 79497742520, 0⟩, ⟨5, 174, 2, 2513016, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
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
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (761076, 138568563, 52241517, 29733672699)
  | 1 => (263840, 34802740, 12269750, 5448428940)
  | 2 => (263840, 34802740, 12269750, 5448428940)
  | 3 => (263840, 34802740, 12269750, 5448428940)
  | 4 => (263840, 34802740, 12269750, 5448428940)
  | 5 => (263840, 34802740, 12269750, 5448428940)
  | _ => (761076, 138568563, 52241517, 29733672699)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_313_106_53.symm
  | 1, _ => groupStats_229_72_33.symm
  | 2, _ => groupStats_229_72_33.symm
  | 3, _ => groupStats_229_72_33.symm
  | 4, _ => groupStats_229_72_33.symm
  | 5, _ => groupStats_229_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20462⟩
  | 1 => ⟨239, 75, 34, 3200000, 153377⟩
  | 2 => ⟨239, 75, 34, 3200000, 345269⟩
  | 3 => ⟨239, 75, 34, 3200000, 345448⟩
  | _ => ⟨323, 109, 54, 4200000, 20462⟩
private def bonds : List AQInterval := [⟨0, 310, 10, 1441778, 1639134, 0, 0, 0⟩, ⟨1, 222, 7, 1639135, 1933201, 0, 0, 0⟩, ⟨2, 182, 4, 1933202, 2373166, 107391394360, 107137631960, 0⟩, ⟨3, 146, 1, 2373167, 4434613, 277551859615, 277461692975, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (758160, 137655855, 52035930, 29447995095)
  | 1 => (262480, 34491300, 12204895, 5377109180)
  | 2 => (262480, 34491300, 12204895, 5377109180)
  | 3 => (262480, 34491300, 12204895, 5377109180)
  | _ => (758160, 137655855, 52035930, 29447995095)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_312_106_53.symm
  | 1, _ => groupStats_228_72_33.symm
  | 2, _ => groupStats_228_72_33.symm
  | 3, _ => groupStats_228_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2306⟩
  | 1 => ⟨239, 75, 34, 3200000, 344615⟩
  | 2 => ⟨239, 75, 34, 3200000, 345218⟩
  | 3 => ⟨239, 75, 34, 3200000, 345585⟩
  | _ => ⟨323, 109, 54, 4200000, 2306⟩
private def bonds : List AQInterval := [⟨0, 307, 9, 1572849, 1788570, 202037722801, 199052820340, 0⟩, ⟨1, 221, 6, 1788571, 2124021, 40766879864, 40317128092, 0⟩, ⟨2, 188, 4, 2124022, 2673155, 91519382600, 91262920600, 0⟩, ⟨3, 143, 1, 2673156, 4434613, 252847865495, 252763098055, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (755244, 136746063, 51830343, 29164139991)
  | 1 => (261120, 34181220, 12140040, 5306410940)
  | 2 => (261120, 34181220, 12140040, 5306410940)
  | 3 => (261120, 34181220, 12140040, 5306410940)
  | _ => (755244, 136746063, 51830343, 29164139991)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_311_106_53.symm
  | 1, _ => groupStats_227_72_33.symm
  | 2, _ => groupStats_227_72_33.symm
  | 3, _ => groupStats_227_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152544⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344799⟩
  | 3 => ⟨239, 75, 34, 3200000, 344796⟩
  | 4 => ⟨239, 75, 34, 3200000, 345029⟩
  | _ => ⟨323, 109, 54, 4200000, 152544⟩
private def bonds : List AQInterval := [⟨0, 315, 9, 1703920, 1878176, 79173537741, 77235736674, 0⟩, ⟨1, 235, 6, 1878177, 2047685, 28187609604, 27711525219, 0⟩, ⟨2, 212, 5, 2047686, 2255199, 43439136375, 43090887975, 0⟩, ⟨1, 248, 6, 2255200, 2511618, 0, 0, 0⟩, ⟨3, 211, 4, 2511619, 2866420, 58623317920, 58345259120, 0⟩, ⟨4, 163, 1, 2866421, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (752328, 135839187, 51624756, 28882101555)
  | 1 => (259760, 33872500, 12075185, 5236331500)
  | 2 => (259760, 33872500, 12075185, 5236331500)
  | 3 => (259760, 33872500, 12075185, 5236331500)
  | 4 => (259760, 33872500, 12075185, 5236331500)
  | _ => (752328, 135839187, 51624756, 28882101555)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_310_106_53.symm
  | 1, _ => groupStats_226_72_33.symm
  | 2, _ => groupStats_226_72_33.symm
  | 3, _ => groupStats_226_72_33.symm
  | 4, _ => groupStats_226_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45518⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344766⟩
  | 3 => ⟨239, 75, 34, 3200000, 344832⟩
  | 4 => ⟨239, 75, 34, 3200000, 344752⟩
  | 5 => ⟨239, 75, 34, 3200000, 344736⟩
  | _ => ⟨323, 109, 54, 4200000, 45518⟩
private def bonds : List AQInterval := [⟨0, 307, 8, 1834991, 1992854, 145714836414, 144048118857, 0⟩, ⟨1, 241, 6, 1992855, 2186689, 0, 0, 0⟩, ⟨2, 217, 5, 2186690, 2431780, 17327136375, 16982127495, 0⟩, ⟨3, 208, 4, 2431781, 2711780, 83327312040, 83043854040, 0⟩, ⟨4, 217, 4, 2711781, 3137878, 42751306160, 42470547760, 0⟩, ⟨5, 192, 2, 3137879, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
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
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | 5 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | 5, _ => rank_eq_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (749412, 134935227, 51419169, 28601873955)
  | 1 => (258400, 33565140, 12010330, 5166868140)
  | 2 => (258400, 33565140, 12010330, 5166868140)
  | 3 => (258400, 33565140, 12010330, 5166868140)
  | 4 => (258400, 33565140, 12010330, 5166868140)
  | 5 => (258400, 33565140, 12010330, 5166868140)
  | _ => (749412, 134935227, 51419169, 28601873955)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_309_106_53.symm
  | 1, _ => groupStats_225_72_33.symm
  | 2, _ => groupStats_225_72_33.symm
  | 3, _ => groupStats_225_72_33.symm
  | 4, _ => groupStats_225_72_33.symm
  | 5, _ => groupStats_225_72_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 3 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152559⟩
  | 1 => ⟨239, 75, 34, 3200000, 344774⟩
  | 2 => ⟨239, 75, 34, 3200000, 229699⟩
  | 3 => ⟨239, 75, 34, 3200000, 344767⟩
  | 4 => ⟨239, 75, 34, 3200000, 344860⟩
  | _ => ⟨323, 109, 54, 4200000, 152559⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1966062, 2196491, 201230217486, 199471337967, 0⟩, ⟨1, 217, 5, 2196492, 2427457, 17327136375, 16982127495, 0⟩, ⟨2, 250, 6, 2427458, 2690112, 0, 0, 0⟩, ⟨3, 216, 4, 2690113, 3094066, 39807312040, 39529253240, 0⟩, ⟨4, 170, 1, 3094067, 4434613, 322735830215, 322628386135, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (746496, 134034183, 51213582, 28323451359)
  | 1 => (257040, 33259140, 11945475, 5098018140)
  | 2 => (257040, 33259140, 11945475, 5098018140)
  | 3 => (257040, 33259140, 11945475, 5098018140)
  | 4 => (257040, 33259140, 11945475, 5098018140)
  | _ => (746496, 134034183, 51213582, 28323451359)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_308_106_53.symm
  | 1, _ => groupStats_224_72_33.symm
  | 2, _ => groupStats_224_72_33.symm
  | 3, _ => groupStats_224_72_33.symm
  | 4, _ => groupStats_224_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68289⟩
  | 2 => ⟨239, 75, 34, 3200000, 344813⟩
  | 3 => ⟨239, 75, 34, 3200000, 344748⟩
  | 4 => ⟨239, 75, 34, 3200000, 344919⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 6, 2097133, 2299202, 1051592189, 571960609, 0⟩, ⟨1, 244, 6, 2299203, 2536452, 0, 0, 0⟩, ⟨2, 211, 4, 2536453, 2840388, 58623317920, 58345259120, 0⟩, ⟨3, 220, 4, 2840389, 3271779, 51583288520, 51294431320, 0⟩, ⟨4, 169, 1, 3271780, 4434613, 306031833155, 305927628595, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255680, 32954500, 11880620, 5029778780)
  | 1 => (255680, 32954500, 11880620, 5029778780)
  | 2 => (255680, 32954500, 11880620, 5029778780)
  | 3 => (255680, 32954500, 11880620, 5029778780)
  | 4 => (255680, 32954500, 11880620, 5029778780)
  | _ => (255680, 32954500, 11880620, 5029778780)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_223_72_33.symm
  | 1, _ => groupStats_223_72_33.symm
  | 2, _ => groupStats_223_72_33.symm
  | 3, _ => groupStats_223_72_33.symm
  | 4, _ => groupStats_223_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344771⟩
  | 3 => ⟨239, 75, 34, 3200000, 344808⟩
  | 4 => ⟨239, 75, 34, 3200000, 344779⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 220, 5, 2228204, 2485312, 13138398639, 12818628240, 0⟩, ⟨1, 244, 5, 2485313, 2740682, 47374975449, 46962351117, 0⟩, ⟨2, 217, 4, 2740683, 3132477, 42751306160, 42470547760, 0⟩, ⟨3, 207, 3, 3132478, 3627748, 108751481825, 108532274305, 0⟩, ⟨4, 196, 2, 3627749, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_68_30, tailRank_68_30)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_68_30, tailRank_68_30)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_68_30.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (193440, 21830510, 8435100, 2896228010)
  | 1 => (254320, 32651220, 11815765, 4962147340)
  | 2 => (254320, 32651220, 11815765, 4962147340)
  | 3 => (254320, 32651220, 11815765, 4962147340)
  | 4 => (254320, 32651220, 11815765, 4962147340)
  | _ => (193440, 21830510, 8435100, 2896228010)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_193_68_30.symm
  | 1, _ => groupStats_222_72_33.symm
  | 2, _ => groupStats_222_72_33.symm
  | 3, _ => groupStats_222_72_33.symm
  | 4, _ => groupStats_222_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228612⟩
  | 1 => ⟨239, 75, 34, 3200000, 344800⟩
  | 2 => ⟨239, 75, 34, 3200000, 344724⟩
  | 3 => ⟨239, 75, 34, 3200000, 344769⟩
  | 4 => ⟨239, 75, 34, 3200000, 344867⟩
  | _ => ⟨323, 109, 54, 4200000, 228612⟩
private def bonds : List AQInterval := [⟨0, 321, 7, 2359275, 2650711, 102547682016, 101061948819, 0⟩, ⟨1, 214, 4, 2650712, 2983282, 67455300280, 67169142680, 0⟩, ⟨2, 224, 4, 2983283, 3411816, 29823288520, 29537130920, 0⟩, ⟨3, 213, 3, 3411817, 4074110, 73935481825, 73720593665, 0⟩, ⟨4, 198, 2, 4074111, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | 4 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | 4, _ => rank_eq_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (737748, 131348547, 50596821, 27498955275)
  | 1 => (252960, 32349300, 11750910, 4895121100)
  | 2 => (252960, 32349300, 11750910, 4895121100)
  | 3 => (252960, 32349300, 11750910, 4895121100)
  | 4 => (252960, 32349300, 11750910, 4895121100)
  | _ => (737748, 131348547, 50596821, 27498955275)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_305_106_53.symm
  | 1, _ => groupStats_221_72_33.symm
  | 2, _ => groupStats_221_72_33.symm
  | 3, _ => groupStats_221_72_33.symm
  | 4, _ => groupStats_221_72_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 3 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 342648⟩
  | 1 => ⟨239, 75, 34, 3200000, 344772⟩
  | 2 => ⟨239, 75, 34, 3200000, 345443⟩
  | 3 => ⟨239, 75, 34, 3200000, 344858⟩
  | _ => ⟨323, 109, 54, 4200000, 342648⟩
private def bonds : List AQInterval := [⟨0, 328, 7, 2490346, 2787381, 147810933655, 146262022672, 0⟩, ⟨1, 218, 4, 2787382, 3168568, 45695300280, 45411842280, 0⟩, ⟨2, 186, 3, 3168569, 3600156, 39535574435, 39361720195, 0⟩, ⟨3, 193, 2, 3600157, 4434613, 171455661900, 171300164940, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734832, 130459167, 50391234, 27227694375)
  | 1 => (251600, 32048740, 11686055, 4828697340)
  | 2 => (251600, 32048740, 11686055, 4828697340)
  | 3 => (251600, 32048740, 11686055, 4828697340)
  | _ => (734832, 130459167, 50391234, 27227694375)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_304_106_53.symm
  | 1, _ => groupStats_220_72_33.symm
  | 2, _ => groupStats_220_72_33.symm
  | 3, _ => groupStats_220_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68289⟩
  | 1 => ⟨239, 75, 34, 3200000, 344716⟩
  | 2 => ⟨239, 75, 34, 3200000, 344814⟩
  | 3 => ⟨239, 75, 34, 3200000, 344796⟩
  | _ => ⟨239, 75, 34, 3200000, 68289⟩
private def bonds : List AQInterval := [⟨0, 240, 5, 2621417, 2925530, 0, 0, 0⟩, ⟨1, 223, 4, 2925531, 3324819, 26879294400, 26595836400, 0⟩, ⟨2, 210, 3, 3324820, 3859032, 91343481825, 91126433985, 0⟩, ⟨3, 198, 2, 3859033, 4434613, 169343653080, 169184916600, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250240, 31749540, 11621200, 4762873340)
  | 1 => (250240, 31749540, 11621200, 4762873340)
  | 2 => (250240, 31749540, 11621200, 4762873340)
  | 3 => (250240, 31749540, 11621200, 4762873340)
  | _ => (250240, 31749540, 11621200, 4762873340)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_219_72_33.symm
  | 1, _ => groupStats_219_72_33.symm
  | 2, _ => groupStats_219_72_33.symm
  | 3, _ => groupStats_219_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 30521⟩
  | 1 => ⟨239, 75, 34, 3200000, 344712⟩
  | 2 => ⟨239, 75, 34, 3200000, 344767⟩
  | 3 => ⟨239, 75, 34, 3200000, 344812⟩
  | _ => ⟨239, 75, 34, 3200000, 30521⟩
private def bonds : List AQInterval := [⟨0, 245, 5, 2752488, 3143530, 0, 0, 0⟩, ⟨1, 228, 4, 3143531, 3528560, 8063288520, 7779830520, 0⟩, ⟨2, 215, 3, 3528561, 4175930, 80527473005, 80308265485, 0⟩, ⟨3, 201, 2, 4175931, 4434613, 139583656020, 139429778820, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | 3 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | 3, _ => rank_eq_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248880, 31451700, 11556345, 4697646380)
  | 1 => (248880, 31451700, 11556345, 4697646380)
  | 2 => (248880, 31451700, 11556345, 4697646380)
  | 3 => (248880, 31451700, 11556345, 4697646380)
  | _ => (248880, 31451700, 11556345, 4697646380)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_218_72_33.symm
  | 1, _ => groupStats_218_72_33.symm
  | 2, _ => groupStats_218_72_33.symm
  | 3, _ => groupStats_218_72_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 3 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 9345⟩
  | 1 => ⟨239, 75, 34, 3200000, 344820⟩
  | 2 => ⟨239, 75, 34, 3200000, 344713⟩
  | _ => ⟨323, 109, 54, 4200000, 9345⟩
private def bonds : List AQInterval := [⟨0, 294, 5, 2883559, 3335946, 284236774500, 283246983628, 0⟩, ⟨1, 210, 3, 3335947, 3836332, 91343481825, 91126433985, 0⟩, ⟨2, 222, 3, 3836333, 4434613, 49007468595, 48790420755, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_106_53, tailRank_106_53)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_106_53, tailRank_106_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_106_53.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726084, 127808523, 49774473, 26424543411)
  | 1 => (247520, 31155220, 11491490, 4633013740)
  | 2 => (247520, 31155220, 11491490, 4633013740)
  | _ => (726084, 127808523, 49774473, 26424543411)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_301_106_53.symm
  | 1, _ => groupStats_217_72_33.symm
  | 2, _ => groupStats_217_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 45654⟩
  | 1 => ⟨239, 75, 34, 3200000, 344774⟩
  | 2 => ⟨239, 75, 34, 3200000, 344866⟩
  | _ => ⟨239, 75, 34, 3200000, 45654⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 3014630, 3481705, 41567265000, 41270312970, 0⟩, ⟨1, 214, 3, 3481706, 4071088, 77231477415, 77014429575, 0⟩, ⟨2, 198, 2, 4071089, 4434613, 148991658960, 148837781760, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (246160, 30860100, 11426635, 4568972700)
  | 1 => (246160, 30860100, 11426635, 4568972700)
  | 2 => (246160, 30860100, 11426635, 4568972700)
  | _ => (246160, 30860100, 11426635, 4568972700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_216_72_33.symm
  | 1, _ => groupStats_216_72_33.symm
  | 2, _ => groupStats_216_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 102331⟩
  | 1 => ⟨239, 75, 34, 3200000, 344757⟩
  | 2 => ⟨239, 75, 34, 3200000, 344871⟩
  | _ => ⟨239, 75, 34, 3200000, 102331⟩
private def bonds : List AQInterval := [⟨0, 231, 4, 3145701, 3567341, 16882470880, 16590915668, 0⟩, ⟨1, 216, 3, 3567342, 4176481, 83823468595, 83602101395, 0⟩, ⟨2, 199, 2, 4176482, 4434613, 132287661900, 132137024220, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (244800, 30566340, 11361780, 4505520540)
  | 1 => (244800, 30566340, 11361780, 4505520540)
  | 2 => (244800, 30566340, 11361780, 4505520540)
  | _ => (244800, 30566340, 11361780, 4505520540)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_215_72_33.symm
  | 1, _ => groupStats_215_72_33.symm
  | 2, _ => groupStats_215_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153339⟩
  | 1 => ⟨239, 75, 34, 3200000, 344753⟩
  | 2 => ⟨239, 75, 34, 3200000, 344866⟩
  | _ => ⟨239, 75, 34, 3200000, 153339⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 3276772, 3618334, 0, 0, 0⟩, ⟨1, 217, 3, 3618335, 4250166, 59823477415, 59608589255, 0⟩, ⟨2, 200, 2, 4250167, 4434613, 135935658960, 135783401520, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | 2 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | 2, _ => rank_eq_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243440, 30273940, 11296925, 4442654540)
  | 1 => (243440, 30273940, 11296925, 4442654540)
  | 2 => (243440, 30273940, 11296925, 4442654540)
  | _ => (243440, 30273940, 11296925, 4442654540)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_214_72_33.symm
  | 1, _ => groupStats_214_72_33.symm
  | 2, _ => groupStats_214_72_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 3 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153325⟩
  | 1 => ⟨239, 75, 34, 3200000, 344714⟩
  | _ => ⟨239, 75, 34, 3200000, 153325⟩
private def bonds : List AQInterval := [⟨0, 238, 4, 3407843, 3896911, 0, 0, 0⟩, ⟨1, 223, 3, 3896912, 4434613, 52303464185, 52084256665, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242080, 29982900, 11232070, 4380371980)
  | 1 => (242080, 29982900, 11232070, 4380371980)
  | _ => (242080, 29982900, 11232070, 4380371980)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_213_72_33.symm
  | 1, _ => groupStats_213_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153311⟩
  | 1 => ⟨239, 75, 34, 3200000, 344688⟩
  | _ => ⟨239, 75, 34, 3200000, 153311⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3538914, 4142636, 0, 0, 0⟩, ⟨1, 228, 3, 4142637, 4434613, 14191468595, 13978740115, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240720, 29693220, 11167215, 4318670140)
  | 1 => (240720, 29693220, 11167215, 4318670140)
  | _ => (240720, 29693220, 11167215, 4318670140)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_212_72_33.symm
  | 1, _ => groupStats_212_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 45662⟩
  | 1 => ⟨239, 75, 34, 3200000, 344673⟩
  | _ => ⟨239, 75, 34, 3200000, 45662⟩
private def bonds : List AQInterval := [⟨0, 220, 3, 3669985, 4352501, 69711464185, 69490096985, 0⟩, ⟨1, 232, 3, 4352502, 4434613, 79464185, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | 1 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | 1, _ => rank_eq_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239360, 29404900, 11102360, 4257546300)
  | 1 => (239360, 29404900, 11102360, 4257546300)
  | _ => (239360, 29404900, 11102360, 4257546300)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_211_72_33.symm
  | 1, _ => groupStats_211_72_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 3 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153359⟩
  | _ => ⟨239, 75, 34, 3200000, 153359⟩
private def bonds : List AQInterval := [⟨0, 223, 3, 3801056, 4434613, 52303464185, 52084256665, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238000, 29117940, 11037505, 4196997740)
  | _ => (238000, 29117940, 11037505, 4196997740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_210_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 153348⟩
  | _ => ⟨239, 75, 34, 3200000, 153348⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 3932127, 4434613, 62124250955, 61898572732, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (236640, 28832340, 10972650, 4137021740)
  | _ => (236640, 28832340, 10972650, 4137021740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_209_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 229831⟩
  | _ => ⟨239, 75, 34, 3200000, 229831⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 4063198, 4434613, 47957846545, 47732175071, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (235280, 28548100, 10907795, 4077615580)
  | _ => (235280, 28548100, 10907795, 4077615580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_208_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4194269, 4434613, 55551411349, 55310824982, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (233920, 28265220, 10842940, 4018776540)
  | _ => (233920, 28265220, 10842940, 4018776540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_207_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4325340, 4434613, 44095402610, 43852768120, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_72_33, tailRank_72_33)
  | _ => (baseRank_72_33, tailRank_72_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232560, 27983700, 10778085, 3960501900)
  | _ => (232560, 27983700, 10778085, 3960501900)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 3) (b.u - 1)
  | 0, _ => groupStats_206_72_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 3 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 3 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 3 1481 2030 ≤ 4434613) : HasBook d 3 1 := by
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
  | _ + 34 => omega

end R3H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R4H1

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344531⟩
  | 3 => ⟨239, 75, 34, 3200000, 344483⟩
  | _ => ⟨300, 93, 43, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 10, 391179, 653534, 119970387595, 118362578486, 0⟩, ⟨1, 198, 8, 653535, 794106, 15026492800, 14079212480, 0⟩, ⟨1, 205, 8, 794107, 941689, 0, 0, 0⟩, ⟨2, 206, 8, 941690, 1106814, 0, 0, 0⟩, ⟨3, 215, 8, 1106815, 1310637, 0, 0, 0⟩, ⟨1, 190, 2, 1310638, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (523224, 88983512, 30199846, 18025394288)
  | 1 => (267189, 36123113, 12279423, 5817447311)
  | 2 => (267189, 36123113, 12279423, 5817447311)
  | 3 => (267189, 36123113, 12279423, 5817447311)
  | _ => (523224, 88983512, 30199846, 18025394288)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_297_89_42.symm
  | 1, _ => groupStats_236_71_33.symm
  | 2, _ => groupStats_236_71_33.symm
  | 3, _ => groupStats_236_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 229684⟩
  | 3 => ⟨239, 75, 34, 3200000, 344499⟩
  | 4 => ⟨239, 75, 34, 3200000, 344536⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 203, 8, 522250, 769916, 36372018600, 35422090101, 0⟩, ⟨1, 205, 8, 769917, 931341, 0, 0, 0⟩, ⟨2, 211, 8, 931342, 1074454, 0, 0, 0⟩, ⟨3, 213, 8, 1074455, 1260090, 0, 0, 0⟩, ⟨4, 213, 7, 1260091, 1464725, 0, 0, 0⟩, ⟨1, 192, 2, 1464726, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265863, 35810177, 12217016, 5743594415)
  | 1 => (265863, 35810177, 12217016, 5743594415)
  | 2 => (265863, 35810177, 12217016, 5743594415)
  | 3 => (265863, 35810177, 12217016, 5743594415)
  | 4 => (265863, 35810177, 12217016, 5743594415)
  | _ => (265863, 35810177, 12217016, 5743594415)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_235_71_33.symm
  | 1, _ => groupStats_235_71_33.symm
  | 2, _ => groupStats_235_71_33.symm
  | 3, _ => groupStats_235_71_33.symm
  | 4, _ => groupStats_235_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344522⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 209, 8, 653321, 895662, 0, 0, 0⟩, ⟨1, 209, 7, 895663, 1027161, 17640226512, 17092763115, 0⟩, ⟨0, 210, 7, 1027162, 1181279, 18853016310, 18301352256, 0⟩, ⟨0, 218, 7, 1181280, 1349509, 0, 0, 0⟩, ⟨2, 217, 7, 1349510, 1563063, 0, 0, 0⟩, ⟨0, 169, 1, 1563064, 4434613, 411964618455, 411841435707, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264537, 35498567, 12154609, 5670366065)
  | 1 => (264537, 35498567, 12154609, 5670366065)
  | 2 => (264537, 35498567, 12154609, 5670366065)
  | _ => (264537, 35498567, 12154609, 5670366065)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_234_71_33.symm
  | 1, _ => groupStats_234_71_33.symm
  | 2, _ => groupStats_234_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2346⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 345263⟩
  | 4 => ⟨239, 75, 34, 3200000, 2251⟩
  | _ => ⟨300, 93, 43, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 264, 9, 784392, 1098039, 89670018279, 88236949911, 0⟩, ⟨1, 214, 7, 1098040, 1325106, 0, 0, 0⟩, ⟨2, 195, 5, 1325107, 1610079, 58491951075, 58147671087, 0⟩, ⟨3, 166, 3, 1610080, 2249415, 185769143565, 185564891829, 0⟩, ⟨4, 173, 2, 2249416, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (517032, 87150680, 29834002, 17482871888)
  | 1 => (263211, 35188283, 12092202, 5597759609)
  | 2 => (263211, 35188283, 12092202, 5597759609)
  | 3 => (263211, 35188283, 12092202, 5597759609)
  | 4 => (263211, 35188283, 12092202, 5597759609)
  | _ => (517032, 87150680, 29834002, 17482871888)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_294_89_42.symm
  | 1, _ => groupStats_233_71_33.symm
  | 2, _ => groupStats_233_71_33.symm
  | 3, _ => groupStats_233_71_33.symm
  | 4, _ => groupStats_233_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 345236⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨300, 93, 43, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 276, 9, 915463, 1208961, 28700359431, 27251492448, 0⟩, ⟨1, 221, 7, 1208962, 1418785, 0, 0, 0⟩, ⟨2, 198, 5, 1418786, 1703162, 29154365775, 28819561383, 0⟩, ⟨3, 178, 4, 1703163, 2174234, 88079394360, 87828027855, 0⟩, ⟨4, 174, 2, 2174235, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (514968, 86543864, 29712054, 17304467984)
  | 1 => (261885, 34879325, 12029795, 5525772395)
  | 2 => (261885, 34879325, 12029795, 5525772395)
  | 3 => (261885, 34879325, 12029795, 5525772395)
  | 4 => (261885, 34879325, 12029795, 5525772395)
  | _ => (514968, 86543864, 29712054, 17304467984)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_293_89_42.symm
  | 1, _ => groupStats_232_71_33.symm
  | 2, _ => groupStats_232_71_33.symm
  | 3, _ => groupStats_232_71_33.symm
  | 4, _ => groupStats_232_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 2346⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 345229⟩
  | 3 => ⟨239, 75, 34, 3200000, 345222⟩
  | 4 => ⟨239, 75, 34, 3200000, 345628⟩
  | _ => ⟨284, 88, 43, 2000000, 2346⟩
private def bonds : List AQInterval := [⟨0, 254, 8, 1046534, 1297430, 16722097728, 15169575633, 0⟩, ⟨1, 218, 7, 1297431, 1497842, 0, 0, 0⟩, ⟨2, 182, 5, 1497843, 1771120, 33282446625, 32979227553, 0⟩, ⟨3, 180, 4, 1771121, 2216456, 92879382600, 92622751875, 0⟩, ⟨4, 139, 1, 2216457, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_42, tailRank_84_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_84_42, tailRank_84_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_84_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434515, 68803139, 23692613, 12960977827)
  | 1 => (260559, 34571693, 11967388, 5454401771)
  | 2 => (260559, 34571693, 11967388, 5454401771)
  | 3 => (260559, 34571693, 11967388, 5454401771)
  | 4 => (260559, 34571693, 11967388, 5454401771)
  | _ => (434515, 68803139, 23692613, 12960977827)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_276_84_42.symm
  | 1, _ => groupStats_231_71_33.symm
  | 2, _ => groupStats_231_71_33.symm
  | 3, _ => groupStats_231_71_33.symm
  | 4, _ => groupStats_231_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 2257⟩
  | 3 => ⟨239, 75, 34, 3200000, 345263⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨300, 93, 43, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 277, 8, 1177605, 1350655, 91007989998, 89722328127, 0⟩, ⟨1, 209, 6, 1350656, 1518345, 24405279864, 23957557953, 0⟩, ⟨2, 208, 5, 1518346, 1744263, 83733455535, 83348114631, 0⟩, ⟨3, 178, 4, 1744264, 2124558, 88079394360, 87828027855, 0⟩, ⟨4, 185, 2, 2124559, 3548755, 294268432500, 294086027277, 0⟩, ⟨4, 236, 3, 3548756, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_42, tailRank_89_42)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_89_42, tailRank_89_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_89_42.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510840, 85336424, 29468158, 16951290752)
  | 1 => (259233, 34265387, 11904981, 5383645085)
  | 2 => (259233, 34265387, 11904981, 5383645085)
  | 3 => (259233, 34265387, 11904981, 5383645085)
  | 4 => (259233, 34265387, 11904981, 5383645085)
  | _ => (510840, 85336424, 29468158, 16951290752)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_291_89_42.symm
  | 1, _ => groupStats_230_71_33.symm
  | 2, _ => groupStats_230_71_33.symm
  | 3, _ => groupStats_230_71_33.symm
  | 4, _ => groupStats_230_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 344705⟩
  | 3 => ⟨239, 75, 34, 3200000, 345243⟩
  | 4 => ⟨239, 75, 34, 3200000, 345381⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 310, 9, 1308676, 1496437, 53712788535, 51638759300, 0⟩, ⟨1, 220, 6, 1496438, 1647085, 2290035864, 1827589620, 0⟩, ⟨2, 204, 5, 1647086, 1892847, 40789521675, 40435766091, 0⟩, ⟨3, 182, 4, 1892848, 2338352, 66863394360, 66614659965, 0⟩, ⟨4, 135, 0, 2338353, 4434613, 367036800000, 366991264497, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (748413, 136090008, 50899239, 29188978002)
  | 1 => (257907, 33960407, 11842574, 5313499685)
  | 2 => (257907, 33960407, 11842574, 5313499685)
  | 3 => (257907, 33960407, 11842574, 5313499685)
  | 4 => (257907, 33960407, 11842574, 5313499685)
  | _ => (748413, 136090008, 50899239, 29188978002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_313_105_53.symm
  | 1, _ => groupStats_229_71_33.symm
  | 2, _ => groupStats_229_71_33.symm
  | 3, _ => groupStats_229_71_33.symm
  | 4, _ => groupStats_229_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨305, 100, 47, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 102293⟩
  | 3 => ⟨239, 75, 34, 3200000, 344700⟩
  | 4 => ⟨239, 75, 34, 3200000, 345213⟩
  | 5 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 9, 1439747, 1455206, 0, 0, 0⟩, ⟨1, 291, 8, 1455207, 1609198, 17058805710, 15629755776, 0⟩, ⟨2, 219, 6, 1609199, 1748728, 690044646, 231283356, 0⟩, ⟨3, 207, 5, 1748729, 1981449, 46607099625, 46243868445, 0⟩, ⟨4, 185, 4, 1981450, 2439389, 43247400240, 43003930065, 0⟩, ⟨5, 189, 2, 2439390, 3930425, 268809232500, 268629985809, 0⟩, ⟨5, 239, 3, 3930426, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_100_47, tailRank_100_47)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_100_47.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_305_100_47.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_96_46, tailRank_96_46)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_96_46.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (745551, 135194202, 50699376, 28908590724)
  | 1 => (592059, 100761890, 36803679, 20276806270)
  | 2 => (256581, 33656753, 11780167, 5243962919)
  | 3 => (256581, 33656753, 11780167, 5243962919)
  | 4 => (256581, 33656753, 11780167, 5243962919)
  | 5 => (256581, 33656753, 11780167, 5243962919)
  | _ => (745551, 135194202, 50699376, 28908590724)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_312_105_53.symm
  | 1, _ => groupStats_294_96_46.symm
  | 2, _ => groupStats_228_71_33.symm
  | 3, _ => groupStats_228_71_33.symm
  | 4, _ => groupStats_228_71_33.symm
  | 5, _ => groupStats_228_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 1715⟩
  | 2 => ⟨239, 75, 34, 3200000, 229905⟩
  | 3 => ⟨239, 75, 34, 3200000, 345221⟩
  | 4 => ⟨239, 75, 34, 3200000, 2306⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 307, 8, 1570818, 1700777, 163018450021, 161196698803, 0⟩, ⟨1, 294, 7, 1700778, 1821147, 253134460705, 251626033003, 0⟩, ⟨2, 209, 5, 1821148, 2083369, 15330321675, 14979724623, 0⟩, ⟨3, 187, 4, 2083370, 2560739, 48047388480, 47798654085, 0⟩, ⟨4, 189, 2, 2560740, 3898272, 249436438380, 249261929487, 0⟩, ⟨4, 241, 3, 3898273, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_105_53, tailRank_105_53)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_105_53.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (742689, 134301258, 50499513, 28629992196)
  | 1 => (742689, 134301258, 50499513, 28629992196)
  | 2 => (255255, 33354425, 11717760, 5175032135)
  | 3 => (255255, 33354425, 11717760, 5175032135)
  | 4 => (255255, 33354425, 11717760, 5175032135)
  | _ => (742689, 134301258, 50499513, 28629992196)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_311_105_53.symm
  | 1, _ => groupStats_311_105_53.symm
  | 2, _ => groupStats_227_71_33.symm
  | 3, _ => groupStats_227_71_33.symm
  | 4, _ => groupStats_227_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 68066⟩
  | 2 => ⟨239, 75, 34, 3200000, 344650⟩
  | 3 => ⟨239, 75, 34, 3200000, 2297⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 8, 1701889, 1811265, 46061097555, 44269272594, 0⟩, ⟨1, 295, 7, 1811266, 1973955, 122842189015, 121397016117, 0⟩, ⟨2, 215, 5, 1973956, 2316943, 0, 0, 0⟩, ⟨3, 212, 4, 2316944, 2867650, 0, 0, 0⟩, ⟨3, 167, 1, 2867651, 4434613, 306249433155, 306145201599, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_105_53, tailRank_105_53)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_105_53.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (739827, 133411176, 50299650, 28353176694)
  | 2 => (253929, 33053423, 11655353, 5106704681)
  | 3 => (253929, 33053423, 11655353, 5106704681)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_310_105_53.symm
  | 1, _ => groupStats_310_105_53.symm
  | 2, _ => groupStats_226_71_33.symm
  | 3, _ => groupStats_226_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344772⟩
  | 3 => ⟨239, 75, 34, 3200000, 344397⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 325, 8, 1832960, 2054025, 0, 0, 0⟩, ⟨1, 230, 5, 2054026, 2268171, 21106204361, 20708317066, 0⟩, ⟨1, 235, 5, 2268172, 2518667, 0, 0, 0⟩, ⟨2, 212, 4, 2518668, 2847758, 15599312040, 15324256545, 0⟩, ⟨3, 248, 5, 2847759, 3274268, 0, 0, 0⟩, ⟨1, 202, 2, 3274269, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (736965, 132523956, 50099787, 28078138494)
  | 1 => (252603, 32753747, 11592946, 5038977905)
  | 2 => (252603, 32753747, 11592946, 5038977905)
  | 3 => (252603, 32753747, 11592946, 5038977905)
  | _ => (736965, 132523956, 50099787, 28078138494)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_309_105_53.symm
  | 1, _ => groupStats_225_71_33.symm
  | 2, _ => groupStats_225_71_33.symm
  | 3, _ => groupStats_225_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45498⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345449⟩
  | 3 => ⟨239, 75, 34, 3200000, 344777⟩
  | 4 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨323, 109, 54, 4200000, 45498⟩
private def bonds : List AQInterval := [⟨0, 307, 7, 1964031, 2238250, 186190533655, 184637994886, 0⟩, ⟨1, 234, 5, 2238251, 2453234, 0, 0, 0⟩, ⟨1, 243, 5, 2453235, 2762876, 0, 0, 0⟩, ⟨2, 179, 3, 2762877, 3130424, 44073178845, 43900512429, 0⟩, ⟨3, 208, 3, 3130425, 3712694, 75925877415, 75708991551, 0⟩, ⟨4, 197, 2, 3712695, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734103, 131639598, 49899924, 27804871872)
  | 1 => (251277, 32455397, 11530539, 4971849155)
  | 2 => (251277, 32455397, 11530539, 4971849155)
  | 3 => (251277, 32455397, 11530539, 4971849155)
  | 4 => (251277, 32455397, 11530539, 4971849155)
  | _ => (734103, 131639598, 49899924, 27804871872)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_308_105_53.symm
  | 1, _ => groupStats_224_71_33.symm
  | 2, _ => groupStats_224_71_33.symm
  | 3, _ => groupStats_224_71_33.symm
  | 4, _ => groupStats_224_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152547⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 229684⟩
  | 3 => ⟨239, 75, 34, 3200000, 153247⟩
  | 4 => ⟨239, 75, 34, 3200000, 344761⟩
  | 5 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨323, 109, 54, 4200000, 152547⟩
private def bonds : List AQInterval := [⟨0, 311, 7, 2095102, 2292357, 74352996991, 72836173930, 0⟩, ⟨1, 236, 5, 2292358, 2527491, 0, 0, 0⟩, ⟨2, 240, 5, 2527492, 2834176, 0, 0, 0⟩, ⟨3, 247, 5, 2834177, 3216290, 0, 0, 0⟩, ⟨4, 210, 3, 3216291, 3798955, 81647468595, 81426371355, 0⟩, ⟨5, 199, 2, 3798956, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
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
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (731241, 130758102, 49700061, 27533371104)
  | 1 => (249951, 32158373, 11468132, 4905315779)
  | 2 => (249951, 32158373, 11468132, 4905315779)
  | 3 => (249951, 32158373, 11468132, 4905315779)
  | 4 => (249951, 32158373, 11468132, 4905315779)
  | 5 => (249951, 32158373, 11468132, 4905315779)
  | _ => (731241, 130758102, 49700061, 27533371104)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_307_105_53.symm
  | 1, _ => groupStats_223_71_33.symm
  | 2, _ => groupStats_223_71_33.symm
  | 3, _ => groupStats_223_71_33.symm
  | 4, _ => groupStats_223_71_33.symm
  | 5, _ => groupStats_223_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 45625⟩
  | 2 => ⟨239, 75, 34, 3200000, 45627⟩
  | 3 => ⟨239, 75, 34, 3200000, 102332⟩
  | 4 => ⟨239, 75, 34, 3200000, 344746⟩
  | 5 => ⟨239, 75, 34, 3200000, 344779⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 5, 2226173, 2387608, 0, 0, 0⟩, ⟨1, 235, 5, 2387609, 2662062, 0, 0, 0⟩, ⟨2, 242, 5, 2662063, 2949763, 0, 0, 0⟩, ⟨3, 243, 5, 2949764, 3364981, 0, 0, 0⟩, ⟨4, 213, 3, 3364982, 3985621, 64674668595, 64455677043, 0⟩, ⟨5, 200, 2, 3985622, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | 5 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | 5, _ => rank_eq_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248625, 31862675, 11405725, 4839375125)
  | 1 => (248625, 31862675, 11405725, 4839375125)
  | 2 => (248625, 31862675, 11405725, 4839375125)
  | 3 => (248625, 31862675, 11405725, 4839375125)
  | 4 => (248625, 31862675, 11405725, 4839375125)
  | 5 => (248625, 31862675, 11405725, 4839375125)
  | _ => (248625, 31862675, 11405725, 4839375125)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_222_71_33.symm
  | 1, _ => groupStats_222_71_33.symm
  | 2, _ => groupStats_222_71_33.symm
  | 3, _ => groupStats_222_71_33.symm
  | 4, _ => groupStats_222_71_33.symm
  | 5, _ => groupStats_222_71_33.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 1 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68044⟩
  | 1 => ⟨239, 75, 34, 3200000, 344753⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344769⟩
  | 4 => ⟨239, 75, 34, 3200000, 344739⟩
  | _ => ⟨323, 109, 54, 4200000, 68044⟩
private def bonds : List AQInterval := [⟨0, 307, 6, 2357244, 2668518, 153830222286, 152554128909, 0⟩, ⟨1, 216, 4, 2668519, 2954837, 25199288520, 24913704585, 0⟩, ⟨2, 243, 4, 2954838, 3351766, 28975177480, 28645042205, 0⟩, ⟨3, 212, 3, 3351767, 3951869, 61813873005, 61596987141, 0⟩, ⟨4, 201, 2, 3951870, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (247299, 31568303, 11343318, 4774024541)
  | 2 => (247299, 31568303, 11343318, 4774024541)
  | 3 => (247299, 31568303, 11343318, 4774024541)
  | 4 => (247299, 31568303, 11343318, 4774024541)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_305_105_53.symm
  | 1, _ => groupStats_221_71_33.symm
  | 2, _ => groupStats_221_71_33.symm
  | 3, _ => groupStats_221_71_33.symm
  | 4, _ => groupStats_221_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152540⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344789⟩
  | 3 => ⟨239, 75, 34, 3200000, 344706⟩
  | 4 => ⟨239, 75, 34, 3200000, 344797⟩
  | _ => ⟨323, 109, 54, 4200000, 152540⟩
private def bonds : List AQInterval := [⟨0, 313, 6, 2488315, 2847266, 189227713069, 187904914627, 0⟩, ⟨1, 238, 4, 2847267, 3155008, 46952783229, 46622699961, 0⟩, ⟨2, 208, 3, 3155009, 3643333, 75925877415, 75708991551, 0⟩, ⟨3, 219, 3, 3643334, 4308589, 30729068595, 30514288419, 0⟩, ⟨4, 203, 2, 4308590, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | 4 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | 4, _ => rank_eq_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (245973, 31275257, 11280911, 4709261375)
  | 2 => (245973, 31275257, 11280911, 4709261375)
  | 3 => (245973, 31275257, 11280911, 4709261375)
  | 4 => (245973, 31275257, 11280911, 4709261375)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_304_105_53.symm
  | 1, _ => groupStats_220_71_33.symm
  | 2, _ => groupStats_220_71_33.symm
  | 3, _ => groupStats_220_71_33.symm
  | 4, _ => groupStats_220_71_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228564⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344766⟩
  | 3 => ⟨239, 75, 34, 3200000, 344812⟩
  | _ => ⟨323, 109, 54, 4200000, 228564⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2619386, 2975275, 105084913069, 103770068125, 0⟩, ⟨1, 243, 4, 2975276, 3346911, 28066377480, 27736354953, 0⟩, ⟨2, 212, 3, 3346912, 3906722, 61813873005, 61596987141, 0⟩, ⟨3, 198, 2, 3906723, 4434613, 143721253080, 143565695379, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (244647, 30983537, 11218504, 4645082975)
  | 2 => (244647, 30983537, 11218504, 4645082975)
  | 3 => (244647, 30983537, 11218504, 4645082975)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_303_105_53.symm
  | 1, _ => groupStats_219_71_33.symm
  | 2, _ => groupStats_219_71_33.symm
  | 3, _ => groupStats_219_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2080⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344765⟩
  | 3 => ⟨239, 75, 34, 3200000, 344835⟩
  | _ => ⟨239, 75, 34, 3200000, 2080⟩
private def bonds : List AQInterval := [⟨0, 233, 4, 2750457, 3021680, 34709612218, 34392556505, 0⟩, ⟨1, 239, 4, 3021681, 3404063, 18383200579, 18063549677, 0⟩, ⟨2, 213, 3, 3404064, 3976360, 39119481825, 38908913025, 0⟩, ⟨3, 198, 2, 3976361, 4434613, 124348458960, 124197639057, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | 3 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | 3, _ => rank_eq_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (243321, 30693143, 11156097, 4581486689)
  | 1 => (243321, 30693143, 11156097, 4581486689)
  | 2 => (243321, 30693143, 11156097, 4581486689)
  | 3 => (243321, 30693143, 11156097, 4581486689)
  | _ => (243321, 30693143, 11156097, 4581486689)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_218_71_33.symm
  | 1, _ => groupStats_218_71_33.symm
  | 2, _ => groupStats_218_71_33.symm
  | 3, _ => groupStats_218_71_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344721⟩
  | 2 => ⟨239, 75, 34, 3200000, 344795⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 2881528, 3183102, 6565629758, 6259029040, 0⟩, ⟨0, 245, 4, 3183103, 3612427, 1759188996, 1437002058, 0⟩, ⟨1, 218, 3, 3612428, 4213094, 27868273005, 27655598517, 0⟩, ⟨2, 202, 2, 4213095, 4434613, 118262053080, 118109653911, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241995, 30404075, 11093690, 4518469865)
  | 1 => (241995, 30404075, 11093690, 4518469865)
  | 2 => (241995, 30404075, 11093690, 4518469865)
  | _ => (241995, 30404075, 11093690, 4518469865)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_217_71_33.symm
  | 1, _ => groupStats_217_71_33.symm
  | 2, _ => groupStats_217_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344773⟩
  | 2 => ⟨239, 75, 34, 3200000, 345448⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3012599, 3419698, 21922388996, 21597700561, 0⟩, ⟨1, 213, 3, 3419699, 3963216, 39119481825, 38908913025, 0⟩, ⟨2, 177, 2, 3963217, 4434613, 54594920700, 54477265383, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240669, 30116333, 11031283, 4456029851)
  | 1 => (240669, 30116333, 11031283, 4456029851)
  | 2 => (240669, 30116333, 11031283, 4456029851)
  | _ => (240669, 30116333, 11031283, 4456029851)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_216_71_33.symm
  | 1, _ => groupStats_216_71_33.symm
  | 2, _ => groupStats_216_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229744⟩
  | 2 => ⟨239, 75, 34, 3200000, 229842⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 4, 3143670, 3611083, 2824783229, 2500174591, 0⟩, ⟨1, 247, 4, 3611084, 4057732, 0, 0, 0⟩, ⟨2, 252, 4, 4057733, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239343, 29829917, 10968876, 4394163995)
  | 1 => (239343, 29829917, 10968876, 4394163995)
  | 2 => (239343, 29829917, 10968876, 4394163995)
  | _ => (239343, 29829917, 10968876, 4394163995)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_215_71_33.symm
  | 1, _ => groupStats_215_71_33.symm
  | 2, _ => groupStats_215_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 13735⟩
  | 1 => ⟨239, 75, 34, 3200000, 344719⟩
  | 2 => ⟨239, 75, 34, 3200000, 344829⟩
  | _ => ⟨239, 75, 34, 3200000, 13735⟩
private def bonds : List AQInterval := [⟨0, 244, 4, 3274741, 3728905, 0, 0, 0⟩, ⟨1, 220, 3, 3728906, 4317706, 33589864185, 33372978321, 0⟩, ⟨2, 202, 2, 4317707, 4434613, 98889258960, 98741597589, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | 2 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | 2, _ => rank_eq_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238017, 29544827, 10906469, 4332869645)
  | 1 => (238017, 29544827, 10906469, 4332869645)
  | 2 => (238017, 29544827, 10906469, 4332869645)
  | _ => (238017, 29544827, 10906469, 4332869645)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_214_71_33.symm
  | 1, _ => groupStats_214_71_33.symm
  | 2, _ => groupStats_214_71_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 344686⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 215, 3, 3405812, 3959218, 34405922916, 34212252024, 0⟩, ⟨1, 225, 3, 3959219, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_30, tailRank_67_30)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_67_30, tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_67_30.symm
  | 1, _ => rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178467, 19290339, 7668315, 2444203339)
  | 1 => (236691, 29261063, 10844062, 4272144149)
  | _ => (178467, 19290339, 7668315, 2444203339)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_184_67_30.symm
  | 1, _ => groupStats_213_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45568⟩
  | 1 => ⟨239, 75, 34, 3200000, 344695⟩
  | _ => ⟨323, 109, 54, 4200000, 45568⟩
private def bonds : List AQInterval := [⟨0, 291, 4, 3536883, 4157041, 277046841120, 276242978052, 0⟩, ⟨1, 228, 3, 4157042, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_53, tailRank_105_53)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_105_53, tailRank_105_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_105_53.symm
  | 1, _ => rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699759, 121250538, 47501568, 24661771956)
  | 1 => (235365, 28978625, 10781655, 4211984855)
  | _ => (699759, 121250538, 47501568, 24661771956)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_296_105_53.symm
  | 1, _ => groupStats_212_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2966⟩
  | 1 => ⟨239, 75, 34, 3200000, 344862⟩
  | _ => ⟨239, 75, 34, 3200000, 2966⟩
private def bonds : List AQInterval := [⟨0, 221, 3, 3667954, 4327951, 36450659775, 36231668223, 0⟩, ⟨1, 201, 2, 4327952, 4434613, 95567661900, 95421579795, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | 1 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | 1, _ => rank_eq_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (234039, 28697513, 10719248, 4152389111)
  | 1 => (234039, 28697513, 10719248, 4152389111)
  | _ => (234039, 28697513, 10719248, 4152389111)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_211_71_33.symm
  | 1, _ => groupStats_211_71_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68321⟩
  | _ => ⟨239, 75, 34, 3200000, 68321⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3799025, 4434613, 22335455365, 22116464210, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232713, 28417727, 10656841, 4093354265)
  | _ => (232713, 28417727, 10656841, 4093354265)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_210_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 102327⟩
  | _ => ⟨239, 75, 34, 3200000, 102327⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3930096, 4434613, 27993046545, 27769851954, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231387, 28139267, 10594434, 4034877665)
  | _ => (231387, 28139267, 10594434, 4034877665)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_209_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4061167, 4434613, 40604198255, 40360267957, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230061, 27862133, 10532027, 3976956659)
  | _ => (230061, 27862133, 10532027, 3976956659)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_208_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4192238, 4434613, 26156193911, 25912331500, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228735, 27586325, 10469620, 3919588595)
  | _ => (228735, 27586325, 10469620, 3919588595)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_207_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4323309, 4434613, 11676189579, 11432403789, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_33, tailRank_71_33)
  | _ => (baseRank_71_33, tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 1)
  | 0, _ => rank_eq_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227409, 27311843, 10407213, 3862770821)
  | _ => (227409, 27311843, 10407213, 3862770821)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 1)
  | 0, _ => groupStats_206_71_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 4 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 4 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 4 1481 2030 ≤ 4434613) : HasBook d 4 1 := by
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
  | _ + 34 => omega

end R4H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece6
