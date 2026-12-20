import ProximityPrize.SubmissionLower.FirstRated7040W11RegularBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularHighCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040TailLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040HighRouteCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle003

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H4

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31883⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31883⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 1022456, 3015053, 265019392000, 263164353920, 0⟩, ⟨1, 187, 1, 3015054, 5601749, 201811003782, 201708068034, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (934528, 189357168, 66740520, 45527346480)
  | 1 => (211327, 27643785, 8646458, 4342611223)
  | _ => (934528, 189357168, 66740520, 45527346480)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_352_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71142⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71142⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 1153527, 3139676, 200731392000, 198882578880, 0⟩, ⟨1, 188, 1, 3139677, 5601749, 195065403782, 194963304910, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (931392, 188253296, 66511060, 45138783536)
  | 1 => (210273, 27400311, 8602407, 4286368729)
  | _ => (931392, 188253296, 66511060, 45138783536)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_351_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9805⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9805⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 1284598, 3232211, 387421082788, 385908728756, 0⟩, ⟨1, 190, 1, 3232212, 5601749, 190399802324, 190297703452, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103477, 237341542, 83135779, 60608247960)
  | 1 => (209219, 27157891, 8558356, 4230612129)
  | _ => (1103477, 237341542, 83135779, 60608247960)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_374_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47567⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1415669, 3227631, 336901780236, 334718288176, 0⟩, ⟨1, 177, 1, 3227632, 5601749, 163734221395, 163643001911, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099996, 236039648, 82867152, 60121339604)
  | 1 => (208165, 26916525, 8514305, 4175339315)
  | _ => (1099996, 236039648, 82867152, 60121339604)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_373_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47583⟩
  | 1 => ⟨239, 75, 34, 3200000, 240902⟩
  | _ => ⟨384, 128, 62, 4200000, 47583⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 1546740, 3083720, 263800780236, 261624197961, 0⟩, ⟨1, 208, 2, 3083721, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1096515, 234741235, 82598525, 59637031555)
  | 1 => (207111, 26676213, 8470254, 4120548179)
  | _ => (1096515, 234741235, 82598525, 59637031555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_372_116_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240977⟩
  | 2 => ⟨239, 75, 34, 3200000, 241209⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 199, 2, 1677811, 2871179, 67679580171, 67504511508, 0⟩, ⟨1, 202, 2, 2871180, 5044547, 0, 0, 0⟩, ⟨2, 215, 2, 5044548, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206057, 26436955, 8426203, 4066236613)
  | 1 => (206057, 26436955, 8426203, 4066236613)
  | 2 => (206057, 26436955, 8426203, 4066236613)
  | _ => (206057, 26436955, 8426203, 4066236613)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240839⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 1808882, 3526870, 56959450903, 56716030347, 0⟩, ⟨1, 216, 2, 3526871, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205003, 26198751, 8382152, 4012402509)
  | 1 => (205003, 26198751, 8382152, 4012402509)
  | _ => (205003, 26198751, 8382152, 4012402509)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71576⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1939953, 3646683, 50223968486, 49981383551, 0⟩, ⟨1, 218, 2, 3646684, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203949, 25961601, 8338101, 3959043759)
  | 1 => (203949, 25961601, 8338101, 3959043759)
  | _ => (203949, 25961601, 8338101, 3959043759)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107215⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2071024, 3638602, 42671404650, 42429756705, 0⟩, ⟨1, 217, 2, 3638603, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202895, 25725505, 8294050, 3906158255)
  | 1 => (202895, 25725505, 8294050, 3906158255)
  | _ => (202895, 25725505, 8294050, 3906158255)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240940⟩
  | 2 => ⟨239, 75, 34, 3200000, 241213⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 2202095, 3337466, 32553004650, 32312612019, 0⟩, ⟨1, 209, 2, 3337467, 5330118, 0, 0, 0⟩, ⟨2, 218, 2, 5330119, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201841, 25490463, 8249999, 3853743889)
  | 1 => (201841, 25490463, 8249999, 3853743889)
  | 2 => (201841, 25490463, 8249999, 3853743889)
  | _ => (201841, 25490463, 8249999, 3853743889)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71569⟩
  | 2 => ⟨239, 75, 34, 3200000, 241292⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2333166, 2932570, 22434604650, 22195467333, 0⟩, ⟨1, 211, 2, 2932571, 4957800, 0, 0, 0⟩, ⟨2, 210, 2, 4957801, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200787, 25256475, 8205948, 3801798553)
  | 1 => (200787, 25256475, 8205948, 3801798553)
  | 2 => (200787, 25256475, 8205948, 3801798553)
  | _ => (200787, 25256475, 8205948, 3801798553)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107196⟩
  | 1 => ⟨239, 75, 34, 3200000, 241297⟩
  | _ => ⟨239, 75, 34, 3200000, 107196⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2464237, 5517840, 12316204650, 12078322647, 0⟩, ⟨1, 216, 2, 5517841, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199733, 25023541, 8161897, 3750320139)
  | 1 => (199733, 25023541, 8161897, 3750320139)
  | _ => (199733, 25023541, 8161897, 3750320139)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107191⟩
  | _ => ⟨239, 75, 34, 3200000, 107191⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2595308, 5601749, 2197804650, 1961177961, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198679, 24791661, 8117846, 3699306539)
  | _ => (198679, 24791661, 8117846, 3699306539)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_63_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2726379, 5601749, 36633312970, 36324353218, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261954, 37406952, 11411334, 6428992086)
  | _ => (261954, 37406952, 11411334, 6428992086)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_253_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 2857450, 5601749, 34073841356, 33765199139, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260766, 37106388, 11358512, 6352949394)
  | _ => (260766, 37106388, 11358512, 6352949394)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_252_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2988521, 5601749, 27225811467, 26918018833, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259578, 36807012, 11305690, 6277506642)
  | _ => (259578, 36807012, 11305690, 6277506642)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4056⟩
  | _ => ⟨360, 122, 59, 4100000, 4056⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3119592, 5601749, 278432731375, 277465426583, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884352, 172071536, 63069160, 39571380016)
  | _ => (884352, 172071536, 63069160, 39571380016)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_336_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31909⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31909⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3250663, 5013672, 213755264716, 212807458976, 0⟩, ⟨1, 195, 1, 5013673, 5601749, 112620609638, 112531063906, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881216, 171017840, 62839700, 39217338160)
  | 1 => (193409, 23648071, 7897591, 3451136969)
  | _ => (881216, 171017840, 62839700, 39217338160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_335_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31915⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31915⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5358398, 212430964716, 211483287207, 0⟩, ⟨1, 204, 1, 5358399, 5601749, 122498997969, 122403594105, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878080, 169967280, 62610240, 38865400560)
  | 1 => (192355, 23422515, 7853540, 3402867985)
  | _ => (878080, 169967280, 62610240, 38865400560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_334_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71209⟩
private def bonds : List AQInterval := [⟨0, 321, 3, 3512805, 5590894, 156687375885, 155749530081, 0⟩, ⟨1, 205, 1, 5590895, 5601749, 106895799417, 106802906181, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_30)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874944, 168919856, 62380780, 38515560944)
  | 1 => (191301, 23198013, 7809489, 3355049059)
  | _ => (874944, 168919856, 62380780, 38515560944)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_333_110_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_63_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4622⟩
  | _ => ⟨360, 122, 59, 4100000, 4622⟩
private def bonds : List AQInterval := [⟨0, 318, 3, 3643876, 5601749, 79193343410, 78289808728, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (871808, 167875568, 62151320, 38167813040)
  | _ => (871808, 167875568, 62151320, 38167813040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_332_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14458⟩
  | _ => ⟨360, 122, 59, 4100000, 14458⟩
private def bonds : List AQInterval := [⟨0, 320, 3, 3774947, 5601749, 23400554740, 22506920444, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (868672, 166834416, 61921860, 37822150576)
  | _ => (868672, 166834416, 61921860, 37822150576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_331_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106579⟩
  | _ => ⟨360, 122, 59, 4100000, 106579⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 3906018, 5601749, 25186944000, 23812472832, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_55, tailRank_110_55)
  | _ => (baseRank_110_55, tailRank_110_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865536, 165796400, 61692400, 37478567280)
  | _ => (865536, 165796400, 61692400, 37478567280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_330_110_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47611⟩
  | _ => ⟨384, 128, 62, 4200000, 47611⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4037089, 5601749, 153944129437, 152869364288, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_353_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47616⟩
  | _ => ⟨384, 128, 62, 4200000, 47616⟩
private def bonds : List AQInterval := [⟨0, 343, 3, 4168160, 5601749, 84702954402, 83644645300, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1026895, 209503985, 77225985, 50486213565)
  | _ => (1026895, 209503985, 77225985, 50486213565)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_352_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47617⟩
  | _ => ⟨384, 128, 62, 4200000, 47617⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4299231, 5601749, 20833566912, 19786261459, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023414, 208278673, 76957358, 50054903741)
  | _ => (1023414, 208278673, 76957358, 50054903741)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_351_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31921⟩
  | _ => ⟨384, 128, 62, 4200000, 31921⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4430302, 5601749, 20283366912, 19236113466, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1019933, 207056842, 76688731, 49626041060)
  | _ => (1019933, 207056842, 76688731, 49626041060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_350_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4647⟩
  | _ => ⟨384, 128, 62, 4200000, 4647⟩
private def bonds : List AQInterval := [⟨0, 346, 3, 4561373, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1016452, 205838492, 76420104, 49199618560)
  | _ => (1016452, 205838492, 76420104, 49199618560)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_349_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 4645⟩
  | _ => ⟨384, 128, 62, 4200000, 4645⟩
private def bonds : List AQInterval := [⟨0, 353, 3, 4692444, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_58, tailRank_116_58)
  | _ => (baseRank_116_58, tailRank_116_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => rank_eq_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1012971, 204623623, 76151477, 48775629279)
  | _ => (1012971, 204623623, 76151477, 48775629279)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_348_116_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4823515, 5601749, 35403657804, 34945813584, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384420, 58088700, 20188620, 10432873280)
  | _ => (384420, 58088700, 20188620, 10432873280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4954586, 5601749, 18891657804, 18435862104, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (382700, 57636340, 20096080, 10313902600)
  | _ => (382700, 57636340, 20096080, 10313902600)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_262_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 5085657, 5601749, 2379657804, 1925910624, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (380980, 57185700, 20003540, 10195834920)
  | _ => (380980, 57185700, 20003540, 10195834920)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_261_81_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 5216728, 5601749, 19301531950, 18954521396, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449328, 69079626, 25597704, 12541209494)
  | _ => (449328, 69079626, 25597704, 12541209494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_265_88_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5347799, 5601749, 21810326831, 21460972786, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447304, 68543266, 25479322, 12399074094)
  | _ => (447304, 68543266, 25479322, 12399074094)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 4)
  | 0, _ => groupStats_264_88_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 4 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 4) : HasBook d 12 4 := by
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

end R12H4

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H5

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 891385, 2899945, 35260009942, 34575457566, 0⟩, ⟨1, 187, 1, 2899946, 5601749, 198662203782, 198559658682, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435006, 72290218, 22884212, 14405326364)
  | 1 => (211575, 27782125, 8640945, 4382624225)
  | _ => (435006, 72290218, 22884212, 14405326364)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_293_81_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31883⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31883⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 1022456, 3024462, 258910392000, 257055945450, 0⟩, ⟨1, 187, 1, 3024463, 5601749, 198662203782, 198559658682, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (934230, 189296525, 66707740, 45512800355)
  | 1 => (210525, 27538525, 8597140, 4326109025)
  | _ => (934230, 189296525, 66707740, 45512800355)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_352_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71142⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71142⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 1153527, 3135031, 194642892000, 192794668425, 0⟩, ⟨1, 189, 1, 3135032, 5601749, 193996602324, 193894057224, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (931095, 188193005, 66478390, 45124361315)
  | 1 => (209475, 27295975, 8553335, 4270079975)
  | _ => (931095, 188193005, 66478390, 45124361315)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_351_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21423⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21423⟩
private def bonds : List AQInterval := [⟨0, 315, 4, 1284598, 3183267, 386035066504, 384516378734, 0⟩, ⟨1, 191, 1, 3183268, 5601749, 198134199417, 198029986917, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103160, 237273070, 83099007, 60590803450)
  | 1 => (208425, 27054475, 8509530, 4214534975)
  | _ => (1103160, 237273070, 83099007, 60590803450)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_374_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47571⟩
  | 1 => ⟨239, 75, 34, 3200000, 240882⟩
  | _ => ⟨384, 128, 62, 4200000, 47571⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 1415669, 3088416, 330265780236, 328082915436, 0⟩, ⟨1, 209, 2, 3088417, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099680, 235971550, 82830496, 60104034970)
  | 1 => (207375, 26814025, 8465725, 4159471925)
  | _ => (1099680, 235971550, 82830496, 60104034970)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_373_116_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240945⟩
  | 2 => ⟨239, 75, 34, 3200000, 241296⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1546740, 2912917, 71538783015, 71364364638, 0⟩, ⟨1, 204, 2, 2912918, 5333184, 0, 0, 0⟩, ⟨2, 214, 2, 5333185, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206325, 26574625, 8421920, 4104888725)
  | 1 => (206325, 26574625, 8421920, 4104888725)
  | 2 => (206325, 26574625, 8421920, 4104888725)
  | _ => (206325, 26574625, 8421920, 4104888725)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241069⟩
  | 2 => ⟨239, 75, 34, 3200000, 241017⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1677811, 2646334, 59759588735, 59588902555, 0⟩, ⟨1, 195, 2, 2646335, 4209518, 1020420744, 869729469, 0⟩, ⟨2, 215, 2, 4209519, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205275, 26336275, 8378115, 4050783275)
  | 1 => (205275, 26336275, 8378115, 4050783275)
  | 2 => (205275, 26336275, 8378115, 4050783275)
  | _ => (205275, 26336275, 8378115, 4050783275)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71574⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1808882, 3533235, 51467259642, 51224520461, 0⟩, ⟨1, 217, 2, 3533236, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204225, 26098975, 8334310, 3997153475)
  | 1 => (204225, 26098975, 8334310, 3997153475)
  | _ => (204225, 26098975, 8334310, 3997153475)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 6569⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 1939953, 3625002, 44478019527, 44236147448, 0⟩, ⟨1, 218, 2, 3625003, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203175, 25862725, 8290505, 3943997225)
  | 1 => (203175, 25862725, 8290505, 3943997225)
  | _ => (203175, 25862725, 8290505, 3943997225)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160687⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2071024, 3501591, 35279404650, 35038673775, 0⟩, ⟨1, 214, 2, 3501592, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202125, 25627525, 8246700, 3891312425)
  | 1 => (202125, 25627525, 8246700, 3891312425)
  | _ => (202125, 25627525, 8246700, 3891312425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241127⟩
  | 2 => ⟨239, 75, 34, 3200000, 241429⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 2, 2202095, 3080183, 25199404650, 24959924325, 0⟩, ⟨1, 197, 2, 3080184, 5464526, 0, 0, 0⟩, ⟨2, 209, 2, 5464527, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201075, 25393375, 8202895, 3839096975)
  | 1 => (201075, 25393375, 8202895, 3839096975)
  | 2 => (201075, 25393375, 8202895, 3839096975)
  | _ => (201075, 25393375, 8202895, 3839096975)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160695⟩
  | 2 => ⟨239, 75, 34, 3200000, 241158⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2333166, 2835787, 15119404650, 14881174875, 0⟩, ⟨1, 206, 2, 2835788, 4376123, 0, 0, 0⟩, ⟨2, 210, 2, 4376124, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200025, 25160275, 8159090, 3787348775)
  | 1 => (200025, 25160275, 8159090, 3787348775)
  | 2 => (200025, 25160275, 8159090, 3787348775)
  | _ => (200025, 25160275, 8159090, 3787348775)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107187⟩
  | 1 => ⟨239, 75, 34, 3200000, 241638⟩
  | _ => ⟨239, 75, 34, 3200000, 107187⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 2464237, 5570780, 5039404650, 4802425425, 0⟩, ⟨1, 200, 2, 5570781, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198975, 24928225, 8115285, 3736065725)
  | 1 => (198975, 24928225, 8115285, 3736065725)
  | _ => (198975, 24928225, 8115285, 3736065725)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 2595308, 5601749, 29294600357, 28986551065, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262256, 37581344, 11406128, 6483706544)
  | _ => (262256, 37581344, 11406128, 6483706544)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_254_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2726379, 5601749, 28248277011, 27940357528, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261072, 37280608, 11353568, 6407319600)
  | _ => (261072, 37280608, 11353568, 6407319600)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_253_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 2857450, 5601749, 25697423147, 25389820129, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259888, 36981056, 11301008, 6331532944)
  | _ => (259888, 36981056, 11301008, 6331532944)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_252_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 2988521, 5601749, 21457952673, 21150875615, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258704, 36682688, 11248448, 6256344208)
  | _ => (258704, 36682688, 11248448, 6256344208)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6687⟩
  | _ => ⟨360, 122, 59, 4100000, 6687⟩
private def bonds : List AQInterval := [⟨0, 320, 3, 3119592, 5601749, 279621720320, 278649911563, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884070, 172016405, 63038140, 39558733115)
  | _ => (884070, 172016405, 63038140, 39558733115)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_336_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2864⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 2864⟩
private def bonds : List AQInterval := [⟨0, 316, 3, 3250663, 5013672, 197371698300, 196438811820, 0⟩, ⟨1, 195, 1, 5013673, 5601749, 109881409638, 109792203738, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (880935, 170963045, 62808790, 39204804155)
  | 1 => (192675, 23557975, 7852455, 3438017975)
  | _ => (880935, 170963045, 62808790, 39204804155)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_335_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31915⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31915⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5358398, 209306764716, 208359389721, 0⟩, ⟨1, 204, 1, 5358399, 5601749, 119580597969, 119485556169, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (877800, 169912820, 62579440, 38852978780)
  | 1 => (191625, 23333275, 7808650, 3389932175)
  | _ => (877800, 169912820, 62579440, 38852978780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_334_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71209⟩
private def bonds : List AQInterval := [⟨0, 321, 3, 3512805, 5590894, 153595975885, 152658429419, 0⟩, ⟨1, 205, 1, 5590895, 5601749, 104054199417, 103961658717, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_29, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_29)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874665, 168865730, 62350090, 38503250720)
  | 1 => (190575, 23109625, 7764845, 3342294725)
  | _ => (874665, 168865730, 62350090, 38503250720)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_333_110_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_63_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4622⟩
  | _ => ⟨360, 122, 59, 4100000, 4622⟩
private def bonds : List AQInterval := [⟨0, 318, 3, 3643876, 5601749, 76216743410, 75313496950, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (871530, 167821775, 62120740, 38155613705)
  | _ => (871530, 167821775, 62120740, 38155613705)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_332_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14458⟩
  | _ => ⟨360, 122, 59, 4100000, 14458⟩
private def bonds : List AQInterval := [⟨0, 320, 3, 3774947, 5601749, 20456754740, 19563405490, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (868395, 166780955, 61891390, 37810061465)
  | _ => (868395, 166780955, 61891390, 37810061465)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_331_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106579⟩
  | _ => ⟨360, 122, 59, 4100000, 106579⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 3906018, 5601749, 20660544000, 19286511120, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_54, tailRank_110_54)
  | _ => (baseRank_110_54, tailRank_110_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865260, 165743270, 61662040, 37466587730)
  | _ => (865260, 165743270, 61662040, 37466587730)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_330_110_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31914⟩
  | _ => ⟨384, 128, 62, 4200000, 31914⟩
private def bonds : List AQInterval := [⟨0, 341, 3, 4037089, 5601749, 145317341910, 144248343980, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030080, 210671950, 77460276, 50905316170)
  | _ => (1030080, 210671950, 77460276, 50905316170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_353_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47616⟩
  | _ => ⟨384, 128, 62, 4200000, 47616⟩
private def bonds : List AQInterval := [⟨0, 343, 3, 4168160, 5601749, 81485754402, 80427749402, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1026600, 209443510, 77191765, 50471676850)
  | _ => (1026600, 209443510, 77191765, 50471676850)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_352_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21450⟩
  | _ => ⟨384, 128, 62, 4200000, 21450⟩
private def bonds : List AQInterval := [⟨0, 343, 3, 4299231, 5601749, 6893791982, 5857756962, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023120, 208218550, 76923254, 50040490930)
  | _ => (1023120, 208218550, 76923254, 50040490930)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_351_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31921⟩
  | _ => ⟨384, 128, 62, 4200000, 31921⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4430302, 5601749, 17099766912, 16052814392, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1019640, 206997070, 76654743, 49611751450)
  | _ => (1019640, 206997070, 76654743, 49611751450)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_350_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21451⟩
  | _ => ⟨384, 128, 62, 4200000, 21451⟩
private def bonds : List AQInterval := [⟨0, 347, 3, 4561373, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1016160, 205779070, 76386232, 49185451450)
  | _ => (1016160, 205779070, 76386232, 49185451450)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_349_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9813⟩
  | _ => ⟨384, 128, 62, 4200000, 9813⟩
private def bonds : List AQInterval := [⟨0, 354, 3, 4692444, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_57, tailRank_116_57)
  | _ => (baseRank_116_57, tailRank_116_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => rank_eq_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1012680, 204564550, 76117721, 48761583970)
  | _ => (1012680, 204564550, 76117721, 48761583970)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_348_116_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 4823515, 5601749, 26821257804, 26364478338, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383526, 57953038, 20117552, 10408565024)
  | _ => (383526, 57953038, 20117552, 10408565024)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_263_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4954586, 5601749, 10347657804, 9892922094, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381810, 57501730, 20025330, 10289871020)
  | _ => (381810, 57501730, 20025330, 10289871020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_262_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 5085657, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_81_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_81_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (380094, 57052138, 19933108, 10172077916)
  | _ => (380094, 57052138, 19933108, 10172077916)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_261_81_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5216728, 5601749, 17925526831, 17576654744, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448662, 68976730, 25539764, 12522576788)
  | _ => (448662, 68976730, 25539764, 12522576788)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_265_88_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5347799, 5601749, 20351121722, 19999920436, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446641, 68441165, 25421643, 12380652063)
  | _ => (446641, 68441165, 25421643, 12380652063)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 5)
  | 0, _ => groupStats_264_88_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 5 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 5) : HasBook d 12 5 := by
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

end R12H5

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H6

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 760314, 2792133, 35776566710, 35091950250, 0⟩, ⟨1, 185, 1, 2792134, 5601749, 198614205243, 198512246115, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_81_37.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435195, 72539340, 22856582, 14502695250)
  | 1 => (211410, 27866100, 8611260, 4414226010)
  | _ => (435195, 72539340, 22856582, 14502695250)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_294_81_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 891385, 2915905, 13428575035, 12746731122, 0⟩, ⟨1, 186, 1, 2915906, 5601749, 191932605243, 191831475051, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_93_43, Koala7000.Anchor25QCert.UpperLow7040.tailRank_93_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_300_93_43.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_81_37.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433485, 72036600, 22764831, 14354889690)
  | 1 => (210366, 27622848, 8567818, 4357548294)
  | _ => (433485, 72036600, 22764831, 14354889690)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_293_81_37.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47584⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 47584⟩
private def bonds : List AQInterval := [⟨0, 297, 4, 1022456, 3029630, 240583392000, 238730720040, 0⟩, ⟨1, 187, 1, 3029631, 5601749, 193939003782, 193837044654, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933336, 189114597, 66610296, 45469162089)
  | 1 => (209322, 27380640, 8524376, 4301356038)
  | _ => (933336, 189114597, 66610296, 45469162089)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_352_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71129⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71129⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 1153527, 3085897, 176377392000, 174530937060, 0⟩, ⟨1, 189, 1, 3085898, 5601749, 189273402324, 189171443196, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930204, 188012133, 66381273, 45081094761)
  | 1 => (208278, 27139476, 8480934, 4245647154)
  | _ => (930204, 188012133, 66381273, 45081094761)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_351_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31879⟩
  | 1 => ⟨239, 75, 34, 3200000, 240885⟩
  | _ => ⟨384, 128, 62, 4200000, 31879⟩
private def bonds : List AQInterval := [⟨0, 315, 4, 1284598, 3009954, 372175066504, 370657688834, 0⟩, ⟨1, 208, 2, 3009955, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102209, 237067655, 82989644, 60538470035)
  | 1 => (207234, 26899356, 8437492, 4190419554)
  | _ => (1102209, 237067655, 82989644, 60538470035)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_374_116_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240929⟩
  | 2 => ⟨239, 75, 34, 3200000, 241298⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 191, 2, 1415669, 2841426, 65054138010, 64809713207, 0⟩, ⟨1, 204, 2, 2841427, 5344108, 0, 0, 0⟩, ⟨2, 214, 2, 5344109, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206190, 26660280, 8394050, 4135671150)
  | 1 => (206190, 26660280, 8394050, 4135671150)
  | 2 => (206190, 26660280, 8394050, 4135671150)
  | _ => (206190, 26660280, 8394050, 4135671150)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241017⟩
  | 2 => ⟨239, 75, 34, 3200000, 241068⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 195, 2, 1546740, 2599126, 62706785870, 62534596648, 0⟩, ⟨1, 197, 2, 2599127, 4432427, 0, 0, 0⟩, ⟨2, 215, 2, 4432428, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205146, 26422248, 8350608, 4081399854)
  | 1 => (205146, 26422248, 8350608, 4081399854)
  | 2 => (205146, 26422248, 8350608, 4081399854)
  | _ => (205146, 26422248, 8350608, 4081399854)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107210⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1677811, 3408140, 49003498287, 48761064766, 0⟩, ⟨1, 215, 2, 3408141, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204102, 26185260, 8307166, 4027603578)
  | 1 => (204102, 26185260, 8307166, 4027603578)
  | _ => (204102, 26185260, 8307166, 4027603578)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241066⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1808882, 3530060, 40382725435, 40141361429, 0⟩, ⟨1, 205, 2, 3530061, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203058, 25949316, 8263724, 3974280234)
  | 1 => (203058, 25949316, 8263724, 3974280234)
  | _ => (203058, 25949316, 8263724, 3974280234)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 9697⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1939953, 3519275, 34213804650, 33973205976, 0⟩, ⟨1, 216, 2, 3519276, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202014, 25714416, 8220282, 3921427734)
  | 1 => (202014, 25714416, 8220282, 3921427734)
  | _ => (202014, 25714416, 8220282, 3921427734)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240940⟩
  | 2 => ⟨239, 75, 34, 3200000, 241203⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 2, 2071024, 3247460, 24191404650, 23952049380, 0⟩, ⟨1, 208, 2, 3247461, 5288933, 0, 0, 0⟩, ⟨2, 218, 2, 5288934, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200970, 25480560, 8176840, 3869043990)
  | 1 => (200970, 25480560, 8176840, 3869043990)
  | 2 => (200970, 25480560, 8176840, 3869043990)
  | _ => (200970, 25480560, 8176840, 3869043990)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71569⟩
  | 2 => ⟨239, 75, 34, 3200000, 241290⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 2, 2202095, 2841846, 14169004650, 13930892784, 0⟩, ⟨1, 210, 2, 2841847, 4863238, 0, 0, 0⟩, ⟨2, 209, 2, 4863239, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 2 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199926, 25247748, 8133398, 3817126914)
  | 1 => (199926, 25247748, 8133398, 3817126914)
  | 2 => (199926, 25247748, 8133398, 3817126914)
  | _ => (199926, 25247748, 8133398, 3817126914)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_28.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_28.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 6 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107183⟩
  | 1 => ⟨239, 75, 34, 3200000, 241599⟩
  | _ => ⟨239, 75, 34, 3200000, 107183⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2333166, 5489577, 4146604650, 3909736188, 0⟩, ⟨1, 201, 2, 5489578, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198882, 25015980, 8089956, 3765674418)
  | 1 => (198882, 25015980, 8089956, 3765674418)
  | _ => (198882, 25015980, 8089956, 3765674418)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_28.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 2464237, 5601749, 26188380744, 25880716817, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262105, 37690699, 11372598, 6527410499)
  | _ => (262105, 37690699, 11372598, 6527410499)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_255_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 236, 2, 2595308, 5601749, 21108271042, 20801237366, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260927, 37390309, 11320425, 6450811049)
  | _ => (260927, 37390309, 11320425, 6450811049)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_254_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 2, 2726379, 5601749, 19409821428, 19102998466, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259749, 37091097, 11268252, 6374811201)
  | _ => (259749, 37091097, 11268252, 6374811201)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_253_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 2, 2857450, 5601749, 18857444373, 18550689940, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258571, 36793063, 11216079, 6299408599)
  | _ => (258571, 36793063, 11216079, 6299408599)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_252_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 243, 2, 2988521, 5601749, 13033342980, 12727311100, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_30, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257393, 36496207, 11163906, 6224600887)
  | _ => (257393, 36496207, 11163906, 6224600887)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9792⟩
  | _ => ⟨360, 122, 59, 4100000, 9792⟩
private def bonds : List AQInterval := [⟨0, 318, 3, 3119592, 5601749, 261331642460, 260370394300, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (883224, 171851013, 62945928, 39520792521)
  | _ => (883224, 171851013, 62945928, 39520792521)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_336_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21436⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 21436⟩
private def bonds : List AQInterval := [⟨0, 317, 3, 3250663, 5065934, 192521387080, 191584515911, 0⟩, ⟨1, 195, 1, 5065935, 5601749, 105772609638, 105683913486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (880092, 170798661, 62716905, 39167202249)
  | 1 => (191574, 23422836, 7785862, 3418339794)
  | _ => (880092, 170798661, 62716905, 39167202249)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_335_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47632⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47632⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5381223, 199934164716, 198987697263, 0⟩, ⟨1, 204, 1, 5381224, 5601749, 106473399417, 106380558585, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | 1 => (Koala7000.Anchor25QCert.TailLow7040.baseRank_63_28, Koala7000.Anchor25QCert.TailLow7040.tailRank_63_28)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.TailLow7040.rank_eq_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876960, 169749441, 62487882, 38815713549)
  | 1 => (190530, 23199420, 7742420, 3370528770)
  | _ => (876960, 169749441, 62487882, 38815713549)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_334_110_53.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 6 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71203⟩
  | _ => ⟨360, 122, 59, 4100000, 71203⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3512805, 5601749, 148569364716, 147627870879, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873828, 168703353, 62258859, 38466320157)
  | _ => (873828, 168703353, 62258859, 38466320157)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_333_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6693⟩
  | _ => ⟨360, 122, 59, 4100000, 6693⟩
private def bonds : List AQInterval := [⟨0, 318, 3, 3643876, 5601749, 67286943410, 66384561616, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (870696, 167660397, 62029836, 38119015809)
  | _ => (870696, 167660397, 62029836, 38119015809)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_332_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14458⟩
  | _ => ⟨360, 122, 59, 4100000, 14458⟩
private def bonds : List AQInterval := [⟨0, 320, 3, 3774947, 5601749, 11625354740, 10732860628, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_110_53, tailRank_110_53)
  | _ => (baseRank_110_53, tailRank_110_53)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (867564, 166620573, 61800813, 37773794241)
  | _ => (867564, 166620573, 61800813, 37773794241)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_331_110_53.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21446⟩
  | _ => ⟨384, 128, 62, 4200000, 21446⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3906018, 5601749, 199287329437, 198208278276, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1032669, 211720325, 77626324, 51297056045)
  | _ => (1032669, 211720325, 77626324, 51297056045)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_354_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 3165⟩
  | _ => ⟨384, 128, 62, 4200000, 3165⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 4037089, 5601749, 124926366912, 123869222211, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1029192, 210489467, 77358158, 50861332313)
  | _ => (1029192, 210489467, 77358158, 50861332313)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_353_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14470⟩
  | _ => ⟨384, 128, 62, 4200000, 14470⟩
private def bonds : List AQInterval := [⟨0, 341, 3, 4168160, 5601749, 61187179439, 60141032829, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1025715, 209262086, 77089992, 50428066820)
  | _ => (1025715, 209262086, 77089992, 50428066820)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_352_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21450⟩
  | _ => ⟨384, 128, 62, 4200000, 21450⟩
private def bonds : List AQInterval := [⟨0, 343, 3, 4299231, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1022238, 208038182, 76821826, 49997252612)
  | _ => (1022238, 208038182, 76821826, 49997252612)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_351_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31921⟩
  | _ => ⟨384, 128, 62, 4200000, 31921⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4430302, 5601749, 7548966912, 6502917170, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1018761, 206817755, 76553660, 49568882735)
  | _ => (1018761, 206817755, 76553660, 49568882735)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_350_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14470⟩
  | _ => ⟨384, 128, 62, 4200000, 14470⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4561373, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1015284, 205600805, 76285494, 49142950235)
  | _ => (1015284, 205600805, 76285494, 49142950235)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_349_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9812⟩
  | _ => ⟨384, 128, 62, 4200000, 9812⟩
private def bonds : List AQInterval := [⟨0, 356, 3, 4692444, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56, tailRank_116_56)
  | _ => (baseRank_116_56, tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => rank_eq_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1011807, 204387332, 76017328, 48719448158)
  | _ => (1011807, 204387332, 76017328, 48719448158)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_348_116_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4823515, 5601749, 13947657804, 13492475469, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (382185, 57749550, 20012301, 10372103040)
  | _ => (382185, 57749550, 20012301, 10372103040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_263_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 4954586, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
  | _ => (Koala7000.Anchor25QCert.HighRoute7040.baseRank_81_37, Koala7000.Anchor25QCert.HighRoute7040.tailRank_81_37)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.HighRoute7040.rank_eq_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (380475, 57299820, 19920550, 10253824050)
  | _ => (380475, 57299820, 19920550, 10253824050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_262_81_37.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 5085657, 5601749, 33032721722, 32679947125, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (449568, 69341496, 25562005, 12634166664)
  | _ => (449568, 69341496, 25562005, 12634166664)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_266_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5216728, 5601749, 10965526831, 10617518219, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447552, 68805240, 25444314, 12491522568)
  | _ => (447552, 68805240, 25444314, 12491522568)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_265_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5347799, 5601749, 13343121722, 12992789866, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_88_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 6)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (445536, 68271000, 25326623, 12349948968)
  | _ => (445536, 68271000, 25326623, 12349948968)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 6)
  | 0, _ => groupStats_264_88_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 6 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 6 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 6 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 6) : HasBook d 12 6 := by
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

end R12H6

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R13H1

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240880⟩
  | 2 => ⟨239, 75, 34, 3200000, 241164⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1543839, 2898629, 31468204650, 31227946602, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201728, 25935616, 8130928, 4004018944)
  | 1 => (201728, 25935616, 8130928, 4004018944)
  | 2 => (201728, 25935616, 8130928, 4004018944)
  | _ => (201728, 25935616, 8130928, 4004018944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241081⟩
  | 2 => ⟨239, 75, 34, 3200000, 241210⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1674910, 2521454, 21637804650, 21398766186, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200704, 25703168, 8088768, 3951253248)
  | 1 => (200704, 25703168, 8088768, 3951253248)
  | 2 => (200704, 25703168, 8088768, 3951253248)
  | _ => (200704, 25703168, 8088768, 3951253248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31973⟩
  | 2 => ⟨239, 75, 34, 3200000, 21452⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1805981, 2358869, 11807404650, 11569585770, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 214, 2, 4511558, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199680, 25471744, 8046608, 3898951424)
  | 1 => (199680, 25471744, 8046608, 3898951424)
  | 2 => (199680, 25471744, 8046608, 3898951424)
  | _ => (199680, 25471744, 8046608, 3898951424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107181⟩
  | 2 => ⟨239, 75, 34, 3200000, 160946⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1937052, 2313806, 3810777339, 3642508095, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 1977004650, 1740405354, 0⟩, ⟨2, 203, 2, 4208046, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198656, 25241344, 8004448, 3847111424)
  | 1 => (198656, 25241344, 8004448, 3847111424)
  | 2 => (198656, 25241344, 8004448, 3847111424)
  | _ => (198656, 25241344, 8004448, 3847111424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 2068123, 5468496, 12762648625, 12456650328, 0⟩, ⟨1, 208, 1, 5468497, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_35.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261256, 37901483, 11230472, 6635593459)
  | 1 => (197632, 25011968, 7962288, 3795731200)
  | _ => (261256, 37901483, 11230472, 6635593459)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_258_66_35.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 2199194, 5575335, 1093285755, 788735188, 0⟩, ⟨1, 209, 1, 5575336, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_35.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260100, 37603235, 11179795, 6558645475)
  | 1 => (196608, 24783616, 7920128, 3744808704)
  | _ => (260100, 37603235, 11179795, 6558645475)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_257_66_35.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2330265, 5601749, 3169937184, 2865128983, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258944, 37306143, 11129118, 6482292831)
  | _ => (258944, 37306143, 11129118, 6482292831)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_256_66_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2461336, 4507214, 58269459144, 57870591966, 0⟩, ⟨1, 184, 1, 4507215, 5601749, 100207821395, 100124483155, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_42, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_42)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_42, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_42)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_75_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338637, 51035881, 16509480, 9206699489)
  | 1 => (194560, 24329984, 7835808, 3644328704)
  | _ => (338637, 51035881, 16509480, 9206699489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_265_75_42.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14444⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 14444⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2592407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 5601749, 93654221395, 93571696211, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_58, tailRank_109_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_109_58, tailRank_109_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193536, 24104704, 7793648, 3594767104)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_340_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6689⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 6689⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 2723478, 4986015, 214161175885, 213217764935, 0⟩, ⟨1, 186, 1, 4986016, 5601749, 87100621395, 87018909267, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_58, tailRank_109_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_109_58, tailRank_109_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192512, 23880448, 7751488, 3545655040)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_339_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31913⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31913⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2854549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 5601749, 80547021395, 80466122323, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_58, tailRank_109_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_109_58, tailRank_109_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191488, 23657216, 7709328, 3496990464)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_338_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47630⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47630⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2985620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 5601749, 73993421395, 73913335379, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_58, tailRank_109_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_109_58, tailRank_109_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190464, 23435008, 7667168, 3448771328)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_337_109_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14461⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14461⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3116691, 5454211, 297831879755, 296723790029, 0⟩, ⟨1, 189, 1, 5454212, 5601749, 67439821395, 67360548435, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (189440, 23213824, 7625008, 3400995584)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_360_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9812⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9812⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3247762, 4995341, 226394116984, 225307559744, 0⟩, ⟨1, 200, 1, 4995342, 5601749, 113167800869, 113074705957, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (188416, 22993664, 7582848, 3353661184)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_359_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47599⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47599⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3378833, 5362799, 239435079755, 238332509917, 0⟩, ⟨1, 201, 1, 5362800, 5601749, 98163002324, 98072346580, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_33)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (187392, 22774528, 7540688, 3306766080)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_358_115_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_213_62_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31909⟩
  | _ => ⟨384, 128, 62, 4200000, 31909⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3509904, 5601749, 168274516984, 167193453430, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_357_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71152⟩
  | _ => ⟨384, 128, 62, 4200000, 71152⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3640975, 5601749, 110784916984, 109709287566, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024889, 210920103, 76452613, 51359208481)
  | _ => (1024889, 210920103, 76452613, 51359208481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_356_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71153⟩
  | _ => ⟨384, 128, 62, 4200000, 71153⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3772046, 5601749, 48738329437, 47673508741, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021467, 209701871, 76190830, 50925517889)
  | _ => (1021467, 209701871, 76190830, 50925517889)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_355_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71160⟩
  | _ => ⟨384, 128, 62, 4200000, 71160⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3903117, 5601749, 30895335177, 29278679717, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1018045, 208487061, 75929047, 50494260339)
  | _ => (1018045, 208487061, 75929047, 50494260339)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_354_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4034188, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_61, tailRank_115_61)
  | _ => (baseRank_115_61, tailRank_115_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => rank_eq_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1014623, 207275673, 75667264, 50065428987)
  | _ => (1014623, 207275673, 75667264, 50065428987)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_353_115_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4165259, 5601749, 40482057804, 40023583545, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384949, 59046806, 19997340, 10793085754)
  | _ => (384949, 59046806, 19997340, 10793085754)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_268_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4296330, 5601749, 24344457804, 23887985616, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383268, 58596298, 19907960, 10672349610)
  | _ => (383268, 58596298, 19907960, 10672349610)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_267_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4427401, 5601749, 8206857804, 7752387687, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381587, 58147471, 19818580, 10552512801)
  | _ => (381587, 58147471, 19818580, 10552512801)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_266_80_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4558472, 5601749, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4689543, 5601749, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_269_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4820614, 5601749, 39569872896, 39038103306, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_268_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4951685, 5601749, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_267_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5082756, 5601749, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_266_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5213827, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_265_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5344898, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_46, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 1)
  | 0, _ => groupStats_264_87_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 13 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 13 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 13 2601 2900 ≤ 5601749) (hReg : Regular d 13 1) : HasBook d 13 1 := by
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
  | 9 => omega
  | 10 => omega
  | 11 => omega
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

end R13H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R13H2

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71576⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1412768, 3117632, 40859612965, 40618189795, 0⟩, ⟨1, 212, 2, 3117633, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202752, 26169088, 8173088, 4057250560)
  | 1 => (202752, 26169088, 8173088, 4057250560)
  | _ => (202752, 26169088, 8173088, 4057250560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240880⟩
  | 2 => ⟨239, 75, 34, 3200000, 241164⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1543839, 2898629, 31468204650, 31227946602, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201728, 25935616, 8130928, 4004018944)
  | 1 => (201728, 25935616, 8130928, 4004018944)
  | 2 => (201728, 25935616, 8130928, 4004018944)
  | _ => (201728, 25935616, 8130928, 4004018944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241081⟩
  | 2 => ⟨239, 75, 34, 3200000, 241210⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1674910, 2521454, 21637804650, 21398766186, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200704, 25703168, 8088768, 3951253248)
  | 1 => (200704, 25703168, 8088768, 3951253248)
  | 2 => (200704, 25703168, 8088768, 3951253248)
  | _ => (200704, 25703168, 8088768, 3951253248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31973⟩
  | 2 => ⟨239, 75, 34, 3200000, 21452⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1805981, 2358869, 11807404650, 11569585770, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 214, 2, 4511558, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199680, 25471744, 8046608, 3898951424)
  | 1 => (199680, 25471744, 8046608, 3898951424)
  | 2 => (199680, 25471744, 8046608, 3898951424)
  | _ => (199680, 25471744, 8046608, 3898951424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107181⟩
  | 2 => ⟨239, 75, 34, 3200000, 160946⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1937052, 2313806, 3810777339, 3642508095, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 1977004650, 1740405354, 0⟩, ⟨2, 203, 2, 4208046, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198656, 25241344, 8004448, 3847111424)
  | 1 => (198656, 25241344, 8004448, 3847111424)
  | 2 => (198656, 25241344, 8004448, 3847111424)
  | _ => (198656, 25241344, 8004448, 3847111424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 2068123, 5468496, 12762648625, 12456650328, 0⟩, ⟨1, 208, 1, 5468497, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261256, 37901483, 11230472, 6635593459)
  | 1 => (197632, 25011968, 7962288, 3795731200)
  | _ => (261256, 37901483, 11230472, 6635593459)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_258_66_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 2199194, 5575335, 1093285755, 788735188, 0⟩, ⟨1, 209, 1, 5575336, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260100, 37603235, 11179795, 6558645475)
  | 1 => (196608, 24783616, 7920128, 3744808704)
  | _ => (260100, 37603235, 11179795, 6558645475)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_257_66_34.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2330265, 5601749, 3169937184, 2865128983, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_66_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_66_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_66_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258944, 37306143, 11129118, 6482292831)
  | _ => (258944, 37306143, 11129118, 6482292831)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_256_66_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2461336, 4507214, 58269459144, 57870591966, 0⟩, ⟨1, 184, 1, 4507215, 5601749, 100207821395, 100124483155, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_41, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_41)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_41, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_75_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338637, 51035881, 16509480, 9206699489)
  | 1 => (194560, 24329984, 7835808, 3644328704)
  | _ => (338637, 51035881, 16509480, 9206699489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_265_75_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14444⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 14444⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2592407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 5601749, 93654221395, 93571696211, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_57, tailRank_109_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_109_57, tailRank_109_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193536, 24104704, 7793648, 3594767104)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_340_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6689⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 6689⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 2723478, 4986015, 214161175885, 213217764935, 0⟩, ⟨1, 186, 1, 4986016, 5601749, 87100621395, 87018909267, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_57, tailRank_109_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_109_57, tailRank_109_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192512, 23880448, 7751488, 3545655040)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_339_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31913⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31913⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2854549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 5601749, 80547021395, 80466122323, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_57, tailRank_109_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_109_57, tailRank_109_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191488, 23657216, 7709328, 3496990464)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_338_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47630⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47630⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2985620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 5601749, 73993421395, 73913335379, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_57, tailRank_109_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_109_57, tailRank_109_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190464, 23435008, 7667168, 3448771328)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_337_109_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14461⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14461⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3116691, 5454211, 297831879755, 296723790029, 0⟩, ⟨1, 189, 1, 5454212, 5601749, 67439821395, 67360548435, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (189440, 23213824, 7625008, 3400995584)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_360_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9812⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9812⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3247762, 4995341, 226394116984, 225307559744, 0⟩, ⟨1, 200, 1, 4995342, 5601749, 113167800869, 113074705957, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (188416, 22993664, 7582848, 3353661184)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_359_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47599⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47599⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3378833, 5362799, 239435079755, 238332509917, 0⟩, ⟨1, 201, 1, 5362800, 5601749, 98163002324, 98072346580, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_32)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (187392, 22774528, 7540688, 3306766080)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_358_115_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_213_62_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31909⟩
  | _ => ⟨384, 128, 62, 4200000, 31909⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3509904, 5601749, 168274516984, 167193453430, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_357_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71152⟩
  | _ => ⟨384, 128, 62, 4200000, 71152⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3640975, 5601749, 110784916984, 109709287566, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024889, 210920103, 76452613, 51359208481)
  | _ => (1024889, 210920103, 76452613, 51359208481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_356_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71153⟩
  | _ => ⟨384, 128, 62, 4200000, 71153⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3772046, 5601749, 48738329437, 47673508741, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021467, 209701871, 76190830, 50925517889)
  | _ => (1021467, 209701871, 76190830, 50925517889)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_355_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71160⟩
  | _ => ⟨384, 128, 62, 4200000, 71160⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3903117, 5601749, 30895335177, 29278679717, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1018045, 208487061, 75929047, 50494260339)
  | _ => (1018045, 208487061, 75929047, 50494260339)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_354_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4034188, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_60, tailRank_115_60)
  | _ => (baseRank_115_60, tailRank_115_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => rank_eq_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1014623, 207275673, 75667264, 50065428987)
  | _ => (1014623, 207275673, 75667264, 50065428987)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_353_115_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4165259, 5601749, 40482057804, 40023583545, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384949, 59046806, 19997340, 10793085754)
  | _ => (384949, 59046806, 19997340, 10793085754)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_268_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4296330, 5601749, 24344457804, 23887985616, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383268, 58596298, 19907960, 10672349610)
  | _ => (383268, 58596298, 19907960, 10672349610)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_267_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4427401, 5601749, 8206857804, 7752387687, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381587, 58147471, 19818580, 10552512801)
  | _ => (381587, 58147471, 19818580, 10552512801)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_266_80_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4558472, 5601749, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4689543, 5601749, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_269_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4820614, 5601749, 39569872896, 39038103306, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_268_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4951685, 5601749, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_267_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5082756, 5601749, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_266_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5213827, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_265_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5344898, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_45, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 2)
  | 0, _ => groupStats_264_87_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 13 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 13 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 13 2601 2900 ≤ 5601749) (hReg : Regular d 13 2) : HasBook d 13 2 := by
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
  | 9 => omega
  | 10 => omega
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

end R13H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R13H3

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241037⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1281697, 3135668, 42416286650, 42174670356, 0⟩, ⟨1, 202, 2, 3135669, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203776, 26403584, 8215248, 4110950144)
  | 1 => (203776, 26403584, 8215248, 4110950144)
  | _ => (203776, 26403584, 8215248, 4110950144)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71576⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1412768, 3117632, 40859612965, 40618189795, 0⟩, ⟨1, 212, 2, 3117633, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202752, 26169088, 8173088, 4057250560)
  | 1 => (202752, 26169088, 8173088, 4057250560)
  | _ => (202752, 26169088, 8173088, 4057250560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240880⟩
  | 2 => ⟨239, 75, 34, 3200000, 241164⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1543839, 2898629, 31468204650, 31227946602, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201728, 25935616, 8130928, 4004018944)
  | 1 => (201728, 25935616, 8130928, 4004018944)
  | 2 => (201728, 25935616, 8130928, 4004018944)
  | _ => (201728, 25935616, 8130928, 4004018944)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241081⟩
  | 2 => ⟨239, 75, 34, 3200000, 241210⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1674910, 2521454, 21637804650, 21398766186, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200704, 25703168, 8088768, 3951253248)
  | 1 => (200704, 25703168, 8088768, 3951253248)
  | 2 => (200704, 25703168, 8088768, 3951253248)
  | _ => (200704, 25703168, 8088768, 3951253248)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31973⟩
  | 2 => ⟨239, 75, 34, 3200000, 21452⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1805981, 2358869, 11807404650, 11569585770, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 214, 2, 4511558, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199680, 25471744, 8046608, 3898951424)
  | 1 => (199680, 25471744, 8046608, 3898951424)
  | 2 => (199680, 25471744, 8046608, 3898951424)
  | _ => (199680, 25471744, 8046608, 3898951424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107181⟩
  | 2 => ⟨239, 75, 34, 3200000, 160946⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1937052, 2313806, 3810777339, 3642508095, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 1977004650, 1740405354, 0⟩, ⟨2, 203, 2, 4208046, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198656, 25241344, 8004448, 3847111424)
  | 1 => (198656, 25241344, 8004448, 3847111424)
  | 2 => (198656, 25241344, 8004448, 3847111424)
  | _ => (198656, 25241344, 8004448, 3847111424)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 2068123, 5468496, 12762648625, 12456650328, 0⟩, ⟨1, 208, 1, 5468497, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261256, 37901483, 11230472, 6635593459)
  | 1 => (197632, 25011968, 7962288, 3795731200)
  | _ => (261256, 37901483, 11230472, 6635593459)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_258_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 234, 2, 2199194, 5575335, 1093285755, 788735188, 0⟩, ⟨1, 209, 1, 5575336, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260100, 37603235, 11179795, 6558645475)
  | 1 => (196608, 24783616, 7920128, 3744808704)
  | _ => (260100, 37603235, 11179795, 6558645475)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_257_66_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2330265, 5601749, 3169937184, 2865128983, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258944, 37306143, 11129118, 6482292831)
  | _ => (258944, 37306143, 11129118, 6482292831)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_256_66_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2461336, 4507214, 58269459144, 57870591966, 0⟩, ⟨1, 184, 1, 4507215, 5601749, 100207821395, 100124483155, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_40, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_40, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_75_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338637, 51035881, 16509480, 9206699489)
  | 1 => (194560, 24329984, 7835808, 3644328704)
  | _ => (338637, 51035881, 16509480, 9206699489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_265_75_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14444⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 14444⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2592407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 5601749, 93654221395, 93571696211, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193536, 24104704, 7793648, 3594767104)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_340_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6689⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 6689⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 2723478, 4986015, 214161175885, 213217764935, 0⟩, ⟨1, 186, 1, 4986016, 5601749, 87100621395, 87018909267, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192512, 23880448, 7751488, 3545655040)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_339_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31913⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31913⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2854549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 5601749, 80547021395, 80466122323, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191488, 23657216, 7709328, 3496990464)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_338_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47630⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47630⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2985620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 5601749, 73993421395, 73913335379, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_56, tailRank_109_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_109_56, tailRank_109_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190464, 23435008, 7667168, 3448771328)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_337_109_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14461⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14461⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3116691, 5454211, 297831879755, 296723790029, 0⟩, ⟨1, 189, 1, 5454212, 5601749, 67439821395, 67360548435, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (189440, 23213824, 7625008, 3400995584)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_360_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9812⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 9812⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3247762, 4995341, 226394116984, 225307559744, 0⟩, ⟨1, 200, 1, 4995342, 5601749, 113167800869, 113074705957, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (188416, 22993664, 7582848, 3353661184)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_359_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47599⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47599⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3378833, 5362799, 239435079755, 238332509917, 0⟩, ⟨1, 201, 1, 5362800, 5601749, 98163002324, 98072346580, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_31)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (187392, 22774528, 7540688, 3306766080)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_358_115_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_213_62_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31909⟩
  | _ => ⟨384, 128, 62, 4200000, 31909⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3509904, 5601749, 168274516984, 167193453430, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_357_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71152⟩
  | _ => ⟨384, 128, 62, 4200000, 71152⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3640975, 5601749, 110784916984, 109709287566, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024889, 210920103, 76452613, 51359208481)
  | _ => (1024889, 210920103, 76452613, 51359208481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_356_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71153⟩
  | _ => ⟨384, 128, 62, 4200000, 71153⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3772046, 5601749, 48738329437, 47673508741, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021467, 209701871, 76190830, 50925517889)
  | _ => (1021467, 209701871, 76190830, 50925517889)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_355_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71160⟩
  | _ => ⟨384, 128, 62, 4200000, 71160⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3903117, 5601749, 30895335177, 29278679717, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1018045, 208487061, 75929047, 50494260339)
  | _ => (1018045, 208487061, 75929047, 50494260339)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_354_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4034188, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_59, tailRank_115_59)
  | _ => (baseRank_115_59, tailRank_115_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => rank_eq_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1014623, 207275673, 75667264, 50065428987)
  | _ => (1014623, 207275673, 75667264, 50065428987)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_353_115_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4165259, 5601749, 40482057804, 40023583545, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384949, 59046806, 19997340, 10793085754)
  | _ => (384949, 59046806, 19997340, 10793085754)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_268_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4296330, 5601749, 24344457804, 23887985616, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383268, 58596298, 19907960, 10672349610)
  | _ => (383268, 58596298, 19907960, 10672349610)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_267_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4427401, 5601749, 8206857804, 7752387687, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381587, 58147471, 19818580, 10552512801)
  | _ => (381587, 58147471, 19818580, 10552512801)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_266_80_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4558472, 5601749, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4689543, 5601749, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_269_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4820614, 5601749, 39569872896, 39038103306, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_268_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4951685, 5601749, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_267_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5082756, 5601749, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_266_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5213827, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_265_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5344898, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_44, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 3)
  | 0, _ => groupStats_264_87_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 13 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 13 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 13 2601 2900 ≤ 5601749) (hReg : Regular d 13 3) : HasBook d 13 3 := by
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
  | 9 => omega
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

end R13H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R13H4

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107198⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 193, 2, 1150626, 3024367, 44657154178, 44415259876, 0⟩, ⟨1, 212, 2, 3024368, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204600, 26613004, 8245008, 4161047044)
  | 1 => (204600, 26613004, 8245008, 4161047044)
  | _ => (204600, 26613004, 8245008, 4161047044)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241037⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 196, 2, 1281697, 3135668, 40514395164, 40273014823, 0⟩, ⟨1, 202, 2, 3135669, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203577, 26377714, 8202910, 4106930344)
  | 1 => (203577, 26377714, 8202910, 4106930344)
  | _ => (203577, 26377714, 8202910, 4106930344)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71576⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 1412768, 3117632, 38959241667, 38718054263, 0⟩, ⟨1, 212, 2, 3117633, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 26143447, 8160812, 4053283201)
  | 1 => (202554, 26143447, 8160812, 4053283201)
  | _ => (202554, 26143447, 8160812, 4053283201)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240880⟩
  | 2 => ⟨239, 75, 34, 3200000, 241164⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1543839, 2898629, 29577004650, 29336981229, 0⟩, ⟨1, 207, 2, 2898630, 5119669, 0, 0, 0⟩, ⟨2, 218, 2, 5119670, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201531, 25910203, 8118714, 4000103569)
  | 1 => (201531, 25910203, 8118714, 4000103569)
  | 2 => (201531, 25910203, 8118714, 4000103569)
  | _ => (201531, 25910203, 8118714, 4000103569)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241081⟩
  | 2 => ⟨239, 75, 34, 3200000, 241210⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 1674910, 2521454, 19756204650, 19517399622, 0⟩, ⟨1, 193, 2, 2521455, 4961883, 0, 0, 0⟩, ⟨2, 214, 2, 4961884, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200508, 25677982, 8076616, 3947389402)
  | 1 => (200508, 25677982, 8076616, 3947389402)
  | 2 => (200508, 25677982, 8076616, 3947389402)
  | _ => (200508, 25677982, 8076616, 3947389402)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 31973⟩
  | 2 => ⟨239, 75, 34, 3200000, 241354⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1805981, 2358869, 9935404650, 9697818015, 0⟩, ⟨1, 208, 2, 2358870, 4511557, 0, 0, 0⟩, ⟨2, 202, 2, 4511558, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199485, 25446784, 8034518, 3895138654)
  | 1 => (199485, 25446784, 8034518, 3895138654)
  | 2 => (199485, 25446784, 8034518, 3895138654)
  | _ => (199485, 25446784, 8034518, 3895138654)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107181⟩
  | 2 => ⟨239, 75, 34, 3200000, 160946⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 1937052, 2313806, 2485977339, 2317872453, 0⟩, ⟨1, 206, 2, 2313807, 4208045, 114604650, 0, 0⟩, ⟨2, 203, 2, 4208046, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198462, 25216609, 7992420, 3843349279)
  | 1 => (198462, 25216609, 7992420, 3843349279)
  | 2 => (198462, 25216609, 7992420, 3843349279)
  | _ => (198462, 25216609, 7992420, 3843349279)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_62_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 13 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 2, 2068123, 5470759, 10479652136, 10173937073, 0⟩, ⟨1, 208, 1, 5470760, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261030, 37868600, 11215556, 6629847070)
  | 1 => (197439, 24987457, 7950322, 3792019231)
  | _ => (261030, 37868600, 11215556, 6629847070)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_258_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 2, 2199194, 5569959, 3896561696, 3591663348, 0⟩, ⟨1, 209, 1, 5569960, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259875, 37570610, 11164945, 6552965650)
  | 1 => (196416, 24759328, 7908224, 3741146464)
  | _ => (259875, 37570610, 11164945, 6552965650)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_257_66_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2330265, 5601749, 1044597821, 740053294, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_79_36, Koala7000.Anchor25QCert.RegularTail7040.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_66_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_66_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_66_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (258720, 37273775, 11114334, 6476679055)
  | _ => (258720, 37273775, 11114334, 6476679055)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_256_66_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2461336, 4507214, 58269459144, 57870591966, 0⟩, ⟨1, 184, 1, 4507215, 5601749, 99551821395, 99468564540, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_75_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_75_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_75_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338637, 51035881, 16509480, 9206699489)
  | 1 => (194370, 24306139, 7824028, 3640764589)
  | _ => (338637, 51035881, 16509480, 9206699489)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_265_75_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 14444⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 14444⟩
private def bonds : List AQInterval := [⟨0, 312, 3, 2592407, 4775954, 287096009296, 286119100280, 0⟩, ⟨1, 185, 1, 4775955, 5601749, 93004621395, 92922176802, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882420, 173266940, 62394640, 40283292280)
  | 1 => (193347, 24081079, 7781930, 3591251389)
  | _ => (882420, 173266940, 62394640, 40283292280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_340_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6689⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 6689⟩
private def bonds : List AQInterval := [⟨0, 309, 3, 2723478, 4986015, 214161175885, 213217764935, 0⟩, ⟨1, 186, 1, 4986016, 5601749, 86457421395, 86375789064, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879340, 172219740, 62171340, 39927244280)
  | 1 => (192324, 23857042, 7739832, 3542187286)
  | _ => (879340, 172219740, 62171340, 39927244280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_339_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31913⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31913⟩
private def bonds : List AQInterval := [⟨0, 311, 3, 2854549, 5162721, 201060544000, 199669043120, 0⟩, ⟨1, 187, 1, 5162722, 5601749, 79910221395, 79829401326, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876260, 171175620, 61948040, 39573287600)
  | 1 => (191301, 23634028, 7697734, 3493570234)
  | _ => (876260, 171175620, 61948040, 39573287600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_338_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 47630⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 47630⟩
private def bonds : List AQInterval := [⟨0, 313, 3, 2985620, 5316730, 150548544000, 149161934160, 0⟩, ⟨1, 188, 1, 5316731, 5601749, 73363021395, 73283013588, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_122_59, tailRank_122_59)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_122_59, tailRank_122_59)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1152000, 241264960, 90996920, 59536356160)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1152000, 241264960, 90996920, 59536356160)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_360_122_59.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_55, tailRank_109_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_109_55, tailRank_109_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873180, 170134580, 61724740, 39221416080)
  | 1 => (190278, 23412037, 7655636, 3445398187)
  | _ => (873180, 170134580, 61724740, 39221416080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_337_109_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14461⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 14461⟩
private def bonds : List AQInterval := [⟨0, 331, 3, 3116691, 5454211, 297831879755, 296723790029, 0⟩, ⟨1, 189, 1, 5454212, 5601749, 66815821395, 66736625850, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1038577, 215827251, 77499745, 53118438149)
  | 1 => (189255, 23191069, 7613538, 3397669099)
  | _ => (1038577, 215827251, 77499745, 53118438149)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_360_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21438⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 21438⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 3247762, 5056419, 231039304552, 229947372726, 0⟩, ⟨1, 200, 1, 5056420, 5601749, 103996602324, 103905222849, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1035155, 214595331, 77237962, 52674946949)
  | 1 => (188232, 22971124, 7571440, 3350380924)
  | _ => (1035155, 214595331, 77237962, 52674946949)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_359_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_214_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14465⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 14465⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 3378833, 5387787, 230321104552, 229229240613, 0⟩, ⟨1, 201, 1, 5387788, 5601749, 89020603782, 88931661093, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_62_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_62_30)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031733, 213366833, 76976179, 52233916167)
  | 1 => (187209, 22752202, 7529342, 3303531616)
  | _ => (1031733, 213366833, 76976179, 52233916167)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_358_115_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularHigh7040.groupStats_213_62_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 13 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31909⟩
  | _ => ⟨384, 128, 62, 4200000, 31909⟩
private def bonds : List AQInterval := [⟨0, 334, 3, 3509904, 5601749, 168274516984, 167193453430, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028311, 212141757, 76714396, 51795338959)
  | _ => (1028311, 212141757, 76714396, 51795338959)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_357_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71152⟩
  | _ => ⟨384, 128, 62, 4200000, 71152⟩
private def bonds : List AQInterval := [⟨0, 337, 3, 3640975, 5601749, 110784916984, 109709287566, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024889, 210920103, 76452613, 51359208481)
  | _ => (1024889, 210920103, 76452613, 51359208481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_356_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71153⟩
  | _ => ⟨384, 128, 62, 4200000, 71153⟩
private def bonds : List AQInterval := [⟨0, 339, 3, 3772046, 5601749, 48738329437, 47673508741, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021467, 209701871, 76190830, 50925517889)
  | _ => (1021467, 209701871, 76190830, 50925517889)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_355_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71160⟩
  | _ => ⟨384, 128, 62, 4200000, 71160⟩
private def bonds : List AQInterval := [⟨0, 340, 3, 3903117, 5601749, 30895335177, 29278679717, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1018045, 208487061, 75929047, 50494260339)
  | _ => (1018045, 208487061, 75929047, 50494260339)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_354_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31903⟩
  | _ => ⟨384, 128, 62, 4200000, 31903⟩
private def bonds : List AQInterval := [⟨0, 345, 3, 4034188, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_115_58, tailRank_115_58)
  | _ => (baseRank_115_58, tailRank_115_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => rank_eq_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1014623, 207275673, 75667264, 50065428987)
  | _ => (1014623, 207275673, 75667264, 50065428987)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_353_115_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4165259, 5601749, 38283657804, 37825456284, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384720, 59011540, 19979020, 10786654060)
  | _ => (384720, 59011540, 19979020, 10786654060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_268_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4296330, 5601749, 22155657804, 21699457164, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383040, 58561300, 19889720, 10665989740)
  | _ => (383040, 58561300, 19889720, 10665989740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_267_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4427401, 5601749, 6027657804, 5573458044, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_80_39, Koala7000.Anchor25QCert.UpperLow7040.tailRank_80_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381360, 58112740, 19800420, 10546224220)
  | _ => (381360, 58112740, 19800420, 10546224220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_266_80_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 4558472, 5601749, 66219886284, 65848925514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (450450, 70281420, 25397790, 12982483470)
  | _ => (450450, 70281420, 25397790, 12982483470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_270_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 4689543, 5601749, 44824691307, 44458379010, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (448470, 69746820, 25283280, 12838141470)
  | _ => (448470, 69746820, 25283280, 12838141470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_269_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 2, 4820614, 5601749, 39569872896, 39038103306, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (446490, 69214200, 25168770, 12694866690)
  | _ => (446490, 69214200, 25168770, 12694866690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_268_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 280, 2, 4951685, 5601749, 20561872896, 20032461486, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (444510, 68683560, 25054260, 12552655170)
  | _ => (444510, 68683560, 25054260, 12552655170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_267_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 2, 5082756, 5601749, 1553872896, 1026819666, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442530, 68154900, 24939750, 12411502950)
  | _ => (442530, 68154900, 24939750, 12411502950)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_266_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 285, 2, 5213827, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440550, 67628220, 24825240, 12271406070)
  | _ => (440550, 67628220, 24825240, 12271406070)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_265_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 286, 2, 5344898, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_100_47, Koala7000.Anchor25QCert.UpperLow7040.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_87_43, Koala7000.Anchor25QCert.RegularTail7040.tailRank_87_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 13) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438570, 67103520, 24710730, 12132360570)
  | _ => (438570, 67103520, 24710730, 12132360570)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 13) (b.u - 4)
  | 0, _ => groupStats_264_87_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 13 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 13 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 13 - 4 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 13 2601 2900 ≤ 5601749) (hReg : Regular d 13 4) : HasBook d 13 4 := by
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

end R13H4

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece6
