import ProximityPrize.SubmissionLower.FirstRated7040W11RegularBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle007
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle008
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCore
import ProximityPrize.SubmissionLower.FirstRated7040RegularTailCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle006
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040W11RegularCacheBundle002

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R11H2

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241005⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1156428, 2548419, 153293251147, 152594055273, 0⟩, ⟨1, 197, 2, 2548420, 4846929, 43042814877, 42884580999, 0⟩, ⟨2, 224, 2, 4846930, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442764, 73239663, 23614073, 14504323743)
  | 1 => (216711, 28290405, 9013840, 4427903403)
  | 2 => (216711, 28290405, 9013840, 4427903403)
  | _ => (442764, 73239663, 23614073, 14504323743)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_291_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 11 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240922⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 3, 1287499, 2901237, 118595411447, 117900520274, 0⟩, ⟨1, 205, 2, 2901238, 5601749, 26562803193, 26401975317, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441000, 72726339, 23517928, 14354946459)
  | 1 => (215622, 28039935, 8967552, 4370295303)
  | _ => (441000, 72726339, 23517928, 14354946459)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_290_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 1418570, 3119104, 97120260132, 96428033219, 0⟩, ⟨1, 178, 1, 3119105, 5601749, 196166218455, 196069808196, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439236, 72214779, 23421783, 14206594059)
  | 1 => (214533, 27790554, 8921264, 4313187054)
  | _ => (439236, 72214779, 23421783, 14206594059)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_289_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 1549641, 3299855, 73275463846, 72586195179, 0⟩, ⟨1, 176, 1, 3299856, 5601749, 182399822865, 182306871270, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437472, 71704983, 23325638, 14059263015)
  | 1 => (213444, 27542262, 8874976, 4256576478)
  | _ => (437472, 71704983, 23325638, 14059263015)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_288_82_41.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21420⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21420⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 1680712, 3459648, 247225392000, 245372076900, 0⟩, ⟨1, 176, 1, 3459649, 5601749, 173164624335, 173073402072, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933660, 187050136, 67237352, 44377931780)
  | 1 => (212355, 27295059, 8828688, 4200461397)
  | _ => (933660, 187050136, 67237352, 44377931780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_347_111_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21431⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21431⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 1811783, 3597998, 181789392000, 179942413020, 0⟩, ⟨1, 177, 1, 3597999, 5601749, 166195024335, 166104666738, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930468, 185942512, 67001676, 43993586252)
  | 1 => (211266, 27048945, 8782400, 4144839633)
  | _ => (930468, 185942512, 67001676, 43993586252)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_346_111_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14454⟩
  | 1 => ⟨239, 75, 34, 3200000, 240925⟩
  | _ => ⟨384, 128, 62, 4200000, 14454⟩
private def bonds : List AQInterval := [⟨0, 328, 4, 1942854, 3721727, 393895780236, 391706900886, 0⟩, ⟨1, 214, 2, 3721728, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102710, 234660110, 83739290, 59177108560)
  | 1 => (210177, 26803920, 8736112, 4089709008)
  | _ => (1102710, 234660110, 83739290, 59177108560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_369_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71093⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | _ => ⟨384, 128, 62, 4200000, 71093⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 2073925, 3812301, 319555780236, 317373927786, 0⟩, ⟨1, 213, 2, 3812302, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099170, 233353850, 83463760, 58695098620)
  | 1 => (209088, 26559984, 8689824, 4035067344)
  | _ => (1099170, 233353850, 83463760, 58695098620)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_368_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9811⟩
  | 1 => ⟨239, 75, 34, 3200000, 240917⟩
  | _ => ⟨384, 128, 62, 4200000, 9811⟩
private def bonds : List AQInterval := [⟨0, 327, 4, 2204996, 3776490, 217136397801, 215685799898, 0⟩, ⟨1, 215, 2, 3776491, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095630, 232051130, 83188230, 58215697660)
  | 1 => (207999, 26317137, 8643536, 3980912463)
  | _ => (1095630, 232051130, 83188230, 58215697660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_367_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47593⟩
  | 1 => ⟨239, 75, 34, 3200000, 240968⟩
  | _ => ⟨384, 128, 62, 4200000, 47593⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2336067, 3552114, 142796397801, 141352826798, 0⟩, ⟨1, 210, 2, 3552115, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1092090, 230751950, 82912700, 57738898600)
  | 1 => (206910, 26075379, 8597248, 3927242187)
  | _ => (1092090, 230751950, 82912700, 57738898600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_366_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21441⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | _ => ⟨384, 128, 62, 4200000, 21441⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2467138, 4063701, 96535780236, 94375008486, 0⟩, ⟨1, 216, 2, 4063702, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1088550, 229456310, 82637170, 57264694360)
  | 1 => (205821, 25834710, 8550960, 3874054338)
  | _ => (1088550, 229456310, 82637170, 57264694360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_365_117_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1574⟩
  | 1 => ⟨239, 75, 34, 3200000, 240993⟩
  | _ => ⟨239, 75, 34, 3200000, 1574⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 2598209, 4196907, 54236385870, 54065247507, 0⟩, ⟨1, 216, 2, 4196908, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204732, 25595130, 8504672, 3821346738)
  | 1 => (204732, 25595130, 8504672, 3821346738)
  | _ => (204732, 25595130, 8504672, 3821346738)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2729280, 4166501, 46066780171, 45894392846, 0⟩, ⟨1, 217, 2, 4166502, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203643, 25356639, 8458384, 3769117209)
  | 1 => (203643, 25356639, 8458384, 3769117209)
  | _ => (203643, 25356639, 8458384, 3769117209)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 11 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241033⟩
  | 2 => ⟨239, 75, 34, 3200000, 241229⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2860351, 3741888, 39397804650, 39156562836, 0⟩, ⟨1, 209, 2, 3741889, 5310609, 0, 0, 0⟩, ⟨2, 217, 2, 5310610, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202554, 25119237, 8412096, 3717363573)
  | 1 => (202554, 25119237, 8412096, 3717363573)
  | 2 => (202554, 25119237, 8412096, 3717363573)
  | _ => (202554, 25119237, 8412096, 3717363573)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 11 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14384⟩
  | _ => ⟨239, 75, 34, 3200000, 14384⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 2991422, 5601749, 28943404650, 28703459835, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201465, 24882924, 8365808, 3666083652)
  | _ => (201465, 24882924, 8365808, 3666083652)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3122493, 5601749, 15199915210, 14961675447, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200376, 24647700, 8319520, 3615275268)
  | _ => (200376, 24647700, 8319520, 3615275268)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14396⟩
  | _ => ⟨239, 75, 34, 3200000, 14396⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 3253564, 5601749, 4489206106, 4332273197, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199287, 24413565, 8273232, 3564936243)
  | _ => (199287, 24413565, 8273232, 3564936243)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2715⟩
  | _ => ⟨239, 75, 34, 3200000, 2715⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 3384635, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198198, 24180519, 8226944, 3515064399)
  | _ => (198198, 24180519, 8226944, 3515064399)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_64_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 3515706, 5601749, 55436266109, 55217433754, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_68_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_68_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_68_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262150, 36707125, 11591790, 6166964825)
  | _ => (262150, 36707125, 11591790, 6166964825)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_247_68_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6690⟩
  | _ => ⟨360, 122, 59, 4100000, 6690⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3646777, 5601749, 244833287080, 243891350588, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (885780, 170770936, 63702212, 38842110020)
  | _ => (885780, 170770936, 63702212, 38842110020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_332_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9797⟩
  | _ => ⟨360, 122, 59, 4100000, 9797⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3777848, 5601749, 171845132100, 170928135942, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882588, 169711192, 63466536, 38490275012)
  | _ => (882588, 169711192, 63466536, 38490275012)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_331_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21445⟩
  | _ => ⟨360, 122, 59, 4100000, 21445⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3908919, 5601749, 176035320811, 175113437186, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879396, 168654640, 63230860, 38140556300)
  | _ => (879396, 168654640, 63230860, 38140556300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_330_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31931⟩
  | _ => ⟨360, 122, 59, 4100000, 31931⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 4039990, 5601749, 113518543410, 112611685044, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876204, 167601280, 62995184, 37792947500)
  | _ => (876204, 167601280, 62995184, 37792947500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_329_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71240⟩
  | _ => ⟨360, 122, 59, 4100000, 71240⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4171061, 5601749, 61169743410, 60267953940, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873012, 166551112, 62759508, 37447442228)
  | _ => (873012, 166551112, 62759508, 37447442228)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_328_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71235⟩
  | _ => ⟨360, 122, 59, 4100000, 71235⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4302132, 5601749, 8820943410, 7924222836, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869820, 165504136, 62523832, 37104034100)
  | _ => (869820, 165504136, 62523832, 37104034100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_327_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106614⟩
  | _ => ⟨360, 122, 59, 4100000, 106614⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4433203, 5601749, 17894220811, 16987649873, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866628, 164460352, 62288156, 36762716732)
  | _ => (866628, 164460352, 62288156, 36762716732)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_326_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31933⟩
  | _ => ⟨360, 122, 59, 4100000, 31933⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4564274, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_111_57, tailRank_111_57)
  | _ => (baseRank_111_57, tailRank_111_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (863436, 163419760, 62052480, 36423483740)
  | _ => (863436, 163419760, 62052480, 36423483740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_325_111_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47632⟩
  | _ => ⟨384, 128, 62, 4200000, 47632⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4695345, 5601749, 40082204540, 39048017952, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028370, 207972050, 77953160, 49593369220)
  | _ => (1028370, 207972050, 77953160, 49593369220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_348_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4826416, 5601749, 39607604540, 38573462813, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024830, 206740130, 77677630, 49164661060)
  | _ => (1024830, 206740130, 77677630, 49164661060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_347_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14475⟩
  | _ => ⟨384, 128, 62, 4200000, 14475⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 4957487, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_60, tailRank_117_60)
  | _ => (baseRank_117_60, tailRank_117_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => rank_eq_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021290, 205511750, 77402100, 48738413200)
  | _ => (1021290, 205511750, 77402100, 48738413200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_346_117_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 2, 5088558, 5601749, 42680846082, 42376245450, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (389844, 58607283, 20729723, 10454506083)
  | _ => (389844, 58607283, 20729723, 10454506083)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_261_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 2, 5219629, 5601749, 23196050549, 22895640649, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (388080, 58146879, 20633578, 10334340639)
  | _ => (388080, 58146879, 20633578, 10334340639)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_260_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 5350700, 5601749, 25631246082, 25328760666, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (386316, 57688239, 20537433, 10215094239)
  | _ => (386316, 57688239, 20537433, 10215094239)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 11) (b.u - 2)
  | 0, _ => groupStats_259_82_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 11 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 11 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 11 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 11 2601 2900 ≤ 5601749) (hReg : Regular d 11 2) : HasBook d 11 2 := by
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

end R11H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R11H3

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1025357, 2934665, 24204754297, 23618998619, 0⟩, ⟨1, 175, 1, 2934666, 5601749, 197897421395, 197801963539, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_77_40, Koala7000.Anchor25QCert.RegularTail7040.tailRank_77_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_77_40, Koala7000.Anchor25QCert.RegularTail7040.tailRank_77_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_77_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372060, 58303700, 18631600, 10948332200)
  | 1 => (217600, 28515664, 9047328, 4481888432)
  | _ => (372060, 58303700, 18631600, 10948332200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_276_77_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240978⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1156428, 2611049, 140079187139, 139381630634, 0⟩, ⟨1, 199, 2, 2611050, 5059593, 44034809025, 43874128833, 0⟩, ⟨2, 226, 2, 5059594, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442513, 73197997, 23593491, 14496089437)
  | 1 => (216512, 28264336, 9001104, 4423831664)
  | 2 => (216512, 28264336, 9001104, 4423831664)
  | _ => (442513, 73197997, 23593491, 14496089437)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_291_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 11 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240925⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 3, 1287499, 2914460, 121540581957, 120845325398, 0⟩, ⟨1, 205, 2, 2914461, 5601749, 25372403193, 25211723001, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440750, 72684964, 23497428, 14346796834)
  | 1 => (215424, 28014096, 8954880, 4366276464)
  | _ => (440750, 72684964, 23497428, 14346796834)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_290_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 1418570, 3127494, 92614943793, 91923275821, 0⟩, ⟨1, 177, 1, 3127495, 5601749, 193193419925, 193097962069, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438987, 72173694, 23401365, 14198528534)
  | 1 => (214336, 27764944, 8908656, 4309220656)
  | _ => (438987, 72173694, 23401365, 14198528534)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_289_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 1549641, 3304894, 69344670958, 68655889954, 0⟩, ⟨1, 176, 1, 3304895, 5601749, 181711822865, 181618956625, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (437224, 71664187, 23305302, 14051281011)
  | 1 => (213248, 27516880, 8862432, 4252662064)
  | _ => (437224, 71664187, 23305302, 14051281011)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_288_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21420⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21420⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 1680712, 3462575, 247225392000, 245372076900, 0⟩, ⟨1, 176, 1, 3462576, 5601749, 172489424335, 172398285839, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933660, 187050136, 67237352, 44377931780)
  | 1 => (212160, 27269904, 8816208, 4196598512)
  | _ => (933660, 187050136, 67237352, 44377931780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_347_111_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21431⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21431⟩
private def bonds : List AQInterval := [⟨0, 306, 4, 1811783, 3599842, 181789392000, 179942413020, 0⟩, ⟨1, 177, 1, 3599843, 5601749, 165526224335, 165435949711, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930468, 185942512, 67001676, 43993586252)
  | 1 => (211072, 27024016, 8769984, 4141027824)
  | _ => (930468, 185942512, 67001676, 43993586252)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_346_111_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14454⟩
  | 1 => ⟨239, 75, 34, 3200000, 240925⟩
  | _ => ⟨384, 128, 62, 4200000, 14454⟩
private def bonds : List AQInterval := [⟨0, 328, 4, 1942854, 3721536, 393895780236, 391706900886, 0⟩, ⟨1, 214, 2, 3721537, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102710, 234660110, 83739290, 59177108560)
  | 1 => (209984, 26779216, 8723760, 4085947824)
  | _ => (1102710, 234660110, 83739290, 59177108560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_369_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71093⟩
  | 1 => ⟨239, 75, 34, 3200000, 240942⟩
  | _ => ⟨384, 128, 62, 4200000, 71093⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 2073925, 3795496, 319555780236, 317373927786, 0⟩, ⟨1, 214, 2, 3795497, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099170, 233353850, 83463760, 58695098620)
  | 1 => (208896, 26535504, 8677536, 4031356336)
  | _ => (1099170, 233353850, 83463760, 58695098620)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_368_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9811⟩
  | 1 => ⟨239, 75, 34, 3200000, 240908⟩
  | _ => ⟨384, 128, 62, 4200000, 9811⟩
private def bonds : List AQInterval := [⟨0, 327, 4, 2204996, 3734831, 217136397801, 215685799898, 0⟩, ⟨1, 215, 2, 3734832, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095630, 232051130, 83188230, 58215697660)
  | 1 => (207808, 26292880, 8631312, 3977251184)
  | _ => (1095630, 232051130, 83188230, 58215697660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_367_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31902⟩
  | 1 => ⟨239, 75, 34, 3200000, 240976⟩
  | _ => ⟨384, 128, 62, 4200000, 31902⟩
private def bonds : List AQInterval := [⟨0, 330, 4, 2336067, 3497078, 138856814362, 137420190462, 0⟩, ⟨1, 209, 2, 3497079, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1092090, 230751950, 82912700, 57738898600)
  | 1 => (206720, 26051344, 8585088, 3923630192)
  | _ => (1092090, 230751950, 82912700, 57738898600)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_366_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21441⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | _ => ⟨384, 128, 62, 4200000, 21441⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2467138, 4063701, 96535780236, 94375008486, 0⟩, ⟨1, 216, 2, 4063702, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1088550, 229456310, 82637170, 57264694360)
  | 1 => (205632, 25810896, 8538864, 3870491184)
  | _ => (1088550, 229456310, 82637170, 57264694360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_365_117_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240993⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 2598209, 4196907, 49567398533, 49324895053, 0⟩, ⟨1, 216, 2, 4196908, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204544, 25571536, 8492640, 3817831984)
  | 1 => (204544, 25571536, 8492640, 3817831984)
  | _ => (204544, 25571536, 8492640, 3817831984)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240966⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2729280, 4166501, 44789980171, 44617751249, 0⟩, ⟨1, 217, 2, 4166502, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203456, 25333264, 8446416, 3765650416)
  | 1 => (203456, 25333264, 8446416, 3765650416)
  | _ => (203456, 25333264, 8446416, 3765650416)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 11 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 241033⟩
  | 2 => ⟨239, 75, 34, 3200000, 241229⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2860351, 3741888, 37612204650, 37371184362, 0⟩, ⟨1, 209, 2, 3741889, 5310609, 0, 0, 0⟩, ⟨2, 217, 2, 5310610, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202368, 25096080, 8400192, 3713944304)
  | 1 => (202368, 25096080, 8400192, 3713944304)
  | 2 => (202368, 25096080, 8400192, 3713944304)
  | _ => (202368, 25096080, 8400192, 3713944304)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 11 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 2991422, 5601749, 19006943037, 18768230964, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201280, 24859984, 8353968, 3662711472)
  | _ => (201280, 24859984, 8353968, 3662711472)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3122493, 5601749, 13436535495, 13198514501, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200192, 24624976, 8307744, 3611949744)
  | _ => (200192, 24624976, 8307744, 3611949744)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 14396⟩
  | _ => ⟨239, 75, 34, 3200000, 14396⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 3253564, 5601749, 3327606106, 3170817308, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199104, 24391056, 8261520, 3561656944)
  | _ => (199104, 24391056, 8261520, 3561656944)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_64_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 3384635, 5601749, 65658305274, 65345744610, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (263160, 36980610, 11632505, 6237204630)
  | _ => (263160, 36980610, 11632505, 6237204630)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_248_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 3515706, 5601749, 53996266109, 53777612404, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261936, 36677058, 11577238, 6161923734)
  | _ => (261936, 36677058, 11577238, 6161923734)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_247_68_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6690⟩
  | _ => ⟨360, 122, 59, 4100000, 6690⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3646777, 5601749, 244833287080, 243891350588, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (885780, 170770936, 63702212, 38842110020)
  | _ => (885780, 170770936, 63702212, 38842110020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_332_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9797⟩
  | _ => ⟨360, 122, 59, 4100000, 9797⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3777848, 5601749, 171845132100, 170928135942, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882588, 169711192, 63466536, 38490275012)
  | _ => (882588, 169711192, 63466536, 38490275012)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_331_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21445⟩
  | _ => ⟨360, 122, 59, 4100000, 21445⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3908919, 5601749, 176035320811, 175113437186, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879396, 168654640, 63230860, 38140556300)
  | _ => (879396, 168654640, 63230860, 38140556300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_330_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31931⟩
  | _ => ⟨360, 122, 59, 4100000, 31931⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 4039990, 5601749, 113518543410, 112611685044, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876204, 167601280, 62995184, 37792947500)
  | _ => (876204, 167601280, 62995184, 37792947500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_329_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71240⟩
  | _ => ⟨360, 122, 59, 4100000, 71240⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4171061, 5601749, 61169743410, 60267953940, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873012, 166551112, 62759508, 37447442228)
  | _ => (873012, 166551112, 62759508, 37447442228)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_328_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71235⟩
  | _ => ⟨360, 122, 59, 4100000, 71235⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4302132, 5601749, 8820943410, 7924222836, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869820, 165504136, 62523832, 37104034100)
  | _ => (869820, 165504136, 62523832, 37104034100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_327_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106614⟩
  | _ => ⟨360, 122, 59, 4100000, 106614⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4433203, 5601749, 17894220811, 16987649873, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866628, 164460352, 62288156, 36762716732)
  | _ => (866628, 164460352, 62288156, 36762716732)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_326_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31933⟩
  | _ => ⟨360, 122, 59, 4100000, 31933⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4564274, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_111_56, tailRank_111_56)
  | _ => (baseRank_111_56, tailRank_111_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (863436, 163419760, 62052480, 36423483740)
  | _ => (863436, 163419760, 62052480, 36423483740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_325_111_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47632⟩
  | _ => ⟨384, 128, 62, 4200000, 47632⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4695345, 5601749, 40082204540, 39048017952, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028370, 207972050, 77953160, 49593369220)
  | _ => (1028370, 207972050, 77953160, 49593369220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_348_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4826416, 5601749, 39607604540, 38573462813, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024830, 206740130, 77677630, 49164661060)
  | _ => (1024830, 206740130, 77677630, 49164661060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_347_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14475⟩
  | _ => ⟨384, 128, 62, 4200000, 14475⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 4957487, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_59, tailRank_117_59)
  | _ => (baseRank_117_59, tailRank_117_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => rank_eq_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021290, 205511750, 77402100, 48738413200)
  | _ => (1021290, 205511750, 77402100, 48738413200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_346_117_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 2, 5088558, 5601749, 41288846082, 40984418145, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (389623, 58573912, 20711601, 10448567592)
  | _ => (389623, 58573912, 20711601, 10448567592)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_261_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 2, 5219629, 5601749, 21823250549, 21523010962, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (387860, 58113769, 20615538, 10328470269)
  | _ => (387860, 58113769, 20615538, 10328470269)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_260_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 5350700, 5601749, 24248846082, 23946532170, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_82_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (386097, 57655389, 20519475, 10209291469)
  | _ => (386097, 57655389, 20519475, 10209291469)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 11) (b.u - 3)
  | 0, _ => groupStats_259_82_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 11 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 11 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 11 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 11 2601 2900 ≤ 5601749) (hReg : Regular d 11 3) : HasBook d 11 3 := by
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

end R11H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R11H4

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31896⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 31896⟩
private def bonds : List AQInterval := [⟨0, 305, 5, 894286, 2789149, 48188225295, 45494111835, 0⟩, ⟨1, 174, 1, 2789150, 5601749, 202719821395, 202623765260, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1131030, 245237630, 85943530, 63127960960)
  | 1 => (218085, 28688485, 9055565, 4527912235)
  | _ => (1131030, 245237630, 85943530, 63127960960)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_377_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1025357, 2934665, 24204754297, 23618998619, 0⟩, ⟨1, 175, 1, 2934666, 5601749, 195775821395, 195680626750, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_77_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_77_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_77_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_77_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_77_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (372060, 58303700, 18631600, 10948332200)
  | 1 => (217000, 28436765, 9009530, 4469513195)
  | _ => (372060, 58303700, 18631600, 10948332200)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_276_77_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240943⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 3, 1156428, 2724181, 129094419411, 128398225704, 0⟩, ⟨1, 202, 2, 2724182, 5390349, 31122806106, 30962568966, 0⟩, ⟨2, 230, 2, 5390350, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (441760, 73073000, 23532500, 14471386600)
  | 1 => (215915, 28186130, 8963495, 4411616510)
  | 2 => (215915, 28186130, 8963495, 4411616510)
  | _ => (441760, 73073000, 23532500, 14471386600)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_291_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 11 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1287499, 2963024, 112425513181, 111731387460, 0⟩, ⟨1, 206, 2, 2963025, 5601749, 22914800286, 22753270911, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440000, 72560840, 23436680, 14322348040)
  | 1 => (214830, 27936580, 8917460, 4354220010)
  | _ => (440000, 72560840, 23436680, 14322348040)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_290_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 1418570, 3155300, 86908609439, 86217649409, 0⟩, ⟨1, 175, 1, 3155301, 5601749, 186591822865, 186498351200, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438240, 72050440, 23340860, 14174332040)
  | 1 => (213745, 27688115, 8871425, 4297321525)
  | _ => (438240, 72050440, 23340860, 14174332040)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_289_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 1549641, 3321360, 65348135532, 64659850348, 0⟩, ⟨1, 175, 1, 3321361, 5601749, 177407824335, 177316075650, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436480, 71541800, 23245040, 14027335080)
  | 1 => (212660, 27440735, 8825390, 4240918885)
  | _ => (436480, 71541800, 23245040, 14027335080)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_288_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21420⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21420⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 1680712, 3470410, 247225392000, 245372076900, 0⟩, ⟨1, 176, 1, 3470411, 5601749, 170463824335, 170372937140, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933660, 187050136, 67237352, 44377931780)
  | 1 => (211575, 27194440, 8779355, 4185009920)
  | _ => (933660, 187050136, 67237352, 44377931780)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_347_111_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31904⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31904⟩
private def bonds : List AQInterval := [⟨0, 307, 4, 1811783, 3605855, 181789392000, 179942413020, 0⟩, ⟨1, 177, 1, 3605856, 5601749, 163519824335, 163429798630, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (930468, 185942512, 67001676, 43993586252)
  | 1 => (210490, 26949230, 8733320, 4129592460)
  | _ => (930468, 185942512, 67001676, 43993586252)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_346_111_55.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14453⟩
  | 1 => ⟨239, 75, 34, 3200000, 240924⟩
  | _ => ⟨384, 128, 62, 4200000, 14453⟩
private def bonds : List AQInterval := [⟨0, 329, 4, 1942854, 3719137, 393895780236, 391706900886, 0⟩, ⟨1, 214, 2, 3719138, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102710, 234660110, 83739290, 59177108560)
  | 1 => (209405, 26705105, 8687285, 4074664335)
  | _ => (1102710, 234660110, 83739290, 59177108560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_369_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71087⟩
  | 1 => ⟨239, 75, 34, 3200000, 240892⟩
  | _ => ⟨384, 128, 62, 4200000, 71087⟩
private def bonds : List AQInterval := [⟨0, 333, 4, 2073925, 3758603, 319555780236, 317373927786, 0⟩, ⟨1, 216, 2, 3758604, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099170, 233353850, 83463760, 58695098620)
  | 1 => (208320, 26462065, 8641250, 4020223375)
  | _ => (1099170, 233353850, 83463760, 58695098620)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_368_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71111⟩
  | 1 => ⟨239, 75, 34, 3200000, 240940⟩
  | _ => ⟨384, 128, 62, 4200000, 71111⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 2204996, 3608120, 237010715472, 235525554352, 0⟩, ⟨1, 212, 2, 3608121, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095630, 232051130, 83188230, 58215697660)
  | 1 => (207235, 26220110, 8595215, 3966267410)
  | _ => (1095630, 232051130, 83188230, 58215697660)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_367_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71123⟩
  | 1 => ⟨239, 75, 34, 3200000, 241055⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 71123⟩
private def bonds : List AQInterval := [⟨0, 333, 4, 2336067, 3300814, 150713364770, 149255932115, 0⟩, ⟨1, 203, 2, 3300815, 5092944, 0, 0, 0⟩, ⟨2, 232, 2, 5092945, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1092090, 230751950, 82912700, 57738898600)
  | 1 => (206150, 25979240, 8549180, 3912794270)
  | 2 => (206150, 25979240, 8549180, 3912794270)
  | _ => (1092090, 230751950, 82912700, 57738898600)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_366_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_30.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_30.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 11 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21441⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | _ => ⟨384, 128, 62, 4200000, 21441⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 2467138, 4063598, 96535780236, 94375008486, 0⟩, ⟨1, 216, 2, 4063599, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1088550, 229456310, 82637170, 57264694360)
  | 1 => (205065, 25739455, 8503145, 3859801785)
  | _ => (1088550, 229456310, 82637170, 57264694360)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_365_117_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240989⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2598209, 4180823, 47569619254, 47327363624, 0⟩, ⟨1, 216, 2, 4180824, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203980, 25500755, 8457110, 3807287785)
  | 1 => (203980, 25500755, 8457110, 3807287785)
  | _ => (203980, 25500755, 8457110, 3807287785)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240905⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 2, 2729280, 4083245, 38751585870, 38582368590, 0⟩, ⟨1, 219, 2, 4083246, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202895, 25263140, 8411075, 3755250100)
  | 1 => (202895, 25263140, 8411075, 3755250100)
  | _ => (202895, 25263140, 8411075, 3755250100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107355⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2860351, 3568614, 32255404650, 32015048940, 0⟩, ⟨1, 201, 2, 3568615, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201810, 25026610, 8365040, 3703686560)
  | 1 => (201810, 25026610, 8365040, 3703686560)
  | _ => (201810, 25026610, 8365040, 3703686560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_30.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_30.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 11 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 2991422, 5601749, 13701444310, 13463390450, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200725, 24791165, 8319005, 3652594995)
  | _ => (200725, 24791165, 8319005, 3652594995)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 217, 2, 3122493, 5601749, 8146396347, 7909031661, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199640, 24556805, 8272970, 3601973235)
  | _ => (199640, 24556805, 8272970, 3601973235)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47832⟩
  | _ => ⟨239, 75, 34, 3200000, 47832⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 3253564, 5601749, 1007404650, 770925645, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_30, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198555, 24323530, 8226935, 3551819110)
  | _ => (198555, 24323530, 8226935, 3551819110)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_64_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 3384635, 5601749, 59483352647, 59171558062, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262515, 36889666, 11589292, 6221896912)
  | _ => (262515, 36889666, 11589292, 6221896912)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_248_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 3515706, 5601749, 49676266109, 49458148354, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_32, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261294, 36586858, 11534226, 6146800528)
  | _ => (261294, 36586858, 11534226, 6146800528)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_247_68_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 6690⟩
  | _ => ⟨360, 122, 59, 4100000, 6690⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3646777, 5601749, 244833287080, 243891350588, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (885780, 170770936, 63702212, 38842110020)
  | _ => (885780, 170770936, 63702212, 38842110020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_332_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9797⟩
  | _ => ⟨360, 122, 59, 4100000, 9797⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3777848, 5601749, 171845132100, 170928135942, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882588, 169711192, 63466536, 38490275012)
  | _ => (882588, 169711192, 63466536, 38490275012)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_331_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 2353⟩
  | _ => ⟨360, 122, 59, 4100000, 2353⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 3908919, 5601749, 63005716674, 61627583542, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (879396, 168654640, 63230860, 38140556300)
  | _ => (879396, 168654640, 63230860, 38140556300)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_330_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31931⟩
  | _ => ⟨360, 122, 59, 4100000, 31931⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 4039990, 5601749, 113518543410, 112611685044, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (876204, 167601280, 62995184, 37792947500)
  | _ => (876204, 167601280, 62995184, 37792947500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_329_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71240⟩
  | _ => ⟨360, 122, 59, 4100000, 71240⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4171061, 5601749, 61169743410, 60267953940, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (873012, 166551112, 62759508, 37447442228)
  | _ => (873012, 166551112, 62759508, 37447442228)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_328_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71235⟩
  | _ => ⟨360, 122, 59, 4100000, 71235⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4302132, 5601749, 8820943410, 7924222836, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869820, 165504136, 62523832, 37104034100)
  | _ => (869820, 165504136, 62523832, 37104034100)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_327_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106614⟩
  | _ => ⟨360, 122, 59, 4100000, 106614⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4433203, 5601749, 17894220811, 16987649873, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866628, 164460352, 62288156, 36762716732)
  | _ => (866628, 164460352, 62288156, 36762716732)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_326_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31933⟩
  | _ => ⟨360, 122, 59, 4100000, 31933⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4564274, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_111_55, tailRank_111_55)
  | _ => (baseRank_111_55, tailRank_111_55)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (863436, 163419760, 62052480, 36423483740)
  | _ => (863436, 163419760, 62052480, 36423483740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_325_111_55.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 2349⟩
  | _ => ⟨384, 128, 62, 4200000, 2349⟩
private def bonds : List AQInterval := [⟨0, 346, 3, 4695345, 5601749, 27541029697, 26518015880, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1028370, 207972050, 77953160, 49593369220)
  | _ => (1028370, 207972050, 77953160, 49593369220)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_348_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4826416, 5601749, 39607604540, 38573462813, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024830, 206740130, 77677630, 49164661060)
  | _ => (1024830, 206740130, 77677630, 49164661060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_347_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 14475⟩
  | _ => ⟨384, 128, 62, 4200000, 14475⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 4957487, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_58, tailRank_117_58)
  | _ => (baseRank_117_58, tailRank_117_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => rank_eq_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1021290, 205511750, 77402100, 48738413200)
  | _ => (1021290, 205511750, 77402100, 48738413200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_346_117_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 271, 2, 5088558, 5601749, 37112846082, 36808936230, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (388960, 58473800, 20657900, 10430752200)
  | _ => (388960, 58473800, 20657900, 10430752200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_261_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 2, 5219629, 5601749, 17704850549, 17405121901, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (387200, 58014440, 20562080, 10310859240)
  | _ => (387200, 58014440, 20562080, 10310859240)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_260_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 5350700, 5601749, 20101646082, 19799846682, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_39, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (385440, 57556840, 20466260, 10191883240)
  | _ => (385440, 57556840, 20466260, 10191883240)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 11) (b.u - 4)
  | 0, _ => groupStats_259_82_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 11 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 11 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 11 - 4 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 11 2601 2900 ≤ 5601749) (hReg : Regular d 11 4) : HasBook d 11 4 := by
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

end R11H4

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R11H5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31894⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 31894⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 763215, 2622276, 121243025295, 118542006417, 0⟩, ⟨1, 173, 1, 2622277, 5601749, 206063821395, 205967350395, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1133929, 246435852, 86144384, 63597750636)
  | 1 => (218160, 28807470, 9038990, 4565650050)
  | _ => (1133929, 246435852, 86144384, 63597750636)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_378_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_233_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 6 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31896⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨384, 128, 62, 4200000, 31896⟩
private def bonds : List AQInterval := [⟨0, 305, 5, 894286, 2789149, 32085425295, 29392833933, 0⟩, ⟨1, 174, 1, 2789150, 5601749, 199151821395, 199056207915, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1130391, 245098488, 85869087, 63092227044)
  | 1 => (217080, 28555830, 8993265, 4507017930)
  | _ => (1130391, 245098488, 85869087, 63092227044)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_377_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_232_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 7 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240948⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 1025357, 2569063, 141105505279, 140407821447, 0⟩, ⟨1, 200, 2, 2569064, 5218771, 35538806106, 35378021106, 0⟩, ⟨2, 228, 2, 5218772, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (442260, 73377135, 23527530, 14579853795)
  | 1 => (216000, 28305270, 8947540, 4448888010)
  | 2 => (216000, 28305270, 8947540, 4448888010)
  | _ => (442260, 73377135, 23527530, 14579853795)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_292_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_231_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 8 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 11 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 1156428, 2828244, 113137704567, 112443490490, 0⟩, ⟨1, 175, 1, 2828245, 5601749, 201359819925, 201263348925, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (440505, 72864675, 23432110, 14430215475)
  | 1 => (214920, 28055790, 8901815, 4391258130)
  | _ => (440505, 72864675, 23432110, 14430215475)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_291_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 3, 1287499, 3032214, 85630658416, 84939856932, 0⟩, ⟨1, 173, 1, 3032215, 5601749, 183878990370, 183738000871, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (438750, 72353970, 23336690, 14281600320)
  | 1 => (213840, 27807390, 8856090, 4334126130)
  | _ => (438750, 72353970, 23336690, 14281600320)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_290_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 3, 1418570, 3203040, 63520132354, 62832073957, 0⟩, ⟨1, 173, 1, 3203041, 5601749, 174922165797, 174782287504, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (436995, 71845020, 23241270, 14134004820)
  | 1 => (212760, 27560070, 8810365, 4277489850)
  | _ => (436995, 71845020, 23241270, 14134004820)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_289_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 3, 1549641, 3351712, 44945976436, 44260222395, 0⟩, ⟨1, 174, 1, 3351713, 5601749, 171791825805, 171701357445, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435240, 71337825, 23145850, 13987425465)
  | 1 => (211680, 27313830, 8764640, 4221347130)
  | _ => (435240, 71337825, 23145850, 13987425465)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_288_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21420⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 21420⟩
private def bonds : List AQInterval := [⟨0, 309, 4, 1680712, 3485096, 235232892000, 233380738125, 0⟩, ⟨1, 175, 1, 3485097, 5601749, 164879825805, 164790214965, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (933075, 186932405, 67172710, 44350067575)
  | 1 => (210600, 27068670, 8718915, 4165695810)
  | _ => (933075, 186932405, 67172710, 44350067575)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_347_111_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31904⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 31904⟩
private def bonds : List AQInterval := [⟨0, 307, 4, 1811783, 3608561, 169837892000, 167992070275, 0⟩, ⟨1, 177, 1, 3608562, 5601749, 160175824335, 160086213495, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (929885, 185825475, 66937255, 43965962865)
  | 1 => (209520, 26824590, 8673190, 4110533730)
  | _ => (929885, 185825475, 66937255, 43965962865)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_346_111_54.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31875⟩
  | 1 => ⟨239, 75, 34, 3200000, 240892⟩
  | _ => ⟨384, 128, 62, 4200000, 31875⟩
private def bonds : List AQInterval := [⟨0, 331, 4, 1942854, 3665293, 380812780236, 378625137541, 0⟩, ⟨1, 215, 2, 3665294, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1102087, 234526944, 83666711, 59143606764)
  | 1 => (208440, 26581590, 8627465, 4055858730)
  | _ => (1102087, 234526944, 83666711, 59143606764)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_369_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71093⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | _ => ⟨384, 128, 62, 4200000, 71093⟩
private def bonds : List AQInterval := [⟨0, 332, 4, 2073925, 3589733, 306514780236, 304334160471, 0⟩, ⟨1, 213, 2, 3589734, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1098549, 233221422, 83391414, 58661869146)
  | 1 => (207360, 26339670, 8581740, 4001668650)
  | _ => (1098549, 233221422, 83391414, 58661869146)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_368_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31899⟩
  | 1 => ⟨239, 75, 34, 3200000, 240984⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31899⟩
private def bonds : List AQInterval := [⟨0, 328, 4, 2204996, 3349582, 212373581270, 210916870758, 0⟩, ⟨1, 207, 2, 3349583, 5515031, 0, 0, 0⟩, ⟨2, 232, 2, 5515032, 5601749, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_128_62, tailRank_128_62)
  | 1 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | 2 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_75_34, Koala7000.Anchor25QCert.UpperLow7040.tailRank_75_34)
  | _ => (baseRank_128_62, tailRank_128_62)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1354941, 302019585, 112370853, 79431072063)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (1354941, 302019585, 112370853, 79431072063)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_384_128_62.symm
  | 1, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | 2, _ => Koala7000.Anchor25QCert.UpperLow7040.groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1095011, 231919438, 83116117, 58182739034)
  | 1 => (206280, 26098830, 8536015, 3947961330)
  | 2 => (206280, 26098830, 8536015, 3947961330)
  | _ => (1095011, 231919438, 83116117, 58182739034)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_367_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 11 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 21440⟩
  | 1 => ⟨239, 75, 34, 3200000, 240890⟩
  | _ => ⟨384, 128, 62, 4200000, 21440⟩
private def bonds : List AQInterval := [⟨0, 329, 4, 2336067, 3925834, 126387030952, 124958171975, 0⟩, ⟨1, 218, 2, 3925835, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1091473, 230620992, 82840820, 57706209352)
  | 1 => (205200, 25859070, 8490290, 3894734610)
  | _ => (1091473, 230620992, 82840820, 57706209352)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_366_117_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240963⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2467138, 4065571, 40305015217, 40063660852, 0⟩, ⟨1, 216, 2, 4065572, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204120, 25620390, 8444565, 3841986330)
  | 1 => (204120, 25620390, 8444565, 3841986330)
  | _ => (204120, 25620390, 8444565, 3841986330)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240953⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2598209, 4110418, 40923164431, 40681733377, 0⟩, ⟨1, 217, 2, 4110419, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203040, 25382790, 8398840, 3789714330)
  | 1 => (203040, 25382790, 8398840, 3789714330)
  | _ => (203040, 25382790, 8398840, 3789714330)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 160712⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2729280, 3845376, 33695404650, 33454870290, 0⟩, ⟨1, 216, 2, 3845377, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201960, 25146270, 8353115, 3737916450)
  | 1 => (201960, 25146270, 8353115, 3737916450)
  | _ => (201960, 25146270, 8353115, 3737916450)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_218_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107252⟩
  | 2 => ⟨239, 75, 34, 3200000, 241320⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 2860351, 3371845, 23327404650, 23088156570, 0⟩, ⟨1, 210, 2, 3371846, 4811233, 0, 0, 0⟩, ⟨2, 207, 2, 4811234, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200880, 24910830, 8307390, 3686590530)
  | 1 => (200880, 24910830, 8307390, 3686590530)
  | 2 => (200880, 24910830, 8307390, 3686590530)
  | _ => (200880, 24910830, 8307390, 3686590530)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_29.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_217_64_29.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 11 5 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47836⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | _ => ⟨239, 75, 34, 3200000, 47836⟩
private def bonds : List AQInterval := [⟨0, 207, 2, 2991422, 5315435, 12959404650, 12721442850, 0⟩, ⟨1, 213, 2, 5315436, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199800, 24676470, 8261665, 3635734410)
  | 1 => (199800, 24676470, 8261665, 3635734410)
  | _ => (199800, 24676470, 8261665, 3635734410)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_29.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_216_64_29.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 11 5 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 47830⟩
  | _ => ⟨239, 75, 34, 3200000, 47830⟩
private def bonds : List AQInterval := [⟨0, 210, 2, 3122493, 5601749, 2591404650, 2354729130, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_64_29, Koala7000.Anchor25QCert.RegularTail7040.tailRank_64_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198720, 24443190, 8215940, 3585345930)
  | _ => (198720, 24443190, 8215940, 3585345930)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_215_64_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 3253564, 5601749, 54197866109, 53979187393, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262656, 37040880, 11573088, 6271777488)
  | _ => (262656, 37040880, 11573088, 6271777488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_249_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 2, 3384635, 5601749, 53165893954, 52854883129, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261440, 36738096, 11518352, 6196384272)
  | _ => (261440, 36738096, 11518352, 6196384272)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_248_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 243, 2, 3515706, 5601749, 43543331353, 43233514328, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_68_31, Koala7000.Anchor25QCert.UpperLow7040.tailRank_68_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260224, 36436528, 11463616, 6121595408)
  | _ => (260224, 36436528, 11463616, 6121595408)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_247_68_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 4620⟩
  | _ => ⟨360, 122, 59, 4100000, 4620⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3646777, 5601749, 233623898300, 232687501546, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (885225, 170663405, 63640885, 38817714375)
  | _ => (885225, 170663405, 63640885, 38817714375)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_332_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 21441⟩
  | _ => ⟨360, 122, 59, 4100000, 21441⟩
private def bonds : List AQInterval := [⟨0, 323, 3, 3777848, 5601749, 171053820811, 170132419541, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (882035, 169604325, 63405430, 38466099815)
  | _ => (882035, 169604325, 63405430, 38466099815)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_331_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 9799⟩
  | _ => ⟨360, 122, 59, 4100000, 9799⟩
private def bonds : List AQInterval := [⟨0, 322, 3, 3908919, 5601749, 165022732100, 164106396550, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878845, 168548435, 63169975, 38116600225)
  | _ => (878845, 168548435, 63169975, 38116600225)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_330_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31931⟩
  | _ => ⟨360, 122, 59, 4100000, 31931⟩
private def bonds : List AQInterval := [⟨0, 324, 3, 4039990, 5601749, 107647343410, 106741053548, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (875655, 167495735, 62934520, 37769209225)
  | _ => (875655, 167495735, 62934520, 37769209225)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_329_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71240⟩
  | _ => ⟨360, 122, 59, 4100000, 71240⟩
private def bonds : List AQInterval := [⟨0, 327, 3, 4171061, 5601749, 55331343410, 54430119268, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (872465, 166446225, 62699065, 37423920435)
  | _ => (872465, 166446225, 62699065, 37423920435)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_328_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71235⟩
  | _ => ⟨360, 122, 59, 4100000, 71235⟩
private def bonds : List AQInterval := [⟨0, 330, 3, 4302132, 5601749, 3015343410, 2119184988, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (869275, 165399905, 62463610, 37080727475)
  | _ => (869275, 165399905, 62463610, 37080727475)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_327_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 106614⟩
  | _ => ⟨360, 122, 59, 4100000, 106614⟩
private def bonds : List AQInterval := [⟨0, 332, 3, 4433203, 5601749, 12023020811, 11117018377, 0⟩]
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
  | 0 => (baseRank_111_54, tailRank_111_54)
  | _ => (baseRank_111_54, tailRank_111_54)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (866085, 164356775, 62228155, 36739623965)
  | _ => (866085, 164356775, 62228155, 36739623965)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_326_111_54.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47627⟩
  | _ => ⟨384, 128, 62, 4200000, 47627⟩
private def bonds : List AQInterval := [⟨0, 347, 3, 4564274, 5601749, 105765979439, 104715619071, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1031327, 209088724, 78160771, 49996213904)
  | _ => (1031327, 209088724, 78160771, 49996213904)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_349_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 2349⟩
  | _ => ⟨384, 128, 62, 4200000, 2349⟩
private def bonds : List AQInterval := [⟨0, 346, 3, 4695345, 5601749, 21425829697, 20403393912, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1027789, 207853962, 77885474, 49565281966)
  | _ => (1027789, 207853962, 77885474, 49565281966)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_348_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 348, 3, 4826416, 5601749, 33425204540, 32391647197, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1024251, 206622738, 77610177, 49136816014)
  | _ => (1024251, 206622738, 77610177, 49136816014)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_347_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9820⟩
  | _ => ⟨384, 128, 62, 4200000, 9820⟩
private def bonds : List AQInterval := [⟨0, 350, 3, 4957487, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_117_57, tailRank_117_57)
  | _ => (baseRank_117_57, tailRank_117_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => rank_eq_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1020713, 205395052, 77334880, 48710808972)
  | _ => (1020713, 205395052, 77334880, 48710808972)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_346_117_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 2, 5088558, 5601749, 32610441621, 32305319331, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (387855, 58306950, 20569510, 10401060150)
  | _ => (387855, 58306950, 20569510, 10401060150)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_261_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 2, 5219629, 5601749, 13304846082, 13003889910, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (386100, 57848895, 20474090, 10281507795)
  | _ => (386100, 57848895, 20474090, 10281507795)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_260_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 274, 2, 5350700, 5601749, 15618441621, 15315427401, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_82_38, Koala7000.Anchor25QCert.RegularTail7040.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 11) (b.u - 5)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384345, 57392595, 20378670, 10162869795)
  | _ => (384345, 57392595, 20378670, 10162869795)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 11) (b.u - 5)
  | 0, _ => groupStats_259_82_38.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 11 5 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 11 5 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 11 - 5 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 11 2601 2900 ≤ 5601749) (hReg : Regular d 11 5) : HasBook d 11 5 := by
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

end R11H5

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H1

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47567⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1415669, 3281749, 336901780236, 334718288176, 0⟩, ⟨1, 175, 1, 3281750, 5601749, 161020624335, 160930908687, 0⟩]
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099996, 236039648, 82867152, 60121339604)
  | 1 => (208560, 26967776, 8538992, 4183273072)
  | _ => (1099996, 236039648, 82867152, 60121339604)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_373_116_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71113⟩
  | 1 => ⟨239, 75, 34, 3200000, 240901⟩
  | _ => ⟨384, 128, 62, 4200000, 71113⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1546740, 3168623, 263800780236, 261624197961, 0⟩, ⟨1, 209, 2, 3168624, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1096515, 234741235, 82598525, 59637031555)
  | 1 => (207504, 26727008, 8494816, 4128377968)
  | _ => (1096515, 234741235, 82598525, 59637031555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_372_116_61.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240960⟩
  | 2 => ⟨239, 75, 34, 3200000, 47840⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 1677811, 2976658, 68524385870, 68351474902, 0⟩, ⟨1, 204, 2, 2976659, 5309553, 0, 0, 0⟩, ⟨2, 232, 2, 5309554, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206448, 26487296, 8450640, 4073963344)
  | 1 => (206448, 26487296, 8450640, 4073963344)
  | 2 => (206448, 26487296, 8450640, 4073963344)
  | _ => (206448, 26487296, 8450640, 4073963344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240839⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 1808882, 3527102, 60220380171, 60046236915, 0⟩, ⟨1, 216, 2, 3527103, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205392, 26248640, 8406464, 4020027088)
  | 1 => (205392, 26248640, 8406464, 4020027088)
  | _ => (205392, 26248640, 8406464, 4020027088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107208⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1939953, 3654657, 53729424099, 53486404269, 0⟩, ⟨1, 218, 2, 3654658, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204336, 26011040, 8362288, 3966567088)
  | 1 => (204336, 26011040, 8362288, 3966567088)
  | _ => (204336, 26011040, 8362288, 3966567088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71577⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 2071024, 3670788, 40106462473, 39865132741, 0⟩, ⟨1, 218, 2, 3670789, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203280, 25774496, 8318112, 3913581232)
  | 1 => (203280, 25774496, 8318112, 3913581232)
  | _ => (203280, 25774496, 8318112, 3913581232)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | 2 => ⟨239, 75, 34, 3200000, 241265⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2202095, 3408674, 36229804650, 35988955866, 0⟩, ⟨1, 211, 2, 3408675, 5557212, 0, 0, 0⟩, ⟨2, 218, 2, 5557213, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202224, 25539008, 8273936, 3861067408)
  | 1 => (202224, 25539008, 8273936, 3861067408)
  | 2 => (202224, 25539008, 8273936, 3861067408)
  | _ => (202224, 25539008, 8273936, 3861067408)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 47815⟩
  | 2 => ⟨239, 75, 34, 3200000, 241322⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2333166, 2974283, 26092204650, 25852613562, 0⟩, ⟨1, 212, 2, 2974284, 5091369, 0, 0, 0⟩, ⟨2, 210, 2, 5091370, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201168, 25304576, 8229760, 3809023504)
  | 1 => (201168, 25304576, 8229760, 3809023504)
  | 2 => (201168, 25304576, 8229760, 3809023504)
  | _ => (201168, 25304576, 8229760, 3809023504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_33.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107196⟩
  | 1 => ⟨239, 75, 34, 3200000, 241311⟩
  | _ => ⟨239, 75, 34, 3200000, 107196⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2464237, 5489272, 15954604650, 15716271258, 0⟩, ⟨1, 215, 2, 5489273, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200112, 25071200, 8185584, 3757447408)
  | 1 => (200112, 25071200, 8185584, 3757447408)
  | _ => (200112, 25071200, 8185584, 3757447408)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_33.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107191⟩
  | _ => ⟨239, 75, 34, 3200000, 107191⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2595308, 5601749, 5817004650, 5579928954, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199056, 24838880, 8141408, 3706337008)
  | _ => (199056, 24838880, 8141408, 3706337008)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_63_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2726379, 5601749, 40825830949, 40516351063, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262395, 37470125, 11440660, 6439828395)
  | _ => (262395, 37470125, 11440660, 6439828395)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_253_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 2857450, 5601749, 38262050461, 37952888644, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261205, 37169055, 11387705, 6363657685)
  | _ => (261205, 37169055, 11387705, 6363657685)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_252_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2988521, 5601749, 31402491901, 31094181099, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_35, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260015, 36869175, 11334750, 6288087925)
  | _ => (260015, 36869175, 11334750, 6288087925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 1 :=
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884352, 172071536, 63069160, 39571380016)
  | _ => (884352, 172071536, 63069160, 39571380016)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_336_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31909⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31909⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3250663, 5013672, 213755264716, 212807458976, 0⟩, ⟨1, 195, 1, 5013673, 5601749, 113990209638, 113900493990, 0⟩]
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881216, 171017840, 62839700, 39217338160)
  | 1 => (193776, 23693120, 7920528, 3457696528)
  | _ => (881216, 171017840, 62839700, 39217338160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_335_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31915⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31915⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5358398, 212430964716, 211483287207, 0⟩, ⟨1, 204, 1, 5358399, 5601749, 123958197969, 123862613073, 0⟩]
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878080, 169967280, 62610240, 38865400560)
  | 1 => (192720, 23467136, 7876352, 3409335952)
  | _ => (878080, 169967280, 62610240, 38865400560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_334_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71209⟩
private def bonds : List AQInterval := [⟨0, 321, 3, 3512805, 5590894, 156687375885, 155749530081, 0⟩, ⟨1, 205, 1, 5590895, 5601749, 108316599417, 108223529913, 0⟩]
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_33, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_33)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874944, 168919856, 62380780, 38515560944)
  | 1 => (191664, 23242208, 7832176, 3361426288)
  | _ => (874944, 168919856, 62380780, 38515560944)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_333_110_58.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_63_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 1 :=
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (871808, 167875568, 62151320, 38167813040)
  | _ => (871808, 167875568, 62151320, 38167813040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_332_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 1 :=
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (868672, 166834416, 61921860, 37822150576)
  | _ => (868672, 166834416, 61921860, 37822150576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_331_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 1 :=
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
  | 0 => (baseRank_110_58, tailRank_110_58)
  | _ => (baseRank_110_58, tailRank_110_58)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865536, 165796400, 61692400, 37478567280)
  | _ => (865536, 165796400, 61692400, 37478567280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_330_110_58.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 1 :=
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_353_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31917⟩
  | _ => ⟨384, 128, 62, 4200000, 31917⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4168160, 5601749, 79314366912, 78261533631, 0⟩]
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1026895, 209503985, 77225985, 50486213565)
  | _ => (1026895, 209503985, 77225985, 50486213565)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_352_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 1 :=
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023414, 208278673, 76957358, 50054903741)
  | _ => (1023414, 208278673, 76957358, 50054903741)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_351_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9818⟩
  | _ => ⟨384, 128, 62, 4200000, 9818⟩
private def bonds : List AQInterval := [⟨0, 344, 3, 4430302, 5601749, 14966179439, 13924401814, 0⟩]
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1019933, 207056842, 76688731, 49626041060)
  | _ => (1019933, 207056842, 76688731, 49626041060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_350_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 1 :=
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1016452, 205838492, 76420104, 49199618560)
  | _ => (1016452, 205838492, 76420104, 49199618560)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_349_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 1 :=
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
  | 0 => (baseRank_116_61, tailRank_116_61)
  | _ => (baseRank_116_61, tailRank_116_61)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1012971, 204623623, 76151477, 48775629279)
  | _ => (1012971, 204623623, 76151477, 48775629279)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_348_116_61.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4823515, 5601749, 39694857804, 39236481207, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384867, 58156532, 20224603, 10445027488)
  | _ => (384867, 58156532, 20224603, 10445027488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 4954586, 5601749, 23163657804, 22707332109, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383145, 57703646, 20131902, 10325918470)
  | _ => (383145, 57703646, 20131902, 10325918470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_262_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5085657, 5601749, 6632457804, 6178183011, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381423, 57252482, 20039201, 10207713502)
  | _ => (381423, 57252482, 20039201, 10207713502)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_261_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 5216728, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_42, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_42)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (379701, 56803040, 19946500, 10090409140)
  | _ => (379701, 56803040, 19946500, 10090409140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_260_81_42.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5347799, 5601749, 23202326831, 22852800091, 0⟩]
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
  | 0 => (baseRank_88_46, tailRank_88_46)
  | _ => (baseRank_88_46, tailRank_88_46)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 1)
  | 0, _ => rank_eq_88_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (447525, 68577300, 25498770, 12405214800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 1)
  | 0, _ => groupStats_264_88_46.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 1 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 1) : HasBook d 12 1 := by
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

end R12H1

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H2

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31862⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31862⟩
private def bonds : List AQInterval := [⟨0, 321, 4, 1284598, 3237966, 410002780236, 407812378391, 0⟩, ⟨1, 190, 1, 3237967, 5601749, 191961402324, 191859109716, 0⟩]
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103477, 237341542, 83135779, 60608247960)
  | 1 => (209616, 27209600, 8583168, 4238650768)
  | _ => (1103477, 237341542, 83135779, 60608247960)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_374_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47567⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1415669, 3281749, 336901780236, 334718288176, 0⟩, ⟨1, 175, 1, 3281750, 5601749, 161020624335, 160930908687, 0⟩]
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099996, 236039648, 82867152, 60121339604)
  | 1 => (208560, 26967776, 8538992, 4183273072)
  | _ => (1099996, 236039648, 82867152, 60121339604)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_373_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71113⟩
  | 1 => ⟨239, 75, 34, 3200000, 240901⟩
  | _ => ⟨384, 128, 62, 4200000, 71113⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1546740, 3168623, 263800780236, 261624197961, 0⟩, ⟨1, 209, 2, 3168624, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1096515, 234741235, 82598525, 59637031555)
  | 1 => (207504, 26727008, 8494816, 4128377968)
  | _ => (1096515, 234741235, 82598525, 59637031555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_372_116_60.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240960⟩
  | 2 => ⟨239, 75, 34, 3200000, 47840⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 1677811, 2976658, 68524385870, 68351474902, 0⟩, ⟨1, 204, 2, 2976659, 5309553, 0, 0, 0⟩, ⟨2, 232, 2, 5309554, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206448, 26487296, 8450640, 4073963344)
  | 1 => (206448, 26487296, 8450640, 4073963344)
  | 2 => (206448, 26487296, 8450640, 4073963344)
  | _ => (206448, 26487296, 8450640, 4073963344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240839⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 1808882, 3527102, 60220380171, 60046236915, 0⟩, ⟨1, 216, 2, 3527103, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205392, 26248640, 8406464, 4020027088)
  | 1 => (205392, 26248640, 8406464, 4020027088)
  | _ => (205392, 26248640, 8406464, 4020027088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107208⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1939953, 3654657, 53729424099, 53486404269, 0⟩, ⟨1, 218, 2, 3654658, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204336, 26011040, 8362288, 3966567088)
  | 1 => (204336, 26011040, 8362288, 3966567088)
  | _ => (204336, 26011040, 8362288, 3966567088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71577⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 2071024, 3670788, 40106462473, 39865132741, 0⟩, ⟨1, 218, 2, 3670789, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203280, 25774496, 8318112, 3913581232)
  | 1 => (203280, 25774496, 8318112, 3913581232)
  | _ => (203280, 25774496, 8318112, 3913581232)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | 2 => ⟨239, 75, 34, 3200000, 241265⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2202095, 3408674, 36229804650, 35988955866, 0⟩, ⟨1, 211, 2, 3408675, 5557212, 0, 0, 0⟩, ⟨2, 218, 2, 5557213, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202224, 25539008, 8273936, 3861067408)
  | 1 => (202224, 25539008, 8273936, 3861067408)
  | 2 => (202224, 25539008, 8273936, 3861067408)
  | _ => (202224, 25539008, 8273936, 3861067408)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 47815⟩
  | 2 => ⟨239, 75, 34, 3200000, 241322⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2333166, 2974283, 26092204650, 25852613562, 0⟩, ⟨1, 212, 2, 2974284, 5091369, 0, 0, 0⟩, ⟨2, 210, 2, 5091370, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201168, 25304576, 8229760, 3809023504)
  | 1 => (201168, 25304576, 8229760, 3809023504)
  | 2 => (201168, 25304576, 8229760, 3809023504)
  | _ => (201168, 25304576, 8229760, 3809023504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_32.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107196⟩
  | 1 => ⟨239, 75, 34, 3200000, 241311⟩
  | _ => ⟨239, 75, 34, 3200000, 107196⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2464237, 5489272, 15954604650, 15716271258, 0⟩, ⟨1, 215, 2, 5489273, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200112, 25071200, 8185584, 3757447408)
  | 1 => (200112, 25071200, 8185584, 3757447408)
  | _ => (200112, 25071200, 8185584, 3757447408)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_32.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107191⟩
  | _ => ⟨239, 75, 34, 3200000, 107191⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2595308, 5601749, 5817004650, 5579928954, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199056, 24838880, 8141408, 3706337008)
  | _ => (199056, 24838880, 8141408, 3706337008)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_63_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2726379, 5601749, 40825830949, 40516351063, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262395, 37470125, 11440660, 6439828395)
  | _ => (262395, 37470125, 11440660, 6439828395)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_253_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 2857450, 5601749, 38262050461, 37952888644, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261205, 37169055, 11387705, 6363657685)
  | _ => (261205, 37169055, 11387705, 6363657685)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_252_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2988521, 5601749, 31402491901, 31094181099, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_67_34, Koala7000.Anchor25QCert.RegularTail7040.tailRank_67_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260015, 36869175, 11334750, 6288087925)
  | _ => (260015, 36869175, 11334750, 6288087925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 2 :=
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884352, 172071536, 63069160, 39571380016)
  | _ => (884352, 172071536, 63069160, 39571380016)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_336_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31909⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31909⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3250663, 5013672, 213755264716, 212807458976, 0⟩, ⟨1, 195, 1, 5013673, 5601749, 113990209638, 113900493990, 0⟩]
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881216, 171017840, 62839700, 39217338160)
  | 1 => (193776, 23693120, 7920528, 3457696528)
  | _ => (881216, 171017840, 62839700, 39217338160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_335_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31915⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31915⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5358398, 212430964716, 211483287207, 0⟩, ⟨1, 204, 1, 5358399, 5601749, 123958197969, 123862613073, 0⟩]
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878080, 169967280, 62610240, 38865400560)
  | 1 => (192720, 23467136, 7876352, 3409335952)
  | _ => (878080, 169967280, 62610240, 38865400560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_334_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71209⟩
private def bonds : List AQInterval := [⟨0, 321, 3, 3512805, 5590894, 156687375885, 155749530081, 0⟩, ⟨1, 205, 1, 5590895, 5601749, 108316599417, 108223529913, 0⟩]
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_32, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_32)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874944, 168919856, 62380780, 38515560944)
  | 1 => (191664, 23242208, 7832176, 3361426288)
  | _ => (874944, 168919856, 62380780, 38515560944)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_333_110_57.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_63_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 2 :=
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (871808, 167875568, 62151320, 38167813040)
  | _ => (871808, 167875568, 62151320, 38167813040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_332_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 2 :=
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (868672, 166834416, 61921860, 37822150576)
  | _ => (868672, 166834416, 61921860, 37822150576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_331_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 2 :=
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
  | 0 => (baseRank_110_57, tailRank_110_57)
  | _ => (baseRank_110_57, tailRank_110_57)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865536, 165796400, 61692400, 37478567280)
  | _ => (865536, 165796400, 61692400, 37478567280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_330_110_57.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 2 :=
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_353_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31917⟩
  | _ => ⟨384, 128, 62, 4200000, 31917⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4168160, 5601749, 79314366912, 78261533631, 0⟩]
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1026895, 209503985, 77225985, 50486213565)
  | _ => (1026895, 209503985, 77225985, 50486213565)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_352_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 2 :=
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023414, 208278673, 76957358, 50054903741)
  | _ => (1023414, 208278673, 76957358, 50054903741)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_351_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9818⟩
  | _ => ⟨384, 128, 62, 4200000, 9818⟩
private def bonds : List AQInterval := [⟨0, 344, 3, 4430302, 5601749, 14966179439, 13924401814, 0⟩]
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1019933, 207056842, 76688731, 49626041060)
  | _ => (1019933, 207056842, 76688731, 49626041060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_350_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 2 :=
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1016452, 205838492, 76420104, 49199618560)
  | _ => (1016452, 205838492, 76420104, 49199618560)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_349_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 2 :=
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
  | 0 => (baseRank_116_60, tailRank_116_60)
  | _ => (baseRank_116_60, tailRank_116_60)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1012971, 204623623, 76151477, 48775629279)
  | _ => (1012971, 204623623, 76151477, 48775629279)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_348_116_60.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4823515, 5601749, 39694857804, 39236481207, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384867, 58156532, 20224603, 10445027488)
  | _ => (384867, 58156532, 20224603, 10445027488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 4954586, 5601749, 23163657804, 22707332109, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383145, 57703646, 20131902, 10325918470)
  | _ => (383145, 57703646, 20131902, 10325918470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_262_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5085657, 5601749, 6632457804, 6178183011, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381423, 57252482, 20039201, 10207713502)
  | _ => (381423, 57252482, 20039201, 10207713502)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_261_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 5216728, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_41, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_41)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (379701, 56803040, 19946500, 10090409140)
  | _ => (379701, 56803040, 19946500, 10090409140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_260_81_41.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5347799, 5601749, 23202326831, 22852800091, 0⟩]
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
  | 0 => (baseRank_88_45, tailRank_88_45)
  | _ => (baseRank_88_45, tailRank_88_45)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 2)
  | 0, _ => rank_eq_88_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (447525, 68577300, 25498770, 12405214800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 2)
  | 0, _ => groupStats_264_88_45.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 2 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 2) : HasBook d 12 2 := by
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

end R12H2

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece5

section BundlePiece6

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.W11Regular7040

namespace R12H3

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71142⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨360, 122, 59, 4100000, 71142⟩
private def bonds : List AQInterval := [⟨0, 299, 4, 1153527, 3136411, 200731392000, 198882578880, 0⟩, ⟨1, 188, 1, 3136412, 5601749, 196627003782, 196524711174, 0⟩]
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (931392, 188253296, 66511060, 45138783536)
  | 1 => (210672, 27452480, 8627344, 4294513168)
  | _ => (931392, 188253296, 66511060, 45138783536)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_351_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_230_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 9 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31862⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 31862⟩
private def bonds : List AQInterval := [⟨0, 321, 4, 1284598, 3237966, 410002780236, 407812378391, 0⟩, ⟨1, 190, 1, 3237967, 5601749, 191961402324, 191859109716, 0⟩]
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1103477, 237341542, 83135779, 60608247960)
  | 1 => (209616, 27209600, 8583168, 4238650768)
  | _ => (1103477, 237341542, 83135779, 60608247960)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_374_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_229_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 10 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 47567⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨384, 128, 62, 4200000, 47567⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1415669, 3281749, 336901780236, 334718288176, 0⟩, ⟨1, 175, 1, 3281750, 5601749, 161020624335, 160930908687, 0⟩]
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1099996, 236039648, 82867152, 60121339604)
  | 1 => (208560, 26967776, 8538992, 4183273072)
  | _ => (1099996, 236039648, 82867152, 60121339604)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_373_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_228_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 11 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 71113⟩
  | 1 => ⟨239, 75, 34, 3200000, 240901⟩
  | _ => ⟨384, 128, 62, 4200000, 71113⟩
private def bonds : List AQInterval := [⟨0, 317, 4, 1546740, 3168623, 263800780236, 261624197961, 0⟩, ⟨1, 209, 2, 3168624, 5601749, 0, 0, 0⟩]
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1096515, 234741235, 82598525, 59637031555)
  | 1 => (207504, 26727008, 8494816, 4128377968)
  | _ => (1096515, 234741235, 82598525, 59637031555)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_372_116_59.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_227_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 12 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240960⟩
  | 2 => ⟨239, 75, 34, 3200000, 47840⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 2, 1677811, 2976658, 68524385870, 68351474902, 0⟩, ⟨1, 204, 2, 2976659, 5309553, 0, 0, 0⟩, ⟨2, 232, 2, 5309554, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206448, 26487296, 8450640, 4073963344)
  | 1 => (206448, 26487296, 8450640, 4073963344)
  | 2 => (206448, 26487296, 8450640, 4073963344)
  | _ => (206448, 26487296, 8450640, 4073963344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_226_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 13 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 12 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240839⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 1808882, 3527102, 60220380171, 60046236915, 0⟩, ⟨1, 216, 2, 3527103, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (205392, 26248640, 8406464, 4020027088)
  | 1 => (205392, 26248640, 8406464, 4020027088)
  | _ => (205392, 26248640, 8406464, 4020027088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_225_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 14 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 107208⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 1939953, 3654657, 53729424099, 53486404269, 0⟩, ⟨1, 218, 2, 3654658, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (204336, 26011040, 8362288, 3966567088)
  | 1 => (204336, 26011040, 8362288, 3966567088)
  | _ => (204336, 26011040, 8362288, 3966567088)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_224_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 15 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 71577⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 202, 2, 2071024, 3670788, 40106462473, 39865132741, 0⟩, ⟨1, 218, 2, 3670789, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (203280, 25774496, 8318112, 3913581232)
  | 1 => (203280, 25774496, 8318112, 3913581232)
  | _ => (203280, 25774496, 8318112, 3913581232)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_223_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 16 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 240915⟩
  | 2 => ⟨239, 75, 34, 3200000, 241265⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2202095, 3408674, 36229804650, 35988955866, 0⟩, ⟨1, 211, 2, 3408675, 5557212, 0, 0, 0⟩, ⟨2, 218, 2, 5557213, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (202224, 25539008, 8273936, 3861067408)
  | 1 => (202224, 25539008, 8273936, 3861067408)
  | 2 => (202224, 25539008, 8273936, 3861067408)
  | _ => (202224, 25539008, 8273936, 3861067408)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_222_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 17 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 12 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 47815⟩
  | 2 => ⟨239, 75, 34, 3200000, 241322⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 2333166, 2974283, 26092204650, 25852613562, 0⟩, ⟨1, 212, 2, 2974284, 5091369, 0, 0, 0⟩, ⟨2, 210, 2, 5091370, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 2 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (201168, 25304576, 8229760, 3809023504)
  | 1 => (201168, 25304576, 8229760, 3809023504)
  | 2 => (201168, 25304576, 8229760, 3809023504)
  | _ => (201168, 25304576, 8229760, 3809023504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_31.symm
  | 2, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_221_63_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 5601749 (384, 128, 62, 4200000) 18 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 12 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107196⟩
  | 1 => ⟨239, 75, 34, 3200000, 241311⟩
  | _ => ⟨239, 75, 34, 3200000, 107196⟩
private def bonds : List AQInterval := [⟨0, 206, 2, 2464237, 5489272, 15954604650, 15716271258, 0⟩, ⟨1, 215, 2, 5489273, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (200112, 25071200, 8185584, 3757447408)
  | 1 => (200112, 25071200, 8185584, 3757447408)
  | _ => (200112, 25071200, 8185584, 3757447408)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_31.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_220_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 19 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 107191⟩
  | _ => ⟨239, 75, 34, 3200000, 107191⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 2595308, 5601749, 5817004650, 5579928954, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (199056, 24838880, 8141408, 3706337008)
  | _ => (199056, 24838880, 8141408, 3706337008)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_219_63_31.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 20 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 237, 2, 2726379, 5601749, 40825830949, 40516351063, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262395, 37470125, 11440660, 6439828395)
  | _ => (262395, 37470125, 11440660, 6439828395)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_253_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 21 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 2, 2857450, 5601749, 38262050461, 37952888644, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (261205, 37169055, 11387705, 6363657685)
  | _ => (261205, 37169055, 11387705, 6363657685)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_252_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 22 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 3200000, 2353⟩
  | _ => ⟨274, 79, 36, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 2, 2988521, 5601749, 31402491901, 31094181099, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_67_33, Koala7000.Anchor25QCert.UpperLow7040.tailRank_67_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260015, 36869175, 11334750, 6288087925)
  | _ => (260015, 36869175, 11334750, 6288087925)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_251_67_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 23 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 12 3 :=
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (884352, 172071536, 63069160, 39571380016)
  | _ => (884352, 172071536, 63069160, 39571380016)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_336_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 24 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31909⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31909⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3250663, 5013672, 213755264716, 212807458976, 0⟩, ⟨1, 195, 1, 5013673, 5601749, 113990209638, 113900493990, 0⟩]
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881216, 171017840, 62839700, 39217338160)
  | 1 => (193776, 23693120, 7920528, 3457696528)
  | _ => (881216, 171017840, 62839700, 39217338160)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_335_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_214_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 25 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 31915⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 31915⟩
private def bonds : List AQInterval := [⟨0, 319, 3, 3381734, 5358398, 212430964716, 211483287207, 0⟩, ⟨1, 204, 1, 5358399, 5601749, 123958197969, 123862613073, 0⟩]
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (878080, 169967280, 62610240, 38865400560)
  | 1 => (192720, 23467136, 7876352, 3409335952)
  | _ => (878080, 169967280, 62610240, 38865400560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_334_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_213_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 26 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 12 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨360, 122, 59, 4100000, 71209⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨360, 122, 59, 4100000, 71209⟩
private def bonds : List AQInterval := [⟨0, 321, 3, 3512805, 5590894, 156687375885, 155749530081, 0⟩, ⟨1, 205, 1, 5590895, 5601749, 108316599417, 108223529913, 0⟩]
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | 1 => (Koala7000.Anchor25QCert.RegularTail7040.baseRank_63_31, Koala7000.Anchor25QCert.RegularTail7040.tailRank_63_31)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.rank_eq_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (874944, 168919856, 62380780, 38515560944)
  | 1 => (191664, 23242208, 7832176, 3361426288)
  | _ => (874944, 168919856, 62380780, 38515560944)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_333_110_56.symm
  | 1, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_212_63_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 5601749 (384, 128, 62, 4200000) 27 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 12 3 :=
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (871808, 167875568, 62151320, 38167813040)
  | _ => (871808, 167875568, 62151320, 38167813040)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_332_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 28 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 12 3 :=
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (868672, 166834416, 61921860, 37822150576)
  | _ => (868672, 166834416, 61921860, 37822150576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_331_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 29 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 12 3 :=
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
  | 0 => (baseRank_110_56, tailRank_110_56)
  | _ => (baseRank_110_56, tailRank_110_56)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (865536, 165796400, 61692400, 37478567280)
  | _ => (865536, 165796400, 61692400, 37478567280)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_330_110_56.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 30 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 12 3 :=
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1030376, 210732778, 77494612, 50919977494)
  | _ => (1030376, 210732778, 77494612, 50919977494)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_353_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 31 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 31917⟩
  | _ => ⟨384, 128, 62, 4200000, 31917⟩
private def bonds : List AQInterval := [⟨0, 342, 3, 4168160, 5601749, 79314366912, 78261533631, 0⟩]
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1026895, 209503985, 77225985, 50486213565)
  | _ => (1026895, 209503985, 77225985, 50486213565)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_352_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 32 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 12 3 :=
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1023414, 208278673, 76957358, 50054903741)
  | _ => (1023414, 208278673, 76957358, 50054903741)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_351_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 33 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨384, 128, 62, 4200000, 9818⟩
  | _ => ⟨384, 128, 62, 4200000, 9818⟩
private def bonds : List AQInterval := [⟨0, 344, 3, 4430302, 5601749, 14966179439, 13924401814, 0⟩]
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1019933, 207056842, 76688731, 49626041060)
  | _ => (1019933, 207056842, 76688731, 49626041060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_350_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 34 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 34 12 3 :=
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1016452, 205838492, 76420104, 49199618560)
  | _ => (1016452, 205838492, 76420104, 49199618560)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_349_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 35 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 35 12 3 :=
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
  | 0 => (baseRank_116_59, tailRank_116_59)
  | _ => (baseRank_116_59, tailRank_116_59)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (1012971, 204623623, 76151477, 48775629279)
  | _ => (1012971, 204623623, 76151477, 48775629279)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_348_116_59.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 36 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 36 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 2, 4823515, 5601749, 39694857804, 39236481207, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (384867, 58156532, 20224603, 10445027488)
  | _ => (384867, 58156532, 20224603, 10445027488)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_263_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 37 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 37 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 4954586, 5601749, 23163657804, 22707332109, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383145, 57703646, 20131902, 10325918470)
  | _ => (383145, 57703646, 20131902, 10325918470)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.RegularTail7040.groupStats_262_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 38 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 38 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5085657, 5601749, 6632457804, 6178183011, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (381423, 57252482, 20039201, 10207713502)
  | _ => (381423, 57252482, 20039201, 10207713502)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_261_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 39 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 39 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 281, 2, 5216728, 5601749, 0, 0, 0⟩]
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
  | 0 => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
  | _ => (Koala7000.Anchor25QCert.UpperLow7040.baseRank_81_40, Koala7000.Anchor25QCert.UpperLow7040.tailRank_81_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.UpperLow7040.rank_eq_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (379701, 56803040, 19946500, 10090409140)
  | _ => (379701, 56803040, 19946500, 10090409140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_260_81_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 40 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 40 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5347799, 5601749, 23202326831, 22852800091, 0⟩]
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
  | 0 => (baseRank_88_44, tailRank_88_44)
  | _ => (baseRank_88_44, tailRank_88_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 12) (b.u - 3)
  | 0, _ => rank_eq_88_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (447525, 68577300, 25498770, 12405214800)
  | _ => (447525, 68577300, 25498770, 12405214800)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 12) (b.u - 3)
  | 0, _ => groupStats_264_88_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 5601749 (384, 128, 62, 4200000) 41 12 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 41 12 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p41

theorem choose (d : Nat) (hd : 12 - 3 ≤ d) (hdHi : d ≤ 41)
    (hLive : lamStartExact d 12 2601 2900 ≤ 5601749) (hReg : Regular d 12 3) : HasBook d 12 3 := by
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

end R12H3

end Koala7000.Anchor25QCert.W11Regular7040

end BundlePiece6
