import ProximityPrize.SubmissionLower.HighRegular7045Bundle003
import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle000
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle001
import ProximityPrize.SubmissionLower.MiddleHighRegularCache7045Bundle002
import ProximityPrize.SubmissionLower.Packed7045Independent_317c0e185d455fb3_0Bundle000

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegular7045R9H3

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 245, 4, 769017, 1889098, 99199298068, 96122009910, 0⟩, ⟨0, 249, 3, 1889099, 3481216, 121447740608, 120076841807, 0⟩, ⟨0, 243, 2, 3481217, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (466785, 78135135, 25466740, 15640737195)
  | _ => (466785, 78135135, 25466740, 15640737195)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_294_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 6 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 6 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 4, 900088, 2149302, 70548240922, 68344519565, 0⟩, ⟨0, 233, 2, 2149303, 4231835, 278898902486, 277901619504, 0⟩, ⟨0, 244, 2, 4231836, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (464940, 77592705, 25363830, 15481262775)
  | _ => (464940, 77592705, 25363830, 15481262775)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_293_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 7 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 7 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 254, 4, 1031159, 2332989, 47360359398, 45665313245, 0⟩, ⟨0, 236, 2, 2332990, 4597694, 250674879699, 249964644105, 0⟩, ⟨0, 248, 2, 4597695, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463095, 77052120, 25260920, 15322871370)
  | _ => (463095, 77052120, 25260920, 15322871370)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_292_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 8 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 8 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 4, 1162230, 2481435, 23345547800, 21983192852, 0⟩, ⟨0, 238, 2, 2481436, 4759177, 240007084558, 239307020441, 0⟩, ⟨0, 250, 2, 4759178, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461250, 76513380, 25158010, 15165559290)
  | _ => (461250, 76513380, 25158010, 15165559290)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_291_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 9 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 9 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 261, 4, 1293301, 2608952, 8836502281, 7714148614, 0⟩, ⟨0, 239, 2, 2608953, 4827478, 228597208618, 227920689400, 0⟩, ⟨0, 250, 2, 4827479, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (459405, 75976485, 25055100, 15009322845)
  | _ => (459405, 75976485, 25055100, 15009322845)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_290_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 10 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 10 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 1424372, 3368356, 59071001481, 57851030534, 0⟩, ⟨0, 224, 2, 3368357, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (295868, 43944473, 13458679, 7851858357)
  | _ => (295868, 43944473, 13458679, 7851858357)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_263_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 11 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 11 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 1555443, 3608355, 45607592082, 44645915438, 0⟩, ⟨0, 225, 2, 3608356, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294576, 43604677, 13398686, 7762492009)
  | _ => (294576, 43604677, 13398686, 7762492009)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 12 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 12 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 1686514, 3785708, 33036116016, 32250471947, 0⟩, ⟨0, 226, 2, 3785709, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293284, 43266173, 13338693, 7673803961)
  | _ => (293284, 43266173, 13338693, 7673803961)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_261_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 13 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 13 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1817585, 3931448, 22787740886, 22129605967, 0⟩, ⟨0, 227, 2, 3931449, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (291992, 42928961, 13278700, 7585791629)
  | _ => (291992, 42928961, 13278700, 7585791629)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_260_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 14 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 14 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 240, 3, 1948656, 4056996, 10325948155, 9764930422, 0⟩, ⟨0, 228, 2, 4056997, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290700, 42593041, 13218707, 7498452429)
  | _ => (290700, 42593041, 13218707, 7498452429)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_259_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 15 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 15 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 3, 2079727, 4147170, 0, 0, 0⟩, ⟨0, 228, 2, 4147171, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289408, 42258413, 13158714, 7411783777)
  | _ => (289408, 42258413, 13158714, 7411783777)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 16 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 16 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 2210798, 4145162, 81752229, 0, 0⟩, ⟨0, 229, 2, 4145163, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288116, 41925077, 13098721, 7325783089)
  | _ => (288116, 41925077, 13098721, 7325783089)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_257_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 17 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 17 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 242, 3, 2341869, 3177983, 0, 0, 0⟩, ⟨0, 224, 2, 3177984, 5880780, 79742306507, 78864373744, 0⟩, ⟨0, 243, 2, 5880781, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (286824, 41593033, 13038728, 7240447781)
  | _ => (286824, 41593033, 13038728, 7240447781)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_256_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 18 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 18 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2472940, 3789903, 38045701264, 37118357873, 0⟩, ⟨0, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 19 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 19 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 2604011, 3964107, 22367421649, 21482370197, 0⟩, ⟨0, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨0, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 20 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 20 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 2735082, 4103007, 5354991910, 4628573843, 0⟩, ⟨0, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨0, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_263_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 21 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 21 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2866153, 4143038, 0, 0, 0⟩, ⟨0, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 22 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 22 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 272, 3, 2997224, 4085540, 53941507550, 51082836141, 0⟩, ⟨0, 256, 2, 4085541, 6083023, 121966343466, 120939081189, 0⟩, ⟨0, 264, 2, 6083024, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (435420, 69164745, 23717270, 13074452895)
  | _ => (435420, 69164745, 23717270, 13074452895)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_277_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 23 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 23 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 275, 3, 3128295, 4387984, 21666460029, 20808493913, 0⟩, ⟨0, 263, 2, 4387985, 6768496, 96094927585, 95318553626, 0⟩, ⟨0, 272, 2, 6768497, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (433575, 68653680, 23614360, 12932887890)
  | _ => (433575, 68653680, 23614360, 12932887890)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_276_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 24 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 24 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 3, 3259366, 4535118, 7589121848, 6390511971, 0⟩, ⟨0, 264, 2, 4535119, 6950000, 62859799627, 62223873160, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (431730, 68144460, 23511450, 12792343170)
  | _ => (431730, 68144460, 23511450, 12792343170)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 25 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 25 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 3390437, 4631502, 3466630017, 2606509107, 0⟩, ⟨0, 263, 2, 4631503, 6950000, 31261279226, 30685581690, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (429885, 67637085, 23408540, 12652815045)
  | _ => (429885, 67637085, 23408540, 12652815045)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 26 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 26 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 282, 3, 3521508, 4455842, 0, 0, 0⟩, ⟨0, 261, 2, 4455843, 6493010, 91953880200, 91171783666, 0⟩, ⟨0, 269, 2, 6493011, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428040, 67131555, 23305630, 12514299825)
  | _ => (428040, 67131555, 23305630, 12514299825)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_273_84_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 27 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 27 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3652579, 5034353, 11280620094, 10278358283, 0⟩, ⟨0, 265, 2, 5034354, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (502200, 80590320, 29590290, 15285148200)
  | _ => (502200, 80590320, 29590290, 15285148200)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_277_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 28 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 28 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 3783650, 5142612, 5513244483, 4502318885, 0⟩, ⟨0, 265, 2, 5142613, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500040, 79992000, 29459670, 15119413560)
  | _ => (500040, 79992000, 29459670, 15119413560)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_276_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 29 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 29 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 297, 3, 3914721, 5131305, 0, 0, 0⟩, ⟨0, 266, 2, 5131306, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (497880, 79395840, 29329050, 14954873400)
  | _ => (497880, 79395840, 29329050, 14954873400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 30 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 30 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4045792, 4442323, 0, 0, 0⟩, ⟨1, 241, 2, 4442324, 6864090, 27328502429, 26826445698, 0⟩, ⟨2, 262, 2, 6864091, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_33)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (495720, 78801840, 29198430, 14791523400)
  | 1 => (270028, 37394033, 12258819, 6190462637)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (495720, 78801840, 29198430, 14791523400)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_243_70_33.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_253_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 6950000 (466, 148, 74, 2350000) 31 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 31 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨217, 80, 36, 2350000, 2297⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 3, 4176863, 4312908, 0, 0, 0⟩, ⟨1, 210, 2, 4312909, 6790027, 0, 0, 0⟩, ⟨2, 261, 2, 6790028, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_33)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493560, 78210000, 29067810, 14629359240)
  | 1 => (199563, 21854027, 9096666, 2792017865)
  | 2 => (350140, 50808840, 17934220, 8750553740)
  | _ => (493560, 78210000, 29067810, 14629359240)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_273_91_44.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_185_71_33.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_252_79_40.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 6950000 (466, 148, 74, 2350000) 32 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 32 9 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 211, 2, 4307934, 6640627, 0, 0, 0⟩, ⟨1, 260, 2, 6640628, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_33)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_33, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198237, 21608717, 9034259, 2746635515)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (198237, 21608717, 9034259, 2746635515)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_184_71_33.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_251_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 33 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 33 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 216, 2, 4439005, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220320, 24722520, 10471350, 3230361240)
  | _ => (220320, 24722520, 10471350, 3230361240)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_189_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 34 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 34 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4570076, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218880, 24450360, 10400640, 3178923000)
  | _ => (218880, 24450360, 10400640, 3178923000)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_188_74_35.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 35 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 35 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4701147, 5391684, 0, 0, 0⟩, ⟨1, 257, 2, 5391685, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (217440, 24179640, 10329930, 3128027640)
  | 1 => (343580, 49165560, 17589820, 8338903900)
  | _ => (217440, 24179640, 10329930, 3128027640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_187_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_248_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 36 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 36 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 220, 2, 4832218, 5031272, 0, 0, 0⟩, ⟨1, 259, 2, 5031273, 6707568, 47117713733, 46176334693, 0⟩, ⟨1, 260, 2, 6707569, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_35, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_35)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216000, 23910360, 10259220, 3077672280)
  | 1 => (341940, 48758840, 17503720, 8238037340)
  | _ => (216000, 23910360, 10259220, 3077672280)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_186_74_35.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_247_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 37 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 37 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 43, 2350000, 1715⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 43, 2350000, 1715⟩
private def bonds : List AQInterval := [⟨0, 254, 2, 4963289, 6843572, 65643930539, 63611042717, 0⟩, ⟨1, 262, 2, 6843573, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_40)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (345548, 47599237, 18310026, 7713581617)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (345548, 47599237, 18310026, 7713581617)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_236_82_40.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_246_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 38 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 38 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 258, 2, 5094360, 6426489, 44961011958, 43645030233, 0⟩, ⟨1, 260, 2, 6426490, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343200, 47102440, 18166580, 7602395240)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (343200, 47102440, 18166580, 7602395240)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_235_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_245_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 39 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 39 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 261, 2, 5225431, 6698940, 30805881544, 30162339488, 0⟩, ⟨1, 261, 2, 6698941, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (341440, 46688840, 18070760, 7505199240)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (341440, 46688840, 18070760, 7505199240)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_234_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_244_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 40 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 40 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 264, 2, 5356502, 6918751, 22032619493, 21466133505, 0⟩, ⟨1, 263, 2, 6918752, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_39)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (339680, 46277000, 17974940, 7408828680)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (339680, 46277000, 17974940, 7408828680)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_233_82_39.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_243_79_40.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 41 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 41 9 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 2, 5487573, 6950000, 8371238900, 7924101262, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_242_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 42 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 42 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 2, 5618644, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_40, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_40)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (332100, 46352960, 16987120, 7649770980)
  | _ => (332100, 46352960, 16987120, 7649770980)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_241_79_40.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 43 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 43 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 2, 5749715, 6950000, 60130311467, 59015731530, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_44, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_44)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (467640, 71276400, 27500370, 12774312360)
  | _ => (467640, 71276400, 27500370, 12774312360)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_261_91_44.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 44 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 44 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5880786, 6950000, 22309405726, 22195743470, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (118320, 10384025, 4687550, 1054053125)
  | _ => (118320, 10384025, 4687550, 1054053125)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_146_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 45 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 45 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6011857, 6950000, 17912810855, 17842637123, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117300, 10235105, 4645635, 1032310805)
  | _ => (117300, 10235105, 4645635, 1032310805)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_145_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 46 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 46 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6142928, 6950000, 5742171017, 5696973060, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116280, 10087205, 4603720, 1010865305)
  | _ => (116280, 10087205, 4603720, 1010865305)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_144_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 47 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 47 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6273999, 6950000, 4268231340, 4281706888, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115260, 9940325, 4561805, 989714585)
  | _ => (115260, 9940325, 4561805, 989714585)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_143_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 48 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 48 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6405070, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114240, 9794465, 4519890, 968856605)
  | _ => (114240, 9794465, 4519890, 968856605)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_142_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 49 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 49 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6536141, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_29, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113220, 9649625, 4477975, 948289325)
  | _ => (113220, 9649625, 4477975, 948289325)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 3)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_141_62_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 50 9 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 50 9 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900)
    (hdl : 6 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(3 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 9 3 (tierBankHi d 9 3) := by
  interval_cases d
  · obtain ⟨count, book, intervals, valid, checked⟩ := p6.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p7.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p8.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p9.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p10.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p11.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p12.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p13.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p14.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p15.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p16.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p17.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p18.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p19.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p20.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p21.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p22.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p23.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p24.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p25.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p26.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p27.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p28.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p29.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p30.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p31.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p32.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p33.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p34.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p35.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p36.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p37.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p38.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p39.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p40.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p41.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p42.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p43.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p44.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p45.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p46.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p47.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p48.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p49.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p50.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.HighRegular7045R9H3

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.HighRegular7045R9H4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 637946, 1045114, 0, 0, 0⟩, ⟨0, 215, 3, 1045115, 3008062, 70028634585, 68770322407, 0⟩, ⟨0, 218, 2, 3008063, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (302445, 45831786, 13738747, 8369891244)
  | _ => (302445, 45831786, 13738747, 8369891244)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_269_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 5 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 5 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 4, 769017, 2031932, 74763281697, 73012336789, 0⟩, ⟨0, 233, 2, 2031933, 4268338, 282801477548, 282051156694, 0⟩, ⟨0, 244, 2, 4268339, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (465520, 77922620, 25363020, 15598286740)
  | _ => (465520, 77922620, 25363020, 15598286740)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_294_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 6 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 6 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 251, 4, 900088, 2215440, 51667553164, 50175726000, 0⟩, ⟨0, 236, 2, 2215441, 4606822, 258400631321, 257774677376, 0⟩, ⟨0, 248, 2, 4606823, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463680, 77381660, 25260520, 15439244500)
  | _ => (463680, 77381660, 25260520, 15439244500)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_293_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 7 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 7 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 4, 1031159, 2374198, 32512508903, 31151668304, 0⟩, ⟨0, 238, 2, 2374199, 4797633, 241991146238, 241369173119, 0⟩, ⟨0, 250, 2, 4797634, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (461840, 76842540, 25158020, 15281282340)
  | _ => (461840, 76842540, 25158020, 15281282340)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_292_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 8 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 8 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 4, 1162230, 2502313, 11810645865, 10455195706, 0⟩, ⟨0, 239, 2, 2502314, 4864676, 230885125536, 230274634292, 0⟩, ⟨0, 251, 2, 4864677, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (460000, 76305260, 25055520, 15124396580)
  | _ => (460000, 76305260, 25055520, 15124396580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_291_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 9 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 9 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 226, 3, 1293301, 3277994, 58147739665, 56706924298, 0⟩, ⟨0, 224, 2, 3277995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296010, 44113641, 13440482, 7911133659)
  | _ => (296010, 44113641, 13440482, 7911133659)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 10 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 10 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 230, 3, 1424372, 3527342, 43987879259, 42927940598, 0⟩, ⟨0, 225, 2, 3527343, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (294723, 43773873, 13380829, 7821434907)
  | _ => (294723, 43773873, 13380829, 7821434907)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_263_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 11 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 11 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 1555443, 3703227, 31582025923, 30644792012, 0⟩, ⟨0, 226, 2, 3703228, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (293436, 43435392, 13321176, 7732414404)
  | _ => (293436, 43435392, 13321176, 7732414404)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 12 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 12 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 235, 3, 1686514, 3841477, 18130384774, 17347843980, 0⟩, ⟨0, 227, 2, 3841478, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (292149, 43098198, 13261523, 7644069576)
  | _ => (292149, 43098198, 13261523, 7644069576)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_261_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 13 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 13 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 1817585, 3958123, 10295649947, 9640115817, 0⟩, ⟨0, 227, 2, 3958124, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (290862, 42762291, 13201870, 7556397849)
  | _ => (290862, 42762291, 13201870, 7556397849)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_260_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 14 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 14 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 1948656, 4056566, 3317199202, 2758552517, 0⟩, ⟨0, 228, 2, 4056567, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (289575, 42427671, 13142217, 7469396649)
  | _ => (289575, 42427671, 13142217, 7469396649)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_259_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 15 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 15 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 244, 3, 2079727, 4063589, 0, 0, 0⟩, ⟨0, 229, 2, 4063590, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (288288, 42094338, 13082564, 7383063402)
  | _ => (288288, 42094338, 13082564, 7383063402)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_258_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 16 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 16 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨274, 79, 36, 2350000, 2353⟩
  | _ => ⟨274, 79, 36, 2350000, 2353⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 2210798, 3415463, 0, 0, 0⟩, ⟨0, 233, 2, 3415464, 6899961, 45614311365, 45173983171, 0⟩, ⟨0, 255, 2, 6899962, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_36)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_36.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (383394, 59872956, 19610370, 11174625374)
  | _ => (383394, 59872956, 19610370, 11174625374)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_79_36.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_70_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (287001, 41762292, 13022911, 7297395534)
  | _ => (287001, 41762292, 13022911, 7297395534)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_257_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 17 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 17 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨267, 84, 38, 2350000, 2351⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨267, 84, 38, 2350000, 2351⟩
private def bonds : List AQInterval := [⟨0, 239, 3, 2341869, 4240138, 853023422, 31651221, 0⟩, ⟨1, 247, 2, 4240139, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (414258, 63718135, 22467406, 11627995379)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (414258, 63718135, 22467406, 11627995379)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_267_84_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_75_34)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_75_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_75_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (312375, 44564765, 15141280, 7572019735)
  | 1 => (373100, 56766960, 19139620, 10297058980)
  | _ => (312375, 44564765, 15141280, 7572019735)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_249_75_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_266_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 18 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 18 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 254, 3, 2472940, 3789903, 38045701264, 37118357873, 0⟩, ⟨0, 245, 2, 3789904, 6321414, 79618881307, 79046303524, 0⟩, ⟨0, 256, 2, 6321415, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (371460, 56330720, 19053520, 10181019140)
  | _ => (371460, 56330720, 19053520, 10181019140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_265_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 19 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 19 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 3, 2604011, 3964107, 22367421649, 21482370197, 0⟩, ⟨0, 248, 2, 3964108, 6584266, 67594315481, 67019349449, 0⟩, ⟨0, 259, 2, 6584267, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (369820, 55896120, 18967420, 10065850140)
  | _ => (369820, 55896120, 18967420, 10065850140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_264_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 20 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 20 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 259, 3, 2735082, 4103007, 5354991910, 4628573843, 0⟩, ⟨0, 250, 2, 4103008, 6764991, 56066138187, 55498177455, 0⟩, ⟨0, 261, 2, 6764992, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (368180, 55463160, 18881320, 9951548700)
  | _ => (368180, 55463160, 18881320, 9951548700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_263_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 21 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 21 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 262, 3, 2866153, 4143038, 0, 0, 0⟩, ⟨0, 250, 2, 4143039, 6738654, 53681996409, 53109937442, 0⟩, ⟨0, 261, 2, 6738655, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (366540, 55031840, 18795220, 9838111540)
  | _ => (366540, 55031840, 18795220, 9838111540)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 22 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 22 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 3, 2997224, 4240162, 31392916561, 30322270763, 0⟩, ⟨0, 261, 2, 4240163, 6558415, 106540863975, 105751912021, 0⟩, ⟨0, 270, 2, 6558416, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (434240, 68976540, 23620520, 13038957140)
  | _ => (434240, 68976540, 23620520, 13038957140)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_277_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 23 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 23 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 3, 3128295, 4417163, 19470715427, 18099119663, 0⟩, ⟨0, 264, 2, 4417164, 6855090, 88176747199, 87384847876, 0⟩, ⟨0, 273, 2, 6855091, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (432400, 68466860, 23518020, 12897775780)
  | _ => (432400, 68466860, 23518020, 12897775780)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_276_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 24 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 24 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 279, 3, 3259366, 4551991, 0, 0, 0⟩, ⟨0, 263, 2, 4551992, 6950000, 37451160639, 36875024179, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (430560, 67959020, 23415520, 12757611940)
  | _ => (430560, 67959020, 23415520, 12757611940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 25 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 25 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 3, 3390437, 4563163, 0, 0, 0⟩, ⟨0, 266, 2, 4563164, 6950000, 84207379261, 83409618030, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (428720, 67453020, 23313020, 12618461940)
  | _ => (428720, 67453020, 23313020, 12618461940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 26 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 26 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 3, 3521508, 4872283, 28512724363, 27273483458, 0⟩, ⟨0, 264, 2, 4872284, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503426, 81039728, 29637322, 15423401994)
  | _ => (503426, 81039728, 29637322, 15423401994)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_278_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 27 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 27 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 290, 3, 3652579, 5035853, 2389329249, 1388918412, 0⟩, ⟨0, 265, 2, 5035854, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501270, 80440360, 29507060, 15256777690)
  | _ => (501270, 80440360, 29507060, 15256777690)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_277_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 28 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 28 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 3, 3783650, 5108216, 0, 0, 0⟩, ⟨0, 265, 2, 5108217, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (499114, 79843148, 29376798, 15091349966)
  | _ => (499114, 79843148, 29376798, 15091349966)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_276_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 29 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 29 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 3, 3914721, 4851966, 0, 0, 0⟩, ⟨0, 267, 2, 4851967, 6950000, 47363555644, 46709622201, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (496958, 79248092, 29246536, 14927114510)
  | _ => (496958, 79248092, 29246536, 14927114510)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_275_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 30 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 30 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | 1 => ⟨217, 80, 36, 2350000, 2297⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 3, 4045792, 4287376, 0, 0, 0⟩, ⟨1, 209, 2, 4287377, 6746072, 0, 0, 0⟩, ⟨2, 261, 2, 6746073, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (296370, 37848225, 15217212, 5657636145)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_217_80_36.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (494802, 78655192, 29116274, 14764067010)
  | 1 => (199980, 22000000, 9096824, 2825004820)
  | 2 => (351780, 51223760, 18020320, 8855528500)
  | _ => (494802, 78655192, 29116274, 14764067010)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_43.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_186_71_32.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_253_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 6950000 (466, 148, 74, 2350000) 31 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 31 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨217, 80, 36, 2350000, 2297⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨217, 80, 36, 2350000, 2297⟩
private def bonds : List AQInterval := [⟨0, 208, 2, 4176863, 6500141, 471055781, 208372686, 0⟩, ⟨1, 258, 2, 6500142, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_80_36, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_80_36)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (296370, 37848225, 15217212, 5657636145)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (296370, 37848225, 15217212, 5657636145)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_217_80_36.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (198660, 21754480, 9034828, 2779338100)
  | 1 => (350140, 50808840, 17934220, 8750553740)
  | _ => (198660, 21754480, 9034828, 2779338100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_185_71_32.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_252_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 32 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 32 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 215, 2, 4307934, 6942609, 1602410195, 1304109935, 0⟩, ⟨1, 263, 2, 6942610, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (220990, 24908730, 10486630, 3270904560)
  | 1 => (348500, 50395560, 17848120, 8646407180)
  | _ => (220990, 24908730, 10486630, 3270904560)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_190_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_251_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 33 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 33 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p33

namespace p34
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4439005, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (219555, 24636080, 10416280, 3219101060)
  | _ => (219555, 24636080, 10416280, 3219101060)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 34) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_189_74_34.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 34 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 34 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p34

namespace p35
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 218, 2, 4570076, 6628388, 0, 0, 0⟩, ⟨1, 260, 2, 6628389, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (218120, 24364865, 10345930, 3167841425)
  | 1 => (345220, 49573920, 17675920, 8440585540)
  | _ => (218120, 24364865, 10345930, 3167841425)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 35) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_188_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_249_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 35 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 35 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p35

namespace p36
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 219, 2, 4701147, 4965336, 0, 0, 0⟩, ⟨1, 258, 2, 4965337, 6730994, 43224148253, 42537398931, 0⟩, ⟨1, 261, 2, 6730995, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (216685, 24095085, 10275580, 3117122785)
  | 1 => (343580, 49165560, 17589820, 8338903900)
  | _ => (216685, 24095085, 10275580, 3117122785)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 36) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_187_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_248_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 36 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 36 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p36

namespace p37
private def book : Nat → BankSpec
  | 0 => ⟨223, 83, 38, 2350000, 2306⟩
  | 1 => ⟨274, 91, 42, 2350000, 965⟩
  | 2 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨223, 83, 38, 2350000, 2306⟩
private def bonds : List AQInterval := [⟨0, 221, 2, 4832218, 4896234, 0, 0, 0⟩, ⟨1, 253, 2, 4896235, 5981945, 60766692118, 59597758385, 0⟩, ⟨2, 258, 2, 5981946, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_83_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_83_38)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (327405, 43027595, 17461470, 6612745295)
  | 1 => (493425, 78435225, 28994427, 14722882875)
  | 2 => (487784, 79655026, 27846962, 15450598174)
  | _ => (327405, 43027595, 17461470, 6612745295)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_223_83_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
  | 2 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_74_34, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_74_34)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (215250, 23826740, 10205230, 3066942270)
  | 1 => (345735, 47798010, 18279430, 7777061370)
  | 2 => (341940, 48758840, 17503720, 8238037340)
  | _ => (215250, 23826740, 10205230, 3066942270)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 37) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_186_74_34.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_237_82_38.symm
  | 2, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_247_79_39.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 2601 2900 6950000 (466, 148, 74, 2350000) 37 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 37 9 4 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p37

namespace p38
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 255, 2, 4963289, 6115906, 56507345227, 54454425769, 0⟩, ⟨1, 259, 2, 6115907, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (343980, 47382075, 18184010, 7678484775)
  | 1 => (340300, 48353760, 17417620, 8137982580)
  | _ => (343980, 47382075, 18184010, 7678484775)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 38) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_236_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_246_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 38 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 38 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p38

namespace p39
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 259, 2, 5094360, 6487341, 40489531610, 39800394908, 0⟩, ⟨1, 260, 2, 6487342, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (342225, 46967895, 18088590, 7580738295)
  | 1 => (338660, 47950320, 17331520, 8038736340)
  | _ => (342225, 46967895, 18088590, 7580738295)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 39) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_235_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_245_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 39 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 39 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p39

namespace p40
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 262, 2, 5225431, 6732760, 29007839967, 28428274118, 0⟩, ⟨1, 261, 2, 6732761, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (340470, 46555470, 17993170, 7483818420)
  | 1 => (337020, 47548520, 17245420, 7940295340)
  | _ => (340470, 46555470, 17993170, 7483818420)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 40) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_234_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_244_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 40 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 40 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p40

namespace p41
private def book : Nat → BankSpec
  | 0 => ⟨274, 91, 42, 2350000, 965⟩
  | 1 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨274, 91, 42, 2350000, 965⟩
private def bonds : List AQInterval := [⟨0, 265, 2, 5356502, 6933786, 21805423360, 21024056005, 0⟩, ⟨1, 263, 2, 6933787, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_42, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_42)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (493425, 78435225, 28994427, 14722882875)
  | 1 => (487784, 79655026, 27846962, 15450598174)
  | _ => (493425, 78435225, 28994427, 14722882875)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_274_91_42.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
  | 1 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_82_38, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_82_38)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (338715, 46144800, 17897750, 7387721640)
  | 1 => (335380, 47148360, 17159320, 7842656300)
  | _ => (338715, 46144800, 17897750, 7387721640)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 41) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_233_82_38.symm
  | 1, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_243_79_39.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 2601 2900 6950000 (466, 148, 74, 2350000) 41 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 41 9 4 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p41

namespace p42
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨284, 88, 43, 2350000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 2, 5487573, 6950000, 8371238900, 7924101262, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_88_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_88_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_88_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_284_88_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_79_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_79_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (333740, 46749840, 17073220, 7745815940)
  | _ => (333740, 46749840, 17073220, 7745815940)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 42) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_242_79_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 42 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 42 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p42

namespace p43
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨305, 100, 47, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 278, 2, 5618644, 6950000, 86880294778, 85106160098, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_100_47, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_100_47)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_100_47.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_305_100_47.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_91_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_91_43)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (468930, 71708560, 27553130, 12898588010)
  | _ => (468930, 71708560, 27553130, 12898588010)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 43) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_262_91_43.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 43 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 43 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p43

namespace p44
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 2350000, 1500⟩
  | _ => ⟨300, 93, 43, 2350000, 1500⟩
private def bonds : List AQInterval := [⟨0, 277, 2, 5749715, 6950000, 38555409964, 37658753246, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_93_43, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_93_43)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_93_43.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_300_93_43.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_84_39, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_84_39)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (395600, 58659660, 21468020, 10282933380)
  | _ => (395600, 58659660, 21468020, 10282933380)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 44) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_256_84_39.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 44 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 44 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p44

namespace p45
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 165, 1, 5880786, 6950000, 19285901537, 19172869041, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (117740, 10332700, 4652760, 1048860400)
  | _ => (117740, 10332700, 4652760, 1048860400)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 45) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_146_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 45 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 45 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p45

namespace p46
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6011857, 6950000, 15461664433, 15392002370, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (116725, 10184510, 4611145, 1027224660)
  | _ => (116725, 10184510, 4611145, 1027224660)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 46) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_145_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 46 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 46 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p46

namespace p47
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6142928, 6950000, 4587455165, 4542497895, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (115710, 10037335, 4569530, 1005884285)
  | _ => (115710, 10037335, 4569530, 1005884285)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 47) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_144_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 47 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 47 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p47

namespace p48
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6273999, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (114695, 9891175, 4527915, 984837245)
  | _ => (114695, 9891175, 4527915, 984837245)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 48) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_143_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 48 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 48 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p48

namespace p49
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 162, 1, 6405070, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (113680, 9746030, 4486300, 964081510)
  | _ => (113680, 9746030, 4486300, 964081510)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 49) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_142_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 49 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 49 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p49

namespace p50
private def book : Nat → BankSpec
  | 0 => ⟨191, 71, 32, 2350000, 2262⟩
  | _ => ⟨191, 71, 32, 2350000, 2262⟩
private def bonds : List AQInterval := [⟨0, 163, 1, 6536141, 6950000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_71_32, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_71_32)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_71_32.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (206580, 23247400, 9406804, 3060776620)
  | _ => (206580, 23247400, 9406804, 3060776620)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_191_71_32.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
  | _ => (Koala7000.Anchor25QCert.HighRegularCache7045.baseRank_62_28, Koala7000.Anchor25QCert.HighRegularCache7045.tailRank_62_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.rank_eq_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (112665, 9601900, 4444685, 943615050)
  | _ => (112665, 9601900, 4444685, 943615050)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 50) (b.w - 9) (b.u - 4)
  | 0, _ => Koala7000.Anchor25QCert.HighRegularCache7045.groupStats_141_62_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 2601 2900 6950000 (466, 148, 74, 2350000) 50 9 4 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HighRegularBook7045 50 9 4 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p50

theorem quote {m d : ℕ} (hl : 2601 ≤ m) (hh : m ≤ 2900)
    (hdl : 5 ≤ d) (hdh : d ≤ 50)
    (reg : ¬(4 = 1 ∧
      (9 = 2 ∧ d ≤ 11 ∨ 9 = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d 9 4 (tierBankHi d 9 4) := by
  interval_cases d
  · obtain ⟨count, book, intervals, valid, checked⟩ := p5.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p6.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p7.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p8.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p9.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p10.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p11.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p12.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p13.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p14.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p15.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p16.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p17.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p18.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p19.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p20.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p21.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p22.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p23.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p24.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p25.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p26.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p27.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p28.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p29.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p30.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p31.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p32.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p33.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p34.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p35.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p36.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p37.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p38.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p39.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p40.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p41.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p42.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p43.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p44.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p45.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p46.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p47.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p48.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p49.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked
  · obtain ⟨count, book, intervals, valid, checked⟩ := p50.offer
    exact quote_book (count := count) (book := book) (hi := true) valid hl hh (by decide) checked

end Koala7000.Anchor25QCert.HighRegular7045R9H4

end BundlePiece1
