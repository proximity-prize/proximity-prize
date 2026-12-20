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

namespace block2030_7_3
def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨274, 79, 36, 3200000, 2353⟩
  | 2 => ⟨191, 55, 25, 3200000, 2246⟩
  | 3 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 281, 11, 917494, 1062162, 12600494952, 10889827113, 0⟩, ⟨1, 252, 9, 1062163, 1153243, 0, 0, 0⟩, ⟨1, 259, 9, 1153244, 1294922, 343233933, 0, 0⟩, ⟨3, 183, 6, 1294923, 1535014, 34443986749, 34116852794, 0⟩, ⟨3, 183, 5, 1535015, 1876348, 75237706676, 74953122784, 0⟩, ⟨3, 142, 1, 1876349, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43,tailRank_93_43)
  | 1 => (baseRank_79_36,tailRank_79_36)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | 3 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_93_43,tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_79_36.symm
  | 2, _ => rank_eq_55_25.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_300_93_43.symm
  | 1, _ => scalarA_274_79_36.symm
  | 2, _ => scalarA_191_55_25.symm
  | 3, _ => scalarA_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42,tailRank_90_42)
  | 1 => (baseRank_76_35,tailRank_76_35)
  | 2 => (baseRank_52_24,tailRank_52_24)
  | 3 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_90_42,tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_76_35.symm
  | 2, _ => rank_eq_52_24.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (524643, 88291728, 30582804, 17661792652)
  | 1 => (347760, 52840746, 17128272, 9606157470)
  | 2 => (115275, 12059650, 3878600, 1511497400)
  | 3 => (183616, 19889200, 8015248, 2522040848)
  | _ => (524643, 88291728, 30582804, 17661792652)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_293_90_42.symm
  | 1, _ => scalarA_267_76_35.symm
  | 2, _ => scalarA_184_52_24.symm
  | 3, _ => scalarA_184_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 391 2030 hMaxLo (323, 109, 54, 4200000) 7 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_7_3

namespace block2030_8_3
def book : Nat → BankSpec
  | 0 => ⟨323, 97, 48, 4200000, 1520⟩
  | 1 => ⟨309, 101, 48, 3200000, 2410⟩
  | 2 => ⟨191, 66, 30, 3200000, 2257⟩
  | 3 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨323, 97, 48, 4200000, 1520⟩
theorem valid : ∀ i : Fin 4, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 301, 11, 1048565, 1085777, 99614614892, 97546710573, 0⟩, ⟨1, 294, 11, 1085778, 1208337, 0, 0, 0⟩, ⟨1, 303, 11, 1208338, 1341309, 14666727222, 12571614111, 0⟩, ⟨2, 185, 6, 1341310, 1561876, 21192861714, 20897132841, 0⟩, ⟨3, 194, 6, 1561877, 1869988, 0, 0, 0⟩, ⟨3, 147, 1, 1869989, 4891767, 291478266341, 291389042179, 0⟩, ⟨3, 156, 1, 4891768, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_48,tailRank_97_48)
  | 1 => (baseRank_101_48,tailRank_101_48)
  | 2 => (baseRank_66_30,tailRank_66_30)
  | 3 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_97_48,tailRank_97_48)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_97_48.symm
  | 1, _ => rank_eq_101_48.symm
  | 2, _ => rank_eq_66_30.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (674975, 124876500, 42535675, 27509869100)
  | 1 => (686637, 122837022, 44896299, 25979821560)
  | 2 => (182373, 20314517, 7742746, 2664654197)
  | 3 => (206580, 23247400, 9406804, 3060776620)
  | _ => (674975, 124876500, 42535675, 27509869100)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_323_97_48.symm
  | 1, _ => scalarA_309_101_48.symm
  | 2, _ => scalarA_191_66_30.symm
  | 3, _ => scalarA_191_71_32.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_47,tailRank_94_47)
  | 1 => (baseRank_98_47,tailRank_98_47)
  | 2 => (baseRank_63_29,tailRank_63_29)
  | 3 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_94_47,tailRank_94_47)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_94_47.symm
  | 1, _ => rank_eq_98_47.symm
  | 2, _ => rank_eq_63_29.symm
  | 3, _ => rank_eq_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (619776, 111737280, 37853800, 24000608448)
  | 1 => (631488, 109989776, 40080360, 22657176464)
  | 2 => (160125, 17080525, 6494500, 2146401425)
  | 3 => (182400, 19665456, 7960512, 2480871952)
  | _ => (619776, 111737280, 37853800, 24000608448)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_315_94_47.symm
  | 1, _ => scalarA_301_98_47.symm
  | 2, _ => scalarA_183_63_29.symm
  | 3, _ => scalarA_183_68_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 4 book 391 2030 hMaxLo (323, 109, 54, 4200000) 8 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_8_3

namespace block2030_9_3
def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨305, 100, 47, 3200000, 1500⟩
  | 2 => ⟨191, 71, 32, 3200000, 2262⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 288, 10, 1179636, 1267556, 46300031309, 44718716392, 0⟩, ⟨1, 295, 10, 1267557, 1376181, 11013183335, 9258400459, 0⟩, ⟨2, 185, 6, 1376182, 1548025, 36034371754, 35701087475, 0⟩, ⟨2, 193, 6, 1548026, 1825788, 0, 0, 0⟩, ⟨2, 179, 4, 1825789, 2291520, 57823483240, 57611155730, 0⟩, ⟨2, 142, 1, 2291521, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43,tailRank_93_43)
  | 1 => (baseRank_100_47,tailRank_100_47)
  | 2 => (baseRank_71_32,tailRank_71_32)
  | _ => (baseRank_93_43,tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_100_47.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (663552, 117216936, 42927440, 24474067704)
  | 2 => (206580, 23247400, 9406804, 3060776620)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_300_93_43.symm
  | 1, _ => scalarA_305_100_47.symm
  | 2, _ => scalarA_191_71_32.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_90_42,tailRank_90_42)
  | 1 => (baseRank_97_46,tailRank_97_46)
  | 2 => (baseRank_68_31,tailRank_68_31)
  | _ => (baseRank_90_42,tailRank_90_42)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 3) (b.u - 1)
  | 0, _ => rank_eq_90_42.symm
  | 1, _ => rank_eq_97_46.symm
  | 2, _ => rank_eq_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (520429, 87059133, 30331168, 17301257561)
  | 1 => (607334, 104113178, 38126118, 21096930608)
  | 2 => (181184, 19442928, 7905776, 2440149328)
  | _ => (520429, 87059133, 30331168, 17301257561)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 3) (b.u - 1)
  | 0, _ => scalarA_291_90_42.symm
  | 1, _ => scalarA_296_97_46.symm
  | 2, _ => scalarA_182_68_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 391 2030 hMaxLo (323, 109, 54, 4200000) 9 3 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_9_3

end Koala7000.Anchor25QCert
