import ProximityPrize.SubmissionLower.Rated7039
import ProximityPrize.SubmissionLower.RouteStats7044AG10
import ProximityPrize.SubmissionLower.RouteStats7044AG11
import ProximityPrize.SubmissionLower.RouteStats7044AG5
import ProximityPrize.SubmissionLower.RouteStats7044AG6
import ProximityPrize.SubmissionLower.RouteStats7044AG7
import ProximityPrize.SubmissionLower.RouteStats7044AG8
import ProximityPrize.SubmissionLower.RouteStats7044AG9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

namespace block2030_2_2_1
def book : Nat → BankSpec
  | 0 => ⟨269, 73, 36, 2350000, 2342⟩
  | 1 => ⟨274, 79, 36, 2350000, 2353⟩
  | 2 => ⟨191, 55, 25, 2350000, 2246⟩
  | 3 => ⟨191, 60, 27, 2350000, 2251⟩
  | 4 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨269, 73, 36, 2350000, 2342⟩
theorem valid : ∀ i : Fin 5, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 229, 16, 264170, 371456, 27812046537, 25287648541, 0⟩, ⟨0, 228, 15, 371457, 409563, 0, 0, 1⟩, ⟨0, 233, 15, 409564, 471662, 0, 0, 1⟩, ⟨1, 242, 15, 471663, 533270, 0, 0, 1⟩, ⟨2, 170, 10, 533271, 579913, 0, 0, 1⟩, ⟨2, 172, 10, 579914, 629519, 727277904, 129049594, 0⟩, ⟨2, 175, 10, 629520, 679530, 2266143180, 1686940044, 0⟩, ⟨3, 178, 10, 679531, 723137, 17822116877, 17098318259, 0⟩, ⟨4, 213, 2, 723138, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_73_36,tailRank_73_36)
  | 1 => (baseRank_79_36,tailRank_79_36)
  | 2 => (baseRank_55_25,tailRank_55_25)
  | 3 => (baseRank_60_27,tailRank_60_27)
  | 4 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_73_36,tailRank_73_36)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_73_36.symm
  | 1, _ => rank_eq_79_36.symm
  | 2, _ => rank_eq_55_25.symm
  | 3, _ => rank_eq_60_27.symm
  | 4, _ => rank_eq_88_43.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (328301, 49983300, 15593243, 9139861878)
  | 1 => (383394, 59872956, 19610370, 11174625374)
  | 2 => (132587, 14430221, 4712500, 1878510751)
  | 3 => (154224, 16964878, 5963048, 2215853066)
  | 4 => (487784, 79655026, 27846962, 15450598174)
  | _ => (328301, 49983300, 15593243, 9139861878)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_269_73_36.symm
  | 1, _ => scalarA_274_79_36.symm
  | 2, _ => scalarA_191_55_25.symm
  | 3, _ => scalarA_191_60_27.symm
  | 4, _ => scalarA_284_88_43.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_35,tailRank_71_35)
  | 1 => (baseRank_77_35,tailRank_77_35)
  | 2 => (baseRank_53_24,tailRank_53_24)
  | 3 => (baseRank_58_26,tailRank_58_26)
  | 4 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_71_35,tailRank_71_35)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_71_35.symm
  | 1, _ => rank_eq_77_35.symm
  | 2, _ => rank_eq_53_24.symm
  | 3, _ => rank_eq_58_26.symm
  | 4, _ => rank_eq_86_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (309690, 46692816, 14311452, 8469327750)
  | 1 => (363006, 56153958, 18100824, 10397420124)
  | 2 => (122625, 13165250, 4200775, 1694369000)
  | 3 => (143451, 15568740, 5362668, 2010352608)
  | 4 => (464400, 75152820, 25918680, 14465608500)
  | _ => (309690, 46692816, 14311452, 8469327750)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_267_71_35.symm
  | 1, _ => scalarA_272_77_35.symm
  | 2, _ => scalarA_189_53_24.symm
  | 3, _ => scalarA_189_58_26.symm
  | 4, _ => scalarA_282_86_42.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 5 book 151 2030 hMaxLo (383, 122, 58, 2350000) 2 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_2_2_1

namespace block2030_3_2_1
def book : Nat → BankSpec
  | 0 => ⟨336, 97, 44, 2350000, 2433⟩
  | 1 => ⟨355, 103, 47, 2350000, 2458⟩
  | 2 => ⟨300, 92, 43, 2350000, 2947⟩
  | 3 => ⟨269, 87, 43, 2350000, 2356⟩
  | 4 => ⟨223, 77, 35, 2350000, 2300⟩
  | 5 => ⟨223, 83, 38, 2350000, 2306⟩
  | 6 => ⟨284, 88, 43, 2350000, 1572⟩
  | _ => ⟨336, 97, 44, 2350000, 2433⟩
theorem valid : ∀ i : Fin 7, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 302, 20, 395241, 521526, 0, 0, 1⟩, ⟨1, 319, 19, 521527, 581555, 0, 0, 1⟩, ⟨0, 305, 18, 581556, 620690, 0, 0, 0⟩, ⟨1, 327, 19, 620691, 664478, 15333556956, 7697553310, 0⟩, ⟨2, 279, 16, 664479, 700822, 50999512555, 46521115963, 0⟩, ⟨2, 278, 15, 700823, 729692, 102268996700, 97878746040, 0⟩, ⟨3, 254, 14, 729693, 774102, 0, 0, 0⟩, ⟨4, 216, 12, 774103, 842214, 2133536132, 607703431, 0⟩, ⟨5, 221, 12, 842215, 910645, 30108282376, 28305347304, 0⟩, ⟨6, 213, 2, 910646, 6000000, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_97_44,tailRank_97_44)
  | 1 => (baseRank_103_47,tailRank_103_47)
  | 2 => (baseRank_92_43,tailRank_92_43)
  | 3 => (baseRank_87_43,tailRank_87_43)
  | 4 => (baseRank_77_35,tailRank_77_35)
  | 5 => (baseRank_83_38,tailRank_83_38)
  | 6 => (baseRank_88_43,tailRank_88_43)
  | _ => (baseRank_97_44,tailRank_97_44)
private theorem hyT : ∀ i, i < 7 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_97_44.symm
  | 1, _ => rank_eq_103_47.symm
  | 2, _ => rank_eq_92_43.symm
  | 3, _ => rank_eq_87_43.symm
  | 4, _ => rank_eq_77_35.symm
  | 5, _ => rank_eq_83_38.symm
  | 6, _ => rank_eq_88_43.symm
  | k + 7, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701055, 134277750, 44044800, 30725503200)
  | 1 => (833112, 168697200, 55607664, 40788904968)
  | 2 => (561000, 96646550, 33436150, 19793054050)
  | 3 => (448470, 69746820, 25283280, 12838141470)
  | 4 => (287154, 37342662, 14233842, 5717048316)
  | 5 => (327405, 43027595, 17461470, 6612745295)
  | 6 => (487784, 79655026, 27846962, 15450598174)
  | _ => (701055, 134277750, 44044800, 30725503200)
private theorem hyS : ∀ i, i < 7 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_336_97_44.symm
  | 1, _ => scalarA_355_103_47.symm
  | 2, _ => scalarA_300_92_43.symm
  | 3, _ => scalarA_269_87_43.symm
  | 4, _ => scalarA_223_77_35.symm
  | 5, _ => scalarA_223_83_38.symm
  | 6, _ => scalarA_284_88_43.symm
  | k + 7, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_95_43,tailRank_95_43)
  | 1 => (baseRank_101_46,tailRank_101_46)
  | 2 => (baseRank_90_42,tailRank_90_42)
  | 3 => (baseRank_85_42,tailRank_85_42)
  | 4 => (baseRank_75_34,tailRank_75_34)
  | 5 => (baseRank_81_37,tailRank_81_37)
  | 6 => (baseRank_86_42,tailRank_86_42)
  | _ => (baseRank_95_43,tailRank_95_43)
private theorem hpT : ∀ i, decide (i < 7) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_95_43.symm
  | 1, _ => rank_eq_101_46.symm
  | 2, _ => rank_eq_90_42.symm
  | 3, _ => rank_eq_85_42.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_81_37.symm
  | 6, _ => rank_eq_86_42.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (668118, 126648588, 41112984, 28709248502)
  | 1 => (796180, 159645276, 52115292, 38259159960)
  | 2 => (533071, 90782202, 31086076, 18397738254)
  | 3 => (424754, 65220078, 23402148, 11865087696)
  | 4 => (269745, 34546715, 13025005, 5214793885)
  | 5 => (308655, 39955290, 16067008, 6054568500)
  | 6 => (462465, 74607150, 25808084, 14311729560)
  | _ => (668118, 126648588, 41112984, 28709248502)
private theorem hpS : ∀ i, decide (i < 7) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_333_95_43.symm
  | 1, _ => scalarA_352_101_46.symm
  | 2, _ => scalarA_297_90_42.symm
  | 3, _ => scalarA_266_85_42.symm
  | 4, _ => scalarA_220_75_34.symm
  | 5, _ => scalarA_220_81_37.symm
  | 6, _ => scalarA_281_86_42.symm
  | k + 7, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 7 book 151 2030 hMaxLo (383, 122, 58, 2350000) 3 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 7)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_3_2_1

namespace block2030_8_2_1
def book : Nat → BankSpec
  | 0 => ⟨303, 118, 57, 2350000, 2021⟩
  | 1 => ⟨275, 118, 57, 2350000, 1993⟩
  | 2 => ⟨305, 100, 47, 2350000, 1500⟩
  | _ => ⟨303, 118, 57, 2350000, 2021⟩
theorem valid : ∀ i : Fin 3, (book i).D ≤ (book i).A := by decide +kernel
def bonds : List AQInterval := [⟨0, 316, 15, 1050596, 1135416, 57908016519, 51954852934, 0⟩, ⟨1, 291, 13, 1135417, 1301065, 22072958830, 17609329438, 0⟩, ⟨1, 296, 12, 1301066, 1507404, 0, 0, 0⟩, ⟨1, 293, 10, 1507405, 1781156, 106822003310, 103083587298, 0⟩, ⟨2, 241, 2, 1781157, 6000000, 189197132820, 187867143361, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_118_57,tailRank_118_57)
  | 1 => (baseRank_118_57,tailRank_118_57)
  | 2 => (baseRank_100_47,tailRank_100_47)
  | _ => (baseRank_118_57,tailRank_118_57)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_118_57.symm
  | 1, _ => rank_eq_118_57.symm
  | 2, _ => rank_eq_100_47.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (881020, 158384921, 66965147, 33143633477)
  | 1 => (780332, 129235745, 59065199, 24698377133)
  | 2 => (663552, 117216936, 42927440, 24474067704)
  | _ => (881020, 158384921, 66965147, 33143633477)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => scalarA_303_118_57.symm
  | 1, _ => scalarA_275_118_57.symm
  | 2, _ => scalarA_305_100_47.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_116_56,tailRank_116_56)
  | 1 => (baseRank_116_56,tailRank_116_56)
  | 2 => (baseRank_98_46,tailRank_98_46)
  | _ => (baseRank_116_56,tailRank_116_56)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 2) (b.u - 1)
  | 0, _ => rank_eq_116_56.symm
  | 1, _ => rank_eq_116_56.symm
  | 2, _ => rank_eq_98_46.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (827526, 145048850, 61804530, 29569335200)
  | 1 => (730170, 117643136, 54295882, 21848274230)
  | 2 => (620259, 106784188, 39310706, 21717903068)
  | _ => (827526, 145048850, 61804530, 29569335200)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 2) (b.u - 1)
  | 0, _ => scalarA_295_116_56.symm
  | 1, _ => scalarA_267_116_56.symm
  | 2, _ => scalarA_297_98_46.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
theorem tested : Rated.checkProfileCanon 3 book 151 2030 hMaxLo (383, 122, 58, 2350000) 8 2 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)

end block2030_8_2_1

end Koala7000.Anchor25QCert
