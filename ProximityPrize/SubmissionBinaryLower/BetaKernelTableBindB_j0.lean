import ProximityPrize.SubmissionBinaryLower.BetaKernelTableBindA
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
import ProximityPrize.SubmissionBinaryLower.BetaKernelAll
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.j0
open B6407IntFarkas B6407Table4Common B6407Table4K
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

attribute [local irreducible] pointB
def tableSlot (i : Fin 49) : ℕ := 500 + i.val
theorem tableSlot_injective : Function.Injective tableSlot := by
  intro i j h
  apply Fin.ext
  unfold tableSlot at h
  omega
theorem tableSlot_nonzero (i : Fin 49) : tableSlot i ≠ 0 := by
  unfold tableSlot
  omega
noncomputable def withTableB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) : ℕ → ℚ := overlay tableSlot (pointB S K) x
theorem withTableB_coord {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) (i : Fin 49) :
    withTableB S K x (tableSlot i) = pointB S K i :=
  overlay_slot tableSlot tableSlot_injective tableSlot_nonzero (pointB S K) x i

def realizedIndex (row : Fin 130) : ℕ := ![917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 995, 996, 997, 45, 342, 117, 478, 480, 225, 348, 66, 130, 299, 71, 137, 184, 341, 340, 177, 168, 68, 447, 61, 405, 320, 391, 295, 198, 236, 133, 428, 78, 291, 269, 106, 165, 11, 381, 1, 254, 386, 163, 52, 314, 101, 2, 172, 235, 20, 5, 364, 457] row

private theorem check0 : checkLift tableSlot bRow0 (sourceRow BetaKernel.j0.rows 917) 8388608 1 = true := by decide +kernel
private theorem check1 : checkLift tableSlot bRow1 (sourceRow BetaKernel.j0.rows 918) 8388608 1 = true := by decide +kernel
private theorem check2 : checkLift tableSlot bRow2 (sourceRow BetaKernel.j0.rows 919) 8388608 1 = true := by decide +kernel
private theorem check3 : checkLift tableSlot bRow3 (sourceRow BetaKernel.j0.rows 920) 8388608 1 = true := by decide +kernel
private theorem check4 : checkLift tableSlot bRow4 (sourceRow BetaKernel.j0.rows 921) 8388608 1 = true := by decide +kernel
private theorem check5 : checkLift tableSlot bRow5 (sourceRow BetaKernel.j0.rows 922) 8388608 1 = true := by decide +kernel
private theorem check6 : checkLift tableSlot bRow6 (sourceRow BetaKernel.j0.rows 923) 8388608 1 = true := by decide +kernel
private theorem check7 : checkLift tableSlot bRow7 (sourceRow BetaKernel.j0.rows 924) 8388608 1 = true := by decide +kernel
private theorem check8 : checkLift tableSlot bRow8 (sourceRow BetaKernel.j0.rows 925) 8388608 1 = true := by decide +kernel
private theorem check9 : checkLift tableSlot bRow9 (sourceRow BetaKernel.j0.rows 926) 8388608 1 = true := by decide +kernel
private theorem check10 : checkLift tableSlot bRow10 (sourceRow BetaKernel.j0.rows 927) 8388608 1 = true := by decide +kernel
private theorem check11 : checkLift tableSlot bRow11 (sourceRow BetaKernel.j0.rows 928) 8388608 1 = true := by decide +kernel
private theorem check12 : checkLift tableSlot bRow12 (sourceRow BetaKernel.j0.rows 929) 8388608 1 = true := by decide +kernel
private theorem check13 : checkLift tableSlot bRow13 (sourceRow BetaKernel.j0.rows 930) 8388608 1 = true := by decide +kernel
private theorem check14 : checkLift tableSlot bRow14 (sourceRow BetaKernel.j0.rows 931) 8388608 1 = true := by decide +kernel
private theorem check15 : checkLift tableSlot bRow15 (sourceRow BetaKernel.j0.rows 932) 8388608 1 = true := by decide +kernel
private theorem check16 : checkLift tableSlot bRow16 (sourceRow BetaKernel.j0.rows 933) 8388608 1 = true := by decide +kernel
private theorem check17 : checkLift tableSlot bRow17 (sourceRow BetaKernel.j0.rows 934) 8388608 1 = true := by decide +kernel
private theorem check18 : checkLift tableSlot bRow18 (sourceRow BetaKernel.j0.rows 935) 8388608 1 = true := by decide +kernel
private theorem check19 : checkLift tableSlot bRow19 (sourceRow BetaKernel.j0.rows 936) 8388608 1 = true := by decide +kernel
private theorem check20 : checkLift tableSlot bRow20 (sourceRow BetaKernel.j0.rows 937) 8388608 1 = true := by decide +kernel
private theorem check21 : checkLift tableSlot bRow21 (sourceRow BetaKernel.j0.rows 938) 8388608 1 = true := by decide +kernel
private theorem check22 : checkLift tableSlot bRow22 (sourceRow BetaKernel.j0.rows 939) 8388608 1 = true := by decide +kernel
private theorem check23 : checkLift tableSlot bRow23 (sourceRow BetaKernel.j0.rows 940) 8388608 1 = true := by decide +kernel
private theorem check24 : checkLift tableSlot bRow24 (sourceRow BetaKernel.j0.rows 941) 8388608 1 = true := by decide +kernel
private theorem check25 : checkLift tableSlot bRow25 (sourceRow BetaKernel.j0.rows 942) 8388608 1 = true := by decide +kernel
private theorem check26 : checkLift tableSlot bRow26 (sourceRow BetaKernel.j0.rows 943) 8388608 1 = true := by decide +kernel
private theorem check27 : checkLift tableSlot bRow27 (sourceRow BetaKernel.j0.rows 944) 8388608 1 = true := by decide +kernel
private theorem check28 : checkLift tableSlot bRow28 (sourceRow BetaKernel.j0.rows 945) 8388608 1 = true := by decide +kernel
private theorem check29 : checkLift tableSlot bRow29 (sourceRow BetaKernel.j0.rows 946) 8388608 1 = true := by decide +kernel
private theorem check30 : checkLift tableSlot bRow30 (sourceRow BetaKernel.j0.rows 947) 8388608 1 = true := by decide +kernel
private theorem check31 : checkLift tableSlot bRow31 (sourceRow BetaKernel.j0.rows 948) 8388608 1 = true := by decide +kernel
private theorem check32 : checkLift tableSlot bRow32 (sourceRow BetaKernel.j0.rows 949) 8388608 1 = true := by decide +kernel
private theorem check33 : checkLift tableSlot bRow33 (sourceRow BetaKernel.j0.rows 950) 8388608 1 = true := by decide +kernel
private theorem check34 : checkLift tableSlot bRow34 (sourceRow BetaKernel.j0.rows 951) 8388608 1 = true := by decide +kernel
private theorem check35 : checkLift tableSlot bRow35 (sourceRow BetaKernel.j0.rows 952) 8388608 1 = true := by decide +kernel
private theorem check36 : checkLift tableSlot bRow36 (sourceRow BetaKernel.j0.rows 953) 8388608 1 = true := by decide +kernel
private theorem check37 : checkLift tableSlot bRow37 (sourceRow BetaKernel.j0.rows 954) 8388608 1 = true := by decide +kernel
private theorem check38 : checkLift tableSlot bRow38 (sourceRow BetaKernel.j0.rows 955) 8388608 1 = true := by decide +kernel
private theorem check39 : checkLift tableSlot bRow39 (sourceRow BetaKernel.j0.rows 956) 8388608 1 = true := by decide +kernel
private theorem check40 : checkLift tableSlot bRow40 (sourceRow BetaKernel.j0.rows 957) 8388608 1 = true := by decide +kernel
private theorem check41 : checkLift tableSlot bRow41 (sourceRow BetaKernel.j0.rows 958) 8388608 1 = true := by decide +kernel
private theorem check42 : checkLift tableSlot bRow42 (sourceRow BetaKernel.j0.rows 959) 8388608 1 = true := by decide +kernel
private theorem check43 : checkLift tableSlot bRow43 (sourceRow BetaKernel.j0.rows 960) 8388608 1 = true := by decide +kernel
private theorem check44 : checkLift tableSlot bRow44 (sourceRow BetaKernel.j0.rows 961) 8388608 1 = true := by decide +kernel
private theorem check45 : checkLift tableSlot bRow45 (sourceRow BetaKernel.j0.rows 962) 8388608 1 = true := by decide +kernel
private theorem check46 : checkLift tableSlot bRow46 (sourceRow BetaKernel.j0.rows 963) 8388608 1 = true := by decide +kernel
private theorem check47 : checkLift tableSlot bRow47 (sourceRow BetaKernel.j0.rows 964) 8388608 1 = true := by decide +kernel
private theorem check48 : checkLift tableSlot bRow48 (sourceRow BetaKernel.j0.rows 965) 8388608 1 = true := by decide +kernel
private theorem check49 : checkLift tableSlot bRow49 (sourceRow BetaKernel.j0.rows 966) 8388608 1 = true := by decide +kernel
private theorem check50 : checkLift tableSlot bRow50 (sourceRow BetaKernel.j0.rows 967) 8388608 1 = true := by decide +kernel
private theorem check51 : checkLift tableSlot bRow51 (sourceRow BetaKernel.j0.rows 968) 8388608 1 = true := by decide +kernel
private theorem check52 : checkLift tableSlot bRow52 (sourceRow BetaKernel.j0.rows 969) 8388608 1 = true := by decide +kernel
private theorem check53 : checkLift tableSlot bRow53 (sourceRow BetaKernel.j0.rows 970) 8388608 1 = true := by decide +kernel
private theorem check54 : checkLift tableSlot bRow54 (sourceRow BetaKernel.j0.rows 971) 8388608 1 = true := by decide +kernel
private theorem check55 : checkLift tableSlot bRow55 (sourceRow BetaKernel.j0.rows 972) 8388608 1 = true := by decide +kernel
private theorem check56 : checkLift tableSlot bRow56 (sourceRow BetaKernel.j0.rows 973) 8388608 1 = true := by decide +kernel
private theorem check57 : checkLift tableSlot bRow57 (sourceRow BetaKernel.j0.rows 974) 8388608 1 = true := by decide +kernel
private theorem check58 : checkLift tableSlot bRow58 (sourceRow BetaKernel.j0.rows 975) 8388608 1 = true := by decide +kernel
private theorem check59 : checkLift tableSlot bRow59 (sourceRow BetaKernel.j0.rows 976) 8388608 1 = true := by decide +kernel
private theorem check60 : checkLift tableSlot bRow60 (sourceRow BetaKernel.j0.rows 977) 8388608 1 = true := by decide +kernel
private theorem check61 : checkLift tableSlot bRow61 (sourceRow BetaKernel.j0.rows 978) 8388608 1 = true := by decide +kernel
private theorem check62 : checkLift tableSlot bRow62 (sourceRow BetaKernel.j0.rows 979) 8388608 1 = true := by decide +kernel
private theorem check63 : checkLift tableSlot bRow63 (sourceRow BetaKernel.j0.rows 980) 4194304 1 = true := by decide +kernel
private theorem check64 : checkLift tableSlot bRow64 (sourceRow BetaKernel.j0.rows 981) 8388608 1 = true := by decide +kernel
private theorem check65 : checkLift tableSlot bRow65 (sourceRow BetaKernel.j0.rows 982) 4194304 1 = true := by decide +kernel
private theorem check66 : checkLift tableSlot bRow66 (sourceRow BetaKernel.j0.rows 983) 8388608 1 = true := by decide +kernel
private theorem check67 : checkLift tableSlot bRow67 (sourceRow BetaKernel.j0.rows 984) 8388608 1 = true := by decide +kernel
private theorem check68 : checkLift tableSlot bRow68 (sourceRow BetaKernel.j0.rows 985) 8388608 1 = true := by decide +kernel
private theorem check69 : checkLift tableSlot bRow69 (sourceRow BetaKernel.j0.rows 986) 8388608 1 = true := by decide +kernel
private theorem check70 : checkLift tableSlot bRow70 (sourceRow BetaKernel.j0.rows 987) 8388608 1 = true := by decide +kernel
private theorem check71 : checkLift tableSlot bRow71 (sourceRow BetaKernel.j0.rows 988) 8388608 1 = true := by decide +kernel
private theorem check72 : checkLift tableSlot bRow72 (sourceRow BetaKernel.j0.rows 989) 8388608 1 = true := by decide +kernel
private theorem check73 : checkLift tableSlot bRow73 (sourceRow BetaKernel.j0.rows 990) 8388608 1 = true := by decide +kernel
private theorem check74 : checkLift tableSlot bRow74 (sourceRow BetaKernel.j0.rows 991) 8388608 1 = true := by decide +kernel
private theorem check75 : checkLift tableSlot bRow75 (sourceRow BetaKernel.j0.rows 992) 8388608 1 = true := by decide +kernel
private theorem check76 : checkLift tableSlot bRow76 (sourceRow BetaKernel.j0.rows 993) 8388608 1 = true := by decide +kernel
private theorem check77 : checkLift tableSlot bRow77 (sourceRow BetaKernel.j0.rows 994) 8388608 1 = true := by decide +kernel
private theorem check78 : checkLift tableSlot bRow78 (sourceRow BetaKernel.j0.rows 995) 8388608 1 = true := by decide +kernel
private theorem check79 : checkLift tableSlot bRow79 (sourceRow BetaKernel.j0.rows 996) 8388608 1 = true := by decide +kernel
private theorem check80 : checkLift tableSlot bRow80 (sourceRow BetaKernel.j0.rows 997) 8388608 1 = true := by decide +kernel
private theorem check81 : checkLift tableSlot (nonnegRow (0 : Fin 49)) (sourceRow BetaKernel.j0.rows 45) 1 1 = true := by decide +kernel
private theorem check82 : checkLift tableSlot (nonnegRow (1 : Fin 49)) (sourceRow BetaKernel.j0.rows 342) 1 1 = true := by decide +kernel
private theorem check83 : checkLift tableSlot (nonnegRow (2 : Fin 49)) (sourceRow BetaKernel.j0.rows 117) 1 1 = true := by decide +kernel
private theorem check84 : checkLift tableSlot (nonnegRow (3 : Fin 49)) (sourceRow BetaKernel.j0.rows 478) 1 1 = true := by decide +kernel
private theorem check85 : checkLift tableSlot (nonnegRow (4 : Fin 49)) (sourceRow BetaKernel.j0.rows 480) 1 1 = true := by decide +kernel
private theorem check86 : checkLift tableSlot (nonnegRow (5 : Fin 49)) (sourceRow BetaKernel.j0.rows 225) 1 1 = true := by decide +kernel
private theorem check87 : checkLift tableSlot (nonnegRow (6 : Fin 49)) (sourceRow BetaKernel.j0.rows 348) 1 1 = true := by decide +kernel
private theorem check88 : checkLift tableSlot (nonnegRow (7 : Fin 49)) (sourceRow BetaKernel.j0.rows 66) 1 1 = true := by decide +kernel
private theorem check89 : checkLift tableSlot (nonnegRow (8 : Fin 49)) (sourceRow BetaKernel.j0.rows 130) 1 1 = true := by decide +kernel
private theorem check90 : checkLift tableSlot (nonnegRow (9 : Fin 49)) (sourceRow BetaKernel.j0.rows 299) 1 1 = true := by decide +kernel
private theorem check91 : checkLift tableSlot (nonnegRow (10 : Fin 49)) (sourceRow BetaKernel.j0.rows 71) 1 1 = true := by decide +kernel
private theorem check92 : checkLift tableSlot (nonnegRow (11 : Fin 49)) (sourceRow BetaKernel.j0.rows 137) 1 1 = true := by decide +kernel
private theorem check93 : checkLift tableSlot (nonnegRow (12 : Fin 49)) (sourceRow BetaKernel.j0.rows 184) 1 1 = true := by decide +kernel
private theorem check94 : checkLift tableSlot (nonnegRow (13 : Fin 49)) (sourceRow BetaKernel.j0.rows 341) 1 1 = true := by decide +kernel
private theorem check95 : checkLift tableSlot (nonnegRow (14 : Fin 49)) (sourceRow BetaKernel.j0.rows 340) 1 1 = true := by decide +kernel
private theorem check96 : checkLift tableSlot (nonnegRow (15 : Fin 49)) (sourceRow BetaKernel.j0.rows 177) 1 1 = true := by decide +kernel
private theorem check97 : checkLift tableSlot (nonnegRow (16 : Fin 49)) (sourceRow BetaKernel.j0.rows 168) 1 1 = true := by decide +kernel
private theorem check98 : checkLift tableSlot (nonnegRow (17 : Fin 49)) (sourceRow BetaKernel.j0.rows 68) 1 1 = true := by decide +kernel
private theorem check99 : checkLift tableSlot (nonnegRow (18 : Fin 49)) (sourceRow BetaKernel.j0.rows 447) 1 1 = true := by decide +kernel
private theorem check100 : checkLift tableSlot (nonnegRow (19 : Fin 49)) (sourceRow BetaKernel.j0.rows 61) 1 1 = true := by decide +kernel
private theorem check101 : checkLift tableSlot (nonnegRow (20 : Fin 49)) (sourceRow BetaKernel.j0.rows 405) 1 1 = true := by decide +kernel
private theorem check102 : checkLift tableSlot (nonnegRow (21 : Fin 49)) (sourceRow BetaKernel.j0.rows 320) 1 1 = true := by decide +kernel
private theorem check103 : checkLift tableSlot (nonnegRow (22 : Fin 49)) (sourceRow BetaKernel.j0.rows 391) 1 1 = true := by decide +kernel
private theorem check104 : checkLift tableSlot (nonnegRow (23 : Fin 49)) (sourceRow BetaKernel.j0.rows 295) 1 1 = true := by decide +kernel
private theorem check105 : checkLift tableSlot (nonnegRow (24 : Fin 49)) (sourceRow BetaKernel.j0.rows 198) 1 1 = true := by decide +kernel
private theorem check106 : checkLift tableSlot (nonnegRow (25 : Fin 49)) (sourceRow BetaKernel.j0.rows 236) 1 1 = true := by decide +kernel
private theorem check107 : checkLift tableSlot (nonnegRow (26 : Fin 49)) (sourceRow BetaKernel.j0.rows 133) 1 1 = true := by decide +kernel
private theorem check108 : checkLift tableSlot (nonnegRow (27 : Fin 49)) (sourceRow BetaKernel.j0.rows 428) 1 1 = true := by decide +kernel
private theorem check109 : checkLift tableSlot (nonnegRow (28 : Fin 49)) (sourceRow BetaKernel.j0.rows 78) 1 1 = true := by decide +kernel
private theorem check110 : checkLift tableSlot (nonnegRow (29 : Fin 49)) (sourceRow BetaKernel.j0.rows 291) 1 1 = true := by decide +kernel
private theorem check111 : checkLift tableSlot (nonnegRow (30 : Fin 49)) (sourceRow BetaKernel.j0.rows 269) 1 1 = true := by decide +kernel
private theorem check112 : checkLift tableSlot (nonnegRow (31 : Fin 49)) (sourceRow BetaKernel.j0.rows 106) 1 1 = true := by decide +kernel
private theorem check113 : checkLift tableSlot (nonnegRow (32 : Fin 49)) (sourceRow BetaKernel.j0.rows 165) 1 1 = true := by decide +kernel
private theorem check114 : checkLift tableSlot (nonnegRow (33 : Fin 49)) (sourceRow BetaKernel.j0.rows 11) 1 1 = true := by decide +kernel
private theorem check115 : checkLift tableSlot (nonnegRow (34 : Fin 49)) (sourceRow BetaKernel.j0.rows 381) 1 1 = true := by decide +kernel
private theorem check116 : checkLift tableSlot (nonnegRow (35 : Fin 49)) (sourceRow BetaKernel.j0.rows 1) 1 1 = true := by decide +kernel
private theorem check117 : checkLift tableSlot (nonnegRow (36 : Fin 49)) (sourceRow BetaKernel.j0.rows 254) 1 1 = true := by decide +kernel
private theorem check118 : checkLift tableSlot (nonnegRow (37 : Fin 49)) (sourceRow BetaKernel.j0.rows 386) 1 1 = true := by decide +kernel
private theorem check119 : checkLift tableSlot (nonnegRow (38 : Fin 49)) (sourceRow BetaKernel.j0.rows 163) 1 1 = true := by decide +kernel
private theorem check120 : checkLift tableSlot (nonnegRow (39 : Fin 49)) (sourceRow BetaKernel.j0.rows 52) 1 1 = true := by decide +kernel
private theorem check121 : checkLift tableSlot (nonnegRow (40 : Fin 49)) (sourceRow BetaKernel.j0.rows 314) 1 1 = true := by decide +kernel
private theorem check122 : checkLift tableSlot (nonnegRow (41 : Fin 49)) (sourceRow BetaKernel.j0.rows 101) 1 1 = true := by decide +kernel
private theorem check123 : checkLift tableSlot (nonnegRow (42 : Fin 49)) (sourceRow BetaKernel.j0.rows 2) 1 1 = true := by decide +kernel
private theorem check124 : checkLift tableSlot (nonnegRow (43 : Fin 49)) (sourceRow BetaKernel.j0.rows 172) 1 1 = true := by decide +kernel
private theorem check125 : checkLift tableSlot (nonnegRow (44 : Fin 49)) (sourceRow BetaKernel.j0.rows 235) 1 1 = true := by decide +kernel
private theorem check126 : checkLift tableSlot (nonnegRow (45 : Fin 49)) (sourceRow BetaKernel.j0.rows 20) 1 1 = true := by decide +kernel
private theorem check127 : checkLift tableSlot (nonnegRow (46 : Fin 49)) (sourceRow BetaKernel.j0.rows 5) 1 1 = true := by decide +kernel
private theorem check128 : checkLift tableSlot (nonnegRow (47 : Fin 49)) (sourceRow BetaKernel.j0.rows 364) 1 1 = true := by decide +kernel
private theorem check129 : checkLift tableSlot (nonnegRow (48 : Fin 49)) (sourceRow BetaKernel.j0.rows 457) 1 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 130) :
    BetaKernel.j0.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.j0.rows 917).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow0 _ 8388608 1 check0 y _ zero slot (sat bRow0 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 918).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow1 _ 8388608 1 check1 y _ zero slot (sat bRow1 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 919).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow2 _ 8388608 1 check2 y _ zero slot (sat bRow2 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 920).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow3 _ 8388608 1 check3 y _ zero slot (sat bRow3 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 921).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow4 _ 8388608 1 check4 y _ zero slot (sat bRow4 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 922).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow5 _ 8388608 1 check5 y _ zero slot (sat bRow5 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 923).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow6 _ 8388608 1 check6 y _ zero slot (sat bRow6 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 924).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow7 _ 8388608 1 check7 y _ zero slot (sat bRow7 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 925).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow8 _ 8388608 1 check8 y _ zero slot (sat bRow8 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 926).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow9 _ 8388608 1 check9 y _ zero slot (sat bRow9 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 927).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow10 _ 8388608 1 check10 y _ zero slot (sat bRow10 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 928).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow11 _ 8388608 1 check11 y _ zero slot (sat bRow11 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 929).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow12 _ 8388608 1 check12 y _ zero slot (sat bRow12 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 930).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow13 _ 8388608 1 check13 y _ zero slot (sat bRow13 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 931).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow14 _ 8388608 1 check14 y _ zero slot (sat bRow14 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 932).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow15 _ 8388608 1 check15 y _ zero slot (sat bRow15 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 933).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow16 _ 8388608 1 check16 y _ zero slot (sat bRow16 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 934).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow17 _ 8388608 1 check17 y _ zero slot (sat bRow17 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 935).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow18 _ 8388608 1 check18 y _ zero slot (sat bRow18 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 936).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow19 _ 8388608 1 check19 y _ zero slot (sat bRow19 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 937).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow20 _ 8388608 1 check20 y _ zero slot (sat bRow20 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 938).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow21 _ 8388608 1 check21 y _ zero slot (sat bRow21 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 939).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check22 y _ zero slot (sat bRow22 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 940).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow23 _ 8388608 1 check23 y _ zero slot (sat bRow23 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 941).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow24 _ 8388608 1 check24 y _ zero slot (sat bRow24 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 942).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow25 _ 8388608 1 check25 y _ zero slot (sat bRow25 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 943).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow26 _ 8388608 1 check26 y _ zero slot (sat bRow26 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 944).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow27 _ 8388608 1 check27 y _ zero slot (sat bRow27 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 945).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow28 _ 8388608 1 check28 y _ zero slot (sat bRow28 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 946).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow29 _ 8388608 1 check29 y _ zero slot (sat bRow29 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 947).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow30 _ 8388608 1 check30 y _ zero slot (sat bRow30 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 948).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow31 _ 8388608 1 check31 y _ zero slot (sat bRow31 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 949).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow32 _ 8388608 1 check32 y _ zero slot (sat bRow32 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 950).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow33 _ 8388608 1 check33 y _ zero slot (sat bRow33 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 951).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow34 _ 8388608 1 check34 y _ zero slot (sat bRow34 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 952).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow35 _ 8388608 1 check35 y _ zero slot (sat bRow35 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 953).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow36 _ 8388608 1 check36 y _ zero slot (sat bRow36 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 954).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow37 _ 8388608 1 check37 y _ zero slot (sat bRow37 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 955).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow38 _ 8388608 1 check38 y _ zero slot (sat bRow38 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 956).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow39 _ 8388608 1 check39 y _ zero slot (sat bRow39 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 957).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow40 _ 8388608 1 check40 y _ zero slot (sat bRow40 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 958).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow41 _ 8388608 1 check41 y _ zero slot (sat bRow41 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 959).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow42 _ 8388608 1 check42 y _ zero slot (sat bRow42 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 960).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow43 _ 8388608 1 check43 y _ zero slot (sat bRow43 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 961).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow44 _ 8388608 1 check44 y _ zero slot (sat bRow44 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 962).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow45 _ 8388608 1 check45 y _ zero slot (sat bRow45 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 963).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow46 _ 8388608 1 check46 y _ zero slot (sat bRow46 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 964).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow47 _ 8388608 1 check47 y _ zero slot (sat bRow47 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 965).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow48 _ 8388608 1 check48 y _ zero slot (sat bRow48 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 966).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow49 _ 8388608 1 check49 y _ zero slot (sat bRow49 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 967).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow50 _ 8388608 1 check50 y _ zero slot (sat bRow50 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 968).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow51 _ 8388608 1 check51 y _ zero slot (sat bRow51 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 969).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow52 _ 8388608 1 check52 y _ zero slot (sat bRow52 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 970).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow53 _ 8388608 1 check53 y _ zero slot (sat bRow53 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 971).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow54 _ 8388608 1 check54 y _ zero slot (sat bRow54 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 972).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow55 _ 8388608 1 check55 y _ zero slot (sat bRow55 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 973).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow56 _ 8388608 1 check56 y _ zero slot (sat bRow56 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 974).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow57 _ 8388608 1 check57 y _ zero slot (sat bRow57 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 975).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow58 _ 8388608 1 check58 y _ zero slot (sat bRow58 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 976).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow59 _ 8388608 1 check59 y _ zero slot (sat bRow59 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 977).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow60 _ 8388608 1 check60 y _ zero slot (sat bRow60 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 978).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow61 _ 8388608 1 check61 y _ zero slot (sat bRow61 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 979).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow62 _ 8388608 1 check62 y _ zero slot (sat bRow62 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 980).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow63 _ 4194304 1 check63 y _ zero slot (sat bRow63 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 981).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow64 _ 8388608 1 check64 y _ zero slot (sat bRow64 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 982).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow65 _ 4194304 1 check65 y _ zero slot (sat bRow65 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 983).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow66 _ 8388608 1 check66 y _ zero slot (sat bRow66 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 984).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow67 _ 8388608 1 check67 y _ zero slot (sat bRow67 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 985).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow68 _ 8388608 1 check68 y _ zero slot (sat bRow68 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 986).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow69 _ 8388608 1 check69 y _ zero slot (sat bRow69 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 987).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow70 _ 8388608 1 check70 y _ zero slot (sat bRow70 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 988).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow71 _ 8388608 1 check71 y _ zero slot (sat bRow71 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 989).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow72 _ 8388608 1 check72 y _ zero slot (sat bRow72 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 990).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow73 _ 8388608 1 check73 y _ zero slot (sat bRow73 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 991).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow74 _ 8388608 1 check74 y _ zero slot (sat bRow74 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 992).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow75 _ 8388608 1 check75 y _ zero slot (sat bRow75 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 993).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow76 _ 8388608 1 check76 y _ zero slot (sat bRow76 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 994).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow77 _ 8388608 1 check77 y _ zero slot (sat bRow77 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 995).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow78 _ 8388608 1 check78 y _ zero slot (sat bRow78 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 996).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow79 _ 8388608 1 check79 y _ zero slot (sat bRow79 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 997).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow80 _ 8388608 1 check80 y _ zero slot (sat bRow80 (by simp [bRows]))
  · change (sourceRow BetaKernel.j0.rows 45).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (0 : Fin 49)) _ 1 1 check81 y _ zero slot (nonnegRow_sat _ 0 (nn 0))
  · change (sourceRow BetaKernel.j0.rows 342).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (1 : Fin 49)) _ 1 1 check82 y _ zero slot (nonnegRow_sat _ 1 (nn 1))
  · change (sourceRow BetaKernel.j0.rows 117).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (2 : Fin 49)) _ 1 1 check83 y _ zero slot (nonnegRow_sat _ 2 (nn 2))
  · change (sourceRow BetaKernel.j0.rows 478).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (3 : Fin 49)) _ 1 1 check84 y _ zero slot (nonnegRow_sat _ 3 (nn 3))
  · change (sourceRow BetaKernel.j0.rows 480).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (4 : Fin 49)) _ 1 1 check85 y _ zero slot (nonnegRow_sat _ 4 (nn 4))
  · change (sourceRow BetaKernel.j0.rows 225).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (5 : Fin 49)) _ 1 1 check86 y _ zero slot (nonnegRow_sat _ 5 (nn 5))
  · change (sourceRow BetaKernel.j0.rows 348).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (6 : Fin 49)) _ 1 1 check87 y _ zero slot (nonnegRow_sat _ 6 (nn 6))
  · change (sourceRow BetaKernel.j0.rows 66).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (7 : Fin 49)) _ 1 1 check88 y _ zero slot (nonnegRow_sat _ 7 (nn 7))
  · change (sourceRow BetaKernel.j0.rows 130).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (8 : Fin 49)) _ 1 1 check89 y _ zero slot (nonnegRow_sat _ 8 (nn 8))
  · change (sourceRow BetaKernel.j0.rows 299).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (9 : Fin 49)) _ 1 1 check90 y _ zero slot (nonnegRow_sat _ 9 (nn 9))
  · change (sourceRow BetaKernel.j0.rows 71).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (10 : Fin 49)) _ 1 1 check91 y _ zero slot (nonnegRow_sat _ 10 (nn 10))
  · change (sourceRow BetaKernel.j0.rows 137).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (11 : Fin 49)) _ 1 1 check92 y _ zero slot (nonnegRow_sat _ 11 (nn 11))
  · change (sourceRow BetaKernel.j0.rows 184).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (12 : Fin 49)) _ 1 1 check93 y _ zero slot (nonnegRow_sat _ 12 (nn 12))
  · change (sourceRow BetaKernel.j0.rows 341).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (13 : Fin 49)) _ 1 1 check94 y _ zero slot (nonnegRow_sat _ 13 (nn 13))
  · change (sourceRow BetaKernel.j0.rows 340).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (14 : Fin 49)) _ 1 1 check95 y _ zero slot (nonnegRow_sat _ 14 (nn 14))
  · change (sourceRow BetaKernel.j0.rows 177).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (15 : Fin 49)) _ 1 1 check96 y _ zero slot (nonnegRow_sat _ 15 (nn 15))
  · change (sourceRow BetaKernel.j0.rows 168).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (16 : Fin 49)) _ 1 1 check97 y _ zero slot (nonnegRow_sat _ 16 (nn 16))
  · change (sourceRow BetaKernel.j0.rows 68).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (17 : Fin 49)) _ 1 1 check98 y _ zero slot (nonnegRow_sat _ 17 (nn 17))
  · change (sourceRow BetaKernel.j0.rows 447).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (18 : Fin 49)) _ 1 1 check99 y _ zero slot (nonnegRow_sat _ 18 (nn 18))
  · change (sourceRow BetaKernel.j0.rows 61).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (19 : Fin 49)) _ 1 1 check100 y _ zero slot (nonnegRow_sat _ 19 (nn 19))
  · change (sourceRow BetaKernel.j0.rows 405).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (20 : Fin 49)) _ 1 1 check101 y _ zero slot (nonnegRow_sat _ 20 (nn 20))
  · change (sourceRow BetaKernel.j0.rows 320).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (21 : Fin 49)) _ 1 1 check102 y _ zero slot (nonnegRow_sat _ 21 (nn 21))
  · change (sourceRow BetaKernel.j0.rows 391).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (22 : Fin 49)) _ 1 1 check103 y _ zero slot (nonnegRow_sat _ 22 (nn 22))
  · change (sourceRow BetaKernel.j0.rows 295).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (23 : Fin 49)) _ 1 1 check104 y _ zero slot (nonnegRow_sat _ 23 (nn 23))
  · change (sourceRow BetaKernel.j0.rows 198).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (24 : Fin 49)) _ 1 1 check105 y _ zero slot (nonnegRow_sat _ 24 (nn 24))
  · change (sourceRow BetaKernel.j0.rows 236).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (25 : Fin 49)) _ 1 1 check106 y _ zero slot (nonnegRow_sat _ 25 (nn 25))
  · change (sourceRow BetaKernel.j0.rows 133).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (26 : Fin 49)) _ 1 1 check107 y _ zero slot (nonnegRow_sat _ 26 (nn 26))
  · change (sourceRow BetaKernel.j0.rows 428).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (27 : Fin 49)) _ 1 1 check108 y _ zero slot (nonnegRow_sat _ 27 (nn 27))
  · change (sourceRow BetaKernel.j0.rows 78).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (28 : Fin 49)) _ 1 1 check109 y _ zero slot (nonnegRow_sat _ 28 (nn 28))
  · change (sourceRow BetaKernel.j0.rows 291).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (29 : Fin 49)) _ 1 1 check110 y _ zero slot (nonnegRow_sat _ 29 (nn 29))
  · change (sourceRow BetaKernel.j0.rows 269).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (30 : Fin 49)) _ 1 1 check111 y _ zero slot (nonnegRow_sat _ 30 (nn 30))
  · change (sourceRow BetaKernel.j0.rows 106).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (31 : Fin 49)) _ 1 1 check112 y _ zero slot (nonnegRow_sat _ 31 (nn 31))
  · change (sourceRow BetaKernel.j0.rows 165).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (32 : Fin 49)) _ 1 1 check113 y _ zero slot (nonnegRow_sat _ 32 (nn 32))
  · change (sourceRow BetaKernel.j0.rows 11).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (33 : Fin 49)) _ 1 1 check114 y _ zero slot (nonnegRow_sat _ 33 (nn 33))
  · change (sourceRow BetaKernel.j0.rows 381).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (34 : Fin 49)) _ 1 1 check115 y _ zero slot (nonnegRow_sat _ 34 (nn 34))
  · change (sourceRow BetaKernel.j0.rows 1).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (35 : Fin 49)) _ 1 1 check116 y _ zero slot (nonnegRow_sat _ 35 (nn 35))
  · change (sourceRow BetaKernel.j0.rows 254).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (36 : Fin 49)) _ 1 1 check117 y _ zero slot (nonnegRow_sat _ 36 (nn 36))
  · change (sourceRow BetaKernel.j0.rows 386).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (37 : Fin 49)) _ 1 1 check118 y _ zero slot (nonnegRow_sat _ 37 (nn 37))
  · change (sourceRow BetaKernel.j0.rows 163).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (38 : Fin 49)) _ 1 1 check119 y _ zero slot (nonnegRow_sat _ 38 (nn 38))
  · change (sourceRow BetaKernel.j0.rows 52).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (39 : Fin 49)) _ 1 1 check120 y _ zero slot (nonnegRow_sat _ 39 (nn 39))
  · change (sourceRow BetaKernel.j0.rows 314).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (40 : Fin 49)) _ 1 1 check121 y _ zero slot (nonnegRow_sat _ 40 (nn 40))
  · change (sourceRow BetaKernel.j0.rows 101).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (41 : Fin 49)) _ 1 1 check122 y _ zero slot (nonnegRow_sat _ 41 (nn 41))
  · change (sourceRow BetaKernel.j0.rows 2).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (42 : Fin 49)) _ 1 1 check123 y _ zero slot (nonnegRow_sat _ 42 (nn 42))
  · change (sourceRow BetaKernel.j0.rows 172).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (43 : Fin 49)) _ 1 1 check124 y _ zero slot (nonnegRow_sat _ 43 (nn 43))
  · change (sourceRow BetaKernel.j0.rows 235).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (44 : Fin 49)) _ 1 1 check125 y _ zero slot (nonnegRow_sat _ 44 (nn 44))
  · change (sourceRow BetaKernel.j0.rows 20).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (45 : Fin 49)) _ 1 1 check126 y _ zero slot (nonnegRow_sat _ 45 (nn 45))
  · change (sourceRow BetaKernel.j0.rows 5).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (46 : Fin 49)) _ 1 1 check127 y _ zero slot (nonnegRow_sat _ 46 (nn 46))
  · change (sourceRow BetaKernel.j0.rows 364).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (47 : Fin 49)) _ 1 1 check128 y _ zero slot (nonnegRow_sat _ 47 (nn 47))
  · change (sourceRow BetaKernel.j0.rows 457).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (48 : Fin 49)) _ 1 1 check129 y _ zero slot (nonnegRow_sat _ 48 (nn 48))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.j0
