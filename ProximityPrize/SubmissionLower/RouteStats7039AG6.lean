import ProximityPrize.SubmissionLower.AnchorRankGroup15
import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup26
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup35
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup41
import ProximityPrize.SubmissionLower.AnchorStatsTail7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 62000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert

open BTree renaming node → n, leaf → l
private abbrev quad (a b c d : Nat) : BTree Nat :=
  n (n (l a) (l b)) (n (l c) (l d))

private theorem baseStats_60_27 : tailBase 60 27 = (28560, 1194046, 978992, 54159994) := by decide +kernel
private theorem plateStats_60_27 : tailPlate 60 27 = (952, 37758) := by decide +kernel
theorem scalarA_191_60_27 : statsWU 191 60 27 = (154224, 16964878, 5963048, 2215853066) :=
  statsWU_of_cached (by decide) baseStats_60_27 plateStats_60_27 (by decide +kernel)
theorem scalarA_211_60_27 : statsWU 211 60 27 = (173264, 20801438, 6718208, 2989552986) :=
  statsWU_of_cached (by decide) baseStats_60_27 plateStats_60_27 (by decide +kernel)
private theorem baseStats_63_28 : tailBase 63 28 = (32886, 1444548, 1182678, 68832834) := by decide +kernel
private theorem plateStats_63_28 : tailPlate 63 28 = (1044, 43442) := by decide +kernel
theorem scalarA_217_63_28 : statsWU 217 63 28 = (194706, 24099348, 7916188, 3564468474) :=
  statsWU_of_cached (by decide) baseStats_63_28 plateStats_63_28 (by decide +kernel)
private theorem baseStats_63_29 : tailBase 63 29 = (33075, 1453375, 1194095, 69260975) := by decide +kernel
private theorem plateStats_63_29 : tailPlate 63 29 = (1050, 43805) := by decide +kernel
theorem scalarA_183_63_29 : statsWU 183 63 29 = (160125, 17080525, 6494500, 2146401425) :=
  statsWU_of_cached (by decide) baseStats_63_29 plateStats_63_29 (by decide +kernel)
theorem scalarA_186_63_29 : statsWU 186 63 29 = (163275, 17663275, 6625915, 2254212275) :=
  statsWU_of_cached (by decide) baseStats_63_29 plateStats_63_29 (by decide +kernel)
private theorem baseStats_64_29 : tailBase 64 29 = (34560, 1542870, 1265740, 74702250) := by decide +kernel
private theorem plateStats_64_29 : tailPlate 64 29 = (1080, 45725) := by decide +kernel
theorem scalarA_187_64_29 : statsWU 187 64 29 = (168480, 18349830, 6935640, 2355560730) :=
  statsWU_of_cached (by decide) baseStats_64_29 plateStats_64_29 (by decide +kernel)
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem scalarA_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
theorem scalarA_213_66_30 : statsWU 213 66 30 = (207607, 25424402, 8844858, 3700421578) :=
  statsWU_of_cached (by decide) baseStats_66_30 plateStats_66_30 (by decide +kernel)
private theorem baseStats_67_33 : tailBase 67 33 = (39865, 1865325, 1538075, 94607975) := by decide +kernel
private theorem plateStats_67_33 : tailPlate 67 33 = (1190, 52955) := by decide +kernel
theorem scalarA_254_67_33 : statsWU 254 67 33 = (263585, 37772385, 11493615, 6516602435) :=
  statsWU_of_cached (by decide) baseStats_67_33 plateStats_67_33 (by decide +kernel)
private theorem baseStats_68_31 : tailBase 68 31 = (41344, 1962928, 1611136, 101045648) := by decide +kernel
private theorem plateStats_68_31 : tailPlate 68 31 = (1216, 54736) := by decide +kernel
theorem scalarA_180_68_31 : statsWU 180 68 31 = (178752, 19001520, 7796304, 2360033168) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_181_68_31 : statsWU 181 68 31 = (179968, 19221616, 7851040, 2399870544) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_182_68_31 : statsWU 182 68 31 = (181184, 19442928, 7905776, 2440149328) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_183_68_31 : statsWU 183 68 31 = (182400, 19665456, 7960512, 2480871952) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_184_68_31 : statsWU 184 68 31 = (183616, 19889200, 8015248, 2522040848) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_185_68_31 : statsWU 185 68 31 = (184832, 20114160, 8069984, 2563658448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_217_68_31 : statsWU 217 68 31 = (223744, 27954928, 9821536, 4146890448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem scalarA_257_68_33 : statsWU 257 68 33 = (274176, 39767658, 12129908, 6942401214) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
private theorem baseStats_69_31 : tailBase 69 31 = (43056, 2074384, 1700096, 108364256) := by decide +kernel
private theorem plateStats_69_31 : tailPlate 69 31 = (1248, 56944) := by decide +kernel
theorem scalarA_180_69_31 : statsWU 180 69 31 = (182832, 19476496, 8077824, 2421028064) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_181_69_31 : statsWU 181 69 31 = (184080, 19702384, 8134768, 2461913792) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_182_69_31 : statsWU 182 69 31 = (185328, 19929520, 8191712, 2503252544) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_183_69_31 : statsWU 183 69 31 = (186576, 20157904, 8248656, 2545046816) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_184_69_31 : statsWU 184 69 31 = (187824, 20387536, 8305600, 2587299104) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_185_69_31 : statsWU 185 69 31 = (189072, 20618416, 8362544, 2630011904) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_186_69_31 : statsWU 186 69 31 = (190320, 20850544, 8419488, 2673187712) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)

end Koala7000.Anchor25QCert
