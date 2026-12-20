import ProximityPrize.SubmissionLower.AnchorRankGroup22
import ProximityPrize.SubmissionLower.AnchorRankGroup24
import ProximityPrize.SubmissionLower.AnchorRankGroup28
import ProximityPrize.SubmissionLower.AnchorRankGroup30
import ProximityPrize.SubmissionLower.AnchorRankGroup39
import ProximityPrize.SubmissionLower.AnchorRankGroup4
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
private theorem baseStats_62_28 : tailBase 62 28 = (31465, 1360100, 1115485, 63772450) := by decide +kernel
private theorem plateStats_62_28 : tailPlate 62 28 = (1015, 41615) := by decide +kernel
theorem scalarA_179_62_28 : statsWU 179 62 28 = (151235, 15792385, 6026055, 1941825935) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
theorem scalarA_180_62_28 : statsWU 180 62 28 = (152250, 15975085, 6067670, 1974711935) :=
  statsWU_of_cached (by decide) baseStats_62_28 plateStats_62_28 (by decide +kernel)
private theorem baseStats_62_29 : tailBase 62 29 = (31620, 1367225, 1124775, 64112525) := by decide +kernel
private theorem plateStats_62_29 : tailPlate 62 29 = (1020, 41915) := by decide +kernel
theorem scalarA_179_62_29 : statsWU 179 62 29 = (151980, 15870605, 6070745, 1951417505) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
theorem scalarA_180_62_29 : statsWU 180 62 29 = (153000, 16054205, 6112660, 1984465505) :=
  statsWU_of_cached (by decide) baseStats_62_29 plateStats_62_29 (by decide +kernel)
private theorem baseStats_66_30 : tailBase 66 30 = (37851, 1743440, 1430650, 87080240) := by decide +kernel
private theorem plateStats_66_30 : tailPlate 66 30 = (1147, 50096) := by decide +kernel
theorem scalarA_191_66_30 : statsWU 191 66 30 = (182373, 20314517, 7742746, 2664654197) :=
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
theorem scalarA_184_68_31 : statsWU 184 68 31 = (183616, 19889200, 8015248, 2522040848) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_185_68_31 : statsWU 185 68 31 = (184832, 20114160, 8069984, 2563658448) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
theorem scalarA_186_68_31 : statsWU 186 68 31 = (186048, 20340336, 8124720, 2605727184) :=
  statsWU_of_cached (by decide) baseStats_68_31 plateStats_68_31 (by decide +kernel)
private theorem baseStats_68_33 : tailBase 68 33 = (41616, 1976658, 1629178, 101765094) := by decide +kernel
private theorem plateStats_68_33 : tailPlate 68 33 = (1224, 55267) := by decide +kernel
theorem scalarA_258_68_33 : statsWU 258 68 33 = (275400, 40083450, 12185175, 7023875550) :=
  statsWU_of_cached (by decide) baseStats_68_33 plateStats_68_33 (by decide +kernel)
private theorem baseStats_69_31 : tailBase 69 31 = (43056, 2074384, 1700096, 108364256) := by decide +kernel
private theorem plateStats_69_31 : tailPlate 69 31 = (1248, 56944) := by decide +kernel
theorem scalarA_180_69_31 : statsWU 180 69 31 = (182832, 19476496, 8077824, 2421028064) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_181_69_31 : statsWU 181 69 31 = (184080, 19702384, 8134768, 2461913792) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_182_69_31 : statsWU 182 69 31 = (185328, 19929520, 8191712, 2503252544) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)
theorem scalarA_186_69_31 : statsWU 186 69 31 = (190320, 20850544, 8419488, 2673187712) :=
  statsWU_of_cached (by decide) baseStats_69_31 plateStats_69_31 (by decide +kernel)

end Koala7000.Anchor25QCert
