import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part00_a4071d5298338389
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part08_39bf08dda3ba45f0
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part16_1e0dd82392cc15c2
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part24_d494057866d8637f
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part32_f2cf9ec20150c5d6
set_option Elab.async false

-- merge9 module CP_LowJoinTileData00
section Merged_CP_LowJoinTileData00

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData00
open LowJoinTileTable

def rows : List (Row 0) := LowJoinTileData00Part00.rows ++ LowJoinTileData00Part01.rows ++ LowJoinTileData00Part02.rows ++ LowJoinTileData00Part03.rows ++ LowJoinTileData00Part04.rows ++ LowJoinTileData00Part05.rows ++ LowJoinTileData00Part06.rows ++ LowJoinTileData00Part07.rows ++ LowJoinTileData00Part08.rows ++ LowJoinTileData00Part09.rows ++ LowJoinTileData00Part10.rows ++ LowJoinTileData00Part11.rows ++ LowJoinTileData00Part12.rows ++ LowJoinTileData00Part13.rows ++ LowJoinTileData00Part14.rows ++ LowJoinTileData00Part15.rows ++ LowJoinTileData00Part16.rows ++ LowJoinTileData00Part17.rows ++ LowJoinTileData00Part18.rows ++ LowJoinTileData00Part19.rows ++ LowJoinTileData00Part20.rows ++ LowJoinTileData00Part21.rows ++ LowJoinTileData00Part22.rows ++ LowJoinTileData00Part23.rows ++ LowJoinTileData00Part24.rows ++ LowJoinTileData00Part25.rows ++ LowJoinTileData00Part26.rows ++ LowJoinTileData00Part27.rows ++ LowJoinTileData00Part28.rows ++ LowJoinTileData00Part29.rows ++ LowJoinTileData00Part30.rows ++ LowJoinTileData00Part31.rows ++ LowJoinTileData00Part32.rows

theorem rows_keys : rows.map key = keys 0 := by
  simp only [rows,List.map_append,LowJoinTileData00Part00.rows_sourceKeys,LowJoinTileData00Part01.rows_sourceKeys,LowJoinTileData00Part02.rows_sourceKeys,LowJoinTileData00Part03.rows_sourceKeys,LowJoinTileData00Part04.rows_sourceKeys,LowJoinTileData00Part05.rows_sourceKeys,LowJoinTileData00Part06.rows_sourceKeys,LowJoinTileData00Part07.rows_sourceKeys,LowJoinTileData00Part08.rows_sourceKeys,LowJoinTileData00Part09.rows_sourceKeys,LowJoinTileData00Part10.rows_sourceKeys,LowJoinTileData00Part11.rows_sourceKeys,LowJoinTileData00Part12.rows_sourceKeys,LowJoinTileData00Part13.rows_sourceKeys,LowJoinTileData00Part14.rows_sourceKeys,LowJoinTileData00Part15.rows_sourceKeys,LowJoinTileData00Part16.rows_sourceKeys,LowJoinTileData00Part17.rows_sourceKeys,LowJoinTileData00Part18.rows_sourceKeys,LowJoinTileData00Part19.rows_sourceKeys,LowJoinTileData00Part20.rows_sourceKeys,LowJoinTileData00Part21.rows_sourceKeys,LowJoinTileData00Part22.rows_sourceKeys,LowJoinTileData00Part23.rows_sourceKeys,LowJoinTileData00Part24.rows_sourceKeys,LowJoinTileData00Part25.rows_sourceKeys,LowJoinTileData00Part26.rows_sourceKeys,LowJoinTileData00Part27.rows_sourceKeys,LowJoinTileData00Part28.rows_sourceKeys,LowJoinTileData00Part29.rows_sourceKeys,LowJoinTileData00Part30.rows_sourceKeys,LowJoinTileData00Part31.rows_sourceKeys,LowJoinTileData00Part32.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 0 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 0 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData00

end Merged_CP_LowJoinTileData00

-- merge9 module CP_LowJoinTileData01
section Merged_CP_LowJoinTileData01

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData01
open LowJoinTileTable

def rows : List (Row 1) := LowJoinTileData01Part00.rows ++ LowJoinTileData01Part01.rows ++ LowJoinTileData01Part02.rows ++ LowJoinTileData01Part03.rows

theorem rows_keys : rows.map key = keys 1 := by
  simp only [rows,List.map_append,LowJoinTileData01Part00.rows_sourceKeys,LowJoinTileData01Part01.rows_sourceKeys,LowJoinTileData01Part02.rows_sourceKeys,LowJoinTileData01Part03.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 1 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 1 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData01

end Merged_CP_LowJoinTileData01
