import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData00Part32_f2cf9ec20150c5d6
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData02Part03_f381731dd8aa33df
set_option Elab.async false

-- merge9 module CP_LowJoinTileData02
section Merged_CP_LowJoinTileData02

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData02
open LowJoinTileTable

def rows : List (Row 2) := LowJoinTileData02Part00.rows ++ LowJoinTileData02Part01.rows ++ LowJoinTileData02Part02.rows ++ LowJoinTileData02Part03.rows

theorem rows_keys : rows.map key = keys 2 := by
  simp only [rows,List.map_append,LowJoinTileData02Part00.rows_sourceKeys,LowJoinTileData02Part01.rows_sourceKeys,LowJoinTileData02Part02.rows_sourceKeys,LowJoinTileData02Part03.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 2 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 2 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData02

end Merged_CP_LowJoinTileData02

-- merge9 module CP_LowJoinTileData03
section Merged_CP_LowJoinTileData03

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData03
open LowJoinTileTable

def rows : List (Row 3) := LowJoinTileData03Part00.rows ++ LowJoinTileData03Part01.rows ++ LowJoinTileData03Part02.rows ++ LowJoinTileData03Part03.rows

theorem rows_keys : rows.map key = keys 3 := by
  simp only [rows,List.map_append,LowJoinTileData03Part00.rows_sourceKeys,LowJoinTileData03Part01.rows_sourceKeys,LowJoinTileData03Part02.rows_sourceKeys,LowJoinTileData03Part03.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 3 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 3 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData03

end Merged_CP_LowJoinTileData03
