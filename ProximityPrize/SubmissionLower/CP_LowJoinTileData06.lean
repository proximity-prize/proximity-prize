import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData02Part03_f381731dd8aa33df
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData04Part03_f9fea2600c340738
set_option Elab.async false

-- merge9 module CP_LowJoinTileData04
section Merged_CP_LowJoinTileData04

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData04
open LowJoinTileTable

def rows : List (Row 4) := LowJoinTileData04Part00.rows ++ LowJoinTileData04Part01.rows ++ LowJoinTileData04Part02.rows ++ LowJoinTileData04Part03.rows

theorem rows_keys : rows.map key = keys 4 := by
  simp only [rows,List.map_append,LowJoinTileData04Part00.rows_sourceKeys,LowJoinTileData04Part01.rows_sourceKeys,LowJoinTileData04Part02.rows_sourceKeys,LowJoinTileData04Part03.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 4 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 4 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData04

end Merged_CP_LowJoinTileData04

-- merge9 module CP_LowJoinTileData05
section Merged_CP_LowJoinTileData05

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData05
open LowJoinTileTable

def rows : List (Row 5) := LowJoinTileData05Part00.rows ++ LowJoinTileData05Part01.rows ++ LowJoinTileData05Part02.rows

theorem rows_keys : rows.map key = keys 5 := by
  simp only [rows,List.map_append,LowJoinTileData05Part00.rows_sourceKeys,LowJoinTileData05Part01.rows_sourceKeys,LowJoinTileData05Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 5 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 5 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData05

end Merged_CP_LowJoinTileData05

-- merge9 module CP_LowJoinTileData06
section Merged_CP_LowJoinTileData06

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData06
open LowJoinTileTable

def rows : List (Row 6) := LowJoinTileData06Part00.rows ++ LowJoinTileData06Part01.rows ++ LowJoinTileData06Part02.rows

theorem rows_keys : rows.map key = keys 6 := by
  simp only [rows,List.map_append,LowJoinTileData06Part00.rows_sourceKeys,LowJoinTileData06Part01.rows_sourceKeys,LowJoinTileData06Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 6 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 6 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData06

end Merged_CP_LowJoinTileData06
