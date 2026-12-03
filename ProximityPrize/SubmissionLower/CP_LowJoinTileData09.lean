import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData04Part03_f9fea2600c340738
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData07Part01_2dc1dda8cd006c2d
set_option Elab.async false

-- merge9 module CP_LowJoinTileData07
section Merged_CP_LowJoinTileData07

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData07
open LowJoinTileTable

def rows : List (Row 7) := LowJoinTileData07Part00.rows ++ LowJoinTileData07Part01.rows ++ LowJoinTileData07Part02.rows

theorem rows_keys : rows.map key = keys 7 := by
  simp only [rows,List.map_append,LowJoinTileData07Part00.rows_sourceKeys,LowJoinTileData07Part01.rows_sourceKeys,LowJoinTileData07Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 7 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 7 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData07

end Merged_CP_LowJoinTileData07

-- merge9 module CP_LowJoinTileData08
section Merged_CP_LowJoinTileData08

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData08
open LowJoinTileTable

def rows : List (Row 8) := LowJoinTileData08Part00.rows ++ LowJoinTileData08Part01.rows ++ LowJoinTileData08Part02.rows

theorem rows_keys : rows.map key = keys 8 := by
  simp only [rows,List.map_append,LowJoinTileData08Part00.rows_sourceKeys,LowJoinTileData08Part01.rows_sourceKeys,LowJoinTileData08Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 8 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 8 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData08

end Merged_CP_LowJoinTileData08

-- merge9 module CP_LowJoinTileData09
section Merged_CP_LowJoinTileData09

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData09
open LowJoinTileTable

def rows : List (Row 9) := LowJoinTileData09Part00.rows ++ LowJoinTileData09Part01.rows ++ LowJoinTileData09Part02.rows

theorem rows_keys : rows.map key = keys 9 := by
  simp only [rows,List.map_append,LowJoinTileData09Part00.rows_sourceKeys,LowJoinTileData09Part01.rows_sourceKeys,LowJoinTileData09Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 9 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 9 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData09

end Merged_CP_LowJoinTileData09
