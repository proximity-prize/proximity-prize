import ProximityPrize.SubmissionLower.CP_LowJoinTileData11
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinTileData12Part02_84184582a1858f15
import ProximityPrize.SubmissionLower.CP_Batch_LowJoinCompanionCert00_025a6ccd6d64fae4
set_option Elab.async false

-- merge9 module CP_LowJoinTileData12
section Merged_CP_LowJoinTileData12

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData12
open LowJoinTileTable

def rows : List (Row 12) := LowJoinTileData12Part00.rows ++ LowJoinTileData12Part01.rows ++ LowJoinTileData12Part02.rows

theorem rows_keys : rows.map key = keys 12 := by
  simp only [rows,List.map_append,LowJoinTileData12Part00.rows_sourceKeys,LowJoinTileData12Part01.rows_sourceKeys,LowJoinTileData12Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 12 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 12 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData12

end Merged_CP_LowJoinTileData12

-- merge9 module CP_LowJoinTileData13
section Merged_CP_LowJoinTileData13

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData13
open LowJoinTileTable

def rows : List (Row 13) := LowJoinTileData13Part00.rows ++ LowJoinTileData13Part01.rows ++ LowJoinTileData13Part02.rows

theorem rows_keys : rows.map key = keys 13 := by
  simp only [rows,List.map_append,LowJoinTileData13Part00.rows_sourceKeys,LowJoinTileData13Part01.rows_sourceKeys,LowJoinTileData13Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 13 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 13 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData13

end Merged_CP_LowJoinTileData13

-- merge9 module CP_LowJoinTileData14
section Merged_CP_LowJoinTileData14

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData14
open LowJoinTileTable

def rows : List (Row 14) := LowJoinTileData14Part00.rows ++ LowJoinTileData14Part01.rows ++ LowJoinTileData14Part02.rows

theorem rows_keys : rows.map key = keys 14 := by
  simp only [rows,List.map_append,LowJoinTileData14Part00.rows_sourceKeys,LowJoinTileData14Part01.rows_sourceKeys,LowJoinTileData14Part02.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 14 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 14 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData14

end Merged_CP_LowJoinTileData14

-- merge9 module CP_LowJoinTileData15
section Merged_CP_LowJoinTileData15

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData15
open LowJoinTileTable

def rows : List (Row 15) := LowJoinTileData15Part00.rows ++ LowJoinTileData15Part01.rows

theorem rows_keys : rows.map key = keys 15 := by
  simp only [rows,List.map_append,LowJoinTileData15Part00.rows_sourceKeys,LowJoinTileData15Part01.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 15 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 15 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData15

end Merged_CP_LowJoinTileData15

-- merge9 module CP_LowJoinTileData16
section Merged_CP_LowJoinTileData16

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData16
open LowJoinTileTable

def rows : List (Row 16) := LowJoinTileData16Part00.rows ++ LowJoinTileData16Part01.rows

theorem rows_keys : rows.map key = keys 16 := by
  simp only [rows,List.map_append,LowJoinTileData16Part00.rows_sourceKeys,LowJoinTileData16Part01.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 16 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 16 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData16

end Merged_CP_LowJoinTileData16

-- merge9 module CP_LowJoinTileData17
section Merged_CP_LowJoinTileData17

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace LowJoinTileData17
open LowJoinTileTable

def rows : List (Row 17) := LowJoinTileData17Part00.rows ++ LowJoinTileData17Part01.rows

theorem rows_keys : rows.map key = keys 17 := by
  simp only [rows,List.map_append,LowJoinTileData17Part00.rows_sourceKeys,LowJoinTileData17Part01.rows_sourceKeys]
  decide +kernel

theorem point {r : K1_13.Shape} (hr : Height2307Bands.Admits 17 r)
    (x : K1_13.Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox (r.plus x) (Low6969Prices.fullCap 16)) :
    ∃ l fee, LowJoinPointCheck.admission 17 r x l fee :=
  of_rows rows rows_keys hr x hv strong fit

end LowJoinTileData17

end Merged_CP_LowJoinTileData17
