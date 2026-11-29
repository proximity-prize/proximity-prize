import ProximityPrize.SubmissionLower.Z6970H2307PointRows

set_option autoImplicit false

namespace Height2307PointCertificates
open Height2307Bands (Band)
open Height2307PointRowsCore (beginWidth covers endWidth)

inductive Segment where
  | tile (value : Tile)
  | gateRun (first last order bucket : Nat)

def Segment.tiles : Segment → List Tile
  | .tile value => [value]
  | .gateRun first last order bucket =>
    (List.range (last + 1 - first)).map fun i =>
      ⟨first + i, first + i, order, .gate, none, bucket⟩

structure RowData where
  t : Nat
  j : Nat
  segments : List Segment

def RowData.tiles (r : RowData) : List Tile := r.segments.flatMap Segment.tiles

def RowData.check (k : Band) (r : RowData) : Bool :=
  covers (endWidth k) (beginWidth r.j r.t) r.tiles && r.tiles.all (paid k r.j r.t)

def RowData.toRow {k : Band} (r : RowData) (h : r.check k = true) : Row k :=
  ⟨r.t, r.j, r.tiles, (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

def checkedRows {k : Band} (rs : List RowData) (h : rs.all (RowData.check k) = true) :
    List (Row k) :=
  rs.attach.map fun r => r.1.toRow (List.all_eq_true.mp h r.1 r.2)

open Height2307PointRowsCore (checkOrder checkOrder_mono geom room covers beginWidth endWidth)
open Height2307Bands (Band)

def runCheck (k : Band) (j t : Nat) : Segment → Bool
  | .tile r => paid k j t r
  | .gateRun lo hi m bucket =>
    (decide (0 < m) && checkOrder k bucket lo j m) &&
      (List.range (hi + 1 - lo)).all (fun i =>
        let r : Tile := ⟨lo+i,lo+i,m,.gate,none,bucket⟩
        decide (geom gates k j t r ∧ room gates k j t r))

theorem runCheck_sound (k : Band) (j t : Nat) (s : Segment) (h : runCheck k j t s = true) :
    s.tiles.all (paid k j t) = true := by
  cases s with
  | tile r => simpa [Segment.tiles, runCheck] using h
  | gateRun lo hi m bucket =>
    obtain ⟨hm, ho⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hg := (Bool.and_eq_true_iff.mp h).2
    simp only [Segment.tiles, List.all_map, Function.comp_def, List.all_eq_true]
    intro i hi
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨hm, checkOrder_mono k bucket lo (lo+i) j m (Nat.le_add_right lo i) ho⟩,
      List.all_eq_true.mp hg i hi⟩

def checkShared (k : Band) (row : RowData) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles && row.segments.all (runCheck k row.j row.t)

theorem checkShared_sound (k : Band) (row : RowData) (h : checkShared k row = true) :
    row.check k = true := by
  obtain ⟨hcover, hpaid⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hcover, ?_⟩
  simp only [RowData.tiles, List.all_flatMap]
  exact List.all_eq_true.mpr fun seg hs => runCheck_sound k row.j row.t seg (List.all_eq_true.mp hpaid seg hs)

def checkedSharedRows {k : Band} (rs : List RowData) (h : rs.all (checkShared k) = true) :
    List (Row k) :=
  checkedRows rs (List.all_eq_true.mpr fun row hr =>
    checkShared_sound k row (List.all_eq_true.mp h row hr))

end Height2307PointCertificates
