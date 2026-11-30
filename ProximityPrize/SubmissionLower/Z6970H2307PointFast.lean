import ProximityPrize.SubmissionLower.Z6970H2307PointFeeFast
set_option Elab.async false

set_option autoImplicit false

/-! Fast row checker: explicit-Nat fee/geometry/room and the Nat-only gate quote, with bridges to `checkShared`. -/
namespace Height2307PointCertificates
open Height2307Bands (Band)
open Height2307PointRowsCore (beginWidth covers endWidth checkOrder geom room Gates paidN geomN roomN paidN_eq' decN_eq)

def runCheckN (k : Band) (j t : Nat) : Segment → Bool
  | .tile r => paidN k j t r
  | .gateRun lo hi m bucket =>
    (decide (0 < m) && checkOrder k bucket lo j m) &&
      (List.range (hi + 1 - lo)).all (fun i =>
        let r : Tile := ⟨lo+i,lo+i,m,.gate,none,bucket⟩
        decide (geomN k j t r ∧ roomN k j t r))

def checkSharedN (k : Band) (row : RowData) : Bool :=
  covers (endWidth k) (beginWidth row.j row.t) row.tiles && row.segments.all (runCheckN k row.j row.t)

def RowData.checkN (k : Band) (r : RowData) : Bool :=
  covers (endWidth k) (beginWidth r.j r.t) r.tiles && r.tiles.all (paidN k r.j r.t)

theorem runCheckN_eq (k : Band) (j t : Nat) (s : Segment) : runCheckN k j t s = runCheck k j t s := by
  cases s with
  | tile r => exact paidN_eq' gates gatesF_eq.symm k j t r
  | gateRun lo hi m bucket =>
    unfold runCheckN runCheck
    refine congrArg (fun b => (decide (0 < m) && checkOrder k bucket lo j m) && b) ?_
    refine congrArg (List.all _) ?_
    funext i
    exact decN_eq gates gatesF_eq.symm k j t _

theorem checkSharedN_eq (k : Band) (row : RowData) : checkSharedN k row = checkShared k row := by
  have h : runCheckN k row.j row.t = runCheck k row.j row.t := funext (runCheckN_eq k row.j row.t)
  unfold checkSharedN checkShared
  rw [h]

theorem checkN_eq (k : Band) (r : RowData) : RowData.checkN k r = RowData.check k r := by
  have h : paidN k r.j r.t = paid k r.j r.t := funext (paidN_eq' gates gatesF_eq.symm k r.j r.t)
  unfold RowData.checkN RowData.check
  rw [h]

theorem all_of_fast {k : Band} (rs : List RowData) (h : rs.all (checkSharedN k) = true) :
    rs.all (checkShared k) = true := by
  have : checkSharedN k = checkShared k := funext (checkSharedN_eq k)
  rw [this] at h
  exact h

theorem all_of_fastRows {k : Band} (rs : List RowData) (h : rs.all (RowData.checkN k) = true) :
    rs.all (RowData.check k) = true := by
  have : RowData.checkN k = RowData.check k := funext (checkN_eq k)
  rw [this] at h
  exact h

end Height2307PointCertificates
