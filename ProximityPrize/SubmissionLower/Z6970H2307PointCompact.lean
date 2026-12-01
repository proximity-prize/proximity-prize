import ProximityPrize.SubmissionLower.Z6970H2307PointRowsCore
import ProximityPrize.SubmissionLower.Z6970H2307GateDispatchData
set_option Elab.async false

-- merged module Z6970H2307PointRows
section Merged_Z6970H2307PointRows
set_option Elab.async false

set_option autoImplicit false
namespace ExpandedGate6970.Numeric
private theorem foldMax_seed (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

private theorem foldMax_mem (xs : List Nat) (a x : Nat) (h : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact (le_max_right a x).trans (foldMax_seed ys (max a x))
    · exact ih (max a y) hrest

private theorem cd_below (rx rh : Fin 3 → Fin 3 → Int) (i k : Fin 3) :
    cd (rx i k) (rh i k) ≤ thNum rx rh := by
  apply foldMax_mem
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, List.mem_map.mpr ⟨k, by simp, rfl⟩⟩

private theorem cd_sound {x y : Int} (hy : 0 < y) :
    (DEN : Int)*x ≤ (cd x y : Int)*y := by
  have hz : 0 < y.toNat := by omega
  have h : ((DEN : Int)*x).toNat ≤ y.toNat * cd x y := by
    simpa only [cd, if_neg (not_le.mpr hy)] using ceil_le ((DEN : Int)*x).toNat y.toNat hz
  have ht : (((DEN : Int)*x).toNat : Int) ≤ (y.toNat : Int) * (cd x y : Int) := by
    exact_mod_cast h
  have hleft : (DEN : Int)*x ≤ (((DEN : Int)*x).toNat : Int) := by omega
  rw [Int.toNat_of_nonneg (le_of_lt hy), mul_comm y (cd x y : Int)] at ht
  exact hleft.trans ht

/-- Positive denominator entries are bounded by the maximum by construction. -/
def thSigns (rx rh : Fin 3 → Fin 3 → Int) : Prop :=
  ∀ i k, 0 < rh i k ∨ (DEN : Int)*rx i k ≤ 0

instance (rx rh : Fin 3 → Fin 3 → Int) : Decidable (thSigns rx rh) := by
  unfold thSigns
  infer_instance

theorem thSigns_iff (rx rh : Fin 3 → Fin 3 → Int) (hn : ∀ i k, 0 ≤ rh i k) :
    thSigns rx rh ↔ thOK rx rh = true := by
  simp only [thOK, decide_eq_true_eq]
  constructor
  · intro h i k
    rcases h i k with hp | hzero
    · have hcd : (cd (rx i k) (rh i k) : Int) ≤ (thNum rx rh : Int) := by exact_mod_cast cd_below rx rh i k
      exact (cd_sound hp).trans (mul_le_mul_of_nonneg_right hcd (hn i k))
    · exact hzero.trans (mul_nonneg (by positivity) (hn i k))
  · intro h i k
    by_cases hp : 0 < rh i k
    · exact Or.inl hp
    · have hz : rh i k = 0 := le_antisymm (not_lt.mp hp) (hn i k)
      exact Or.inr (by simpa only [hz, mul_zero] using h i k)

end ExpandedGate6970.Numeric

namespace Height2307GateDispatch
open K1_13 (Shape)
open Low6969GateCell ExpandedGate6970.Numeric
private theorem mat_nonneg (g : Gt) (i k : Fin 3) : 0 ≤ Gt.mat g i k := by
  fin_cases i <;> fin_cases k <;> simp [Gt.mat]

private def packetSigns (g : Gt) (x : Shape) : Prop :=
  inR g x = true ∧
  if g.lift then thSigns (rayO x) (Gt.mat g)
  else tfB x = true ∧ thSigns (rayT x) (Gt.mat g)

private theorem packetSigns_iff (g : Gt) (x : Shape) : packetSigns g x ↔ packetOK g x := by
  unfold packetSigns packetOK
  rw [thSigns_iff _ _ (mat_nonneg g), thSigns_iff _ _ (mat_nonneg g)]

private theorem packet_data_positive (i : Packet) :
    0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 :=
  (show ∀ i : Packet, 0 < (data i).m01 ∧ 0 < (data i).m02 ∧ 0 < (data i).m11 ∧
      0 < (data i).m12 ∧ 0 < (data i).m22 by decide +kernel) i

private theorem signs_of_zero_zero (i : Packet) (ray : Fin 3 → Fin 3 → Int) (h : ray 0 0 = 0) :
    thSigns ray (Gt.mat (data i)) := by
  obtain ⟨h01, h02, h11, h12, h22⟩ := packet_data_positive i
  intro a b
  fin_cases a <;> fin_cases b <;> simp [Gt.mat, h, h01, h02, h11, h12, h22]

private theorem rayT_zero_zero (x : Shape) : rayT x 0 0 = 0 := by
  simp [rayT, Low6969GateBilinear.TP.ray, Low6969GateBilinear.TP.cone,
    Low6969GateBilinear.TP.eval, Low6969GateBilinear.Nt]

private theorem rayO_zero_zero (x : Shape) : rayO x 0 0 = 0 := by
  simp [rayO, Low6969GateBilinear.OP.ray, Low6969GateBilinear.OP.cone, Low6969GateBilinear.No]

private def fitsBox (i : Packet) (x : Shape) : Prop :=
  inR (data i) x = true ∧ (if (data i).lift then True else tfB x = true)

private theorem fitsBox_iff (i : Packet) (x : Shape) : fitsBox i x ↔ packetOK (data i) x := by
  rw [← packetSigns_iff]
  have ht := signs_of_zero_zero i (rayT x) (rayT_zero_zero x)
  have ho := signs_of_zero_zero i (rayO x) (rayO_zero_zero x)
  unfold fitsBox packetSigns
  split <;> simp [ht, ho]

def gatedFast (k : ℕ) (x : Shape) : Decidable (Gated k x) := by
  unfold Gated
  split
  · infer_instance
  · rename_i i hi
    letI : Decidable (fitsBox i x) := by unfold fitsBox; infer_instance
    exact decidable_of_iff (fitsBox i x) (fitsBox_iff i x)

end Height2307GateDispatch

namespace Height2307PointCertificates
open K1_13 (Shape)
open Height2307Bands (Band)
open Height2307PointRowsCore (Method Tile order book)

abbrev G := Height2307GateDispatch.G
abbrev Gated := Height2307GateDispatch.Gated
abbrev gates : Height2307PointRowsCore.Gates := ⟨G,Gated,Height2307GateDispatch.gatedFast⟩
abbrev paid := Height2307PointRowsCore.paid gates
abbrev Row := Height2307PointRowsCore.Row gates
abbrev Point := Height2307PointRowsCore.Point gates

theorem of_rows {k : Band} (rs : List (Row k))
    (rowKeys : rs.map (Height2307PointRowsCore.key gates) = Height2307PointRowsCore.keys k)
    (x : Shape) (hv : K1_13_8.Valid x) (strong : x.j≤2*x.b+x.t)
    (fit : K1_13.InBox ((Height2307Bands.start k).plus x) (Low6969Prices.fullCap 16)) :
    Point k x :=
  Height2307PointRowsCore.of_rows gates rs rowKeys x hv strong fit

export Height2307PointRowsCore (Method Tile order book)
end Height2307PointCertificates

end Merged_Z6970H2307PointRows

-- merged module Z6970H2307PointCompact
section Merged_Z6970H2307PointCompact
set_option Elab.async false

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

end Merged_Z6970H2307PointCompact
