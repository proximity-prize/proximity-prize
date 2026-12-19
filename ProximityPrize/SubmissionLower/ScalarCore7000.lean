import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.29 bits. The order-two box (163, 222, 70, 32)
has prefix rank at most 11477946 and surplus 35358896 for agreement 179157. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨163, 222, 70, 32, CJ0.fullBox 222 70 32⟩
def cut (q : ℕ) := 70
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 233
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 70)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (71 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 33 (min (q - b + 1) ((70 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 70 + 1)) × Fin (colLenCut q u b)

def rowAt (q u h i : ℕ) : CJ0.Jet :=
  let d := rowLo q u h + i
  ⟨q - (h + d), d, h⟩
def rowJet (q u : ℕ) (r : Row q u) : CJ0.Jet := rowAt q u r.1 r.2
def colAt (q u b i : ℕ) : CJ0.Jet :=
  let c := colLo u b + i
  ⟨c, b, q - (b + c)⟩
def colJetCut (q u : ℕ) (s : ColCut q u) : CJ0.Jet := colAt q u s.1 s.2

def packetCut (q u : ℕ) : Matrix (Row q u) (ColCut q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJetCut q u s)

def rows (q u : ℕ) := total (rowLen q u) (q + 1)
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 70 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 163 q ((u : ℤ) - 70)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 70)) :
    b < min q 70 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 222 70 32 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 163 q ((u : ℤ) - 70)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 70)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 163 q ((u : ℤ) - 70))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 70))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 70)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 70) =
      (packetCut q u).submatrix (rowIndex q u) (colIndexCut q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJetCut q u (colIndexCut q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index_cut q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem card_row (q u : ℕ) : Fintype.card (Row q u) = rows q u := by
  simp only [Row, Fintype.card_sigma, Fintype.card_fin, rows, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem card_col_cut (q u : ℕ) : Fintype.card (ColCut q u) = colsCut q u := by
  simp only [ColCut, Fintype.card_sigma, Fintype.card_fin, colsCut, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem rank_le_nominal_cut (q u : ℕ) : (packetCut q u).rank ≤ nominalCut q u :=
  le_min ((packetCut q u).rank_le_card_height.trans_eq (card_row q u))
    ((packetCut q u).rank_le_card_width.trans_eq (card_col_cut q u))

theorem full_shape : ShapeOK fullSource := by
  have hmem := mem_fullBox (B := 222) (J := 70) (C := 32) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 222
  unfold Jet.q at hq
  omega

theorem native_shape : ShapeOK source := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro j hj
    exact full_shape.support j (Finset.mem_filter.mp hj).1
  · intro j hj hp
    obtain ⟨hm, hcut⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨full_shape.lower j hm hp, ?_⟩
    change j.b + j.c ≤ cut ((j.a - 1) + j.b + j.c)
    change j.b + j.c ≤ cut (j.a + j.b + j.c) at hcut
    unfold cut at *
    omega

private def runLength (c b : ℕ) := 222 - (b + c) + 1
private def bRange (c : ℕ) := range (70 - 2*c + 1)
private theorem explicit_box : source.E = (range 33).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 222 70 32).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 33, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 33, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 33, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 13348 ∧ totalRow 0 = 1700308 ∧ indexRow 0 = 437360 := by decide +kernel
private theorem row1 : countRow 1 = 12972 ∧ totalRow 1 = 1653217 ∧ indexRow 1 = 439622 := by decide +kernel
private theorem row2 : countRow 2 = 12596 ∧ totalRow 2 = 1606057 ∧ indexRow 2 = 440994 := by decide +kernel
private theorem row3 : countRow 3 = 12220 ∧ totalRow 3 = 1558830 ∧ indexRow 3 = 441480 := by decide +kernel
private theorem row4 : countRow 4 = 11844 ∧ totalRow 4 = 1511538 ∧ indexRow 4 = 441084 := by decide +kernel
private theorem row5 : countRow 5 = 11468 ∧ totalRow 5 = 1464183 ∧ indexRow 5 = 439810 := by decide +kernel
private theorem row6 : countRow 6 = 11092 ∧ totalRow 6 = 1416767 ∧ indexRow 6 = 437662 := by decide +kernel
private theorem row7 : countRow 7 = 10716 ∧ totalRow 7 = 1369292 ∧ indexRow 7 = 434644 := by decide +kernel
private theorem row8 : countRow 8 = 10340 ∧ totalRow 8 = 1321760 ∧ indexRow 8 = 430760 := by decide +kernel
private theorem row9 : countRow 9 = 9964 ∧ totalRow 9 = 1274173 ∧ indexRow 9 = 426014 := by decide +kernel
private theorem row10 : countRow 10 = 9588 ∧ totalRow 10 = 1226533 ∧ indexRow 10 = 420410 := by decide +kernel
private theorem row11 : countRow 11 = 9212 ∧ totalRow 11 = 1178842 ∧ indexRow 11 = 413952 := by decide +kernel
private theorem row12 : countRow 12 = 8836 ∧ totalRow 12 = 1131102 ∧ indexRow 12 = 406644 := by decide +kernel
private theorem row13 : countRow 13 = 8460 ∧ totalRow 13 = 1083315 ∧ indexRow 13 = 398490 := by decide +kernel
private theorem row14 : countRow 14 = 8084 ∧ totalRow 14 = 1035483 ∧ indexRow 14 = 389494 := by decide +kernel
private theorem row15 : countRow 15 = 7708 ∧ totalRow 15 = 987608 ∧ indexRow 15 = 379660 := by decide +kernel
private theorem row16 : countRow 16 = 7332 ∧ totalRow 16 = 939692 ∧ indexRow 16 = 368992 := by decide +kernel
private theorem row17 : countRow 17 = 6956 ∧ totalRow 17 = 891737 ∧ indexRow 17 = 357494 := by decide +kernel
private theorem row18 : countRow 18 = 6580 ∧ totalRow 18 = 843745 ∧ indexRow 18 = 345170 := by decide +kernel
private theorem row19 : countRow 19 = 6204 ∧ totalRow 19 = 795718 ∧ indexRow 19 = 332024 := by decide +kernel
private theorem row20 : countRow 20 = 5828 ∧ totalRow 20 = 747658 ∧ indexRow 20 = 318060 := by decide +kernel
private theorem row21 : countRow 21 = 5452 ∧ totalRow 21 = 699567 ∧ indexRow 21 = 303282 := by decide +kernel
private theorem row22 : countRow 22 = 5076 ∧ totalRow 22 = 651447 ∧ indexRow 22 = 287694 := by decide +kernel
private theorem row23 : countRow 23 = 4700 ∧ totalRow 23 = 603300 ∧ indexRow 23 = 271300 := by decide +kernel
private theorem row24 : countRow 24 = 4324 ∧ totalRow 24 = 555128 ∧ indexRow 24 = 254104 := by decide +kernel
private theorem row25 : countRow 25 = 3948 ∧ totalRow 25 = 506933 ∧ indexRow 25 = 236110 := by decide +kernel
private theorem row26 : countRow 26 = 3572 ∧ totalRow 26 = 458717 ∧ indexRow 26 = 217322 := by decide +kernel
private theorem row27 : countRow 27 = 3196 ∧ totalRow 27 = 410482 ∧ indexRow 27 = 197744 := by decide +kernel
private theorem row28 : countRow 28 = 2820 ∧ totalRow 28 = 362230 ∧ indexRow 28 = 177380 := by decide +kernel
private theorem row29 : countRow 29 = 2444 ∧ totalRow 29 = 313963 ∧ indexRow 29 = 156234 := by decide +kernel
private theorem row30 : countRow 30 = 2068 ∧ totalRow 30 = 265683 ∧ indexRow 30 = 134310 := by decide +kernel
private theorem row31 : countRow 31 = 1692 ∧ totalRow 31 = 217392 ∧ indexRow 31 = 111612 := by decide +kernel
private theorem row32 : countRow 32 = 1316 ∧ totalRow 32 = 169092 ∧ indexRow 32 = 88144 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 33, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 241956 ∧ (∑ j ∈ source.E, j.q) = 30951492 ∧ (∑ j ∈ source.E, j.v) = 10935056 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2]
end Koala7000.ScalarCore
