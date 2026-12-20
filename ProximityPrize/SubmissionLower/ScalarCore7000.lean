import ProximityPrize.SubmissionLower.HallCut
import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.44 bits. The order-two box (247, 336, 107, 49)
has prefix rank at most 59993556 and surplus 46614961 for agreement 179011. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨247, 336, 107, 49, CJ0.fullBox 336 107 49⟩
def cut (q : ℕ) := 107
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 354
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 107)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (108 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 50 (min (q - b + 1) ((107 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 107 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 107 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 247 q ((u : ℤ) - 107)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 107)) :
    b < min q 107 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 336 107 49 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 247 q ((u : ℤ) - 107)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 107)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 247 q ((u : ℤ) - 107))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 107))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 107)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 107) =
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
  have hmem := mem_fullBox (B := 336) (J := 107) (C := 49) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 336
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

private def runLength (c b : ℕ) := 336 - (b + c) + 1
private def bRange (c : ℕ) := range (107 - 2*c + 1)
private theorem explicit_box : source.E = (range 50).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 336 107 49).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 50, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 50, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 50, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 30618 ∧ totalRow 0 = 5910372 ∧ indexRow 0 = 1533096 := by decide +kernel
private theorem row1 : countRow 1 = 30051 ∧ totalRow 1 = 5802811 ∧ indexRow 1 = 1538537 := by decide +kernel
private theorem row2 : countRow 2 = 29484 ∧ totalRow 2 = 5695144 ∧ indexRow 2 = 1542632 := by decide +kernel
private theorem row3 : countRow 3 = 28917 ∧ totalRow 3 = 5587373 ∧ indexRow 3 = 1545385 := by decide +kernel
private theorem row4 : countRow 4 = 28350 ∧ totalRow 4 = 5479500 ∧ indexRow 4 = 1546800 := by decide +kernel
private theorem row5 : countRow 5 = 27783 ∧ totalRow 5 = 5371527 ∧ indexRow 5 = 1546881 := by decide +kernel
private theorem row6 : countRow 6 = 27216 ∧ totalRow 6 = 5263456 ∧ indexRow 6 = 1545632 := by decide +kernel
private theorem row7 : countRow 7 = 26649 ∧ totalRow 7 = 5155289 ∧ indexRow 7 = 1543057 := by decide +kernel
private theorem row8 : countRow 8 = 26082 ∧ totalRow 8 = 5047028 ∧ indexRow 8 = 1539160 := by decide +kernel
private theorem row9 : countRow 9 = 25515 ∧ totalRow 9 = 4938675 ∧ indexRow 9 = 1533945 := by decide +kernel
private theorem row10 : countRow 10 = 24948 ∧ totalRow 10 = 4830232 ∧ indexRow 10 = 1527416 := by decide +kernel
private theorem row11 : countRow 11 = 24381 ∧ totalRow 11 = 4721701 ∧ indexRow 11 = 1519577 := by decide +kernel
private theorem row12 : countRow 12 = 23814 ∧ totalRow 12 = 4613084 ∧ indexRow 12 = 1510432 := by decide +kernel
private theorem row13 : countRow 13 = 23247 ∧ totalRow 13 = 4504383 ∧ indexRow 13 = 1499985 := by decide +kernel
private theorem row14 : countRow 14 = 22680 ∧ totalRow 14 = 4395600 ∧ indexRow 14 = 1488240 := by decide +kernel
private theorem row15 : countRow 15 = 22113 ∧ totalRow 15 = 4286737 ∧ indexRow 15 = 1475201 := by decide +kernel
private theorem row16 : countRow 16 = 21546 ∧ totalRow 16 = 4177796 ∧ indexRow 16 = 1460872 := by decide +kernel
private theorem row17 : countRow 17 = 20979 ∧ totalRow 17 = 4068779 ∧ indexRow 17 = 1445257 := by decide +kernel
private theorem row18 : countRow 18 = 20412 ∧ totalRow 18 = 3959688 ∧ indexRow 18 = 1428360 := by decide +kernel
private theorem row19 : countRow 19 = 19845 ∧ totalRow 19 = 3850525 ∧ indexRow 19 = 1410185 := by decide +kernel
private theorem row20 : countRow 20 = 19278 ∧ totalRow 20 = 3741292 ∧ indexRow 20 = 1390736 := by decide +kernel
private theorem row21 : countRow 21 = 18711 ∧ totalRow 21 = 3631991 ∧ indexRow 21 = 1370017 := by decide +kernel
private theorem row22 : countRow 22 = 18144 ∧ totalRow 22 = 3522624 ∧ indexRow 22 = 1348032 := by decide +kernel
private theorem row23 : countRow 23 = 17577 ∧ totalRow 23 = 3413193 ∧ indexRow 23 = 1324785 := by decide +kernel
private theorem row24 : countRow 24 = 17010 ∧ totalRow 24 = 3303700 ∧ indexRow 24 = 1300280 := by decide +kernel
private theorem row25 : countRow 25 = 16443 ∧ totalRow 25 = 3194147 ∧ indexRow 25 = 1274521 := by decide +kernel
private theorem row26 : countRow 26 = 15876 ∧ totalRow 26 = 3084536 ∧ indexRow 26 = 1247512 := by decide +kernel
private theorem row27 : countRow 27 = 15309 ∧ totalRow 27 = 2974869 ∧ indexRow 27 = 1219257 := by decide +kernel
private theorem row28 : countRow 28 = 14742 ∧ totalRow 28 = 2865148 ∧ indexRow 28 = 1189760 := by decide +kernel
private theorem row29 : countRow 29 = 14175 ∧ totalRow 29 = 2755375 ∧ indexRow 29 = 1159025 := by decide +kernel
private theorem row30 : countRow 30 = 13608 ∧ totalRow 30 = 2645552 ∧ indexRow 30 = 1127056 := by decide +kernel
private theorem row31 : countRow 31 = 13041 ∧ totalRow 31 = 2535681 ∧ indexRow 31 = 1093857 := by decide +kernel
private theorem row32 : countRow 32 = 12474 ∧ totalRow 32 = 2425764 ∧ indexRow 32 = 1059432 := by decide +kernel
private theorem row33 : countRow 33 = 11907 ∧ totalRow 33 = 2315803 ∧ indexRow 33 = 1023785 := by decide +kernel
private theorem row34 : countRow 34 = 11340 ∧ totalRow 34 = 2205800 ∧ indexRow 34 = 986920 := by decide +kernel
private theorem row35 : countRow 35 = 10773 ∧ totalRow 35 = 2095757 ∧ indexRow 35 = 948841 := by decide +kernel
private theorem row36 : countRow 36 = 10206 ∧ totalRow 36 = 1985676 ∧ indexRow 36 = 909552 := by decide +kernel
private theorem row37 : countRow 37 = 9639 ∧ totalRow 37 = 1875559 ∧ indexRow 37 = 869057 := by decide +kernel
private theorem row38 : countRow 38 = 9072 ∧ totalRow 38 = 1765408 ∧ indexRow 38 = 827360 := by decide +kernel
private theorem row39 : countRow 39 = 8505 ∧ totalRow 39 = 1655225 ∧ indexRow 39 = 784465 := by decide +kernel
private theorem row40 : countRow 40 = 7938 ∧ totalRow 40 = 1545012 ∧ indexRow 40 = 740376 := by decide +kernel
private theorem row41 : countRow 41 = 7371 ∧ totalRow 41 = 1434771 ∧ indexRow 41 = 695097 := by decide +kernel
private theorem row42 : countRow 42 = 6804 ∧ totalRow 42 = 1324504 ∧ indexRow 42 = 648632 := by decide +kernel
private theorem row43 : countRow 43 = 6237 ∧ totalRow 43 = 1214213 ∧ indexRow 43 = 600985 := by decide +kernel
private theorem row44 : countRow 44 = 5670 ∧ totalRow 44 = 1103900 ∧ indexRow 44 = 552160 := by decide +kernel
private theorem row45 : countRow 45 = 5103 ∧ totalRow 45 = 993567 ∧ indexRow 45 = 502161 := by decide +kernel
private theorem row46 : countRow 46 = 4536 ∧ totalRow 46 = 883216 ∧ indexRow 46 = 450992 := by decide +kernel
private theorem row47 : countRow 47 = 3969 ∧ totalRow 47 = 772849 ∧ indexRow 47 = 398657 := by decide +kernel
private theorem row48 : countRow 48 = 3402 ∧ totalRow 48 = 662468 ∧ indexRow 48 = 345160 := by decide +kernel
private theorem row49 : countRow 49 = 2835 ∧ totalRow 49 = 552075 ∧ indexRow 49 = 290505 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 50, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 836325 ∧ (∑ j ∈ source.E, j.q) = 162139375 ∧ (∑ j ∈ source.E, j.v) = 57859625 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2]

def rowCoverLen (q u t a : ℕ) : ℕ :=
  min (rowLen q u a) (q + 1 - (a + rowLo q u a + t))

def colCoverLen (q u t b : ℕ) : ℕ :=
  min (colLenCut q u b) (t - colLo u b)

theorem card_cover_rows (q u t : ℕ) (ht : 0 < t) :
    ((univ : Finset (Row q u)).filter
        (fun r => t ≤ (rowJet q u r).c)).card
      = total (rowCoverLen q u t) (q + 1) := by
  classical
  let lhs : Type := {r : Row q u // t ≤ (rowJet q u r).c}
  let rhs : Type := (a : Fin (q+1)) × Fin (rowCoverLen q u t a)
  have test (r : Row q u) : t ≤ (rowJet q u r).c ↔ r.2.val < rowCoverLen q u t r.1 := by
    unfold rowCoverLen
    change t ≤ q - (r.1.val + (rowLo q u r.1.val + r.2.val)) ↔ _
    have hi := r.2.isLt
    omega
  let e : lhs ≃ rhs :=
    { toFun := fun r => ⟨r.val.1, ⟨r.val.2, (test r.val).mp r.property⟩⟩
      invFun := fun r =>
        let i : Fin (rowLen q u r.1) :=
          ⟨r.2.val, r.2.isLt.trans_le (min_le_left _ _)⟩
        ⟨⟨r.1,i⟩, (test ⟨r.1,i⟩).mpr r.2.isLt⟩
      left_inv := by rintro ⟨⟨a,i⟩,h⟩; rfl
      right_inv := by rintro ⟨a,i⟩; rfl }
  calc
    _ = Fintype.card lhs := by rw [Fintype.card_of_subtype]; simp
    _ = Fintype.card rhs := Fintype.card_congr e
    _ = _ := by
      simp only [rhs, Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun a ha => by simp [Finset.mem_range.mp ha]

theorem card_cover_cols (q u t : ℕ) :
    ((univ : Finset (ColCut q u)).filter
        (fun c => (colJetCut q u c).c < t)).card
      = total (colCoverLen q u t) (min q 107 + 1) := by
  classical
  let lhs : Type := {c : ColCut q u // (colJetCut q u c).c < t}
  let rhs : Type := (b : Fin (min q 107 + 1)) × Fin (colCoverLen q u t b)
  have test (c : ColCut q u) :
      (colJetCut q u c).c < t ↔ c.2.val < colCoverLen q u t c.1 := by
    unfold colCoverLen
    change colLo u c.1.val + c.2.val < t ↔ _
    have hi := c.2.isLt
    omega
  let e : lhs ≃ rhs :=
    { toFun := fun c => ⟨c.val.1, ⟨c.val.2, (test c.val).mp c.property⟩⟩
      invFun := fun c =>
        let i : Fin (colLenCut q u c.1) :=
          ⟨c.2.val, c.2.isLt.trans_le (min_le_left _ _)⟩
        ⟨⟨c.1,i⟩, (test ⟨c.1,i⟩).mpr c.2.isLt⟩
      left_inv := by rintro ⟨⟨b,i⟩,h⟩; rfl
      right_inv := by rintro ⟨b,i⟩; rfl }
  calc
    _ = Fintype.card lhs := by rw [Fintype.card_of_subtype]; simp
    _ = Fintype.card rhs := Fintype.card_congr e
    _ = _ := by
      simp only [rhs, Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun b hb => by simp [Finset.mem_range.mp hb]

def coverPrice (q u t : ℕ) : ℕ :=
  total (rowCoverLen q u t) (q + 1) + total (colCoverLen q u t) (min q 107 + 1)

theorem rank_le_coverPrice (q u t : ℕ) (ht : 0 < t) :
    (packetCut q u).rank ≤ coverPrice q u t := by
  classical
  let rows := (univ : Finset (Row q u)).filter (fun r => t ≤ (rowJet q u r).c)
  let cols := (univ : Finset (ColCut q u)).filter (fun c => (colJetCut q u c).c < t)
  have hz (r : Row q u) (c : ColCut q u) (hr : r ∉ rows) (hc : c ∉ cols) :
      packetCut q u r c = 0 := by
    have hm : ¬ (colJetCut q u c).c ≤ (rowJet q u r).c := by
      simp only [rows, cols, Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
      omega
    simp [packetCut, CJ0.blockEntry, hm]
  have h := ProximityPrize.Scalar.rank_le_cover (packetCut q u) rows cols hz
  simpa only [rows, cols, card_cover_rows q u t ht, card_cover_cols, coverPrice] using h

end Koala7000.ScalarCore
