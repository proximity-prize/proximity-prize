import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.49 bits. The order-two box (296, 403, 129, 59)
has prefix rank at most 123992212 and surplus 25696872 for agreement 178963. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨296, 403, 129, 59, CJ0.fullBox 403 129 59⟩
def cut (q : ℕ) := 129
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 425
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 129)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (130 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 60 (min (q - b + 1) ((129 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 129 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 129 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 296 q ((u : ℤ) - 129)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 129)) :
    b < min q 129 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 403 129 59 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 296 q ((u : ℤ) - 129)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 129)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 296 q ((u : ℤ) - 129))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 129))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 129)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 129) =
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
  have hmem := mem_fullBox (B := 403) (J := 129) (C := 59) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 403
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

private def runLength (c b : ℕ) := 403 - (b + c) + 1
private def bRange (c : ℕ) := range (129 - 2*c + 1)
private theorem explicit_box : source.E = (range 60).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 403 129 59).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 60, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 60, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 60, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 44135 ∧ totalRow 0 = 10225020 ∧ indexRow 0 = 2663635 := by decide +kernel
private theorem row1 : countRow 1 = 43456 ∧ totalRow 1 = 10070464 ∧ indexRow 1 = 2671616 := by decide +kernel
private theorem row2 : countRow 2 = 42777 ∧ totalRow 2 = 9915780 ∧ indexRow 2 = 2677983 := by decide +kernel
private theorem row3 : countRow 3 = 42098 ∧ totalRow 3 = 9760970 ∧ indexRow 3 = 2682740 := by decide +kernel
private theorem row4 : countRow 4 = 41419 ∧ totalRow 4 = 9606036 ∧ indexRow 4 = 2685891 := by decide +kernel
private theorem row5 : countRow 5 = 40740 ∧ totalRow 5 = 9450980 ∧ indexRow 5 = 2687440 := by decide +kernel
private theorem row6 : countRow 6 = 40061 ∧ totalRow 6 = 9295804 ∧ indexRow 6 = 2687391 := by decide +kernel
private theorem row7 : countRow 7 = 39382 ∧ totalRow 7 = 9140510 ∧ indexRow 7 = 2685748 := by decide +kernel
private theorem row8 : countRow 8 = 38703 ∧ totalRow 8 = 8985100 ∧ indexRow 8 = 2682515 := by decide +kernel
private theorem row9 : countRow 9 = 38024 ∧ totalRow 9 = 8829576 ∧ indexRow 9 = 2677696 := by decide +kernel
private theorem row10 : countRow 10 = 37345 ∧ totalRow 10 = 8673940 ∧ indexRow 10 = 2671295 := by decide +kernel
private theorem row11 : countRow 11 = 36666 ∧ totalRow 11 = 8518194 ∧ indexRow 11 = 2663316 := by decide +kernel
private theorem row12 : countRow 12 = 35987 ∧ totalRow 12 = 8362340 ∧ indexRow 12 = 2653763 := by decide +kernel
private theorem row13 : countRow 13 = 35308 ∧ totalRow 13 = 8206380 ∧ indexRow 13 = 2642640 := by decide +kernel
private theorem row14 : countRow 14 = 34629 ∧ totalRow 14 = 8050316 ∧ indexRow 14 = 2629951 := by decide +kernel
private theorem row15 : countRow 15 = 33950 ∧ totalRow 15 = 7894150 ∧ indexRow 15 = 2615700 := by decide +kernel
private theorem row16 : countRow 16 = 33271 ∧ totalRow 16 = 7737884 ∧ indexRow 16 = 2599891 := by decide +kernel
private theorem row17 : countRow 17 = 32592 ∧ totalRow 17 = 7581520 ∧ indexRow 17 = 2582528 := by decide +kernel
private theorem row18 : countRow 18 = 31913 ∧ totalRow 18 = 7425060 ∧ indexRow 18 = 2563615 := by decide +kernel
private theorem row19 : countRow 19 = 31234 ∧ totalRow 19 = 7268506 ∧ indexRow 19 = 2543156 := by decide +kernel
private theorem row20 : countRow 20 = 30555 ∧ totalRow 20 = 7111860 ∧ indexRow 20 = 2521155 := by decide +kernel
private theorem row21 : countRow 21 = 29876 ∧ totalRow 21 = 6955124 ∧ indexRow 21 = 2497616 := by decide +kernel
private theorem row22 : countRow 22 = 29197 ∧ totalRow 22 = 6798300 ∧ indexRow 22 = 2472543 := by decide +kernel
private theorem row23 : countRow 23 = 28518 ∧ totalRow 23 = 6641390 ∧ indexRow 23 = 2445940 := by decide +kernel
private theorem row24 : countRow 24 = 27839 ∧ totalRow 24 = 6484396 ∧ indexRow 24 = 2417811 := by decide +kernel
private theorem row25 : countRow 25 = 27160 ∧ totalRow 25 = 6327320 ∧ indexRow 25 = 2388160 := by decide +kernel
private theorem row26 : countRow 26 = 26481 ∧ totalRow 26 = 6170164 ∧ indexRow 26 = 2356991 := by decide +kernel
private theorem row27 : countRow 27 = 25802 ∧ totalRow 27 = 6012930 ∧ indexRow 27 = 2324308 := by decide +kernel
private theorem row28 : countRow 28 = 25123 ∧ totalRow 28 = 5855620 ∧ indexRow 28 = 2290115 := by decide +kernel
private theorem row29 : countRow 29 = 24444 ∧ totalRow 29 = 5698236 ∧ indexRow 29 = 2254416 := by decide +kernel
private theorem row30 : countRow 30 = 23765 ∧ totalRow 30 = 5540780 ∧ indexRow 30 = 2217215 := by decide +kernel
private theorem row31 : countRow 31 = 23086 ∧ totalRow 31 = 5383254 ∧ indexRow 31 = 2178516 := by decide +kernel
private theorem row32 : countRow 32 = 22407 ∧ totalRow 32 = 5225660 ∧ indexRow 32 = 2138323 := by decide +kernel
private theorem row33 : countRow 33 = 21728 ∧ totalRow 33 = 5068000 ∧ indexRow 33 = 2096640 := by decide +kernel
private theorem row34 : countRow 34 = 21049 ∧ totalRow 34 = 4910276 ∧ indexRow 34 = 2053471 := by decide +kernel
private theorem row35 : countRow 35 = 20370 ∧ totalRow 35 = 4752490 ∧ indexRow 35 = 2008820 := by decide +kernel
private theorem row36 : countRow 36 = 19691 ∧ totalRow 36 = 4594644 ∧ indexRow 36 = 1962691 := by decide +kernel
private theorem row37 : countRow 37 = 19012 ∧ totalRow 37 = 4436740 ∧ indexRow 37 = 1915088 := by decide +kernel
private theorem row38 : countRow 38 = 18333 ∧ totalRow 38 = 4278780 ∧ indexRow 38 = 1866015 := by decide +kernel
private theorem row39 : countRow 39 = 17654 ∧ totalRow 39 = 4120766 ∧ indexRow 39 = 1815476 := by decide +kernel
private theorem row40 : countRow 40 = 16975 ∧ totalRow 40 = 3962700 ∧ indexRow 40 = 1763475 := by decide +kernel
private theorem row41 : countRow 41 = 16296 ∧ totalRow 41 = 3804584 ∧ indexRow 41 = 1710016 := by decide +kernel
private theorem row42 : countRow 42 = 15617 ∧ totalRow 42 = 3646420 ∧ indexRow 42 = 1655103 := by decide +kernel
private theorem row43 : countRow 43 = 14938 ∧ totalRow 43 = 3488210 ∧ indexRow 43 = 1598740 := by decide +kernel
private theorem row44 : countRow 44 = 14259 ∧ totalRow 44 = 3329956 ∧ indexRow 44 = 1540931 := by decide +kernel
private theorem row45 : countRow 45 = 13580 ∧ totalRow 45 = 3171660 ∧ indexRow 45 = 1481680 := by decide +kernel
private theorem row46 : countRow 46 = 12901 ∧ totalRow 46 = 3013324 ∧ indexRow 46 = 1420991 := by decide +kernel
private theorem row47 : countRow 47 = 12222 ∧ totalRow 47 = 2854950 ∧ indexRow 47 = 1358868 := by decide +kernel
private theorem row48 : countRow 48 = 11543 ∧ totalRow 48 = 2696540 ∧ indexRow 48 = 1295315 := by decide +kernel
private theorem row49 : countRow 49 = 10864 ∧ totalRow 49 = 2538096 ∧ indexRow 49 = 1230336 := by decide +kernel
private theorem row50 : countRow 50 = 10185 ∧ totalRow 50 = 2379620 ∧ indexRow 50 = 1163935 := by decide +kernel
private theorem row51 : countRow 51 = 9506 ∧ totalRow 51 = 2221114 ∧ indexRow 51 = 1096116 := by decide +kernel
private theorem row52 : countRow 52 = 8827 ∧ totalRow 52 = 2062580 ∧ indexRow 52 = 1026883 := by decide +kernel
private theorem row53 : countRow 53 = 8148 ∧ totalRow 53 = 1904020 ∧ indexRow 53 = 956240 := by decide +kernel
private theorem row54 : countRow 54 = 7469 ∧ totalRow 54 = 1745436 ∧ indexRow 54 = 884191 := by decide +kernel
private theorem row55 : countRow 55 = 6790 ∧ totalRow 55 = 1586830 ∧ indexRow 55 = 810740 := by decide +kernel
private theorem row56 : countRow 56 = 6111 ∧ totalRow 56 = 1428204 ∧ indexRow 56 = 735891 := by decide +kernel
private theorem row57 : countRow 57 = 5432 ∧ totalRow 57 = 1269560 ∧ indexRow 57 = 659648 := by decide +kernel
private theorem row58 : countRow 58 = 4753 ∧ totalRow 58 = 1110900 ∧ indexRow 58 = 582015 := by decide +kernel
private theorem row59 : countRow 59 = 4074 ∧ totalRow 59 = 952226 ∧ indexRow 59 = 502996 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 60, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 1446270 ∧ (∑ j ∈ source.E, j.q) = 336532190 ∧ (∑ j ∈ source.E, j.v) = 120663930 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2]
end Koala7000.ScalarCore
