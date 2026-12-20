import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.39 bits. The order-two box (211, 287, 91, 41)
has prefix rank at most 31880945 and surplus 11092601 for agreement 179060. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨211, 287, 91, 41, CJ0.fullBox 287 91 41⟩
def cut (q : ℕ) := 91
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 302
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 91)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (92 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 42 (min (q - b + 1) ((91 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 91 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 91 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 211 q ((u : ℤ) - 91)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 91)) :
    b < min q 91 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 287 91 41 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 211 q ((u : ℤ) - 91)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 91)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 211 q ((u : ℤ) - 91))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 91))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 91)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 91) =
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
  have hmem := mem_fullBox (B := 287) (J := 91) (C := 41) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 287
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

private def runLength (c b : ℕ) := 287 - (b + c) + 1
private def bRange (c : ℕ) := range (91 - 2*c + 1)
private theorem explicit_box : source.E = (range 42).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 287 91 41).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 42, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 42, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 42, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 22310 ∧ totalRow 0 = 3676596 ∧ indexRow 0 = 950222 := by decide +kernel
private theorem row1 : countRow 1 = 21825 ∧ totalRow 1 = 3598035 ∧ indexRow 1 = 954120 := by decide +kernel
private theorem row2 : countRow 2 = 21340 ∧ totalRow 2 = 3519384 ∧ indexRow 2 = 956868 := by decide +kernel
private theorem row3 : countRow 3 = 20855 ∧ totalRow 3 = 3440645 ∧ indexRow 3 = 958470 := by decide +kernel
private theorem row4 : countRow 4 = 20370 ∧ totalRow 4 = 3361820 ∧ indexRow 4 = 958930 := by decide +kernel
private theorem row5 : countRow 5 = 19885 ∧ totalRow 5 = 3282911 ∧ indexRow 5 = 958252 := by decide +kernel
private theorem row6 : countRow 6 = 19400 ∧ totalRow 6 = 3203920 ∧ indexRow 6 = 956440 := by decide +kernel
private theorem row7 : countRow 7 = 18915 ∧ totalRow 7 = 3124849 ∧ indexRow 7 = 953498 := by decide +kernel
private theorem row8 : countRow 8 = 18430 ∧ totalRow 8 = 3045700 ∧ indexRow 8 = 949430 := by decide +kernel
private theorem row9 : countRow 9 = 17945 ∧ totalRow 9 = 2966475 ∧ indexRow 9 = 944240 := by decide +kernel
private theorem row10 : countRow 10 = 17460 ∧ totalRow 10 = 2887176 ∧ indexRow 10 = 937932 := by decide +kernel
private theorem row11 : countRow 11 = 16975 ∧ totalRow 11 = 2807805 ∧ indexRow 11 = 930510 := by decide +kernel
private theorem row12 : countRow 12 = 16490 ∧ totalRow 12 = 2728364 ∧ indexRow 12 = 921978 := by decide +kernel
private theorem row13 : countRow 13 = 16005 ∧ totalRow 13 = 2648855 ∧ indexRow 13 = 912340 := by decide +kernel
private theorem row14 : countRow 14 = 15520 ∧ totalRow 14 = 2569280 ∧ indexRow 14 = 901600 := by decide +kernel
private theorem row15 : countRow 15 = 15035 ∧ totalRow 15 = 2489641 ∧ indexRow 15 = 889762 := by decide +kernel
private theorem row16 : countRow 16 = 14550 ∧ totalRow 16 = 2409940 ∧ indexRow 16 = 876830 := by decide +kernel
private theorem row17 : countRow 17 = 14065 ∧ totalRow 17 = 2330179 ∧ indexRow 17 = 862808 := by decide +kernel
private theorem row18 : countRow 18 = 13580 ∧ totalRow 18 = 2250360 ∧ indexRow 18 = 847700 := by decide +kernel
private theorem row19 : countRow 19 = 13095 ∧ totalRow 19 = 2170485 ∧ indexRow 19 = 831510 := by decide +kernel
private theorem row20 : countRow 20 = 12610 ∧ totalRow 20 = 2090556 ∧ indexRow 20 = 814242 := by decide +kernel
private theorem row21 : countRow 21 = 12125 ∧ totalRow 21 = 2010575 ∧ indexRow 21 = 795900 := by decide +kernel
private theorem row22 : countRow 22 = 11640 ∧ totalRow 22 = 1930544 ∧ indexRow 22 = 776488 := by decide +kernel
private theorem row23 : countRow 23 = 11155 ∧ totalRow 23 = 1850465 ∧ indexRow 23 = 756010 := by decide +kernel
private theorem row24 : countRow 24 = 10670 ∧ totalRow 24 = 1770340 ∧ indexRow 24 = 734470 := by decide +kernel
private theorem row25 : countRow 25 = 10185 ∧ totalRow 25 = 1690171 ∧ indexRow 25 = 711872 := by decide +kernel
private theorem row26 : countRow 26 = 9700 ∧ totalRow 26 = 1609960 ∧ indexRow 26 = 688220 := by decide +kernel
private theorem row27 : countRow 27 = 9215 ∧ totalRow 27 = 1529709 ∧ indexRow 27 = 663518 := by decide +kernel
private theorem row28 : countRow 28 = 8730 ∧ totalRow 28 = 1449420 ∧ indexRow 28 = 637770 := by decide +kernel
private theorem row29 : countRow 29 = 8245 ∧ totalRow 29 = 1369095 ∧ indexRow 29 = 610980 := by decide +kernel
private theorem row30 : countRow 30 = 7760 ∧ totalRow 30 = 1288736 ∧ indexRow 30 = 583152 := by decide +kernel
private theorem row31 : countRow 31 = 7275 ∧ totalRow 31 = 1208345 ∧ indexRow 31 = 554290 := by decide +kernel
private theorem row32 : countRow 32 = 6790 ∧ totalRow 32 = 1127924 ∧ indexRow 32 = 524398 := by decide +kernel
private theorem row33 : countRow 33 = 6305 ∧ totalRow 33 = 1047475 ∧ indexRow 33 = 493480 := by decide +kernel
private theorem row34 : countRow 34 = 5820 ∧ totalRow 34 = 967000 ∧ indexRow 34 = 461540 := by decide +kernel
private theorem row35 : countRow 35 = 5335 ∧ totalRow 35 = 886501 ∧ indexRow 35 = 428582 := by decide +kernel
private theorem row36 : countRow 36 = 4850 ∧ totalRow 36 = 805980 ∧ indexRow 36 = 394610 := by decide +kernel
private theorem row37 : countRow 37 = 4365 ∧ totalRow 37 = 725439 ∧ indexRow 37 = 359628 := by decide +kernel
private theorem row38 : countRow 38 = 3880 ∧ totalRow 38 = 644880 ∧ indexRow 38 = 323640 := by decide +kernel
private theorem row39 : countRow 39 = 3395 ∧ totalRow 39 = 564305 ∧ indexRow 39 = 286650 := by decide +kernel
private theorem row40 : countRow 40 = 2910 ∧ totalRow 40 = 483716 ∧ indexRow 40 = 248662 := by decide +kernel
private theorem row41 : countRow 41 = 2425 ∧ totalRow 41 = 403115 ∧ indexRow 41 = 209680 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 42, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 519435 ∧ (∑ j ∈ source.E, j.q) = 85966671 ∧ (∑ j ∈ source.E, j.v) = 30511222 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2]
end Koala7000.ScalarCore
