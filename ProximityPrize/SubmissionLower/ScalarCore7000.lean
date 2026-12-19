import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Zero-Hall-cut order-two scalar source `(m = 138, B = 188, J = 59, C = 27)`
for KoalaBear 70.20 bits (`A = 179,244`, `radius = 956 / 3023`). -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨138, 188, 59, 27, CJ0.fullBox 188 59 27⟩
def cut (q : ℕ) := 59
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 197
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 59)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (60 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 28 (min (q - b + 1) ((59 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 59 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 59 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 138 q ((u : ℤ) - 59)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 59)) :
    b < min q 59 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 188 59 27 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 138 q ((u : ℤ) - 59)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 59)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 138 q ((u : ℤ) - 59))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 59))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 59)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 59) =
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
  have hmem := mem_fullBox (B := 188) (J := 59) (C := 27) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 188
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

private def runLength (c b : ℕ) := 188 - (b + c) + 1
private def bRange (c : ℕ) := range (59 - 2*c + 1)
private theorem explicit_box : source.E = (range 28).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 188 59 27).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 28, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 28, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 28, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 9570 ∧ totalRow 0 = 1031740 ∧ indexRow 0 = 264320 := by decide +kernel
private theorem row1 : countRow 1 = 9251 ∧ totalRow 1 = 997919 ∧ indexRow 1 = 265901 := by decide +kernel
private theorem row2 : countRow 2 = 8932 ∧ totalRow 2 = 964040 ∧ indexRow 2 = 266728 := by decide +kernel
private theorem row3 : countRow 3 = 8613 ∧ totalRow 3 = 930105 ∧ indexRow 3 = 266805 := by decide +kernel
private theorem row4 : countRow 4 = 8294 ∧ totalRow 4 = 896116 ∧ indexRow 4 = 266136 := by decide +kernel
private theorem row5 : countRow 5 = 7975 ∧ totalRow 5 = 862075 ∧ indexRow 5 = 264725 := by decide +kernel
private theorem row6 : countRow 6 = 7656 ∧ totalRow 6 = 827984 ∧ indexRow 6 = 262576 := by decide +kernel
private theorem row7 : countRow 7 = 7337 ∧ totalRow 7 = 793845 ∧ indexRow 7 = 259693 := by decide +kernel
private theorem row8 : countRow 8 = 7018 ∧ totalRow 8 = 759660 ∧ indexRow 8 = 256080 := by decide +kernel
private theorem row9 : countRow 9 = 6699 ∧ totalRow 9 = 725431 ∧ indexRow 9 = 251741 := by decide +kernel
private theorem row10 : countRow 10 = 6380 ∧ totalRow 10 = 691160 ∧ indexRow 10 = 246680 := by decide +kernel
private theorem row11 : countRow 11 = 6061 ∧ totalRow 11 = 656849 ∧ indexRow 11 = 240901 := by decide +kernel
private theorem row12 : countRow 12 = 5742 ∧ totalRow 12 = 622500 ∧ indexRow 12 = 234408 := by decide +kernel
private theorem row13 : countRow 13 = 5423 ∧ totalRow 13 = 588115 ∧ indexRow 13 = 227205 := by decide +kernel
private theorem row14 : countRow 14 = 5104 ∧ totalRow 14 = 553696 ∧ indexRow 14 = 219296 := by decide +kernel
private theorem row15 : countRow 15 = 4785 ∧ totalRow 15 = 519245 ∧ indexRow 15 = 210685 := by decide +kernel
private theorem row16 : countRow 16 = 4466 ∧ totalRow 16 = 484764 ∧ indexRow 16 = 201376 := by decide +kernel
private theorem row17 : countRow 17 = 4147 ∧ totalRow 17 = 450255 ∧ indexRow 17 = 191373 := by decide +kernel
private theorem row18 : countRow 18 = 3828 ∧ totalRow 18 = 415720 ∧ indexRow 18 = 180680 := by decide +kernel
private theorem row19 : countRow 19 = 3509 ∧ totalRow 19 = 381161 ∧ indexRow 19 = 169301 := by decide +kernel
private theorem row20 : countRow 20 = 3190 ∧ totalRow 20 = 346580 ∧ indexRow 20 = 157240 := by decide +kernel
private theorem row21 : countRow 21 = 2871 ∧ totalRow 21 = 311979 ∧ indexRow 21 = 144501 := by decide +kernel
private theorem row22 : countRow 22 = 2552 ∧ totalRow 22 = 277360 ∧ indexRow 22 = 131088 := by decide +kernel
private theorem row23 : countRow 23 = 2233 ∧ totalRow 23 = 242725 ∧ indexRow 23 = 117005 := by decide +kernel
private theorem row24 : countRow 24 = 1914 ∧ totalRow 24 = 208076 ∧ indexRow 24 = 102256 := by decide +kernel
private theorem row25 : countRow 25 = 1595 ∧ totalRow 25 = 173415 ∧ indexRow 25 = 86845 := by decide +kernel
private theorem row26 : countRow 26 = 1276 ∧ totalRow 26 = 138744 ∧ indexRow 26 = 70776 := by decide +kernel
private theorem row27 : countRow 27 = 957 ∧ totalRow 27 = 104065 ∧ indexRow 27 = 54053 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 28, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 147378 ∧ (∑ j ∈ source.E, j.q) = 15955324 ∧ (∑ j ∈ source.E, j.v) = 5610374 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2]
end Koala7000.ScalarCore
