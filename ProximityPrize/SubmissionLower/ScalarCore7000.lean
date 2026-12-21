import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6300000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.50 bits. The order-two box (309, 421, 136, 62)
has prefix rank at most 149290930 and surplus 416277074 for agreement 178953. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨309, 421, 136, 62, CJ0.fullBox 421 136 62⟩
def cut (q : ℕ) := 136
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 445
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 136)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (137 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 63 (min (q - b + 1) ((136 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 136 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 136 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 309 q ((u : ℤ) - 136)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 136)) :
    b < min q 136 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 421 136 62 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 309 q ((u : ℤ) - 136)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 136)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 309 q ((u : ℤ) - 136))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 136))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 136)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 136) =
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
  have hmem := mem_fullBox (B := 421) (J := 136) (C := 62) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 421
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

private def runLength (c b : ℕ) := 421 - (b + c) + 1
private def bRange (c : ℕ) := range (136 - 2*c + 1)
private theorem explicit_box : source.E = (range 63).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 421 136 62).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 63, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 63, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 63, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 48498 ∧ totalRow 0 = 11750627 ∧ indexRow 0 = 3083596 := by decide +kernel
private theorem row1 : countRow 1 = 47790 ∧ totalRow 1 = 11582145 ∧ indexRow 1 = 3092490 := by decide +kernel
private theorem row2 : countRow 2 = 47082 ∧ totalRow 2 = 11413528 ∧ indexRow 2 = 3099698 := by decide +kernel
private theorem row3 : countRow 3 = 46374 ∧ totalRow 3 = 11244778 ∧ indexRow 3 = 3105224 := by decide +kernel
private theorem row4 : countRow 4 = 45666 ∧ totalRow 4 = 11075897 ∧ indexRow 4 = 3109072 := by decide +kernel
private theorem row5 : countRow 5 = 44958 ∧ totalRow 5 = 10906887 ∧ indexRow 5 = 3111246 := by decide +kernel
private theorem row6 : countRow 6 = 44250 ∧ totalRow 6 = 10737750 ∧ indexRow 6 = 3111750 := by decide +kernel
private theorem row7 : countRow 7 = 43542 ∧ totalRow 7 = 10568488 ∧ indexRow 7 = 3110588 := by decide +kernel
private theorem row8 : countRow 8 = 42834 ∧ totalRow 8 = 10399103 ∧ indexRow 8 = 3107764 := by decide +kernel
private theorem row9 : countRow 9 = 42126 ∧ totalRow 9 = 10229597 ∧ indexRow 9 = 3103282 := by decide +kernel
private theorem row10 : countRow 10 = 41418 ∧ totalRow 10 = 10059972 ∧ indexRow 10 = 3097146 := by decide +kernel
private theorem row11 : countRow 11 = 40710 ∧ totalRow 11 = 9890230 ∧ indexRow 11 = 3089360 := by decide +kernel
private theorem row12 : countRow 12 = 40002 ∧ totalRow 12 = 9720373 ∧ indexRow 12 = 3079928 := by decide +kernel
private theorem row13 : countRow 13 = 39294 ∧ totalRow 13 = 9550403 ∧ indexRow 13 = 3068854 := by decide +kernel
private theorem row14 : countRow 14 = 38586 ∧ totalRow 14 = 9380322 ∧ indexRow 14 = 3056142 := by decide +kernel
private theorem row15 : countRow 15 = 37878 ∧ totalRow 15 = 9210132 ∧ indexRow 15 = 3041796 := by decide +kernel
private theorem row16 : countRow 16 = 37170 ∧ totalRow 16 = 9039835 ∧ indexRow 16 = 3025820 := by decide +kernel
private theorem row17 : countRow 17 = 36462 ∧ totalRow 17 = 8869433 ∧ indexRow 17 = 3008218 := by decide +kernel
private theorem row18 : countRow 18 = 35754 ∧ totalRow 18 = 8698928 ∧ indexRow 18 = 2988994 := by decide +kernel
private theorem row19 : countRow 19 = 35046 ∧ totalRow 19 = 8528322 ∧ indexRow 19 = 2968152 := by decide +kernel
private theorem row20 : countRow 20 = 34338 ∧ totalRow 20 = 8357617 ∧ indexRow 20 = 2945696 := by decide +kernel
private theorem row21 : countRow 21 = 33630 ∧ totalRow 21 = 8186815 ∧ indexRow 21 = 2921630 := by decide +kernel
private theorem row22 : countRow 22 = 32922 ∧ totalRow 22 = 8015918 ∧ indexRow 22 = 2895958 := by decide +kernel
private theorem row23 : countRow 23 = 32214 ∧ totalRow 23 = 7844928 ∧ indexRow 23 = 2868684 := by decide +kernel
private theorem row24 : countRow 24 = 31506 ∧ totalRow 24 = 7673847 ∧ indexRow 24 = 2839812 := by decide +kernel
private theorem row25 : countRow 25 = 30798 ∧ totalRow 25 = 7502677 ∧ indexRow 25 = 2809346 := by decide +kernel
private theorem row26 : countRow 26 = 30090 ∧ totalRow 26 = 7331420 ∧ indexRow 26 = 2777290 := by decide +kernel
private theorem row27 : countRow 27 = 29382 ∧ totalRow 27 = 7160078 ∧ indexRow 27 = 2743648 := by decide +kernel
private theorem row28 : countRow 28 = 28674 ∧ totalRow 28 = 6988653 ∧ indexRow 28 = 2708424 := by decide +kernel
private theorem row29 : countRow 29 = 27966 ∧ totalRow 29 = 6817147 ∧ indexRow 29 = 2671622 := by decide +kernel
private theorem row30 : countRow 30 = 27258 ∧ totalRow 30 = 6645562 ∧ indexRow 30 = 2633246 := by decide +kernel
private theorem row31 : countRow 31 = 26550 ∧ totalRow 31 = 6473900 ∧ indexRow 31 = 2593300 := by decide +kernel
private theorem row32 : countRow 32 = 25842 ∧ totalRow 32 = 6302163 ∧ indexRow 32 = 2551788 := by decide +kernel
private theorem row33 : countRow 33 = 25134 ∧ totalRow 33 = 6130353 ∧ indexRow 33 = 2508714 := by decide +kernel
private theorem row34 : countRow 34 = 24426 ∧ totalRow 34 = 5958472 ∧ indexRow 34 = 2464082 := by decide +kernel
private theorem row35 : countRow 35 = 23718 ∧ totalRow 35 = 5786522 ∧ indexRow 35 = 2417896 := by decide +kernel
private theorem row36 : countRow 36 = 23010 ∧ totalRow 36 = 5614505 ∧ indexRow 36 = 2370160 := by decide +kernel
private theorem row37 : countRow 37 = 22302 ∧ totalRow 37 = 5442423 ∧ indexRow 37 = 2320878 := by decide +kernel
private theorem row38 : countRow 38 = 21594 ∧ totalRow 38 = 5270278 ∧ indexRow 38 = 2270054 := by decide +kernel
private theorem row39 : countRow 39 = 20886 ∧ totalRow 39 = 5098072 ∧ indexRow 39 = 2217692 := by decide +kernel
private theorem row40 : countRow 40 = 20178 ∧ totalRow 40 = 4925807 ∧ indexRow 40 = 2163796 := by decide +kernel
private theorem row41 : countRow 41 = 19470 ∧ totalRow 41 = 4753485 ∧ indexRow 41 = 2108370 := by decide +kernel
private theorem row42 : countRow 42 = 18762 ∧ totalRow 42 = 4581108 ∧ indexRow 42 = 2051418 := by decide +kernel
private theorem row43 : countRow 43 = 18054 ∧ totalRow 43 = 4408678 ∧ indexRow 43 = 1992944 := by decide +kernel
private theorem row44 : countRow 44 = 17346 ∧ totalRow 44 = 4236197 ∧ indexRow 44 = 1932952 := by decide +kernel
private theorem row45 : countRow 45 = 16638 ∧ totalRow 45 = 4063667 ∧ indexRow 45 = 1871446 := by decide +kernel
private theorem row46 : countRow 46 = 15930 ∧ totalRow 46 = 3891090 ∧ indexRow 46 = 1808430 := by decide +kernel
private theorem row47 : countRow 47 = 15222 ∧ totalRow 47 = 3718468 ∧ indexRow 47 = 1743908 := by decide +kernel
private theorem row48 : countRow 48 = 14514 ∧ totalRow 48 = 3545803 ∧ indexRow 48 = 1677884 := by decide +kernel
private theorem row49 : countRow 49 = 13806 ∧ totalRow 49 = 3373097 ∧ indexRow 49 = 1610362 := by decide +kernel
private theorem row50 : countRow 50 = 13098 ∧ totalRow 50 = 3200352 ∧ indexRow 50 = 1541346 := by decide +kernel
private theorem row51 : countRow 51 = 12390 ∧ totalRow 51 = 3027570 ∧ indexRow 51 = 1470840 := by decide +kernel
private theorem row52 : countRow 52 = 11682 ∧ totalRow 52 = 2854753 ∧ indexRow 52 = 1398848 := by decide +kernel
private theorem row53 : countRow 53 = 10974 ∧ totalRow 53 = 2681903 ∧ indexRow 53 = 1325374 := by decide +kernel
private theorem row54 : countRow 54 = 10266 ∧ totalRow 54 = 2509022 ∧ indexRow 54 = 1250422 := by decide +kernel
private theorem row55 : countRow 55 = 9558 ∧ totalRow 55 = 2336112 ∧ indexRow 55 = 1173996 := by decide +kernel
private theorem row56 : countRow 56 = 8850 ∧ totalRow 56 = 2163175 ∧ indexRow 56 = 1096100 := by decide +kernel
private theorem row57 : countRow 57 = 8142 ∧ totalRow 57 = 1990213 ∧ indexRow 57 = 1016738 := by decide +kernel
private theorem row58 : countRow 58 = 7434 ∧ totalRow 58 = 1817228 ∧ indexRow 58 = 935914 := by decide +kernel
private theorem row59 : countRow 59 = 6726 ∧ totalRow 59 = 1644222 ∧ indexRow 59 = 853632 := by decide +kernel
private theorem row60 : countRow 60 = 6018 ∧ totalRow 60 = 1471197 ∧ indexRow 60 = 769896 := by decide +kernel
private theorem row61 : countRow 61 = 5310 ∧ totalRow 61 = 1298155 ∧ indexRow 61 = 684710 := by decide +kernel
private theorem row62 : countRow 62 = 4602 ∧ totalRow 62 = 1125098 ∧ indexRow 62 = 598078 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 63, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 1672650 ∧ (∑ j ∈ source.E, j.q) = 407074500 ∧ (∑ j ∈ source.E, j.v) = 147066444 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2]
end Koala7000.ScalarCore
