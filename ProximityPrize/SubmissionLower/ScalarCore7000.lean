import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.54 bits. The order-two box (373, 508, 163, 75)
has prefix rank at most 311910571 and surplus 2244606 for agreement 178914. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨373, 508, 163, 75, CJ0.fullBox 508 163 75⟩
def cut (q : ℕ) := 163
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 536
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 163)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (164 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 76 (min (q - b + 1) ((163 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 163 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 163 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 373 q ((u : ℤ) - 163)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 163)) :
    b < min q 163 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 508 163 75 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 373 q ((u : ℤ) - 163)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 163)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 373 q ((u : ℤ) - 163))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 163))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 163)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 163) =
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
  have hmem := mem_fullBox (B := 508) (J := 163) (C := 75) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 508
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

private def runLength (c b : ℕ) := 508 - (b + c) + 1
private def bRange (c : ℕ) := range (163 - 2*c + 1)
private theorem explicit_box : source.E = (range 76).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 508 163 75).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 76, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 76, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 76, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 70110 ∧ totalRow 0 = 20481140 ∧ indexRow 0 = 5346400 := by decide +kernel
private theorem row1 : countRow 1 = 69255 ∧ totalRow 1 = 20235771 ∧ indexRow 1 = 5359257 := by decide +kernel
private theorem row2 : countRow 2 = 68400 ∧ totalRow 2 = 19990240 ∧ indexRow 2 = 5370080 := by decide +kernel
private theorem row3 : countRow 3 = 67545 ∧ totalRow 3 = 19744549 ∧ indexRow 3 = 5378873 := by decide +kernel
private theorem row4 : countRow 4 = 66690 ∧ totalRow 4 = 19498700 ∧ indexRow 4 = 5385640 := by decide +kernel
private theorem row5 : countRow 5 = 65835 ∧ totalRow 5 = 19252695 ∧ indexRow 5 = 5390385 := by decide +kernel
private theorem row6 : countRow 6 = 64980 ∧ totalRow 6 = 19006536 ∧ indexRow 6 = 5393112 := by decide +kernel
private theorem row7 : countRow 7 = 64125 ∧ totalRow 7 = 18760225 ∧ indexRow 7 = 5393825 := by decide +kernel
private theorem row8 : countRow 8 = 63270 ∧ totalRow 8 = 18513764 ∧ indexRow 8 = 5392528 := by decide +kernel
private theorem row9 : countRow 9 = 62415 ∧ totalRow 9 = 18267155 ∧ indexRow 9 = 5389225 := by decide +kernel
private theorem row10 : countRow 10 = 61560 ∧ totalRow 10 = 18020400 ∧ indexRow 10 = 5383920 := by decide +kernel
private theorem row11 : countRow 11 = 60705 ∧ totalRow 11 = 17773501 ∧ indexRow 11 = 5376617 := by decide +kernel
private theorem row12 : countRow 12 = 59850 ∧ totalRow 12 = 17526460 ∧ indexRow 12 = 5367320 := by decide +kernel
private theorem row13 : countRow 13 = 58995 ∧ totalRow 13 = 17279279 ∧ indexRow 13 = 5356033 := by decide +kernel
private theorem row14 : countRow 14 = 58140 ∧ totalRow 14 = 17031960 ∧ indexRow 14 = 5342760 := by decide +kernel
private theorem row15 : countRow 15 = 57285 ∧ totalRow 15 = 16784505 ∧ indexRow 15 = 5327505 := by decide +kernel
private theorem row16 : countRow 16 = 56430 ∧ totalRow 16 = 16536916 ∧ indexRow 16 = 5310272 := by decide +kernel
private theorem row17 : countRow 17 = 55575 ∧ totalRow 17 = 16289195 ∧ indexRow 17 = 5291065 := by decide +kernel
private theorem row18 : countRow 18 = 54720 ∧ totalRow 18 = 16041344 ∧ indexRow 18 = 5269888 := by decide +kernel
private theorem row19 : countRow 19 = 53865 ∧ totalRow 19 = 15793365 ∧ indexRow 19 = 5246745 := by decide +kernel
private theorem row20 : countRow 20 = 53010 ∧ totalRow 20 = 15545260 ∧ indexRow 20 = 5221640 := by decide +kernel
private theorem row21 : countRow 21 = 52155 ∧ totalRow 21 = 15297031 ∧ indexRow 21 = 5194577 := by decide +kernel
private theorem row22 : countRow 22 = 51300 ∧ totalRow 22 = 15048680 ∧ indexRow 22 = 5165560 := by decide +kernel
private theorem row23 : countRow 23 = 50445 ∧ totalRow 23 = 14800209 ∧ indexRow 23 = 5134593 := by decide +kernel
private theorem row24 : countRow 24 = 49590 ∧ totalRow 24 = 14551620 ∧ indexRow 24 = 5101680 := by decide +kernel
private theorem row25 : countRow 25 = 48735 ∧ totalRow 25 = 14302915 ∧ indexRow 25 = 5066825 := by decide +kernel
private theorem row26 : countRow 26 = 47880 ∧ totalRow 26 = 14054096 ∧ indexRow 26 = 5030032 := by decide +kernel
private theorem row27 : countRow 27 = 47025 ∧ totalRow 27 = 13805165 ∧ indexRow 27 = 4991305 := by decide +kernel
private theorem row28 : countRow 28 = 46170 ∧ totalRow 28 = 13556124 ∧ indexRow 28 = 4950648 := by decide +kernel
private theorem row29 : countRow 29 = 45315 ∧ totalRow 29 = 13306975 ∧ indexRow 29 = 4908065 := by decide +kernel
private theorem row30 : countRow 30 = 44460 ∧ totalRow 30 = 13057720 ∧ indexRow 30 = 4863560 := by decide +kernel
private theorem row31 : countRow 31 = 43605 ∧ totalRow 31 = 12808361 ∧ indexRow 31 = 4817137 := by decide +kernel
private theorem row32 : countRow 32 = 42750 ∧ totalRow 32 = 12558900 ∧ indexRow 32 = 4768800 := by decide +kernel
private theorem row33 : countRow 33 = 41895 ∧ totalRow 33 = 12309339 ∧ indexRow 33 = 4718553 := by decide +kernel
private theorem row34 : countRow 34 = 41040 ∧ totalRow 34 = 12059680 ∧ indexRow 34 = 4666400 := by decide +kernel
private theorem row35 : countRow 35 = 40185 ∧ totalRow 35 = 11809925 ∧ indexRow 35 = 4612345 := by decide +kernel
private theorem row36 : countRow 36 = 39330 ∧ totalRow 36 = 11560076 ∧ indexRow 36 = 4556392 := by decide +kernel
private theorem row37 : countRow 37 = 38475 ∧ totalRow 37 = 11310135 ∧ indexRow 37 = 4498545 := by decide +kernel
private theorem row38 : countRow 38 = 37620 ∧ totalRow 38 = 11060104 ∧ indexRow 38 = 4438808 := by decide +kernel
private theorem row39 : countRow 39 = 36765 ∧ totalRow 39 = 10809985 ∧ indexRow 39 = 4377185 := by decide +kernel
private theorem row40 : countRow 40 = 35910 ∧ totalRow 40 = 10559780 ∧ indexRow 40 = 4313680 := by decide +kernel
private theorem row41 : countRow 41 = 35055 ∧ totalRow 41 = 10309491 ∧ indexRow 41 = 4248297 := by decide +kernel
private theorem row42 : countRow 42 = 34200 ∧ totalRow 42 = 10059120 ∧ indexRow 42 = 4181040 := by decide +kernel
private theorem row43 : countRow 43 = 33345 ∧ totalRow 43 = 9808669 ∧ indexRow 43 = 4111913 := by decide +kernel
private theorem row44 : countRow 44 = 32490 ∧ totalRow 44 = 9558140 ∧ indexRow 44 = 4040920 := by decide +kernel
private theorem row45 : countRow 45 = 31635 ∧ totalRow 45 = 9307535 ∧ indexRow 45 = 3968065 := by decide +kernel
private theorem row46 : countRow 46 = 30780 ∧ totalRow 46 = 9056856 ∧ indexRow 46 = 3893352 := by decide +kernel
private theorem row47 : countRow 47 = 29925 ∧ totalRow 47 = 8806105 ∧ indexRow 47 = 3816785 := by decide +kernel
private theorem row48 : countRow 48 = 29070 ∧ totalRow 48 = 8555284 ∧ indexRow 48 = 3738368 := by decide +kernel
private theorem row49 : countRow 49 = 28215 ∧ totalRow 49 = 8304395 ∧ indexRow 49 = 3658105 := by decide +kernel
private theorem row50 : countRow 50 = 27360 ∧ totalRow 50 = 8053440 ∧ indexRow 50 = 3576000 := by decide +kernel
private theorem row51 : countRow 51 = 26505 ∧ totalRow 51 = 7802421 ∧ indexRow 51 = 3492057 := by decide +kernel
private theorem row52 : countRow 52 = 25650 ∧ totalRow 52 = 7551340 ∧ indexRow 52 = 3406280 := by decide +kernel
private theorem row53 : countRow 53 = 24795 ∧ totalRow 53 = 7300199 ∧ indexRow 53 = 3318673 := by decide +kernel
private theorem row54 : countRow 54 = 23940 ∧ totalRow 54 = 7049000 ∧ indexRow 54 = 3229240 := by decide +kernel
private theorem row55 : countRow 55 = 23085 ∧ totalRow 55 = 6797745 ∧ indexRow 55 = 3137985 := by decide +kernel
private theorem row56 : countRow 56 = 22230 ∧ totalRow 56 = 6546436 ∧ indexRow 56 = 3044912 := by decide +kernel
private theorem row57 : countRow 57 = 21375 ∧ totalRow 57 = 6295075 ∧ indexRow 57 = 2950025 := by decide +kernel
private theorem row58 : countRow 58 = 20520 ∧ totalRow 58 = 6043664 ∧ indexRow 58 = 2853328 := by decide +kernel
private theorem row59 : countRow 59 = 19665 ∧ totalRow 59 = 5792205 ∧ indexRow 59 = 2754825 := by decide +kernel
private theorem row60 : countRow 60 = 18810 ∧ totalRow 60 = 5540700 ∧ indexRow 60 = 2654520 := by decide +kernel
private theorem row61 : countRow 61 = 17955 ∧ totalRow 61 = 5289151 ∧ indexRow 61 = 2552417 := by decide +kernel
private theorem row62 : countRow 62 = 17100 ∧ totalRow 62 = 5037560 ∧ indexRow 62 = 2448520 := by decide +kernel
private theorem row63 : countRow 63 = 16245 ∧ totalRow 63 = 4785929 ∧ indexRow 63 = 2342833 := by decide +kernel
private theorem row64 : countRow 64 = 15390 ∧ totalRow 64 = 4534260 ∧ indexRow 64 = 2235360 := by decide +kernel
private theorem row65 : countRow 65 = 14535 ∧ totalRow 65 = 4282555 ∧ indexRow 65 = 2126105 := by decide +kernel
private theorem row66 : countRow 66 = 13680 ∧ totalRow 66 = 4030816 ∧ indexRow 66 = 2015072 := by decide +kernel
private theorem row67 : countRow 67 = 12825 ∧ totalRow 67 = 3779045 ∧ indexRow 67 = 1902265 := by decide +kernel
private theorem row68 : countRow 68 = 11970 ∧ totalRow 68 = 3527244 ∧ indexRow 68 = 1787688 := by decide +kernel
private theorem row69 : countRow 69 = 11115 ∧ totalRow 69 = 3275415 ∧ indexRow 69 = 1671345 := by decide +kernel
private theorem row70 : countRow 70 = 10260 ∧ totalRow 70 = 3023560 ∧ indexRow 70 = 1553240 := by decide +kernel
private theorem row71 : countRow 71 = 9405 ∧ totalRow 71 = 2771681 ∧ indexRow 71 = 1433377 := by decide +kernel
private theorem row72 : countRow 72 = 8550 ∧ totalRow 72 = 2519780 ∧ indexRow 72 = 1311760 := by decide +kernel
private theorem row73 : countRow 73 = 7695 ∧ totalRow 73 = 2267859 ∧ indexRow 73 = 1188393 := by decide +kernel
private theorem row74 : countRow 74 = 6840 ∧ totalRow 74 = 2015920 ∧ indexRow 74 = 1063280 := by decide +kernel
private theorem row75 : countRow 75 = 5985 ∧ totalRow 75 = 1763965 ∧ indexRow 75 = 936425 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 76, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 2891610 ∧ (∑ j ∈ source.E, j.q) = 848442340 ∧ (∑ j ∈ source.E, j.v) = 305110550 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2]
end Koala7000.ScalarCore
