import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.59 bits. The order-two box (498, 678, 219, 100)
has prefix rank at most 992707707 and surplus 334652922 for agreement 178866. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨498, 678, 219, 100, CJ0.fullBox 678 219 100⟩
def cut (q : ℕ) := 219
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 717
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 219)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (220 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 101 (min (q - b + 1) ((219 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 219 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 219 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 498 q ((u : ℤ) - 219)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 219)) :
    b < min q 219 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 678 219 100 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 498 q ((u : ℤ) - 219)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 219)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 498 q ((u : ℤ) - 219))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 219))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 219)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 219) =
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
  have hmem := mem_fullBox (B := 678) (J := 219) (C := 100) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 678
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

private def runLength (c b : ℕ) := 678 - (b + c) + 1
private def bRange (c : ℕ) := range (219 - 2*c + 1)
private theorem explicit_box : source.E = (range 101).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 678 219 100).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 101, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 101, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 101, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 125290 ∧ totalRow 0 = 48889280 ∧ indexRow 0 = 12831940 := by decide +kernel
private theorem row1 : countRow 1 = 124151 ∧ totalRow 1 = 48452789 ∧ indexRow 1 = 12855351 := by decide +kernel
private theorem row2 : countRow 2 = 123012 ∧ totalRow 2 = 48016080 ∧ indexRow 2 = 12876048 := by decide +kernel
private theorem row3 : countRow 3 = 121873 ∧ totalRow 3 = 47579155 ∧ indexRow 3 = 12894035 := by decide +kernel
private theorem row4 : countRow 4 = 120734 ∧ totalRow 4 = 47142016 ∧ indexRow 4 = 12909316 := by decide +kernel
private theorem row5 : countRow 5 = 119595 ∧ totalRow 5 = 46704665 ∧ indexRow 5 = 12921895 := by decide +kernel
private theorem row6 : countRow 6 = 118456 ∧ totalRow 6 = 46267104 ∧ indexRow 6 = 12931776 := by decide +kernel
private theorem row7 : countRow 7 = 117317 ∧ totalRow 7 = 45829335 ∧ indexRow 7 = 12938963 := by decide +kernel
private theorem row8 : countRow 8 = 116178 ∧ totalRow 8 = 45391360 ∧ indexRow 8 = 12943460 := by decide +kernel
private theorem row9 : countRow 9 = 115039 ∧ totalRow 9 = 44953181 ∧ indexRow 9 = 12945271 := by decide +kernel
private theorem row10 : countRow 10 = 113900 ∧ totalRow 10 = 44514800 ∧ indexRow 10 = 12944400 := by decide +kernel
private theorem row11 : countRow 11 = 112761 ∧ totalRow 11 = 44076219 ∧ indexRow 11 = 12940851 := by decide +kernel
private theorem row12 : countRow 12 = 111622 ∧ totalRow 12 = 43637440 ∧ indexRow 12 = 12934628 := by decide +kernel
private theorem row13 : countRow 13 = 110483 ∧ totalRow 13 = 43198465 ∧ indexRow 13 = 12925735 := by decide +kernel
private theorem row14 : countRow 14 = 109344 ∧ totalRow 14 = 42759296 ∧ indexRow 14 = 12914176 := by decide +kernel
private theorem row15 : countRow 15 = 108205 ∧ totalRow 15 = 42319935 ∧ indexRow 15 = 12899955 := by decide +kernel
private theorem row16 : countRow 16 = 107066 ∧ totalRow 16 = 41880384 ∧ indexRow 16 = 12883076 := by decide +kernel
private theorem row17 : countRow 17 = 105927 ∧ totalRow 17 = 41440645 ∧ indexRow 17 = 12863543 := by decide +kernel
private theorem row18 : countRow 18 = 104788 ∧ totalRow 18 = 41000720 ∧ indexRow 18 = 12841360 := by decide +kernel
private theorem row19 : countRow 19 = 103649 ∧ totalRow 19 = 40560611 ∧ indexRow 19 = 12816531 := by decide +kernel
private theorem row20 : countRow 20 = 102510 ∧ totalRow 20 = 40120320 ∧ indexRow 20 = 12789060 := by decide +kernel
private theorem row21 : countRow 21 = 101371 ∧ totalRow 21 = 39679849 ∧ indexRow 21 = 12758951 := by decide +kernel
private theorem row22 : countRow 22 = 100232 ∧ totalRow 22 = 39239200 ∧ indexRow 22 = 12726208 := by decide +kernel
private theorem row23 : countRow 23 = 99093 ∧ totalRow 23 = 38798375 ∧ indexRow 23 = 12690835 := by decide +kernel
private theorem row24 : countRow 24 = 97954 ∧ totalRow 24 = 38357376 ∧ indexRow 24 = 12652836 := by decide +kernel
private theorem row25 : countRow 25 = 96815 ∧ totalRow 25 = 37916205 ∧ indexRow 25 = 12612215 := by decide +kernel
private theorem row26 : countRow 26 = 95676 ∧ totalRow 26 = 37474864 ∧ indexRow 26 = 12568976 := by decide +kernel
private theorem row27 : countRow 27 = 94537 ∧ totalRow 27 = 37033355 ∧ indexRow 27 = 12523123 := by decide +kernel
private theorem row28 : countRow 28 = 93398 ∧ totalRow 28 = 36591680 ∧ indexRow 28 = 12474660 := by decide +kernel
private theorem row29 : countRow 29 = 92259 ∧ totalRow 29 = 36149841 ∧ indexRow 29 = 12423591 := by decide +kernel
private theorem row30 : countRow 30 = 91120 ∧ totalRow 30 = 35707840 ∧ indexRow 30 = 12369920 := by decide +kernel
private theorem row31 : countRow 31 = 89981 ∧ totalRow 31 = 35265679 ∧ indexRow 31 = 12313651 := by decide +kernel
private theorem row32 : countRow 32 = 88842 ∧ totalRow 32 = 34823360 ∧ indexRow 32 = 12254788 := by decide +kernel
private theorem row33 : countRow 33 = 87703 ∧ totalRow 33 = 34380885 ∧ indexRow 33 = 12193335 := by decide +kernel
private theorem row34 : countRow 34 = 86564 ∧ totalRow 34 = 33938256 ∧ indexRow 34 = 12129296 := by decide +kernel
private theorem row35 : countRow 35 = 85425 ∧ totalRow 35 = 33495475 ∧ indexRow 35 = 12062675 := by decide +kernel
private theorem row36 : countRow 36 = 84286 ∧ totalRow 36 = 33052544 ∧ indexRow 36 = 11993476 := by decide +kernel
private theorem row37 : countRow 37 = 83147 ∧ totalRow 37 = 32609465 ∧ indexRow 37 = 11921703 := by decide +kernel
private theorem row38 : countRow 38 = 82008 ∧ totalRow 38 = 32166240 ∧ indexRow 38 = 11847360 := by decide +kernel
private theorem row39 : countRow 39 = 80869 ∧ totalRow 39 = 31722871 ∧ indexRow 39 = 11770451 := by decide +kernel
private theorem row40 : countRow 40 = 79730 ∧ totalRow 40 = 31279360 ∧ indexRow 40 = 11690980 := by decide +kernel
private theorem row41 : countRow 41 = 78591 ∧ totalRow 41 = 30835709 ∧ indexRow 41 = 11608951 := by decide +kernel
private theorem row42 : countRow 42 = 77452 ∧ totalRow 42 = 30391920 ∧ indexRow 42 = 11524368 := by decide +kernel
private theorem row43 : countRow 43 = 76313 ∧ totalRow 43 = 29947995 ∧ indexRow 43 = 11437235 := by decide +kernel
private theorem row44 : countRow 44 = 75174 ∧ totalRow 44 = 29503936 ∧ indexRow 44 = 11347556 := by decide +kernel
private theorem row45 : countRow 45 = 74035 ∧ totalRow 45 = 29059745 ∧ indexRow 45 = 11255335 := by decide +kernel
private theorem row46 : countRow 46 = 72896 ∧ totalRow 46 = 28615424 ∧ indexRow 46 = 11160576 := by decide +kernel
private theorem row47 : countRow 47 = 71757 ∧ totalRow 47 = 28170975 ∧ indexRow 47 = 11063283 := by decide +kernel
private theorem row48 : countRow 48 = 70618 ∧ totalRow 48 = 27726400 ∧ indexRow 48 = 10963460 := by decide +kernel
private theorem row49 : countRow 49 = 69479 ∧ totalRow 49 = 27281701 ∧ indexRow 49 = 10861111 := by decide +kernel
private theorem row50 : countRow 50 = 68340 ∧ totalRow 50 = 26836880 ∧ indexRow 50 = 10756240 := by decide +kernel
private theorem row51 : countRow 51 = 67201 ∧ totalRow 51 = 26391939 ∧ indexRow 51 = 10648851 := by decide +kernel
private theorem row52 : countRow 52 = 66062 ∧ totalRow 52 = 25946880 ∧ indexRow 52 = 10538948 := by decide +kernel
private theorem row53 : countRow 53 = 64923 ∧ totalRow 53 = 25501705 ∧ indexRow 53 = 10426535 := by decide +kernel
private theorem row54 : countRow 54 = 63784 ∧ totalRow 54 = 25056416 ∧ indexRow 54 = 10311616 := by decide +kernel
private theorem row55 : countRow 55 = 62645 ∧ totalRow 55 = 24611015 ∧ indexRow 55 = 10194195 := by decide +kernel
private theorem row56 : countRow 56 = 61506 ∧ totalRow 56 = 24165504 ∧ indexRow 56 = 10074276 := by decide +kernel
private theorem row57 : countRow 57 = 60367 ∧ totalRow 57 = 23719885 ∧ indexRow 57 = 9951863 := by decide +kernel
private theorem row58 : countRow 58 = 59228 ∧ totalRow 58 = 23274160 ∧ indexRow 58 = 9826960 := by decide +kernel
private theorem row59 : countRow 59 = 58089 ∧ totalRow 59 = 22828331 ∧ indexRow 59 = 9699571 := by decide +kernel
private theorem row60 : countRow 60 = 56950 ∧ totalRow 60 = 22382400 ∧ indexRow 60 = 9569700 := by decide +kernel
private theorem row61 : countRow 61 = 55811 ∧ totalRow 61 = 21936369 ∧ indexRow 61 = 9437351 := by decide +kernel
private theorem row62 : countRow 62 = 54672 ∧ totalRow 62 = 21490240 ∧ indexRow 62 = 9302528 := by decide +kernel
private theorem row63 : countRow 63 = 53533 ∧ totalRow 63 = 21044015 ∧ indexRow 63 = 9165235 := by decide +kernel
private theorem row64 : countRow 64 = 52394 ∧ totalRow 64 = 20597696 ∧ indexRow 64 = 9025476 := by decide +kernel
private theorem row65 : countRow 65 = 51255 ∧ totalRow 65 = 20151285 ∧ indexRow 65 = 8883255 := by decide +kernel
private theorem row66 : countRow 66 = 50116 ∧ totalRow 66 = 19704784 ∧ indexRow 66 = 8738576 := by decide +kernel
private theorem row67 : countRow 67 = 48977 ∧ totalRow 67 = 19258195 ∧ indexRow 67 = 8591443 := by decide +kernel
private theorem row68 : countRow 68 = 47838 ∧ totalRow 68 = 18811520 ∧ indexRow 68 = 8441860 := by decide +kernel
private theorem row69 : countRow 69 = 46699 ∧ totalRow 69 = 18364761 ∧ indexRow 69 = 8289831 := by decide +kernel
private theorem row70 : countRow 70 = 45560 ∧ totalRow 70 = 17917920 ∧ indexRow 70 = 8135360 := by decide +kernel
private theorem row71 : countRow 71 = 44421 ∧ totalRow 71 = 17470999 ∧ indexRow 71 = 7978451 := by decide +kernel
private theorem row72 : countRow 72 = 43282 ∧ totalRow 72 = 17024000 ∧ indexRow 72 = 7819108 := by decide +kernel
private theorem row73 : countRow 73 = 42143 ∧ totalRow 73 = 16576925 ∧ indexRow 73 = 7657335 := by decide +kernel
private theorem row74 : countRow 74 = 41004 ∧ totalRow 74 = 16129776 ∧ indexRow 74 = 7493136 := by decide +kernel
private theorem row75 : countRow 75 = 39865 ∧ totalRow 75 = 15682555 ∧ indexRow 75 = 7326515 := by decide +kernel
private theorem row76 : countRow 76 = 38726 ∧ totalRow 76 = 15235264 ∧ indexRow 76 = 7157476 := by decide +kernel
private theorem row77 : countRow 77 = 37587 ∧ totalRow 77 = 14787905 ∧ indexRow 77 = 6986023 := by decide +kernel
private theorem row78 : countRow 78 = 36448 ∧ totalRow 78 = 14340480 ∧ indexRow 78 = 6812160 := by decide +kernel
private theorem row79 : countRow 79 = 35309 ∧ totalRow 79 = 13892991 ∧ indexRow 79 = 6635891 := by decide +kernel
private theorem row80 : countRow 80 = 34170 ∧ totalRow 80 = 13445440 ∧ indexRow 80 = 6457220 := by decide +kernel
private theorem row81 : countRow 81 = 33031 ∧ totalRow 81 = 12997829 ∧ indexRow 81 = 6276151 := by decide +kernel
private theorem row82 : countRow 82 = 31892 ∧ totalRow 82 = 12550160 ∧ indexRow 82 = 6092688 := by decide +kernel
private theorem row83 : countRow 83 = 30753 ∧ totalRow 83 = 12102435 ∧ indexRow 83 = 5906835 := by decide +kernel
private theorem row84 : countRow 84 = 29614 ∧ totalRow 84 = 11654656 ∧ indexRow 84 = 5718596 := by decide +kernel
private theorem row85 : countRow 85 = 28475 ∧ totalRow 85 = 11206825 ∧ indexRow 85 = 5527975 := by decide +kernel
private theorem row86 : countRow 86 = 27336 ∧ totalRow 86 = 10758944 ∧ indexRow 86 = 5334976 := by decide +kernel
private theorem row87 : countRow 87 = 26197 ∧ totalRow 87 = 10311015 ∧ indexRow 87 = 5139603 := by decide +kernel
private theorem row88 : countRow 88 = 25058 ∧ totalRow 88 = 9863040 ∧ indexRow 88 = 4941860 := by decide +kernel
private theorem row89 : countRow 89 = 23919 ∧ totalRow 89 = 9415021 ∧ indexRow 89 = 4741751 := by decide +kernel
private theorem row90 : countRow 90 = 22780 ∧ totalRow 90 = 8966960 ∧ indexRow 90 = 4539280 := by decide +kernel
private theorem row91 : countRow 91 = 21641 ∧ totalRow 91 = 8518859 ∧ indexRow 91 = 4334451 := by decide +kernel
private theorem row92 : countRow 92 = 20502 ∧ totalRow 92 = 8070720 ∧ indexRow 92 = 4127268 := by decide +kernel
private theorem row93 : countRow 93 = 19363 ∧ totalRow 93 = 7622545 ∧ indexRow 93 = 3917735 := by decide +kernel
private theorem row94 : countRow 94 = 18224 ∧ totalRow 94 = 7174336 ∧ indexRow 94 = 3705856 := by decide +kernel
private theorem row95 : countRow 95 = 17085 ∧ totalRow 95 = 6726095 ∧ indexRow 95 = 3491635 := by decide +kernel
private theorem row96 : countRow 96 = 15946 ∧ totalRow 96 = 6277824 ∧ indexRow 96 = 3275076 := by decide +kernel
private theorem row97 : countRow 97 = 14807 ∧ totalRow 97 = 5829525 ∧ indexRow 97 = 3056183 := by decide +kernel
private theorem row98 : countRow 98 = 13668 ∧ totalRow 98 = 5381200 ∧ indexRow 98 = 2834960 := by decide +kernel
private theorem row99 : countRow 99 = 12529 ∧ totalRow 99 = 4932851 ∧ indexRow 99 = 2611411 := by decide +kernel
private theorem row100 : countRow 100 = 11390 ∧ totalRow 100 = 4484480 ∧ indexRow 100 = 2385540 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 101, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 6902340 ∧ (∑ j ∈ source.E, j.q) = 2705373880 ∧ (∑ j ∈ source.E, j.v) = 978295090 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2]
end Koala7000.ScalarCore
