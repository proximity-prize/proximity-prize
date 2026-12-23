import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.62 bits. The order-two box (626, 853, 276, 126)
has prefix rank at most 2477675856 and surplus 2223015196 for agreement 178837. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨626, 853, 276, 126, CJ0.fullBox 853 276 126⟩
def cut (q : ℕ) := 276
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 902
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 276)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (277 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 127 (min (q - b + 1) ((276 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 276 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 276 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 626 q ((u : ℤ) - 276)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 276)) :
    b < min q 276 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 853 276 126 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 626 q ((u : ℤ) - 276)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 276)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 626 q ((u : ℤ) - 276))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 276))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 276)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 276) =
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
  have hmem := mem_fullBox (B := 853) (J := 276) (C := 126) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 853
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

private def runLength (c b : ℕ) := 853 - (b + c) + 1
private def bRange (c : ℕ) := range (276 - 2*c + 1)
private theorem explicit_box : source.E = (range 127).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 853 276 126).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 127, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 127, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 127, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 198332 ∧ totalRow 0 = 97387937 ∧ indexRow 0 = 25598678 := by decide +kernel
private theorem row1 : countRow 1 = 196900 ∧ totalRow 1 = 96697425 ∧ indexRow 1 = 25636050 := by decide +kernel
private theorem row2 : countRow 2 = 195468 ∧ totalRow 2 = 96006638 ∧ indexRow 2 = 25670008 := by decide +kernel
private theorem row3 : countRow 3 = 194036 ∧ totalRow 3 = 95315578 ∧ indexRow 3 = 25700556 := by decide +kernel
private theorem row4 : countRow 4 = 192604 ∧ totalRow 4 = 94624247 ∧ indexRow 4 = 25727698 := by decide +kernel
private theorem row5 : countRow 5 = 191172 ∧ totalRow 5 = 93932647 ∧ indexRow 5 = 25751438 := by decide +kernel
private theorem row6 : countRow 6 = 189740 ∧ totalRow 6 = 93240780 ∧ indexRow 6 = 25771780 := by decide +kernel
private theorem row7 : countRow 7 = 188308 ∧ totalRow 7 = 92548648 ∧ indexRow 7 = 25788728 := by decide +kernel
private theorem row8 : countRow 8 = 186876 ∧ totalRow 8 = 91856253 ∧ indexRow 8 = 25802286 := by decide +kernel
private theorem row9 : countRow 9 = 185444 ∧ totalRow 9 = 91163597 ∧ indexRow 9 = 25812458 := by decide +kernel
private theorem row10 : countRow 10 = 184012 ∧ totalRow 10 = 90470682 ∧ indexRow 10 = 25819248 := by decide +kernel
private theorem row11 : countRow 11 = 182580 ∧ totalRow 11 = 89777510 ∧ indexRow 11 = 25822660 := by decide +kernel
private theorem row12 : countRow 12 = 181148 ∧ totalRow 12 = 89084083 ∧ indexRow 12 = 25822698 := by decide +kernel
private theorem row13 : countRow 13 = 179716 ∧ totalRow 13 = 88390403 ∧ indexRow 13 = 25819366 := by decide +kernel
private theorem row14 : countRow 14 = 178284 ∧ totalRow 14 = 87696472 ∧ indexRow 14 = 25812668 := by decide +kernel
private theorem row15 : countRow 15 = 176852 ∧ totalRow 15 = 87002292 ∧ indexRow 15 = 25802608 := by decide +kernel
private theorem row16 : countRow 16 = 175420 ∧ totalRow 16 = 86307865 ∧ indexRow 16 = 25789190 := by decide +kernel
private theorem row17 : countRow 17 = 173988 ∧ totalRow 17 = 85613193 ∧ indexRow 17 = 25772418 := by decide +kernel
private theorem row18 : countRow 18 = 172556 ∧ totalRow 18 = 84918278 ∧ indexRow 18 = 25752296 := by decide +kernel
private theorem row19 : countRow 19 = 171124 ∧ totalRow 19 = 84223122 ∧ indexRow 19 = 25728828 := by decide +kernel
private theorem row20 : countRow 20 = 169692 ∧ totalRow 20 = 83527727 ∧ indexRow 20 = 25702018 := by decide +kernel
private theorem row21 : countRow 21 = 168260 ∧ totalRow 21 = 82832095 ∧ indexRow 21 = 25671870 := by decide +kernel
private theorem row22 : countRow 22 = 166828 ∧ totalRow 22 = 82136228 ∧ indexRow 22 = 25638388 := by decide +kernel
private theorem row23 : countRow 23 = 165396 ∧ totalRow 23 = 81440128 ∧ indexRow 23 = 25601576 := by decide +kernel
private theorem row24 : countRow 24 = 163964 ∧ totalRow 24 = 80743797 ∧ indexRow 24 = 25561438 := by decide +kernel
private theorem row25 : countRow 25 = 162532 ∧ totalRow 25 = 80047237 ∧ indexRow 25 = 25517978 := by decide +kernel
private theorem row26 : countRow 26 = 161100 ∧ totalRow 26 = 79350450 ∧ indexRow 26 = 25471200 := by decide +kernel
private theorem row27 : countRow 27 = 159668 ∧ totalRow 27 = 78653438 ∧ indexRow 27 = 25421108 := by decide +kernel
private theorem row28 : countRow 28 = 158236 ∧ totalRow 28 = 77956203 ∧ indexRow 28 = 25367706 := by decide +kernel
private theorem row29 : countRow 29 = 156804 ∧ totalRow 29 = 77258747 ∧ indexRow 29 = 25310998 := by decide +kernel
private theorem row30 : countRow 30 = 155372 ∧ totalRow 30 = 76561072 ∧ indexRow 30 = 25250988 := by decide +kernel
private theorem row31 : countRow 31 = 153940 ∧ totalRow 31 = 75863180 ∧ indexRow 31 = 25187680 := by decide +kernel
private theorem row32 : countRow 32 = 152508 ∧ totalRow 32 = 75165073 ∧ indexRow 32 = 25121078 := by decide +kernel
private theorem row33 : countRow 33 = 151076 ∧ totalRow 33 = 74466753 ∧ indexRow 33 = 25051186 := by decide +kernel
private theorem row34 : countRow 34 = 149644 ∧ totalRow 34 = 73768222 ∧ indexRow 34 = 24978008 := by decide +kernel
private theorem row35 : countRow 35 = 148212 ∧ totalRow 35 = 73069482 ∧ indexRow 35 = 24901548 := by decide +kernel
private theorem row36 : countRow 36 = 146780 ∧ totalRow 36 = 72370535 ∧ indexRow 36 = 24821810 := by decide +kernel
private theorem row37 : countRow 37 = 145348 ∧ totalRow 37 = 71671383 ∧ indexRow 37 = 24738798 := by decide +kernel
private theorem row38 : countRow 38 = 143916 ∧ totalRow 38 = 70972028 ∧ indexRow 38 = 24652516 := by decide +kernel
private theorem row39 : countRow 39 = 142484 ∧ totalRow 39 = 70272472 ∧ indexRow 39 = 24562968 := by decide +kernel
private theorem row40 : countRow 40 = 141052 ∧ totalRow 40 = 69572717 ∧ indexRow 40 = 24470158 := by decide +kernel
private theorem row41 : countRow 41 = 139620 ∧ totalRow 41 = 68872765 ∧ indexRow 41 = 24374090 := by decide +kernel
private theorem row42 : countRow 42 = 138188 ∧ totalRow 42 = 68172618 ∧ indexRow 42 = 24274768 := by decide +kernel
private theorem row43 : countRow 43 = 136756 ∧ totalRow 43 = 67472278 ∧ indexRow 43 = 24172196 := by decide +kernel
private theorem row44 : countRow 44 = 135324 ∧ totalRow 44 = 66771747 ∧ indexRow 44 = 24066378 := by decide +kernel
private theorem row45 : countRow 45 = 133892 ∧ totalRow 45 = 66071027 ∧ indexRow 45 = 23957318 := by decide +kernel
private theorem row46 : countRow 46 = 132460 ∧ totalRow 46 = 65370120 ∧ indexRow 46 = 23845020 := by decide +kernel
private theorem row47 : countRow 47 = 131028 ∧ totalRow 47 = 64669028 ∧ indexRow 47 = 23729488 := by decide +kernel
private theorem row48 : countRow 48 = 129596 ∧ totalRow 48 = 63967753 ∧ indexRow 48 = 23610726 := by decide +kernel
private theorem row49 : countRow 49 = 128164 ∧ totalRow 49 = 63266297 ∧ indexRow 49 = 23488738 := by decide +kernel
private theorem row50 : countRow 50 = 126732 ∧ totalRow 50 = 62564662 ∧ indexRow 50 = 23363528 := by decide +kernel
private theorem row51 : countRow 51 = 125300 ∧ totalRow 51 = 61862850 ∧ indexRow 51 = 23235100 := by decide +kernel
private theorem row52 : countRow 52 = 123868 ∧ totalRow 52 = 61160863 ∧ indexRow 52 = 23103458 := by decide +kernel
private theorem row53 : countRow 53 = 122436 ∧ totalRow 53 = 60458703 ∧ indexRow 53 = 22968606 := by decide +kernel
private theorem row54 : countRow 54 = 121004 ∧ totalRow 54 = 59756372 ∧ indexRow 54 = 22830548 := by decide +kernel
private theorem row55 : countRow 55 = 119572 ∧ totalRow 55 = 59053872 ∧ indexRow 55 = 22689288 := by decide +kernel
private theorem row56 : countRow 56 = 118140 ∧ totalRow 56 = 58351205 ∧ indexRow 56 = 22544830 := by decide +kernel
private theorem row57 : countRow 57 = 116708 ∧ totalRow 57 = 57648373 ∧ indexRow 57 = 22397178 := by decide +kernel
private theorem row58 : countRow 58 = 115276 ∧ totalRow 58 = 56945378 ∧ indexRow 58 = 22246336 := by decide +kernel
private theorem row59 : countRow 59 = 113844 ∧ totalRow 59 = 56242222 ∧ indexRow 59 = 22092308 := by decide +kernel
private theorem row60 : countRow 60 = 112412 ∧ totalRow 60 = 55538907 ∧ indexRow 60 = 21935098 := by decide +kernel
private theorem row61 : countRow 61 = 110980 ∧ totalRow 61 = 54835435 ∧ indexRow 61 = 21774710 := by decide +kernel
private theorem row62 : countRow 62 = 109548 ∧ totalRow 62 = 54131808 ∧ indexRow 62 = 21611148 := by decide +kernel
private theorem row63 : countRow 63 = 108116 ∧ totalRow 63 = 53428028 ∧ indexRow 63 = 21444416 := by decide +kernel
private theorem row64 : countRow 64 = 106684 ∧ totalRow 64 = 52724097 ∧ indexRow 64 = 21274518 := by decide +kernel
private theorem row65 : countRow 65 = 105252 ∧ totalRow 65 = 52020017 ∧ indexRow 65 = 21101458 := by decide +kernel
private theorem row66 : countRow 66 = 103820 ∧ totalRow 66 = 51315790 ∧ indexRow 66 = 20925240 := by decide +kernel
private theorem row67 : countRow 67 = 102388 ∧ totalRow 67 = 50611418 ∧ indexRow 67 = 20745868 := by decide +kernel
private theorem row68 : countRow 68 = 100956 ∧ totalRow 68 = 49906903 ∧ indexRow 68 = 20563346 := by decide +kernel
private theorem row69 : countRow 69 = 99524 ∧ totalRow 69 = 49202247 ∧ indexRow 69 = 20377678 := by decide +kernel
private theorem row70 : countRow 70 = 98092 ∧ totalRow 70 = 48497452 ∧ indexRow 70 = 20188868 := by decide +kernel
private theorem row71 : countRow 71 = 96660 ∧ totalRow 71 = 47792520 ∧ indexRow 71 = 19996920 := by decide +kernel
private theorem row72 : countRow 72 = 95228 ∧ totalRow 72 = 47087453 ∧ indexRow 72 = 19801838 := by decide +kernel
private theorem row73 : countRow 73 = 93796 ∧ totalRow 73 = 46382253 ∧ indexRow 73 = 19603626 := by decide +kernel
private theorem row74 : countRow 74 = 92364 ∧ totalRow 74 = 45676922 ∧ indexRow 74 = 19402288 := by decide +kernel
private theorem row75 : countRow 75 = 90932 ∧ totalRow 75 = 44971462 ∧ indexRow 75 = 19197828 := by decide +kernel
private theorem row76 : countRow 76 = 89500 ∧ totalRow 76 = 44265875 ∧ indexRow 76 = 18990250 := by decide +kernel
private theorem row77 : countRow 77 = 88068 ∧ totalRow 77 = 43560163 ∧ indexRow 77 = 18779558 := by decide +kernel
private theorem row78 : countRow 78 = 86636 ∧ totalRow 78 = 42854328 ∧ indexRow 78 = 18565756 := by decide +kernel
private theorem row79 : countRow 79 = 85204 ∧ totalRow 79 = 42148372 ∧ indexRow 79 = 18348848 := by decide +kernel
private theorem row80 : countRow 80 = 83772 ∧ totalRow 80 = 41442297 ∧ indexRow 80 = 18128838 := by decide +kernel
private theorem row81 : countRow 81 = 82340 ∧ totalRow 81 = 40736105 ∧ indexRow 81 = 17905730 := by decide +kernel
private theorem row82 : countRow 82 = 80908 ∧ totalRow 82 = 40029798 ∧ indexRow 82 = 17679528 := by decide +kernel
private theorem row83 : countRow 83 = 79476 ∧ totalRow 83 = 39323378 ∧ indexRow 83 = 17450236 := by decide +kernel
private theorem row84 : countRow 84 = 78044 ∧ totalRow 84 = 38616847 ∧ indexRow 84 = 17217858 := by decide +kernel
private theorem row85 : countRow 85 = 76612 ∧ totalRow 85 = 37910207 ∧ indexRow 85 = 16982398 := by decide +kernel
private theorem row86 : countRow 86 = 75180 ∧ totalRow 86 = 37203460 ∧ indexRow 86 = 16743860 := by decide +kernel
private theorem row87 : countRow 87 = 73748 ∧ totalRow 87 = 36496608 ∧ indexRow 87 = 16502248 := by decide +kernel
private theorem row88 : countRow 88 = 72316 ∧ totalRow 88 = 35789653 ∧ indexRow 88 = 16257566 := by decide +kernel
private theorem row89 : countRow 89 = 70884 ∧ totalRow 89 = 35082597 ∧ indexRow 89 = 16009818 := by decide +kernel
private theorem row90 : countRow 90 = 69452 ∧ totalRow 90 = 34375442 ∧ indexRow 90 = 15759008 := by decide +kernel
private theorem row91 : countRow 91 = 68020 ∧ totalRow 91 = 33668190 ∧ indexRow 91 = 15505140 := by decide +kernel
private theorem row92 : countRow 92 = 66588 ∧ totalRow 92 = 32960843 ∧ indexRow 92 = 15248218 := by decide +kernel
private theorem row93 : countRow 93 = 65156 ∧ totalRow 93 = 32253403 ∧ indexRow 93 = 14988246 := by decide +kernel
private theorem row94 : countRow 94 = 63724 ∧ totalRow 94 = 31545872 ∧ indexRow 94 = 14725228 := by decide +kernel
private theorem row95 : countRow 95 = 62292 ∧ totalRow 95 = 30838252 ∧ indexRow 95 = 14459168 := by decide +kernel
private theorem row96 : countRow 96 = 60860 ∧ totalRow 96 = 30130545 ∧ indexRow 96 = 14190070 := by decide +kernel
private theorem row97 : countRow 97 = 59428 ∧ totalRow 97 = 29422753 ∧ indexRow 97 = 13917938 := by decide +kernel
private theorem row98 : countRow 98 = 57996 ∧ totalRow 98 = 28714878 ∧ indexRow 98 = 13642776 := by decide +kernel
private theorem row99 : countRow 99 = 56564 ∧ totalRow 99 = 28006922 ∧ indexRow 99 = 13364588 := by decide +kernel
private theorem row100 : countRow 100 = 55132 ∧ totalRow 100 = 27298887 ∧ indexRow 100 = 13083378 := by decide +kernel
private theorem row101 : countRow 101 = 53700 ∧ totalRow 101 = 26590775 ∧ indexRow 101 = 12799150 := by decide +kernel
private theorem row102 : countRow 102 = 52268 ∧ totalRow 102 = 25882588 ∧ indexRow 102 = 12511908 := by decide +kernel
private theorem row103 : countRow 103 = 50836 ∧ totalRow 103 = 25174328 ∧ indexRow 103 = 12221656 := by decide +kernel
private theorem row104 : countRow 104 = 49404 ∧ totalRow 104 = 24465997 ∧ indexRow 104 = 11928398 := by decide +kernel
private theorem row105 : countRow 105 = 47972 ∧ totalRow 105 = 23757597 ∧ indexRow 105 = 11632138 := by decide +kernel
private theorem row106 : countRow 106 = 46540 ∧ totalRow 106 = 23049130 ∧ indexRow 106 = 11332880 := by decide +kernel
private theorem row107 : countRow 107 = 45108 ∧ totalRow 107 = 22340598 ∧ indexRow 107 = 11030628 := by decide +kernel
private theorem row108 : countRow 108 = 43676 ∧ totalRow 108 = 21632003 ∧ indexRow 108 = 10725386 := by decide +kernel
private theorem row109 : countRow 109 = 42244 ∧ totalRow 109 = 20923347 ∧ indexRow 109 = 10417158 := by decide +kernel
private theorem row110 : countRow 110 = 40812 ∧ totalRow 110 = 20214632 ∧ indexRow 110 = 10105948 := by decide +kernel
private theorem row111 : countRow 111 = 39380 ∧ totalRow 111 = 19505860 ∧ indexRow 111 = 9791760 := by decide +kernel
private theorem row112 : countRow 112 = 37948 ∧ totalRow 112 = 18797033 ∧ indexRow 112 = 9474598 := by decide +kernel
private theorem row113 : countRow 113 = 36516 ∧ totalRow 113 = 18088153 ∧ indexRow 113 = 9154466 := by decide +kernel
private theorem row114 : countRow 114 = 35084 ∧ totalRow 114 = 17379222 ∧ indexRow 114 = 8831368 := by decide +kernel
private theorem row115 : countRow 115 = 33652 ∧ totalRow 115 = 16670242 ∧ indexRow 115 = 8505308 := by decide +kernel
private theorem row116 : countRow 116 = 32220 ∧ totalRow 116 = 15961215 ∧ indexRow 116 = 8176290 := by decide +kernel
private theorem row117 : countRow 117 = 30788 ∧ totalRow 117 = 15252143 ∧ indexRow 117 = 7844318 := by decide +kernel
private theorem row118 : countRow 118 = 29356 ∧ totalRow 118 = 14543028 ∧ indexRow 118 = 7509396 := by decide +kernel
private theorem row119 : countRow 119 = 27924 ∧ totalRow 119 = 13833872 ∧ indexRow 119 = 7171528 := by decide +kernel
private theorem row120 : countRow 120 = 26492 ∧ totalRow 120 = 13124677 ∧ indexRow 120 = 6830718 := by decide +kernel
private theorem row121 : countRow 121 = 25060 ∧ totalRow 121 = 12415445 ∧ indexRow 121 = 6486970 := by decide +kernel
private theorem row122 : countRow 122 = 23628 ∧ totalRow 122 = 11706178 ∧ indexRow 122 = 6140288 := by decide +kernel
private theorem row123 : countRow 123 = 22196 ∧ totalRow 123 = 10996878 ∧ indexRow 123 = 5790676 := by decide +kernel
private theorem row124 : countRow 124 = 20764 ∧ totalRow 124 = 10287547 ∧ indexRow 124 = 5438138 := by decide +kernel
private theorem row125 : countRow 125 = 19332 ∧ totalRow 125 = 9578187 ∧ indexRow 125 = 5082678 := by decide +kernel
private theorem row126 : countRow 126 = 17900 ∧ totalRow 126 = 8868800 ∧ indexRow 126 = 4724300 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 127, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 + f 116 + f 117 + f 118 + f 119 + f 120 + f 121 + f 122 + f 123 + f 124 + f 125 + f 126 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 13730732 ∧ (∑ j ∈ source.E, j.q) = 6772472612 ∧ (∑ j ∈ source.E, j.v) = 2453241728 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1, row116.1, row117.1, row118.1, row119.1, row120.1, row121.1, row122.1, row123.1, row124.1, row125.1, row126.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1, row116.2.1, row117.2.1, row118.2.1, row119.2.1, row120.2.1, row121.2.1, row122.2.1, row123.2.1, row124.2.1, row125.2.1, row126.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2, row116.2.2, row117.2.2, row118.2.2, row119.2.2, row120.2.2, row121.2.2, row122.2.2, row123.2.2, row124.2.2, row125.2.2, row126.2.2]
end Koala7000.ScalarCore
