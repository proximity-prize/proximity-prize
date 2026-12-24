import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.63 bits. The order-two box (686, 935, 302, 138)
has prefix rank at most 3559516177 and surplus 137236577 for agreement 178827. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨686, 935, 302, 138, CJ0.fullBox 935 302 138⟩
def cut (q : ℕ) := 302
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 988
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 302)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (303 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 139 (min (q - b + 1) ((302 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 302 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 302 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 686 q ((u : ℤ) - 302)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 302)) :
    b < min q 302 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 935 302 138 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 686 q ((u : ℤ) - 302)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 302)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 686 q ((u : ℤ) - 302))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 302))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 302)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 302) =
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
  have hmem := mem_fullBox (B := 935) (J := 302) (C := 138) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 935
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

private def runLength (c b : ℕ) := 935 - (b + c) + 1
private def bRange (c : ℕ) := range (302 - 2*c + 1)
private theorem explicit_box : source.E = (range 139).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 935 302 138).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 139, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 139, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 139, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 237855 ∧ totalRow 0 = 127996189 ∧ indexRow 0 = 33597953 := by decide +kernel
private theorem row1 : countRow 1 = 236285 ∧ totalRow 1 = 127166480 ∧ indexRow 1 = 33642770 := by decide +kernel
private theorem row2 : countRow 2 = 234715 ∧ totalRow 2 = 126336470 ∧ indexRow 2 = 33683845 := by decide +kernel
private theorem row3 : countRow 3 = 233145 ∧ totalRow 3 = 125506161 ∧ indexRow 3 = 33721182 := by decide +kernel
private theorem row4 : countRow 4 = 231575 ∧ totalRow 4 = 124675555 ∧ indexRow 4 = 33754785 := by decide +kernel
private theorem row5 : countRow 5 = 230005 ∧ totalRow 5 = 123844654 ∧ indexRow 5 = 33784658 := by decide +kernel
private theorem row6 : countRow 6 = 228435 ∧ totalRow 6 = 123013460 ∧ indexRow 6 = 33810805 := by decide +kernel
private theorem row7 : countRow 7 = 226865 ∧ totalRow 7 = 122181975 ∧ indexRow 7 = 33833230 := by decide +kernel
private theorem row8 : countRow 8 = 225295 ∧ totalRow 8 = 121350201 ∧ indexRow 8 = 33851937 := by decide +kernel
private theorem row9 : countRow 9 = 223725 ∧ totalRow 9 = 120518140 ∧ indexRow 9 = 33866930 := by decide +kernel
private theorem row10 : countRow 10 = 222155 ∧ totalRow 10 = 119685794 ∧ indexRow 10 = 33878213 := by decide +kernel
private theorem row11 : countRow 11 = 220585 ∧ totalRow 11 = 118853165 ∧ indexRow 11 = 33885790 := by decide +kernel
private theorem row12 : countRow 12 = 219015 ∧ totalRow 12 = 118020255 ∧ indexRow 12 = 33889665 := by decide +kernel
private theorem row13 : countRow 13 = 217445 ∧ totalRow 13 = 117187066 ∧ indexRow 13 = 33889842 := by decide +kernel
private theorem row14 : countRow 14 = 215875 ∧ totalRow 14 = 116353600 ∧ indexRow 14 = 33886325 := by decide +kernel
private theorem row15 : countRow 15 = 214305 ∧ totalRow 15 = 115519859 ∧ indexRow 15 = 33879118 := by decide +kernel
private theorem row16 : countRow 16 = 212735 ∧ totalRow 16 = 114685845 ∧ indexRow 16 = 33868225 := by decide +kernel
private theorem row17 : countRow 17 = 211165 ∧ totalRow 17 = 113851560 ∧ indexRow 17 = 33853650 := by decide +kernel
private theorem row18 : countRow 18 = 209595 ∧ totalRow 18 = 113017006 ∧ indexRow 18 = 33835397 := by decide +kernel
private theorem row19 : countRow 19 = 208025 ∧ totalRow 19 = 112182185 ∧ indexRow 19 = 33813470 := by decide +kernel
private theorem row20 : countRow 20 = 206455 ∧ totalRow 20 = 111347099 ∧ indexRow 20 = 33787873 := by decide +kernel
private theorem row21 : countRow 21 = 204885 ∧ totalRow 21 = 110511750 ∧ indexRow 21 = 33758610 := by decide +kernel
private theorem row22 : countRow 22 = 203315 ∧ totalRow 22 = 109676140 ∧ indexRow 22 = 33725685 := by decide +kernel
private theorem row23 : countRow 23 = 201745 ∧ totalRow 23 = 108840271 ∧ indexRow 23 = 33689102 := by decide +kernel
private theorem row24 : countRow 24 = 200175 ∧ totalRow 24 = 108004145 ∧ indexRow 24 = 33648865 := by decide +kernel
private theorem row25 : countRow 25 = 198605 ∧ totalRow 25 = 107167764 ∧ indexRow 25 = 33604978 := by decide +kernel
private theorem row26 : countRow 26 = 197035 ∧ totalRow 26 = 106331130 ∧ indexRow 26 = 33557445 := by decide +kernel
private theorem row27 : countRow 27 = 195465 ∧ totalRow 27 = 105494245 ∧ indexRow 27 = 33506270 := by decide +kernel
private theorem row28 : countRow 28 = 193895 ∧ totalRow 28 = 104657111 ∧ indexRow 28 = 33451457 := by decide +kernel
private theorem row29 : countRow 29 = 192325 ∧ totalRow 29 = 103819730 ∧ indexRow 29 = 33393010 := by decide +kernel
private theorem row30 : countRow 30 = 190755 ∧ totalRow 30 = 102982104 ∧ indexRow 30 = 33330933 := by decide +kernel
private theorem row31 : countRow 31 = 189185 ∧ totalRow 31 = 102144235 ∧ indexRow 31 = 33265230 := by decide +kernel
private theorem row32 : countRow 32 = 187615 ∧ totalRow 32 = 101306125 ∧ indexRow 32 = 33195905 := by decide +kernel
private theorem row33 : countRow 33 = 186045 ∧ totalRow 33 = 100467776 ∧ indexRow 33 = 33122962 := by decide +kernel
private theorem row34 : countRow 34 = 184475 ∧ totalRow 34 = 99629190 ∧ indexRow 34 = 33046405 := by decide +kernel
private theorem row35 : countRow 35 = 182905 ∧ totalRow 35 = 98790369 ∧ indexRow 35 = 32966238 := by decide +kernel
private theorem row36 : countRow 36 = 181335 ∧ totalRow 36 = 97951315 ∧ indexRow 36 = 32882465 := by decide +kernel
private theorem row37 : countRow 37 = 179765 ∧ totalRow 37 = 97112030 ∧ indexRow 37 = 32795090 := by decide +kernel
private theorem row38 : countRow 38 = 178195 ∧ totalRow 38 = 96272516 ∧ indexRow 38 = 32704117 := by decide +kernel
private theorem row39 : countRow 39 = 176625 ∧ totalRow 39 = 95432775 ∧ indexRow 39 = 32609550 := by decide +kernel
private theorem row40 : countRow 40 = 175055 ∧ totalRow 40 = 94592809 ∧ indexRow 40 = 32511393 := by decide +kernel
private theorem row41 : countRow 41 = 173485 ∧ totalRow 41 = 93752620 ∧ indexRow 41 = 32409650 := by decide +kernel
private theorem row42 : countRow 42 = 171915 ∧ totalRow 42 = 92912210 ∧ indexRow 42 = 32304325 := by decide +kernel
private theorem row43 : countRow 43 = 170345 ∧ totalRow 43 = 92071581 ∧ indexRow 43 = 32195422 := by decide +kernel
private theorem row44 : countRow 44 = 168775 ∧ totalRow 44 = 91230735 ∧ indexRow 44 = 32082945 := by decide +kernel
private theorem row45 : countRow 45 = 167205 ∧ totalRow 45 = 90389674 ∧ indexRow 45 = 31966898 := by decide +kernel
private theorem row46 : countRow 46 = 165635 ∧ totalRow 46 = 89548400 ∧ indexRow 46 = 31847285 := by decide +kernel
private theorem row47 : countRow 47 = 164065 ∧ totalRow 47 = 88706915 ∧ indexRow 47 = 31724110 := by decide +kernel
private theorem row48 : countRow 48 = 162495 ∧ totalRow 48 = 87865221 ∧ indexRow 48 = 31597377 := by decide +kernel
private theorem row49 : countRow 49 = 160925 ∧ totalRow 49 = 87023320 ∧ indexRow 49 = 31467090 := by decide +kernel
private theorem row50 : countRow 50 = 159355 ∧ totalRow 50 = 86181214 ∧ indexRow 50 = 31333253 := by decide +kernel
private theorem row51 : countRow 51 = 157785 ∧ totalRow 51 = 85338905 ∧ indexRow 51 = 31195870 := by decide +kernel
private theorem row52 : countRow 52 = 156215 ∧ totalRow 52 = 84496395 ∧ indexRow 52 = 31054945 := by decide +kernel
private theorem row53 : countRow 53 = 154645 ∧ totalRow 53 = 83653686 ∧ indexRow 53 = 30910482 := by decide +kernel
private theorem row54 : countRow 54 = 153075 ∧ totalRow 54 = 82810780 ∧ indexRow 54 = 30762485 := by decide +kernel
private theorem row55 : countRow 55 = 151505 ∧ totalRow 55 = 81967679 ∧ indexRow 55 = 30610958 := by decide +kernel
private theorem row56 : countRow 56 = 149935 ∧ totalRow 56 = 81124385 ∧ indexRow 56 = 30455905 := by decide +kernel
private theorem row57 : countRow 57 = 148365 ∧ totalRow 57 = 80280900 ∧ indexRow 57 = 30297330 := by decide +kernel
private theorem row58 : countRow 58 = 146795 ∧ totalRow 58 = 79437226 ∧ indexRow 58 = 30135237 := by decide +kernel
private theorem row59 : countRow 59 = 145225 ∧ totalRow 59 = 78593365 ∧ indexRow 59 = 29969630 := by decide +kernel
private theorem row60 : countRow 60 = 143655 ∧ totalRow 60 = 77749319 ∧ indexRow 60 = 29800513 := by decide +kernel
private theorem row61 : countRow 61 = 142085 ∧ totalRow 61 = 76905090 ∧ indexRow 61 = 29627890 := by decide +kernel
private theorem row62 : countRow 62 = 140515 ∧ totalRow 62 = 76060680 ∧ indexRow 62 = 29451765 := by decide +kernel
private theorem row63 : countRow 63 = 138945 ∧ totalRow 63 = 75216091 ∧ indexRow 63 = 29272142 := by decide +kernel
private theorem row64 : countRow 64 = 137375 ∧ totalRow 64 = 74371325 ∧ indexRow 64 = 29089025 := by decide +kernel
private theorem row65 : countRow 65 = 135805 ∧ totalRow 65 = 73526384 ∧ indexRow 65 = 28902418 := by decide +kernel
private theorem row66 : countRow 66 = 134235 ∧ totalRow 66 = 72681270 ∧ indexRow 66 = 28712325 := by decide +kernel
private theorem row67 : countRow 67 = 132665 ∧ totalRow 67 = 71835985 ∧ indexRow 67 = 28518750 := by decide +kernel
private theorem row68 : countRow 68 = 131095 ∧ totalRow 68 = 70990531 ∧ indexRow 68 = 28321697 := by decide +kernel
private theorem row69 : countRow 69 = 129525 ∧ totalRow 69 = 70144910 ∧ indexRow 69 = 28121170 := by decide +kernel
private theorem row70 : countRow 70 = 127955 ∧ totalRow 70 = 69299124 ∧ indexRow 70 = 27917173 := by decide +kernel
private theorem row71 : countRow 71 = 126385 ∧ totalRow 71 = 68453175 ∧ indexRow 71 = 27709710 := by decide +kernel
private theorem row72 : countRow 72 = 124815 ∧ totalRow 72 = 67607065 ∧ indexRow 72 = 27498785 := by decide +kernel
private theorem row73 : countRow 73 = 123245 ∧ totalRow 73 = 66760796 ∧ indexRow 73 = 27284402 := by decide +kernel
private theorem row74 : countRow 74 = 121675 ∧ totalRow 74 = 65914370 ∧ indexRow 74 = 27066565 := by decide +kernel
private theorem row75 : countRow 75 = 120105 ∧ totalRow 75 = 65067789 ∧ indexRow 75 = 26845278 := by decide +kernel
private theorem row76 : countRow 76 = 118535 ∧ totalRow 76 = 64221055 ∧ indexRow 76 = 26620545 := by decide +kernel
private theorem row77 : countRow 77 = 116965 ∧ totalRow 77 = 63374170 ∧ indexRow 77 = 26392370 := by decide +kernel
private theorem row78 : countRow 78 = 115395 ∧ totalRow 78 = 62527136 ∧ indexRow 78 = 26160757 := by decide +kernel
private theorem row79 : countRow 79 = 113825 ∧ totalRow 79 = 61679955 ∧ indexRow 79 = 25925710 := by decide +kernel
private theorem row80 : countRow 80 = 112255 ∧ totalRow 80 = 60832629 ∧ indexRow 80 = 25687233 := by decide +kernel
private theorem row81 : countRow 81 = 110685 ∧ totalRow 81 = 59985160 ∧ indexRow 81 = 25445330 := by decide +kernel
private theorem row82 : countRow 82 = 109115 ∧ totalRow 82 = 59137550 ∧ indexRow 82 = 25200005 := by decide +kernel
private theorem row83 : countRow 83 = 107545 ∧ totalRow 83 = 58289801 ∧ indexRow 83 = 24951262 := by decide +kernel
private theorem row84 : countRow 84 = 105975 ∧ totalRow 84 = 57441915 ∧ indexRow 84 = 24699105 := by decide +kernel
private theorem row85 : countRow 85 = 104405 ∧ totalRow 85 = 56593894 ∧ indexRow 85 = 24443538 := by decide +kernel
private theorem row86 : countRow 86 = 102835 ∧ totalRow 86 = 55745740 ∧ indexRow 86 = 24184565 := by decide +kernel
private theorem row87 : countRow 87 = 101265 ∧ totalRow 87 = 54897455 ∧ indexRow 87 = 23922190 := by decide +kernel
private theorem row88 : countRow 88 = 99695 ∧ totalRow 88 = 54049041 ∧ indexRow 88 = 23656417 := by decide +kernel
private theorem row89 : countRow 89 = 98125 ∧ totalRow 89 = 53200500 ∧ indexRow 89 = 23387250 := by decide +kernel
private theorem row90 : countRow 90 = 96555 ∧ totalRow 90 = 52351834 ∧ indexRow 90 = 23114693 := by decide +kernel
private theorem row91 : countRow 91 = 94985 ∧ totalRow 91 = 51503045 ∧ indexRow 91 = 22838750 := by decide +kernel
private theorem row92 : countRow 92 = 93415 ∧ totalRow 92 = 50654135 ∧ indexRow 92 = 22559425 := by decide +kernel
private theorem row93 : countRow 93 = 91845 ∧ totalRow 93 = 49805106 ∧ indexRow 93 = 22276722 := by decide +kernel
private theorem row94 : countRow 94 = 90275 ∧ totalRow 94 = 48955960 ∧ indexRow 94 = 21990645 := by decide +kernel
private theorem row95 : countRow 95 = 88705 ∧ totalRow 95 = 48106699 ∧ indexRow 95 = 21701198 := by decide +kernel
private theorem row96 : countRow 96 = 87135 ∧ totalRow 96 = 47257325 ∧ indexRow 96 = 21408385 := by decide +kernel
private theorem row97 : countRow 97 = 85565 ∧ totalRow 97 = 46407840 ∧ indexRow 97 = 21112210 := by decide +kernel
private theorem row98 : countRow 98 = 83995 ∧ totalRow 98 = 45558246 ∧ indexRow 98 = 20812677 := by decide +kernel
private theorem row99 : countRow 99 = 82425 ∧ totalRow 99 = 44708545 ∧ indexRow 99 = 20509790 := by decide +kernel
private theorem row100 : countRow 100 = 80855 ∧ totalRow 100 = 43858739 ∧ indexRow 100 = 20203553 := by decide +kernel
private theorem row101 : countRow 101 = 79285 ∧ totalRow 101 = 43008830 ∧ indexRow 101 = 19893970 := by decide +kernel
private theorem row102 : countRow 102 = 77715 ∧ totalRow 102 = 42158820 ∧ indexRow 102 = 19581045 := by decide +kernel
private theorem row103 : countRow 103 = 76145 ∧ totalRow 103 = 41308711 ∧ indexRow 103 = 19264782 := by decide +kernel
private theorem row104 : countRow 104 = 74575 ∧ totalRow 104 = 40458505 ∧ indexRow 104 = 18945185 := by decide +kernel
private theorem row105 : countRow 105 = 73005 ∧ totalRow 105 = 39608204 ∧ indexRow 105 = 18622258 := by decide +kernel
private theorem row106 : countRow 106 = 71435 ∧ totalRow 106 = 38757810 ∧ indexRow 106 = 18296005 := by decide +kernel
private theorem row107 : countRow 107 = 69865 ∧ totalRow 107 = 37907325 ∧ indexRow 107 = 17966430 := by decide +kernel
private theorem row108 : countRow 108 = 68295 ∧ totalRow 108 = 37056751 ∧ indexRow 108 = 17633537 := by decide +kernel
private theorem row109 : countRow 109 = 66725 ∧ totalRow 109 = 36206090 ∧ indexRow 109 = 17297330 := by decide +kernel
private theorem row110 : countRow 110 = 65155 ∧ totalRow 110 = 35355344 ∧ indexRow 110 = 16957813 := by decide +kernel
private theorem row111 : countRow 111 = 63585 ∧ totalRow 111 = 34504515 ∧ indexRow 111 = 16614990 := by decide +kernel
private theorem row112 : countRow 112 = 62015 ∧ totalRow 112 = 33653605 ∧ indexRow 112 = 16268865 := by decide +kernel
private theorem row113 : countRow 113 = 60445 ∧ totalRow 113 = 32802616 ∧ indexRow 113 = 15919442 := by decide +kernel
private theorem row114 : countRow 114 = 58875 ∧ totalRow 114 = 31951550 ∧ indexRow 114 = 15566725 := by decide +kernel
private theorem row115 : countRow 115 = 57305 ∧ totalRow 115 = 31100409 ∧ indexRow 115 = 15210718 := by decide +kernel
private theorem row116 : countRow 116 = 55735 ∧ totalRow 116 = 30249195 ∧ indexRow 116 = 14851425 := by decide +kernel
private theorem row117 : countRow 117 = 54165 ∧ totalRow 117 = 29397910 ∧ indexRow 117 = 14488850 := by decide +kernel
private theorem row118 : countRow 118 = 52595 ∧ totalRow 118 = 28546556 ∧ indexRow 118 = 14122997 := by decide +kernel
private theorem row119 : countRow 119 = 51025 ∧ totalRow 119 = 27695135 ∧ indexRow 119 = 13753870 := by decide +kernel
private theorem row120 : countRow 120 = 49455 ∧ totalRow 120 = 26843649 ∧ indexRow 120 = 13381473 := by decide +kernel
private theorem row121 : countRow 121 = 47885 ∧ totalRow 121 = 25992100 ∧ indexRow 121 = 13005810 := by decide +kernel
private theorem row122 : countRow 122 = 46315 ∧ totalRow 122 = 25140490 ∧ indexRow 122 = 12626885 := by decide +kernel
private theorem row123 : countRow 123 = 44745 ∧ totalRow 123 = 24288821 ∧ indexRow 123 = 12244702 := by decide +kernel
private theorem row124 : countRow 124 = 43175 ∧ totalRow 124 = 23437095 ∧ indexRow 124 = 11859265 := by decide +kernel
private theorem row125 : countRow 125 = 41605 ∧ totalRow 125 = 22585314 ∧ indexRow 125 = 11470578 := by decide +kernel
private theorem row126 : countRow 126 = 40035 ∧ totalRow 126 = 21733480 ∧ indexRow 126 = 11078645 := by decide +kernel
private theorem row127 : countRow 127 = 38465 ∧ totalRow 127 = 20881595 ∧ indexRow 127 = 10683470 := by decide +kernel
private theorem row128 : countRow 128 = 36895 ∧ totalRow 128 = 20029661 ∧ indexRow 128 = 10285057 := by decide +kernel
private theorem row129 : countRow 129 = 35325 ∧ totalRow 129 = 19177680 ∧ indexRow 129 = 9883410 := by decide +kernel
private theorem row130 : countRow 130 = 33755 ∧ totalRow 130 = 18325654 ∧ indexRow 130 = 9478533 := by decide +kernel
private theorem row131 : countRow 131 = 32185 ∧ totalRow 131 = 17473585 ∧ indexRow 131 = 9070430 := by decide +kernel
private theorem row132 : countRow 132 = 30615 ∧ totalRow 132 = 16621475 ∧ indexRow 132 = 8659105 := by decide +kernel
private theorem row133 : countRow 133 = 29045 ∧ totalRow 133 = 15769326 ∧ indexRow 133 = 8244562 := by decide +kernel
private theorem row134 : countRow 134 = 27475 ∧ totalRow 134 = 14917140 ∧ indexRow 134 = 7826805 := by decide +kernel
private theorem row135 : countRow 135 = 25905 ∧ totalRow 135 = 14064919 ∧ indexRow 135 = 7405838 := by decide +kernel
private theorem row136 : countRow 136 = 24335 ∧ totalRow 136 = 13212665 ∧ indexRow 136 = 6981665 := by decide +kernel
private theorem row137 : countRow 137 = 22765 ∧ totalRow 137 = 12360380 ∧ indexRow 137 = 6554290 := by decide +kernel
private theorem row138 : countRow 138 = 21195 ∧ totalRow 138 = 11508066 ∧ indexRow 138 = 6123717 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 139, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 + f 116 + f 117 + f 118 + f 119 + f 120 + f 121 + f 122 + f 123 + f 124 + f 125 + f 126 + f 127 + f 128 + f 129 + f 130 + f 131 + f 132 + f 133 + f 134 + f 135 + f 136 + f 137 + f 138 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 18003975 ∧ (∑ j ∈ source.E, j.q) = 9731679815 ∧ (∑ j ∈ source.E, j.v) = 3520566980 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1, row116.1, row117.1, row118.1, row119.1, row120.1, row121.1, row122.1, row123.1, row124.1, row125.1, row126.1, row127.1, row128.1, row129.1, row130.1, row131.1, row132.1, row133.1, row134.1, row135.1, row136.1, row137.1, row138.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1, row116.2.1, row117.2.1, row118.2.1, row119.2.1, row120.2.1, row121.2.1, row122.2.1, row123.2.1, row124.2.1, row125.2.1, row126.2.1, row127.2.1, row128.2.1, row129.2.1, row130.2.1, row131.2.1, row132.2.1, row133.2.1, row134.2.1, row135.2.1, row136.2.1, row137.2.1, row138.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2, row116.2.2, row117.2.2, row118.2.2, row119.2.2, row120.2.2, row121.2.2, row122.2.2, row123.2.2, row124.2.2, row125.2.2, row126.2.2, row127.2.2, row128.2.2, row129.2.2, row130.2.2, row131.2.2, row132.2.2, row133.2.2, row134.2.2, row135.2.2, row136.2.2, row137.2.2, row138.2.2]
end Koala7000.ScalarCore
