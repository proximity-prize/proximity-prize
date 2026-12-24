import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.64 bits. The order-two box (752, 1025, 331, 151)
has prefix rank at most 5130103105 and surplus 982255776 for agreement 178818. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨752, 1025, 331, 151, CJ0.fullBox 1025 331 151⟩
def cut (q : ℕ) := 331
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 1083
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 331)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (332 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 152 (min (q - b + 1) ((331 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 331 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 331 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 752 q ((u : ℤ) - 331)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 331)) :
    b < min q 331 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 1025 331 151 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 752 q ((u : ℤ) - 331)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 331)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 752 q ((u : ℤ) - 331))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 331))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 331)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 331) =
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
  have hmem := mem_fullBox (B := 1025) (J := 331) (C := 151) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 1025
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

private def runLength (c b : ℕ) := 1025 - (b + c) + 1
private def bRange (c : ℕ) := range (331 - 2*c + 1)
private theorem explicit_box : source.E = (range 152).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 1025 331 151).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 152, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 152, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 152, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 285686 ∧ totalRow 0 = 168529840 ∧ indexRow 0 = 44231530 := by decide +kernel
private theorem row1 : countRow 1 = 283965 ∧ totalRow 1 = 167532805 ∧ indexRow 1 = 44285450 := by decide +kernel
private theorem row2 : countRow 2 = 282244 ∧ totalRow 2 = 166535440 ∧ indexRow 2 = 44335268 := by decide +kernel
private theorem row3 : countRow 3 = 280523 ∧ totalRow 3 = 165537747 ∧ indexRow 3 = 44380988 := by decide +kernel
private theorem row4 : countRow 4 = 278802 ∧ totalRow 4 = 164539728 ∧ indexRow 4 = 44422614 := by decide +kernel
private theorem row5 : countRow 5 = 277081 ∧ totalRow 5 = 163541385 ∧ indexRow 5 = 44460150 := by decide +kernel
private theorem row6 : countRow 6 = 275360 ∧ totalRow 6 = 162542720 ∧ indexRow 6 = 44493600 := by decide +kernel
private theorem row7 : countRow 7 = 273639 ∧ totalRow 7 = 161543735 ∧ indexRow 7 = 44522968 := by decide +kernel
private theorem row8 : countRow 8 = 271918 ∧ totalRow 8 = 160544432 ∧ indexRow 8 = 44548258 := by decide +kernel
private theorem row9 : countRow 9 = 270197 ∧ totalRow 9 = 159544813 ∧ indexRow 9 = 44569474 := by decide +kernel
private theorem row10 : countRow 10 = 268476 ∧ totalRow 10 = 158544880 ∧ indexRow 10 = 44586620 := by decide +kernel
private theorem row11 : countRow 11 = 266755 ∧ totalRow 11 = 157544635 ∧ indexRow 11 = 44599700 := by decide +kernel
private theorem row12 : countRow 12 = 265034 ∧ totalRow 12 = 156544080 ∧ indexRow 12 = 44608718 := by decide +kernel
private theorem row13 : countRow 13 = 263313 ∧ totalRow 13 = 155543217 ∧ indexRow 13 = 44613678 := by decide +kernel
private theorem row14 : countRow 14 = 261592 ∧ totalRow 14 = 154542048 ∧ indexRow 14 = 44614584 := by decide +kernel
private theorem row15 : countRow 15 = 259871 ∧ totalRow 15 = 153540575 ∧ indexRow 15 = 44611440 := by decide +kernel
private theorem row16 : countRow 16 = 258150 ∧ totalRow 16 = 152538800 ∧ indexRow 16 = 44604250 := by decide +kernel
private theorem row17 : countRow 17 = 256429 ∧ totalRow 17 = 151536725 ∧ indexRow 17 = 44593018 := by decide +kernel
private theorem row18 : countRow 18 = 254708 ∧ totalRow 18 = 150534352 ∧ indexRow 18 = 44577748 := by decide +kernel
private theorem row19 : countRow 19 = 252987 ∧ totalRow 19 = 149531683 ∧ indexRow 19 = 44558444 := by decide +kernel
private theorem row20 : countRow 20 = 251266 ∧ totalRow 20 = 148528720 ∧ indexRow 20 = 44535110 := by decide +kernel
private theorem row21 : countRow 21 = 249545 ∧ totalRow 21 = 147525465 ∧ indexRow 21 = 44507750 := by decide +kernel
private theorem row22 : countRow 22 = 247824 ∧ totalRow 22 = 146521920 ∧ indexRow 22 = 44476368 := by decide +kernel
private theorem row23 : countRow 23 = 246103 ∧ totalRow 23 = 145518087 ∧ indexRow 23 = 44440968 := by decide +kernel
private theorem row24 : countRow 24 = 244382 ∧ totalRow 24 = 144513968 ∧ indexRow 24 = 44401554 := by decide +kernel
private theorem row25 : countRow 25 = 242661 ∧ totalRow 25 = 143509565 ∧ indexRow 25 = 44358130 := by decide +kernel
private theorem row26 : countRow 26 = 240940 ∧ totalRow 26 = 142504880 ∧ indexRow 26 = 44310700 := by decide +kernel
private theorem row27 : countRow 27 = 239219 ∧ totalRow 27 = 141499915 ∧ indexRow 27 = 44259268 := by decide +kernel
private theorem row28 : countRow 28 = 237498 ∧ totalRow 28 = 140494672 ∧ indexRow 28 = 44203838 := by decide +kernel
private theorem row29 : countRow 29 = 235777 ∧ totalRow 29 = 139489153 ∧ indexRow 29 = 44144414 := by decide +kernel
private theorem row30 : countRow 30 = 234056 ∧ totalRow 30 = 138483360 ∧ indexRow 30 = 44081000 := by decide +kernel
private theorem row31 : countRow 31 = 232335 ∧ totalRow 31 = 137477295 ∧ indexRow 31 = 44013600 := by decide +kernel
private theorem row32 : countRow 32 = 230614 ∧ totalRow 32 = 136470960 ∧ indexRow 32 = 43942218 := by decide +kernel
private theorem row33 : countRow 33 = 228893 ∧ totalRow 33 = 135464357 ∧ indexRow 33 = 43866858 := by decide +kernel
private theorem row34 : countRow 34 = 227172 ∧ totalRow 34 = 134457488 ∧ indexRow 34 = 43787524 := by decide +kernel
private theorem row35 : countRow 35 = 225451 ∧ totalRow 35 = 133450355 ∧ indexRow 35 = 43704220 := by decide +kernel
private theorem row36 : countRow 36 = 223730 ∧ totalRow 36 = 132442960 ∧ indexRow 36 = 43616950 := by decide +kernel
private theorem row37 : countRow 37 = 222009 ∧ totalRow 37 = 131435305 ∧ indexRow 37 = 43525718 := by decide +kernel
private theorem row38 : countRow 38 = 220288 ∧ totalRow 38 = 130427392 ∧ indexRow 38 = 43430528 := by decide +kernel
private theorem row39 : countRow 39 = 218567 ∧ totalRow 39 = 129419223 ∧ indexRow 39 = 43331384 := by decide +kernel
private theorem row40 : countRow 40 = 216846 ∧ totalRow 40 = 128410800 ∧ indexRow 40 = 43228290 := by decide +kernel
private theorem row41 : countRow 41 = 215125 ∧ totalRow 41 = 127402125 ∧ indexRow 41 = 43121250 := by decide +kernel
private theorem row42 : countRow 42 = 213404 ∧ totalRow 42 = 126393200 ∧ indexRow 42 = 43010268 := by decide +kernel
private theorem row43 : countRow 43 = 211683 ∧ totalRow 43 = 125384027 ∧ indexRow 43 = 42895348 := by decide +kernel
private theorem row44 : countRow 44 = 209962 ∧ totalRow 44 = 124374608 ∧ indexRow 44 = 42776494 := by decide +kernel
private theorem row45 : countRow 45 = 208241 ∧ totalRow 45 = 123364945 ∧ indexRow 45 = 42653710 := by decide +kernel
private theorem row46 : countRow 46 = 206520 ∧ totalRow 46 = 122355040 ∧ indexRow 46 = 42527000 := by decide +kernel
private theorem row47 : countRow 47 = 204799 ∧ totalRow 47 = 121344895 ∧ indexRow 47 = 42396368 := by decide +kernel
private theorem row48 : countRow 48 = 203078 ∧ totalRow 48 = 120334512 ∧ indexRow 48 = 42261818 := by decide +kernel
private theorem row49 : countRow 49 = 201357 ∧ totalRow 49 = 119323893 ∧ indexRow 49 = 42123354 := by decide +kernel
private theorem row50 : countRow 50 = 199636 ∧ totalRow 50 = 118313040 ∧ indexRow 50 = 41980980 := by decide +kernel
private theorem row51 : countRow 51 = 197915 ∧ totalRow 51 = 117301955 ∧ indexRow 51 = 41834700 := by decide +kernel
private theorem row52 : countRow 52 = 196194 ∧ totalRow 52 = 116290640 ∧ indexRow 52 = 41684518 := by decide +kernel
private theorem row53 : countRow 53 = 194473 ∧ totalRow 53 = 115279097 ∧ indexRow 53 = 41530438 := by decide +kernel
private theorem row54 : countRow 54 = 192752 ∧ totalRow 54 = 114267328 ∧ indexRow 54 = 41372464 := by decide +kernel
private theorem row55 : countRow 55 = 191031 ∧ totalRow 55 = 113255335 ∧ indexRow 55 = 41210600 := by decide +kernel
private theorem row56 : countRow 56 = 189310 ∧ totalRow 56 = 112243120 ∧ indexRow 56 = 41044850 := by decide +kernel
private theorem row57 : countRow 57 = 187589 ∧ totalRow 57 = 111230685 ∧ indexRow 57 = 40875218 := by decide +kernel
private theorem row58 : countRow 58 = 185868 ∧ totalRow 58 = 110218032 ∧ indexRow 58 = 40701708 := by decide +kernel
private theorem row59 : countRow 59 = 184147 ∧ totalRow 59 = 109205163 ∧ indexRow 59 = 40524324 := by decide +kernel
private theorem row60 : countRow 60 = 182426 ∧ totalRow 60 = 108192080 ∧ indexRow 60 = 40343070 := by decide +kernel
private theorem row61 : countRow 61 = 180705 ∧ totalRow 61 = 107178785 ∧ indexRow 61 = 40157950 := by decide +kernel
private theorem row62 : countRow 62 = 178984 ∧ totalRow 62 = 106165280 ∧ indexRow 62 = 39968968 := by decide +kernel
private theorem row63 : countRow 63 = 177263 ∧ totalRow 63 = 105151567 ∧ indexRow 63 = 39776128 := by decide +kernel
private theorem row64 : countRow 64 = 175542 ∧ totalRow 64 = 104137648 ∧ indexRow 64 = 39579434 := by decide +kernel
private theorem row65 : countRow 65 = 173821 ∧ totalRow 65 = 103123525 ∧ indexRow 65 = 39378890 := by decide +kernel
private theorem row66 : countRow 66 = 172100 ∧ totalRow 66 = 102109200 ∧ indexRow 66 = 39174500 := by decide +kernel
private theorem row67 : countRow 67 = 170379 ∧ totalRow 67 = 101094675 ∧ indexRow 67 = 38966268 := by decide +kernel
private theorem row68 : countRow 68 = 168658 ∧ totalRow 68 = 100079952 ∧ indexRow 68 = 38754198 := by decide +kernel
private theorem row69 : countRow 69 = 166937 ∧ totalRow 69 = 99065033 ∧ indexRow 69 = 38538294 := by decide +kernel
private theorem row70 : countRow 70 = 165216 ∧ totalRow 70 = 98049920 ∧ indexRow 70 = 38318560 := by decide +kernel
private theorem row71 : countRow 71 = 163495 ∧ totalRow 71 = 97034615 ∧ indexRow 71 = 38095000 := by decide +kernel
private theorem row72 : countRow 72 = 161774 ∧ totalRow 72 = 96019120 ∧ indexRow 72 = 37867618 := by decide +kernel
private theorem row73 : countRow 73 = 160053 ∧ totalRow 73 = 95003437 ∧ indexRow 73 = 37636418 := by decide +kernel
private theorem row74 : countRow 74 = 158332 ∧ totalRow 74 = 93987568 ∧ indexRow 74 = 37401404 := by decide +kernel
private theorem row75 : countRow 75 = 156611 ∧ totalRow 75 = 92971515 ∧ indexRow 75 = 37162580 := by decide +kernel
private theorem row76 : countRow 76 = 154890 ∧ totalRow 76 = 91955280 ∧ indexRow 76 = 36919950 := by decide +kernel
private theorem row77 : countRow 77 = 153169 ∧ totalRow 77 = 90938865 ∧ indexRow 77 = 36673518 := by decide +kernel
private theorem row78 : countRow 78 = 151448 ∧ totalRow 78 = 89922272 ∧ indexRow 78 = 36423288 := by decide +kernel
private theorem row79 : countRow 79 = 149727 ∧ totalRow 79 = 88905503 ∧ indexRow 79 = 36169264 := by decide +kernel
private theorem row80 : countRow 80 = 148006 ∧ totalRow 80 = 87888560 ∧ indexRow 80 = 35911450 := by decide +kernel
private theorem row81 : countRow 81 = 146285 ∧ totalRow 81 = 86871445 ∧ indexRow 81 = 35649850 := by decide +kernel
private theorem row82 : countRow 82 = 144564 ∧ totalRow 82 = 85854160 ∧ indexRow 82 = 35384468 := by decide +kernel
private theorem row83 : countRow 83 = 142843 ∧ totalRow 83 = 84836707 ∧ indexRow 83 = 35115308 := by decide +kernel
private theorem row84 : countRow 84 = 141122 ∧ totalRow 84 = 83819088 ∧ indexRow 84 = 34842374 := by decide +kernel
private theorem row85 : countRow 85 = 139401 ∧ totalRow 85 = 82801305 ∧ indexRow 85 = 34565670 := by decide +kernel
private theorem row86 : countRow 86 = 137680 ∧ totalRow 86 = 81783360 ∧ indexRow 86 = 34285200 := by decide +kernel
private theorem row87 : countRow 87 = 135959 ∧ totalRow 87 = 80765255 ∧ indexRow 87 = 34000968 := by decide +kernel
private theorem row88 : countRow 88 = 134238 ∧ totalRow 88 = 79746992 ∧ indexRow 88 = 33712978 := by decide +kernel
private theorem row89 : countRow 89 = 132517 ∧ totalRow 89 = 78728573 ∧ indexRow 89 = 33421234 := by decide +kernel
private theorem row90 : countRow 90 = 130796 ∧ totalRow 90 = 77710000 ∧ indexRow 90 = 33125740 := by decide +kernel
private theorem row91 : countRow 91 = 129075 ∧ totalRow 91 = 76691275 ∧ indexRow 91 = 32826500 := by decide +kernel
private theorem row92 : countRow 92 = 127354 ∧ totalRow 92 = 75672400 ∧ indexRow 92 = 32523518 := by decide +kernel
private theorem row93 : countRow 93 = 125633 ∧ totalRow 93 = 74653377 ∧ indexRow 93 = 32216798 := by decide +kernel
private theorem row94 : countRow 94 = 123912 ∧ totalRow 94 = 73634208 ∧ indexRow 94 = 31906344 := by decide +kernel
private theorem row95 : countRow 95 = 122191 ∧ totalRow 95 = 72614895 ∧ indexRow 95 = 31592160 := by decide +kernel
private theorem row96 : countRow 96 = 120470 ∧ totalRow 96 = 71595440 ∧ indexRow 96 = 31274250 := by decide +kernel
private theorem row97 : countRow 97 = 118749 ∧ totalRow 97 = 70575845 ∧ indexRow 97 = 30952618 := by decide +kernel
private theorem row98 : countRow 98 = 117028 ∧ totalRow 98 = 69556112 ∧ indexRow 98 = 30627268 := by decide +kernel
private theorem row99 : countRow 99 = 115307 ∧ totalRow 99 = 68536243 ∧ indexRow 99 = 30298204 := by decide +kernel
private theorem row100 : countRow 100 = 113586 ∧ totalRow 100 = 67516240 ∧ indexRow 100 = 29965430 := by decide +kernel
private theorem row101 : countRow 101 = 111865 ∧ totalRow 101 = 66496105 ∧ indexRow 101 = 29628950 := by decide +kernel
private theorem row102 : countRow 102 = 110144 ∧ totalRow 102 = 65475840 ∧ indexRow 102 = 29288768 := by decide +kernel
private theorem row103 : countRow 103 = 108423 ∧ totalRow 103 = 64455447 ∧ indexRow 103 = 28944888 := by decide +kernel
private theorem row104 : countRow 104 = 106702 ∧ totalRow 104 = 63434928 ∧ indexRow 104 = 28597314 := by decide +kernel
private theorem row105 : countRow 105 = 104981 ∧ totalRow 105 = 62414285 ∧ indexRow 105 = 28246050 := by decide +kernel
private theorem row106 : countRow 106 = 103260 ∧ totalRow 106 = 61393520 ∧ indexRow 106 = 27891100 := by decide +kernel
private theorem row107 : countRow 107 = 101539 ∧ totalRow 107 = 60372635 ∧ indexRow 107 = 27532468 := by decide +kernel
private theorem row108 : countRow 108 = 99818 ∧ totalRow 108 = 59351632 ∧ indexRow 108 = 27170158 := by decide +kernel
private theorem row109 : countRow 109 = 98097 ∧ totalRow 109 = 58330513 ∧ indexRow 109 = 26804174 := by decide +kernel
private theorem row110 : countRow 110 = 96376 ∧ totalRow 110 = 57309280 ∧ indexRow 110 = 26434520 := by decide +kernel
private theorem row111 : countRow 111 = 94655 ∧ totalRow 111 = 56287935 ∧ indexRow 111 = 26061200 := by decide +kernel
private theorem row112 : countRow 112 = 92934 ∧ totalRow 112 = 55266480 ∧ indexRow 112 = 25684218 := by decide +kernel
private theorem row113 : countRow 113 = 91213 ∧ totalRow 113 = 54244917 ∧ indexRow 113 = 25303578 := by decide +kernel
private theorem row114 : countRow 114 = 89492 ∧ totalRow 114 = 53223248 ∧ indexRow 114 = 24919284 := by decide +kernel
private theorem row115 : countRow 115 = 87771 ∧ totalRow 115 = 52201475 ∧ indexRow 115 = 24531340 := by decide +kernel
private theorem row116 : countRow 116 = 86050 ∧ totalRow 116 = 51179600 ∧ indexRow 116 = 24139750 := by decide +kernel
private theorem row117 : countRow 117 = 84329 ∧ totalRow 117 = 50157625 ∧ indexRow 117 = 23744518 := by decide +kernel
private theorem row118 : countRow 118 = 82608 ∧ totalRow 118 = 49135552 ∧ indexRow 118 = 23345648 := by decide +kernel
private theorem row119 : countRow 119 = 80887 ∧ totalRow 119 = 48113383 ∧ indexRow 119 = 22943144 := by decide +kernel
private theorem row120 : countRow 120 = 79166 ∧ totalRow 120 = 47091120 ∧ indexRow 120 = 22537010 := by decide +kernel
private theorem row121 : countRow 121 = 77445 ∧ totalRow 121 = 46068765 ∧ indexRow 121 = 22127250 := by decide +kernel
private theorem row122 : countRow 122 = 75724 ∧ totalRow 122 = 45046320 ∧ indexRow 122 = 21713868 := by decide +kernel
private theorem row123 : countRow 123 = 74003 ∧ totalRow 123 = 44023787 ∧ indexRow 123 = 21296868 := by decide +kernel
private theorem row124 : countRow 124 = 72282 ∧ totalRow 124 = 43001168 ∧ indexRow 124 = 20876254 := by decide +kernel
private theorem row125 : countRow 125 = 70561 ∧ totalRow 125 = 41978465 ∧ indexRow 125 = 20452030 := by decide +kernel
private theorem row126 : countRow 126 = 68840 ∧ totalRow 126 = 40955680 ∧ indexRow 126 = 20024200 := by decide +kernel
private theorem row127 : countRow 127 = 67119 ∧ totalRow 127 = 39932815 ∧ indexRow 127 = 19592768 := by decide +kernel
private theorem row128 : countRow 128 = 65398 ∧ totalRow 128 = 38909872 ∧ indexRow 128 = 19157738 := by decide +kernel
private theorem row129 : countRow 129 = 63677 ∧ totalRow 129 = 37886853 ∧ indexRow 129 = 18719114 := by decide +kernel
private theorem row130 : countRow 130 = 61956 ∧ totalRow 130 = 36863760 ∧ indexRow 130 = 18276900 := by decide +kernel
private theorem row131 : countRow 131 = 60235 ∧ totalRow 131 = 35840595 ∧ indexRow 131 = 17831100 := by decide +kernel
private theorem row132 : countRow 132 = 58514 ∧ totalRow 132 = 34817360 ∧ indexRow 132 = 17381718 := by decide +kernel
private theorem row133 : countRow 133 = 56793 ∧ totalRow 133 = 33794057 ∧ indexRow 133 = 16928758 := by decide +kernel
private theorem row134 : countRow 134 = 55072 ∧ totalRow 134 = 32770688 ∧ indexRow 134 = 16472224 := by decide +kernel
private theorem row135 : countRow 135 = 53351 ∧ totalRow 135 = 31747255 ∧ indexRow 135 = 16012120 := by decide +kernel
private theorem row136 : countRow 136 = 51630 ∧ totalRow 136 = 30723760 ∧ indexRow 136 = 15548450 := by decide +kernel
private theorem row137 : countRow 137 = 49909 ∧ totalRow 137 = 29700205 ∧ indexRow 137 = 15081218 := by decide +kernel
private theorem row138 : countRow 138 = 48188 ∧ totalRow 138 = 28676592 ∧ indexRow 138 = 14610428 := by decide +kernel
private theorem row139 : countRow 139 = 46467 ∧ totalRow 139 = 27652923 ∧ indexRow 139 = 14136084 := by decide +kernel
private theorem row140 : countRow 140 = 44746 ∧ totalRow 140 = 26629200 ∧ indexRow 140 = 13658190 := by decide +kernel
private theorem row141 : countRow 141 = 43025 ∧ totalRow 141 = 25605425 ∧ indexRow 141 = 13176750 := by decide +kernel
private theorem row142 : countRow 142 = 41304 ∧ totalRow 142 = 24581600 ∧ indexRow 142 = 12691768 := by decide +kernel
private theorem row143 : countRow 143 = 39583 ∧ totalRow 143 = 23557727 ∧ indexRow 143 = 12203248 := by decide +kernel
private theorem row144 : countRow 144 = 37862 ∧ totalRow 144 = 22533808 ∧ indexRow 144 = 11711194 := by decide +kernel
private theorem row145 : countRow 145 = 36141 ∧ totalRow 145 = 21509845 ∧ indexRow 145 = 11215610 := by decide +kernel
private theorem row146 : countRow 146 = 34420 ∧ totalRow 146 = 20485840 ∧ indexRow 146 = 10716500 := by decide +kernel
private theorem row147 : countRow 147 = 32699 ∧ totalRow 147 = 19461795 ∧ indexRow 147 = 10213868 := by decide +kernel
private theorem row148 : countRow 148 = 30978 ∧ totalRow 148 = 18437712 ∧ indexRow 148 = 9707718 := by decide +kernel
private theorem row149 : countRow 149 = 29257 ∧ totalRow 149 = 17413593 ∧ indexRow 149 = 9198054 := by decide +kernel
private theorem row150 : countRow 150 = 27536 ∧ totalRow 150 = 16389440 ∧ indexRow 150 = 8684880 := by decide +kernel
private theorem row151 : countRow 151 = 25815 ∧ totalRow 151 = 15365255 ∧ indexRow 151 = 8168200 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 152, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 + f 116 + f 117 + f 118 + f 119 + f 120 + f 121 + f 122 + f 123 + f 124 + f 125 + f 126 + f 127 + f 128 + f 129 + f 130 + f 131 + f 132 + f 133 + f 134 + f 135 + f 136 + f 137 + f 138 + f 139 + f 140 + f 141 + f 142 + f 143 + f 144 + f 145 + f 146 + f 147 + f 148 + f 149 + f 150 + f 151 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 23674076 ∧ (∑ j ∈ source.E, j.q) = 14027956120 ∧ (∑ j ∈ source.E, j.v) = 5073747080 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1, row116.1, row117.1, row118.1, row119.1, row120.1, row121.1, row122.1, row123.1, row124.1, row125.1, row126.1, row127.1, row128.1, row129.1, row130.1, row131.1, row132.1, row133.1, row134.1, row135.1, row136.1, row137.1, row138.1, row139.1, row140.1, row141.1, row142.1, row143.1, row144.1, row145.1, row146.1, row147.1, row148.1, row149.1, row150.1, row151.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1, row116.2.1, row117.2.1, row118.2.1, row119.2.1, row120.2.1, row121.2.1, row122.2.1, row123.2.1, row124.2.1, row125.2.1, row126.2.1, row127.2.1, row128.2.1, row129.2.1, row130.2.1, row131.2.1, row132.2.1, row133.2.1, row134.2.1, row135.2.1, row136.2.1, row137.2.1, row138.2.1, row139.2.1, row140.2.1, row141.2.1, row142.2.1, row143.2.1, row144.2.1, row145.2.1, row146.2.1, row147.2.1, row148.2.1, row149.2.1, row150.2.1, row151.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2, row116.2.2, row117.2.2, row118.2.2, row119.2.2, row120.2.2, row121.2.2, row122.2.2, row123.2.2, row124.2.2, row125.2.2, row126.2.2, row127.2.2, row128.2.2, row129.2.2, row130.2.2, row131.2.2, row132.2.2, row133.2.2, row134.2.2, row135.2.2, row136.2.2, row137.2.2, row138.2.2, row139.2.2, row140.2.2, row141.2.2, row142.2.2, row143.2.2, row144.2.2, row145.2.2, row146.2.2, row147.2.2, row148.2.2, row149.2.2, row150.2.2, row151.2.2]
end Koala7000.ScalarCore
