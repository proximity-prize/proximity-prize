import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.66 bits. The order-two box (950, 1294, 420, 192)
has prefix rank at most 13124133266 and surplus 827856927 for agreement 178798. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨950, 1294, 420, 192, CJ0.fullBox 1294 420 192⟩
def cut (q : ℕ) := 420
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 1370
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 420)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (421 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 193 (min (q - b + 1) ((420 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 420 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 420 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 950 q ((u : ℤ) - 420)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 420)) :
    b < min q 420 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 1294 420 192 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 950 q ((u : ℤ) - 420)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 420)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 950 q ((u : ℤ) - 420))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 420))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 420)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 420) =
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
  have hmem := mem_fullBox (B := 1294) (J := 420) (C := 192) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 1294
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

private def runLength (c b : ℕ) := 1294 - (b + c) + 1
private def bRange (c : ℕ) := range (420 - 2*c + 1)
private theorem explicit_box : source.E = (range 193).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 1294 420 192).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 193, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 193, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 193, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 456785 ∧ totalRow 0 = 340393235 ∧ indexRow 0 = 89706680 := by decide +kernel
private theorem row1 : countRow 1 = 454615 ∧ totalRow 1 = 338805495 ∧ indexRow 1 = 89793795 := by decide +kernel
private theorem row2 : countRow 2 = 452445 ∧ totalRow 2 = 337217336 ∧ indexRow 2 = 89875732 := by decide +kernel
private theorem row3 : countRow 3 = 450275 ∧ totalRow 3 = 335628760 ∧ indexRow 3 = 89952495 := by decide +kernel
private theorem row4 : countRow 4 = 448105 ∧ totalRow 4 = 334039769 ∧ indexRow 4 = 90024088 := by decide +kernel
private theorem row5 : countRow 5 = 445935 ∧ totalRow 5 = 332450365 ∧ indexRow 5 = 90090515 := by decide +kernel
private theorem row6 : countRow 6 = 443765 ∧ totalRow 6 = 330860550 ∧ indexRow 6 = 90151780 := by decide +kernel
private theorem row7 : countRow 7 = 441595 ∧ totalRow 7 = 329270326 ∧ indexRow 7 = 90207887 := by decide +kernel
private theorem row8 : countRow 8 = 439425 ∧ totalRow 8 = 327679695 ∧ indexRow 8 = 90258840 := by decide +kernel
private theorem row9 : countRow 9 = 437255 ∧ totalRow 9 = 326088659 ∧ indexRow 9 = 90304643 := by decide +kernel
private theorem row10 : countRow 10 = 435085 ∧ totalRow 10 = 324497220 ∧ indexRow 10 = 90345300 := by decide +kernel
private theorem row11 : countRow 11 = 432915 ∧ totalRow 11 = 322905380 ∧ indexRow 11 = 90380815 := by decide +kernel
private theorem row12 : countRow 12 = 430745 ∧ totalRow 12 = 321313141 ∧ indexRow 12 = 90411192 := by decide +kernel
private theorem row13 : countRow 13 = 428575 ∧ totalRow 13 = 319720505 ∧ indexRow 13 = 90436435 := by decide +kernel
private theorem row14 : countRow 14 = 426405 ∧ totalRow 14 = 318127474 ∧ indexRow 14 = 90456548 := by decide +kernel
private theorem row15 : countRow 15 = 424235 ∧ totalRow 15 = 316534050 ∧ indexRow 15 = 90471535 := by decide +kernel
private theorem row16 : countRow 16 = 422065 ∧ totalRow 16 = 314940235 ∧ indexRow 16 = 90481400 := by decide +kernel
private theorem row17 : countRow 17 = 419895 ∧ totalRow 17 = 313346031 ∧ indexRow 17 = 90486147 := by decide +kernel
private theorem row18 : countRow 18 = 417725 ∧ totalRow 18 = 311751440 ∧ indexRow 18 = 90485780 := by decide +kernel
private theorem row19 : countRow 19 = 415555 ∧ totalRow 19 = 310156464 ∧ indexRow 19 = 90480303 := by decide +kernel
private theorem row20 : countRow 20 = 413385 ∧ totalRow 20 = 308561105 ∧ indexRow 20 = 90469720 := by decide +kernel
private theorem row21 : countRow 21 = 411215 ∧ totalRow 21 = 306965365 ∧ indexRow 21 = 90454035 := by decide +kernel
private theorem row22 : countRow 22 = 409045 ∧ totalRow 22 = 305369246 ∧ indexRow 22 = 90433252 := by decide +kernel
private theorem row23 : countRow 23 = 406875 ∧ totalRow 23 = 303772750 ∧ indexRow 23 = 90407375 := by decide +kernel
private theorem row24 : countRow 24 = 404705 ∧ totalRow 24 = 302175879 ∧ indexRow 24 = 90376408 := by decide +kernel
private theorem row25 : countRow 25 = 402535 ∧ totalRow 25 = 300578635 ∧ indexRow 25 = 90340355 := by decide +kernel
private theorem row26 : countRow 26 = 400365 ∧ totalRow 26 = 298981020 ∧ indexRow 26 = 90299220 := by decide +kernel
private theorem row27 : countRow 27 = 398195 ∧ totalRow 27 = 297383036 ∧ indexRow 27 = 90253007 := by decide +kernel
private theorem row28 : countRow 28 = 396025 ∧ totalRow 28 = 295784685 ∧ indexRow 28 = 90201720 := by decide +kernel
private theorem row29 : countRow 29 = 393855 ∧ totalRow 29 = 294185969 ∧ indexRow 29 = 90145363 := by decide +kernel
private theorem row30 : countRow 30 = 391685 ∧ totalRow 30 = 292586890 ∧ indexRow 30 = 90083940 := by decide +kernel
private theorem row31 : countRow 31 = 389515 ∧ totalRow 31 = 290987450 ∧ indexRow 31 = 90017455 := by decide +kernel
private theorem row32 : countRow 32 = 387345 ∧ totalRow 32 = 289387651 ∧ indexRow 32 = 89945912 := by decide +kernel
private theorem row33 : countRow 33 = 385175 ∧ totalRow 33 = 287787495 ∧ indexRow 33 = 89869315 := by decide +kernel
private theorem row34 : countRow 34 = 383005 ∧ totalRow 34 = 286186984 ∧ indexRow 34 = 89787668 := by decide +kernel
private theorem row35 : countRow 35 = 380835 ∧ totalRow 35 = 284586120 ∧ indexRow 35 = 89700975 := by decide +kernel
private theorem row36 : countRow 36 = 378665 ∧ totalRow 36 = 282984905 ∧ indexRow 36 = 89609240 := by decide +kernel
private theorem row37 : countRow 37 = 376495 ∧ totalRow 37 = 281383341 ∧ indexRow 37 = 89512467 := by decide +kernel
private theorem row38 : countRow 38 = 374325 ∧ totalRow 38 = 279781430 ∧ indexRow 38 = 89410660 := by decide +kernel
private theorem row39 : countRow 39 = 372155 ∧ totalRow 39 = 278179174 ∧ indexRow 39 = 89303823 := by decide +kernel
private theorem row40 : countRow 40 = 369985 ∧ totalRow 40 = 276576575 ∧ indexRow 40 = 89191960 := by decide +kernel
private theorem row41 : countRow 41 = 367815 ∧ totalRow 41 = 274973635 ∧ indexRow 41 = 89075075 := by decide +kernel
private theorem row42 : countRow 42 = 365645 ∧ totalRow 42 = 273370356 ∧ indexRow 42 = 88953172 := by decide +kernel
private theorem row43 : countRow 43 = 363475 ∧ totalRow 43 = 271766740 ∧ indexRow 43 = 88826255 := by decide +kernel
private theorem row44 : countRow 44 = 361305 ∧ totalRow 44 = 270162789 ∧ indexRow 44 = 88694328 := by decide +kernel
private theorem row45 : countRow 45 = 359135 ∧ totalRow 45 = 268558505 ∧ indexRow 45 = 88557395 := by decide +kernel
private theorem row46 : countRow 46 = 356965 ∧ totalRow 46 = 266953890 ∧ indexRow 46 = 88415460 := by decide +kernel
private theorem row47 : countRow 47 = 354795 ∧ totalRow 47 = 265348946 ∧ indexRow 47 = 88268527 := by decide +kernel
private theorem row48 : countRow 48 = 352625 ∧ totalRow 48 = 263743675 ∧ indexRow 48 = 88116600 := by decide +kernel
private theorem row49 : countRow 49 = 350455 ∧ totalRow 49 = 262138079 ∧ indexRow 49 = 87959683 := by decide +kernel
private theorem row50 : countRow 50 = 348285 ∧ totalRow 50 = 260532160 ∧ indexRow 50 = 87797780 := by decide +kernel
private theorem row51 : countRow 51 = 346115 ∧ totalRow 51 = 258925920 ∧ indexRow 51 = 87630895 := by decide +kernel
private theorem row52 : countRow 52 = 343945 ∧ totalRow 52 = 257319361 ∧ indexRow 52 = 87459032 := by decide +kernel
private theorem row53 : countRow 53 = 341775 ∧ totalRow 53 = 255712485 ∧ indexRow 53 = 87282195 := by decide +kernel
private theorem row54 : countRow 54 = 339605 ∧ totalRow 54 = 254105294 ∧ indexRow 54 = 87100388 := by decide +kernel
private theorem row55 : countRow 55 = 337435 ∧ totalRow 55 = 252497790 ∧ indexRow 55 = 86913615 := by decide +kernel
private theorem row56 : countRow 56 = 335265 ∧ totalRow 56 = 250889975 ∧ indexRow 56 = 86721880 := by decide +kernel
private theorem row57 : countRow 57 = 333095 ∧ totalRow 57 = 249281851 ∧ indexRow 57 = 86525187 := by decide +kernel
private theorem row58 : countRow 58 = 330925 ∧ totalRow 58 = 247673420 ∧ indexRow 58 = 86323540 := by decide +kernel
private theorem row59 : countRow 59 = 328755 ∧ totalRow 59 = 246064684 ∧ indexRow 59 = 86116943 := by decide +kernel
private theorem row60 : countRow 60 = 326585 ∧ totalRow 60 = 244455645 ∧ indexRow 60 = 85905400 := by decide +kernel
private theorem row61 : countRow 61 = 324415 ∧ totalRow 61 = 242846305 ∧ indexRow 61 = 85688915 := by decide +kernel
private theorem row62 : countRow 62 = 322245 ∧ totalRow 62 = 241236666 ∧ indexRow 62 = 85467492 := by decide +kernel
private theorem row63 : countRow 63 = 320075 ∧ totalRow 63 = 239626730 ∧ indexRow 63 = 85241135 := by decide +kernel
private theorem row64 : countRow 64 = 317905 ∧ totalRow 64 = 238016499 ∧ indexRow 64 = 85009848 := by decide +kernel
private theorem row65 : countRow 65 = 315735 ∧ totalRow 65 = 236405975 ∧ indexRow 65 = 84773635 := by decide +kernel
private theorem row66 : countRow 66 = 313565 ∧ totalRow 66 = 234795160 ∧ indexRow 66 = 84532500 := by decide +kernel
private theorem row67 : countRow 67 = 311395 ∧ totalRow 67 = 233184056 ∧ indexRow 67 = 84286447 := by decide +kernel
private theorem row68 : countRow 68 = 309225 ∧ totalRow 68 = 231572665 ∧ indexRow 68 = 84035480 := by decide +kernel
private theorem row69 : countRow 69 = 307055 ∧ totalRow 69 = 229960989 ∧ indexRow 69 = 83779603 := by decide +kernel
private theorem row70 : countRow 70 = 304885 ∧ totalRow 70 = 228349030 ∧ indexRow 70 = 83518820 := by decide +kernel
private theorem row71 : countRow 71 = 302715 ∧ totalRow 71 = 226736790 ∧ indexRow 71 = 83253135 := by decide +kernel
private theorem row72 : countRow 72 = 300545 ∧ totalRow 72 = 225124271 ∧ indexRow 72 = 82982552 := by decide +kernel
private theorem row73 : countRow 73 = 298375 ∧ totalRow 73 = 223511475 ∧ indexRow 73 = 82707075 := by decide +kernel
private theorem row74 : countRow 74 = 296205 ∧ totalRow 74 = 221898404 ∧ indexRow 74 = 82426708 := by decide +kernel
private theorem row75 : countRow 75 = 294035 ∧ totalRow 75 = 220285060 ∧ indexRow 75 = 82141455 := by decide +kernel
private theorem row76 : countRow 76 = 291865 ∧ totalRow 76 = 218671445 ∧ indexRow 76 = 81851320 := by decide +kernel
private theorem row77 : countRow 77 = 289695 ∧ totalRow 77 = 217057561 ∧ indexRow 77 = 81556307 := by decide +kernel
private theorem row78 : countRow 78 = 287525 ∧ totalRow 78 = 215443410 ∧ indexRow 78 = 81256420 := by decide +kernel
private theorem row79 : countRow 79 = 285355 ∧ totalRow 79 = 213828994 ∧ indexRow 79 = 80951663 := by decide +kernel
private theorem row80 : countRow 80 = 283185 ∧ totalRow 80 = 212214315 ∧ indexRow 80 = 80642040 := by decide +kernel
private theorem row81 : countRow 81 = 281015 ∧ totalRow 81 = 210599375 ∧ indexRow 81 = 80327555 := by decide +kernel
private theorem row82 : countRow 82 = 278845 ∧ totalRow 82 = 208984176 ∧ indexRow 82 = 80008212 := by decide +kernel
private theorem row83 : countRow 83 = 276675 ∧ totalRow 83 = 207368720 ∧ indexRow 83 = 79684015 := by decide +kernel
private theorem row84 : countRow 84 = 274505 ∧ totalRow 84 = 205753009 ∧ indexRow 84 = 79354968 := by decide +kernel
private theorem row85 : countRow 85 = 272335 ∧ totalRow 85 = 204137045 ∧ indexRow 85 = 79021075 := by decide +kernel
private theorem row86 : countRow 86 = 270165 ∧ totalRow 86 = 202520830 ∧ indexRow 86 = 78682340 := by decide +kernel
private theorem row87 : countRow 87 = 267995 ∧ totalRow 87 = 200904366 ∧ indexRow 87 = 78338767 := by decide +kernel
private theorem row88 : countRow 88 = 265825 ∧ totalRow 88 = 199287655 ∧ indexRow 88 = 77990360 := by decide +kernel
private theorem row89 : countRow 89 = 263655 ∧ totalRow 89 = 197670699 ∧ indexRow 89 = 77637123 := by decide +kernel
private theorem row90 : countRow 90 = 261485 ∧ totalRow 90 = 196053500 ∧ indexRow 90 = 77279060 := by decide +kernel
private theorem row91 : countRow 91 = 259315 ∧ totalRow 91 = 194436060 ∧ indexRow 91 = 76916175 := by decide +kernel
private theorem row92 : countRow 92 = 257145 ∧ totalRow 92 = 192818381 ∧ indexRow 92 = 76548472 := by decide +kernel
private theorem row93 : countRow 93 = 254975 ∧ totalRow 93 = 191200465 ∧ indexRow 93 = 76175955 := by decide +kernel
private theorem row94 : countRow 94 = 252805 ∧ totalRow 94 = 189582314 ∧ indexRow 94 = 75798628 := by decide +kernel
private theorem row95 : countRow 95 = 250635 ∧ totalRow 95 = 187963930 ∧ indexRow 95 = 75416495 := by decide +kernel
private theorem row96 : countRow 96 = 248465 ∧ totalRow 96 = 186345315 ∧ indexRow 96 = 75029560 := by decide +kernel
private theorem row97 : countRow 97 = 246295 ∧ totalRow 97 = 184726471 ∧ indexRow 97 = 74637827 := by decide +kernel
private theorem row98 : countRow 98 = 244125 ∧ totalRow 98 = 183107400 ∧ indexRow 98 = 74241300 := by decide +kernel
private theorem row99 : countRow 99 = 241955 ∧ totalRow 99 = 181488104 ∧ indexRow 99 = 73839983 := by decide +kernel
private theorem row100 : countRow 100 = 239785 ∧ totalRow 100 = 179868585 ∧ indexRow 100 = 73433880 := by decide +kernel
private theorem row101 : countRow 101 = 237615 ∧ totalRow 101 = 178248845 ∧ indexRow 101 = 73022995 := by decide +kernel
private theorem row102 : countRow 102 = 235445 ∧ totalRow 102 = 176628886 ∧ indexRow 102 = 72607332 := by decide +kernel
private theorem row103 : countRow 103 = 233275 ∧ totalRow 103 = 175008710 ∧ indexRow 103 = 72186895 := by decide +kernel
private theorem row104 : countRow 104 = 231105 ∧ totalRow 104 = 173388319 ∧ indexRow 104 = 71761688 := by decide +kernel
private theorem row105 : countRow 105 = 228935 ∧ totalRow 105 = 171767715 ∧ indexRow 105 = 71331715 := by decide +kernel
private theorem row106 : countRow 106 = 226765 ∧ totalRow 106 = 170146900 ∧ indexRow 106 = 70896980 := by decide +kernel
private theorem row107 : countRow 107 = 224595 ∧ totalRow 107 = 168525876 ∧ indexRow 107 = 70457487 := by decide +kernel
private theorem row108 : countRow 108 = 222425 ∧ totalRow 108 = 166904645 ∧ indexRow 108 = 70013240 := by decide +kernel
private theorem row109 : countRow 109 = 220255 ∧ totalRow 109 = 165283209 ∧ indexRow 109 = 69564243 := by decide +kernel
private theorem row110 : countRow 110 = 218085 ∧ totalRow 110 = 163661570 ∧ indexRow 110 = 69110500 := by decide +kernel
private theorem row111 : countRow 111 = 215915 ∧ totalRow 111 = 162039730 ∧ indexRow 111 = 68652015 := by decide +kernel
private theorem row112 : countRow 112 = 213745 ∧ totalRow 112 = 160417691 ∧ indexRow 112 = 68188792 := by decide +kernel
private theorem row113 : countRow 113 = 211575 ∧ totalRow 113 = 158795455 ∧ indexRow 113 = 67720835 := by decide +kernel
private theorem row114 : countRow 114 = 209405 ∧ totalRow 114 = 157173024 ∧ indexRow 114 = 67248148 := by decide +kernel
private theorem row115 : countRow 115 = 207235 ∧ totalRow 115 = 155550400 ∧ indexRow 115 = 66770735 := by decide +kernel
private theorem row116 : countRow 116 = 205065 ∧ totalRow 116 = 153927585 ∧ indexRow 116 = 66288600 := by decide +kernel
private theorem row117 : countRow 117 = 202895 ∧ totalRow 117 = 152304581 ∧ indexRow 117 = 65801747 := by decide +kernel
private theorem row118 : countRow 118 = 200725 ∧ totalRow 118 = 150681390 ∧ indexRow 118 = 65310180 := by decide +kernel
private theorem row119 : countRow 119 = 198555 ∧ totalRow 119 = 149058014 ∧ indexRow 119 = 64813903 := by decide +kernel
private theorem row120 : countRow 120 = 196385 ∧ totalRow 120 = 147434455 ∧ indexRow 120 = 64312920 := by decide +kernel
private theorem row121 : countRow 121 = 194215 ∧ totalRow 121 = 145810715 ∧ indexRow 121 = 63807235 := by decide +kernel
private theorem row122 : countRow 122 = 192045 ∧ totalRow 122 = 144186796 ∧ indexRow 122 = 63296852 := by decide +kernel
private theorem row123 : countRow 123 = 189875 ∧ totalRow 123 = 142562700 ∧ indexRow 123 = 62781775 := by decide +kernel
private theorem row124 : countRow 124 = 187705 ∧ totalRow 124 = 140938429 ∧ indexRow 124 = 62262008 := by decide +kernel
private theorem row125 : countRow 125 = 185535 ∧ totalRow 125 = 139313985 ∧ indexRow 125 = 61737555 := by decide +kernel
private theorem row126 : countRow 126 = 183365 ∧ totalRow 126 = 137689370 ∧ indexRow 126 = 61208420 := by decide +kernel
private theorem row127 : countRow 127 = 181195 ∧ totalRow 127 = 136064586 ∧ indexRow 127 = 60674607 := by decide +kernel
private theorem row128 : countRow 128 = 179025 ∧ totalRow 128 = 134439635 ∧ indexRow 128 = 60136120 := by decide +kernel
private theorem row129 : countRow 129 = 176855 ∧ totalRow 129 = 132814519 ∧ indexRow 129 = 59592963 := by decide +kernel
private theorem row130 : countRow 130 = 174685 ∧ totalRow 130 = 131189240 ∧ indexRow 130 = 59045140 := by decide +kernel
private theorem row131 : countRow 131 = 172515 ∧ totalRow 131 = 129563800 ∧ indexRow 131 = 58492655 := by decide +kernel
private theorem row132 : countRow 132 = 170345 ∧ totalRow 132 = 127938201 ∧ indexRow 132 = 57935512 := by decide +kernel
private theorem row133 : countRow 133 = 168175 ∧ totalRow 133 = 126312445 ∧ indexRow 133 = 57373715 := by decide +kernel
private theorem row134 : countRow 134 = 166005 ∧ totalRow 134 = 124686534 ∧ indexRow 134 = 56807268 := by decide +kernel
private theorem row135 : countRow 135 = 163835 ∧ totalRow 135 = 123060470 ∧ indexRow 135 = 56236175 := by decide +kernel
private theorem row136 : countRow 136 = 161665 ∧ totalRow 136 = 121434255 ∧ indexRow 136 = 55660440 := by decide +kernel
private theorem row137 : countRow 137 = 159495 ∧ totalRow 137 = 119807891 ∧ indexRow 137 = 55080067 := by decide +kernel
private theorem row138 : countRow 138 = 157325 ∧ totalRow 138 = 118181380 ∧ indexRow 138 = 54495060 := by decide +kernel
private theorem row139 : countRow 139 = 155155 ∧ totalRow 139 = 116554724 ∧ indexRow 139 = 53905423 := by decide +kernel
private theorem row140 : countRow 140 = 152985 ∧ totalRow 140 = 114927925 ∧ indexRow 140 = 53311160 := by decide +kernel
private theorem row141 : countRow 141 = 150815 ∧ totalRow 141 = 113300985 ∧ indexRow 141 = 52712275 := by decide +kernel
private theorem row142 : countRow 142 = 148645 ∧ totalRow 142 = 111673906 ∧ indexRow 142 = 52108772 := by decide +kernel
private theorem row143 : countRow 143 = 146475 ∧ totalRow 143 = 110046690 ∧ indexRow 143 = 51500655 := by decide +kernel
private theorem row144 : countRow 144 = 144305 ∧ totalRow 144 = 108419339 ∧ indexRow 144 = 50887928 := by decide +kernel
private theorem row145 : countRow 145 = 142135 ∧ totalRow 145 = 106791855 ∧ indexRow 145 = 50270595 := by decide +kernel
private theorem row146 : countRow 146 = 139965 ∧ totalRow 146 = 105164240 ∧ indexRow 146 = 49648660 := by decide +kernel
private theorem row147 : countRow 147 = 137795 ∧ totalRow 147 = 103536496 ∧ indexRow 147 = 49022127 := by decide +kernel
private theorem row148 : countRow 148 = 135625 ∧ totalRow 148 = 101908625 ∧ indexRow 148 = 48391000 := by decide +kernel
private theorem row149 : countRow 149 = 133455 ∧ totalRow 149 = 100280629 ∧ indexRow 149 = 47755283 := by decide +kernel
private theorem row150 : countRow 150 = 131285 ∧ totalRow 150 = 98652510 ∧ indexRow 150 = 47114980 := by decide +kernel
private theorem row151 : countRow 151 = 129115 ∧ totalRow 151 = 97024270 ∧ indexRow 151 = 46470095 := by decide +kernel
private theorem row152 : countRow 152 = 126945 ∧ totalRow 152 = 95395911 ∧ indexRow 152 = 45820632 := by decide +kernel
private theorem row153 : countRow 153 = 124775 ∧ totalRow 153 = 93767435 ∧ indexRow 153 = 45166595 := by decide +kernel
private theorem row154 : countRow 154 = 122605 ∧ totalRow 154 = 92138844 ∧ indexRow 154 = 44507988 := by decide +kernel
private theorem row155 : countRow 155 = 120435 ∧ totalRow 155 = 90510140 ∧ indexRow 155 = 43844815 := by decide +kernel
private theorem row156 : countRow 156 = 118265 ∧ totalRow 156 = 88881325 ∧ indexRow 156 = 43177080 := by decide +kernel
private theorem row157 : countRow 157 = 116095 ∧ totalRow 157 = 87252401 ∧ indexRow 157 = 42504787 := by decide +kernel
private theorem row158 : countRow 158 = 113925 ∧ totalRow 158 = 85623370 ∧ indexRow 158 = 41827940 := by decide +kernel
private theorem row159 : countRow 159 = 111755 ∧ totalRow 159 = 83994234 ∧ indexRow 159 = 41146543 := by decide +kernel
private theorem row160 : countRow 160 = 109585 ∧ totalRow 160 = 82364995 ∧ indexRow 160 = 40460600 := by decide +kernel
private theorem row161 : countRow 161 = 107415 ∧ totalRow 161 = 80735655 ∧ indexRow 161 = 39770115 := by decide +kernel
private theorem row162 : countRow 162 = 105245 ∧ totalRow 162 = 79106216 ∧ indexRow 162 = 39075092 := by decide +kernel
private theorem row163 : countRow 163 = 103075 ∧ totalRow 163 = 77476680 ∧ indexRow 163 = 38375535 := by decide +kernel
private theorem row164 : countRow 164 = 100905 ∧ totalRow 164 = 75847049 ∧ indexRow 164 = 37671448 := by decide +kernel
private theorem row165 : countRow 165 = 98735 ∧ totalRow 165 = 74217325 ∧ indexRow 165 = 36962835 := by decide +kernel
private theorem row166 : countRow 166 = 96565 ∧ totalRow 166 = 72587510 ∧ indexRow 166 = 36249700 := by decide +kernel
private theorem row167 : countRow 167 = 94395 ∧ totalRow 167 = 70957606 ∧ indexRow 167 = 35532047 := by decide +kernel
private theorem row168 : countRow 168 = 92225 ∧ totalRow 168 = 69327615 ∧ indexRow 168 = 34809880 := by decide +kernel
private theorem row169 : countRow 169 = 90055 ∧ totalRow 169 = 67697539 ∧ indexRow 169 = 34083203 := by decide +kernel
private theorem row170 : countRow 170 = 87885 ∧ totalRow 170 = 66067380 ∧ indexRow 170 = 33352020 := by decide +kernel
private theorem row171 : countRow 171 = 85715 ∧ totalRow 171 = 64437140 ∧ indexRow 171 = 32616335 := by decide +kernel
private theorem row172 : countRow 172 = 83545 ∧ totalRow 172 = 62806821 ∧ indexRow 172 = 31876152 := by decide +kernel
private theorem row173 : countRow 173 = 81375 ∧ totalRow 173 = 61176425 ∧ indexRow 173 = 31131475 := by decide +kernel
private theorem row174 : countRow 174 = 79205 ∧ totalRow 174 = 59545954 ∧ indexRow 174 = 30382308 := by decide +kernel
private theorem row175 : countRow 175 = 77035 ∧ totalRow 175 = 57915410 ∧ indexRow 175 = 29628655 := by decide +kernel
private theorem row176 : countRow 176 = 74865 ∧ totalRow 176 = 56284795 ∧ indexRow 176 = 28870520 := by decide +kernel
private theorem row177 : countRow 177 = 72695 ∧ totalRow 177 = 54654111 ∧ indexRow 177 = 28107907 := by decide +kernel
private theorem row178 : countRow 178 = 70525 ∧ totalRow 178 = 53023360 ∧ indexRow 178 = 27340820 := by decide +kernel
private theorem row179 : countRow 179 = 68355 ∧ totalRow 179 = 51392544 ∧ indexRow 179 = 26569263 := by decide +kernel
private theorem row180 : countRow 180 = 66185 ∧ totalRow 180 = 49761665 ∧ indexRow 180 = 25793240 := by decide +kernel
private theorem row181 : countRow 181 = 64015 ∧ totalRow 181 = 48130725 ∧ indexRow 181 = 25012755 := by decide +kernel
private theorem row182 : countRow 182 = 61845 ∧ totalRow 182 = 46499726 ∧ indexRow 182 = 24227812 := by decide +kernel
private theorem row183 : countRow 183 = 59675 ∧ totalRow 183 = 44868670 ∧ indexRow 183 = 23438415 := by decide +kernel
private theorem row184 : countRow 184 = 57505 ∧ totalRow 184 = 43237559 ∧ indexRow 184 = 22644568 := by decide +kernel
private theorem row185 : countRow 185 = 55335 ∧ totalRow 185 = 41606395 ∧ indexRow 185 = 21846275 := by decide +kernel
private theorem row186 : countRow 186 = 53165 ∧ totalRow 186 = 39975180 ∧ indexRow 186 = 21043540 := by decide +kernel
private theorem row187 : countRow 187 = 50995 ∧ totalRow 187 = 38343916 ∧ indexRow 187 = 20236367 := by decide +kernel
private theorem row188 : countRow 188 = 48825 ∧ totalRow 188 = 36712605 ∧ indexRow 188 = 19424760 := by decide +kernel
private theorem row189 : countRow 189 = 46655 ∧ totalRow 189 = 35081249 ∧ indexRow 189 = 18608723 := by decide +kernel
private theorem row190 : countRow 190 = 44485 ∧ totalRow 190 = 33449850 ∧ indexRow 190 = 17788260 := by decide +kernel
private theorem row191 : countRow 191 = 42315 ∧ totalRow 191 = 31818410 ∧ indexRow 191 = 16963375 := by decide +kernel
private theorem row192 : countRow 192 = 40145 ∧ totalRow 192 = 30186931 ∧ indexRow 192 = 16134072 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 193, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 + f 116 + f 117 + f 118 + f 119 + f 120 + f 121 + f 122 + f 123 + f 124 + f 125 + f 126 + f 127 + f 128 + f 129 + f 130 + f 131 + f 132 + f 133 + f 134 + f 135 + f 136 + f 137 + f 138 + f 139 + f 140 + f 141 + f 142 + f 143 + f 144 + f 145 + f 146 + f 147 + f 148 + f 149 + f 150 + f 151 + f 152 + f 153 + f 154 + f 155 + f 156 + f 157 + f 158 + f 159 + f 160 + f 161 + f 162 + f 163 + f 164 + f 165 + f 166 + f 167 + f 168 + f 169 + f 170 + f 171 + f 172 + f 173 + f 174 + f 175 + f 176 + f 177 + f 178 + f 179 + f 180 + f 181 + f 182 + f 183 + f 184 + f 185 + f 186 + f 187 + f 188 + f 189 + f 190 + f 191 + f 192 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 47953745 ∧ (∑ j ∈ source.E, j.q) = 35896052051 ∧ (∑ j ∈ source.E, j.v) = 13043531352 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1, row116.1, row117.1, row118.1, row119.1, row120.1, row121.1, row122.1, row123.1, row124.1, row125.1, row126.1, row127.1, row128.1, row129.1, row130.1, row131.1, row132.1, row133.1, row134.1, row135.1, row136.1, row137.1, row138.1, row139.1, row140.1, row141.1, row142.1, row143.1, row144.1, row145.1, row146.1, row147.1, row148.1, row149.1, row150.1, row151.1, row152.1, row153.1, row154.1, row155.1, row156.1, row157.1, row158.1, row159.1, row160.1, row161.1, row162.1, row163.1, row164.1, row165.1, row166.1, row167.1, row168.1, row169.1, row170.1, row171.1, row172.1, row173.1, row174.1, row175.1, row176.1, row177.1, row178.1, row179.1, row180.1, row181.1, row182.1, row183.1, row184.1, row185.1, row186.1, row187.1, row188.1, row189.1, row190.1, row191.1, row192.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1, row116.2.1, row117.2.1, row118.2.1, row119.2.1, row120.2.1, row121.2.1, row122.2.1, row123.2.1, row124.2.1, row125.2.1, row126.2.1, row127.2.1, row128.2.1, row129.2.1, row130.2.1, row131.2.1, row132.2.1, row133.2.1, row134.2.1, row135.2.1, row136.2.1, row137.2.1, row138.2.1, row139.2.1, row140.2.1, row141.2.1, row142.2.1, row143.2.1, row144.2.1, row145.2.1, row146.2.1, row147.2.1, row148.2.1, row149.2.1, row150.2.1, row151.2.1, row152.2.1, row153.2.1, row154.2.1, row155.2.1, row156.2.1, row157.2.1, row158.2.1, row159.2.1, row160.2.1, row161.2.1, row162.2.1, row163.2.1, row164.2.1, row165.2.1, row166.2.1, row167.2.1, row168.2.1, row169.2.1, row170.2.1, row171.2.1, row172.2.1, row173.2.1, row174.2.1, row175.2.1, row176.2.1, row177.2.1, row178.2.1, row179.2.1, row180.2.1, row181.2.1, row182.2.1, row183.2.1, row184.2.1, row185.2.1, row186.2.1, row187.2.1, row188.2.1, row189.2.1, row190.2.1, row191.2.1, row192.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2, row116.2.2, row117.2.2, row118.2.2, row119.2.2, row120.2.2, row121.2.2, row122.2.2, row123.2.2, row124.2.2, row125.2.2, row126.2.2, row127.2.2, row128.2.2, row129.2.2, row130.2.2, row131.2.2, row132.2.2, row133.2.2, row134.2.2, row135.2.2, row136.2.2, row137.2.2, row138.2.2, row139.2.2, row140.2.2, row141.2.2, row142.2.2, row143.2.2, row144.2.2, row145.2.2, row146.2.2, row147.2.2, row148.2.2, row149.2.2, row150.2.2, row151.2.2, row152.2.2, row153.2.2, row154.2.2, row155.2.2, row156.2.2, row157.2.2, row158.2.2, row159.2.2, row160.2.2, row161.2.2, row162.2.2, row163.2.2, row164.2.2, row165.2.2, row166.2.2, row167.2.2, row168.2.2, row169.2.2, row170.2.2, row171.2.2, row172.2.2, row173.2.2, row174.2.2, row175.2.2, row176.2.2, row177.2.2, row178.2.2, row179.2.2, row180.2.2, row181.2.2, row182.2.2, row183.2.2, row184.2.2, row185.2.2, row186.2.2, row187.2.2, row188.2.2, row189.2.2, row190.2.2, row191.2.2, row192.2.2]
end Koala7000.ScalarCore
