import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.60 bits. The order-two box (536, 730, 236, 108)
has prefix rank at most 1333195233 and surplus 991078895 for agreement 178856. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨536, 730, 236, 108, CJ0.fullBox 730 236 108⟩
def cut (q : ℕ) := 236
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 772
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 236)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (237 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 109 (min (q - b + 1) ((236 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 236 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 236 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 536 q ((u : ℤ) - 236)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 236)) :
    b < min q 236 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 730 236 108 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 536 q ((u : ℤ) - 236)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 236)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 536 q ((u : ℤ) - 236))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 236))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 236)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 236) =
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
  have hmem := mem_fullBox (B := 730) (J := 236) (C := 108) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 730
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

private def runLength (c b : ℕ) := 730 - (b + c) + 1
private def bRange (c : ℕ) := range (236 - 2*c + 1)
private theorem explicit_box : source.E = (range 109).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 730 236 108).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 109, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 109, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 109, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 145281 ∧ totalRow 0 = 61044485 ∧ indexRow 0 = 16033840 := by decide +kernel
private theorem row1 : countRow 1 = 144055 ∧ totalRow 1 = 60538585 ∧ indexRow 1 = 16061075 := by decide +kernel
private theorem row2 : countRow 2 = 142829 ∧ totalRow 2 = 60032450 ∧ indexRow 2 = 16085388 := by decide +kernel
private theorem row3 : countRow 3 = 141603 ∧ totalRow 3 = 59526082 ∧ indexRow 3 = 16106783 := by decide +kernel
private theorem row4 : countRow 4 = 140377 ∧ totalRow 4 = 59019483 ∧ indexRow 4 = 16125264 := by decide +kernel
private theorem row5 : countRow 5 = 139151 ∧ totalRow 5 = 58512655 ∧ indexRow 5 = 16140835 := by decide +kernel
private theorem row6 : countRow 6 = 137925 ∧ totalRow 6 = 58005600 ∧ indexRow 6 = 16153500 := by decide +kernel
private theorem row7 : countRow 7 = 136699 ∧ totalRow 7 = 57498320 ∧ indexRow 7 = 16163263 := by decide +kernel
private theorem row8 : countRow 8 = 135473 ∧ totalRow 8 = 56990817 ∧ indexRow 8 = 16170128 := by decide +kernel
private theorem row9 : countRow 9 = 134247 ∧ totalRow 9 = 56483093 ∧ indexRow 9 = 16174099 := by decide +kernel
private theorem row10 : countRow 10 = 133021 ∧ totalRow 10 = 55975150 ∧ indexRow 10 = 16175180 := by decide +kernel
private theorem row11 : countRow 11 = 131795 ∧ totalRow 11 = 55466990 ∧ indexRow 11 = 16173375 := by decide +kernel
private theorem row12 : countRow 12 = 130569 ∧ totalRow 12 = 54958615 ∧ indexRow 12 = 16168688 := by decide +kernel
private theorem row13 : countRow 13 = 129343 ∧ totalRow 13 = 54450027 ∧ indexRow 13 = 16161123 := by decide +kernel
private theorem row14 : countRow 14 = 128117 ∧ totalRow 14 = 53941228 ∧ indexRow 14 = 16150684 := by decide +kernel
private theorem row15 : countRow 15 = 126891 ∧ totalRow 15 = 53432220 ∧ indexRow 15 = 16137375 := by decide +kernel
private theorem row16 : countRow 16 = 125665 ∧ totalRow 16 = 52923005 ∧ indexRow 16 = 16121200 := by decide +kernel
private theorem row17 : countRow 17 = 124439 ∧ totalRow 17 = 52413585 ∧ indexRow 17 = 16102163 := by decide +kernel
private theorem row18 : countRow 18 = 123213 ∧ totalRow 18 = 51903962 ∧ indexRow 18 = 16080268 := by decide +kernel
private theorem row19 : countRow 19 = 121987 ∧ totalRow 19 = 51394138 ∧ indexRow 19 = 16055519 := by decide +kernel
private theorem row20 : countRow 20 = 120761 ∧ totalRow 20 = 50884115 ∧ indexRow 20 = 16027920 := by decide +kernel
private theorem row21 : countRow 21 = 119535 ∧ totalRow 21 = 50373895 ∧ indexRow 21 = 15997475 := by decide +kernel
private theorem row22 : countRow 22 = 118309 ∧ totalRow 22 = 49863480 ∧ indexRow 22 = 15964188 := by decide +kernel
private theorem row23 : countRow 23 = 117083 ∧ totalRow 23 = 49352872 ∧ indexRow 23 = 15928063 := by decide +kernel
private theorem row24 : countRow 24 = 115857 ∧ totalRow 24 = 48842073 ∧ indexRow 24 = 15889104 := by decide +kernel
private theorem row25 : countRow 25 = 114631 ∧ totalRow 25 = 48331085 ∧ indexRow 25 = 15847315 := by decide +kernel
private theorem row26 : countRow 26 = 113405 ∧ totalRow 26 = 47819910 ∧ indexRow 26 = 15802700 := by decide +kernel
private theorem row27 : countRow 27 = 112179 ∧ totalRow 27 = 47308550 ∧ indexRow 27 = 15755263 := by decide +kernel
private theorem row28 : countRow 28 = 110953 ∧ totalRow 28 = 46797007 ∧ indexRow 28 = 15705008 := by decide +kernel
private theorem row29 : countRow 29 = 109727 ∧ totalRow 29 = 46285283 ∧ indexRow 29 = 15651939 := by decide +kernel
private theorem row30 : countRow 30 = 108501 ∧ totalRow 30 = 45773380 ∧ indexRow 30 = 15596060 := by decide +kernel
private theorem row31 : countRow 31 = 107275 ∧ totalRow 31 = 45261300 ∧ indexRow 31 = 15537375 := by decide +kernel
private theorem row32 : countRow 32 = 106049 ∧ totalRow 32 = 44749045 ∧ indexRow 32 = 15475888 := by decide +kernel
private theorem row33 : countRow 33 = 104823 ∧ totalRow 33 = 44236617 ∧ indexRow 33 = 15411603 := by decide +kernel
private theorem row34 : countRow 34 = 103597 ∧ totalRow 34 = 43724018 ∧ indexRow 34 = 15344524 := by decide +kernel
private theorem row35 : countRow 35 = 102371 ∧ totalRow 35 = 43211250 ∧ indexRow 35 = 15274655 := by decide +kernel
private theorem row36 : countRow 36 = 101145 ∧ totalRow 36 = 42698315 ∧ indexRow 36 = 15202000 := by decide +kernel
private theorem row37 : countRow 37 = 99919 ∧ totalRow 37 = 42185215 ∧ indexRow 37 = 15126563 := by decide +kernel
private theorem row38 : countRow 38 = 98693 ∧ totalRow 38 = 41671952 ∧ indexRow 38 = 15048348 := by decide +kernel
private theorem row39 : countRow 39 = 97467 ∧ totalRow 39 = 41158528 ∧ indexRow 39 = 14967359 := by decide +kernel
private theorem row40 : countRow 40 = 96241 ∧ totalRow 40 = 40644945 ∧ indexRow 40 = 14883600 := by decide +kernel
private theorem row41 : countRow 41 = 95015 ∧ totalRow 41 = 40131205 ∧ indexRow 41 = 14797075 := by decide +kernel
private theorem row42 : countRow 42 = 93789 ∧ totalRow 42 = 39617310 ∧ indexRow 42 = 14707788 := by decide +kernel
private theorem row43 : countRow 43 = 92563 ∧ totalRow 43 = 39103262 ∧ indexRow 43 = 14615743 := by decide +kernel
private theorem row44 : countRow 44 = 91337 ∧ totalRow 44 = 38589063 ∧ indexRow 44 = 14520944 := by decide +kernel
private theorem row45 : countRow 45 = 90111 ∧ totalRow 45 = 38074715 ∧ indexRow 45 = 14423395 := by decide +kernel
private theorem row46 : countRow 46 = 88885 ∧ totalRow 46 = 37560220 ∧ indexRow 46 = 14323100 := by decide +kernel
private theorem row47 : countRow 47 = 87659 ∧ totalRow 47 = 37045580 ∧ indexRow 47 = 14220063 := by decide +kernel
private theorem row48 : countRow 48 = 86433 ∧ totalRow 48 = 36530797 ∧ indexRow 48 = 14114288 := by decide +kernel
private theorem row49 : countRow 49 = 85207 ∧ totalRow 49 = 36015873 ∧ indexRow 49 = 14005779 := by decide +kernel
private theorem row50 : countRow 50 = 83981 ∧ totalRow 50 = 35500810 ∧ indexRow 50 = 13894540 := by decide +kernel
private theorem row51 : countRow 51 = 82755 ∧ totalRow 51 = 34985610 ∧ indexRow 51 = 13780575 := by decide +kernel
private theorem row52 : countRow 52 = 81529 ∧ totalRow 52 = 34470275 ∧ indexRow 52 = 13663888 := by decide +kernel
private theorem row53 : countRow 53 = 80303 ∧ totalRow 53 = 33954807 ∧ indexRow 53 = 13544483 := by decide +kernel
private theorem row54 : countRow 54 = 79077 ∧ totalRow 54 = 33439208 ∧ indexRow 54 = 13422364 := by decide +kernel
private theorem row55 : countRow 55 = 77851 ∧ totalRow 55 = 32923480 ∧ indexRow 55 = 13297535 := by decide +kernel
private theorem row56 : countRow 56 = 76625 ∧ totalRow 56 = 32407625 ∧ indexRow 56 = 13170000 := by decide +kernel
private theorem row57 : countRow 57 = 75399 ∧ totalRow 57 = 31891645 ∧ indexRow 57 = 13039763 := by decide +kernel
private theorem row58 : countRow 58 = 74173 ∧ totalRow 58 = 31375542 ∧ indexRow 58 = 12906828 := by decide +kernel
private theorem row59 : countRow 59 = 72947 ∧ totalRow 59 = 30859318 ∧ indexRow 59 = 12771199 := by decide +kernel
private theorem row60 : countRow 60 = 71721 ∧ totalRow 60 = 30342975 ∧ indexRow 60 = 12632880 := by decide +kernel
private theorem row61 : countRow 61 = 70495 ∧ totalRow 61 = 29826515 ∧ indexRow 61 = 12491875 := by decide +kernel
private theorem row62 : countRow 62 = 69269 ∧ totalRow 62 = 29309940 ∧ indexRow 62 = 12348188 := by decide +kernel
private theorem row63 : countRow 63 = 68043 ∧ totalRow 63 = 28793252 ∧ indexRow 63 = 12201823 := by decide +kernel
private theorem row64 : countRow 64 = 66817 ∧ totalRow 64 = 28276453 ∧ indexRow 64 = 12052784 := by decide +kernel
private theorem row65 : countRow 65 = 65591 ∧ totalRow 65 = 27759545 ∧ indexRow 65 = 11901075 := by decide +kernel
private theorem row66 : countRow 66 = 64365 ∧ totalRow 66 = 27242530 ∧ indexRow 66 = 11746700 := by decide +kernel
private theorem row67 : countRow 67 = 63139 ∧ totalRow 67 = 26725410 ∧ indexRow 67 = 11589663 := by decide +kernel
private theorem row68 : countRow 68 = 61913 ∧ totalRow 68 = 26208187 ∧ indexRow 68 = 11429968 := by decide +kernel
private theorem row69 : countRow 69 = 60687 ∧ totalRow 69 = 25690863 ∧ indexRow 69 = 11267619 := by decide +kernel
private theorem row70 : countRow 70 = 59461 ∧ totalRow 70 = 25173440 ∧ indexRow 70 = 11102620 := by decide +kernel
private theorem row71 : countRow 71 = 58235 ∧ totalRow 71 = 24655920 ∧ indexRow 71 = 10934975 := by decide +kernel
private theorem row72 : countRow 72 = 57009 ∧ totalRow 72 = 24138305 ∧ indexRow 72 = 10764688 := by decide +kernel
private theorem row73 : countRow 73 = 55783 ∧ totalRow 73 = 23620597 ∧ indexRow 73 = 10591763 := by decide +kernel
private theorem row74 : countRow 74 = 54557 ∧ totalRow 74 = 23102798 ∧ indexRow 74 = 10416204 := by decide +kernel
private theorem row75 : countRow 75 = 53331 ∧ totalRow 75 = 22584910 ∧ indexRow 75 = 10238015 := by decide +kernel
private theorem row76 : countRow 76 = 52105 ∧ totalRow 76 = 22066935 ∧ indexRow 76 = 10057200 := by decide +kernel
private theorem row77 : countRow 77 = 50879 ∧ totalRow 77 = 21548875 ∧ indexRow 77 = 9873763 := by decide +kernel
private theorem row78 : countRow 78 = 49653 ∧ totalRow 78 = 21030732 ∧ indexRow 78 = 9687708 := by decide +kernel
private theorem row79 : countRow 79 = 48427 ∧ totalRow 79 = 20512508 ∧ indexRow 79 = 9499039 := by decide +kernel
private theorem row80 : countRow 80 = 47201 ∧ totalRow 80 = 19994205 ∧ indexRow 80 = 9307760 := by decide +kernel
private theorem row81 : countRow 81 = 45975 ∧ totalRow 81 = 19475825 ∧ indexRow 81 = 9113875 := by decide +kernel
private theorem row82 : countRow 82 = 44749 ∧ totalRow 82 = 18957370 ∧ indexRow 82 = 8917388 := by decide +kernel
private theorem row83 : countRow 83 = 43523 ∧ totalRow 83 = 18438842 ∧ indexRow 83 = 8718303 := by decide +kernel
private theorem row84 : countRow 84 = 42297 ∧ totalRow 84 = 17920243 ∧ indexRow 84 = 8516624 := by decide +kernel
private theorem row85 : countRow 85 = 41071 ∧ totalRow 85 = 17401575 ∧ indexRow 85 = 8312355 := by decide +kernel
private theorem row86 : countRow 86 = 39845 ∧ totalRow 86 = 16882840 ∧ indexRow 86 = 8105500 := by decide +kernel
private theorem row87 : countRow 87 = 38619 ∧ totalRow 87 = 16364040 ∧ indexRow 87 = 7896063 := by decide +kernel
private theorem row88 : countRow 88 = 37393 ∧ totalRow 88 = 15845177 ∧ indexRow 88 = 7684048 := by decide +kernel
private theorem row89 : countRow 89 = 36167 ∧ totalRow 89 = 15326253 ∧ indexRow 89 = 7469459 := by decide +kernel
private theorem row90 : countRow 90 = 34941 ∧ totalRow 90 = 14807270 ∧ indexRow 90 = 7252300 := by decide +kernel
private theorem row91 : countRow 91 = 33715 ∧ totalRow 91 = 14288230 ∧ indexRow 91 = 7032575 := by decide +kernel
private theorem row92 : countRow 92 = 32489 ∧ totalRow 92 = 13769135 ∧ indexRow 92 = 6810288 := by decide +kernel
private theorem row93 : countRow 93 = 31263 ∧ totalRow 93 = 13249987 ∧ indexRow 93 = 6585443 := by decide +kernel
private theorem row94 : countRow 94 = 30037 ∧ totalRow 94 = 12730788 ∧ indexRow 94 = 6358044 := by decide +kernel
private theorem row95 : countRow 95 = 28811 ∧ totalRow 95 = 12211540 ∧ indexRow 95 = 6128095 := by decide +kernel
private theorem row96 : countRow 96 = 27585 ∧ totalRow 96 = 11692245 ∧ indexRow 96 = 5895600 := by decide +kernel
private theorem row97 : countRow 97 = 26359 ∧ totalRow 97 = 11172905 ∧ indexRow 97 = 5660563 := by decide +kernel
private theorem row98 : countRow 98 = 25133 ∧ totalRow 98 = 10653522 ∧ indexRow 98 = 5422988 := by decide +kernel
private theorem row99 : countRow 99 = 23907 ∧ totalRow 99 = 10134098 ∧ indexRow 99 = 5182879 := by decide +kernel
private theorem row100 : countRow 100 = 22681 ∧ totalRow 100 = 9614635 ∧ indexRow 100 = 4940240 := by decide +kernel
private theorem row101 : countRow 101 = 21455 ∧ totalRow 101 = 9095135 ∧ indexRow 101 = 4695075 := by decide +kernel
private theorem row102 : countRow 102 = 20229 ∧ totalRow 102 = 8575600 ∧ indexRow 102 = 4447388 := by decide +kernel
private theorem row103 : countRow 103 = 19003 ∧ totalRow 103 = 8056032 ∧ indexRow 103 = 4197183 := by decide +kernel
private theorem row104 : countRow 104 = 17777 ∧ totalRow 104 = 7536433 ∧ indexRow 104 = 3944464 := by decide +kernel
private theorem row105 : countRow 105 = 16551 ∧ totalRow 105 = 7016805 ∧ indexRow 105 = 3689235 := by decide +kernel
private theorem row106 : countRow 106 = 15325 ∧ totalRow 106 = 6497150 ∧ indexRow 106 = 3431500 := by decide +kernel
private theorem row107 : countRow 107 = 14099 ∧ totalRow 107 = 5977470 ∧ indexRow 107 = 3171263 := by decide +kernel
private theorem row108 : countRow 108 = 12873 ∧ totalRow 108 = 5457767 ∧ indexRow 108 = 2908528 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 109, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 8619393 ∧ (∑ j ∈ source.E, j.q) = 3637913477 ∧ (∑ j ∈ source.E, j.v) = 1316819626 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2]
end Koala7000.ScalarCore
