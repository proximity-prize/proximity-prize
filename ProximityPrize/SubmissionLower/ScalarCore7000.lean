import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false

/-! Scalar interpolation at 70.61 bits. The order-two box (580, 790, 255, 117)
has prefix rank at most 1821466579 and surplus 166143098 for agreement 178846. -/

namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨580, 790, 255, 117, CJ0.fullBox 790 255 117⟩
def cut (q : ℕ) := 255
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 835
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 255)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (256 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 118 (min (q - b + 1) ((255 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 255 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 255 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 580 q ((u : ℤ) - 255)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 255)) :
    b < min q 255 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 790 255 117 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 580 q ((u : ℤ) - 255)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 255)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 580 q ((u : ℤ) - 255))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 255))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 255)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 255) =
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
  have hmem := mem_fullBox (B := 790) (J := 255) (C := 117) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 790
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

private def runLength (c b : ℕ) := 790 - (b + c) + 1
private def bRange (c : ℕ) := range (255 - 2*c + 1)
private theorem explicit_box : source.E = (range 118).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 790 255 117).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 118, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 118, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 118, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 169856 ∧ totalRow 0 = 77222400 ∧ indexRow 0 = 20258560 := by decide +kernel
private theorem row1 : countRow 1 = 168529 ∧ totalRow 1 = 76629895 ∧ indexRow 1 = 20290409 := by decide +kernel
private theorem row2 : countRow 2 = 167202 ∧ totalRow 2 = 76037136 ∧ indexRow 2 = 20319096 := by decide +kernel
private theorem row3 : countRow 3 = 165875 ∧ totalRow 3 = 75444125 ∧ indexRow 3 = 20344625 := by decide +kernel
private theorem row4 : countRow 4 = 164548 ∧ totalRow 4 = 74850864 ∧ indexRow 4 = 20367000 := by decide +kernel
private theorem row5 : countRow 5 = 163221 ∧ totalRow 5 = 74257355 ∧ indexRow 5 = 20386225 := by decide +kernel
private theorem row6 : countRow 6 = 161894 ∧ totalRow 6 = 73663600 ∧ indexRow 6 = 20402304 := by decide +kernel
private theorem row7 : countRow 7 = 160567 ∧ totalRow 7 = 73069601 ∧ indexRow 7 = 20415241 := by decide +kernel
private theorem row8 : countRow 8 = 159240 ∧ totalRow 8 = 72475360 ∧ indexRow 8 = 20425040 := by decide +kernel
private theorem row9 : countRow 9 = 157913 ∧ totalRow 9 = 71880879 ∧ indexRow 9 = 20431705 := by decide +kernel
private theorem row10 : countRow 10 = 156586 ∧ totalRow 10 = 71286160 ∧ indexRow 10 = 20435240 := by decide +kernel
private theorem row11 : countRow 11 = 155259 ∧ totalRow 11 = 70691205 ∧ indexRow 11 = 20435649 := by decide +kernel
private theorem row12 : countRow 12 = 153932 ∧ totalRow 12 = 70096016 ∧ indexRow 12 = 20432936 := by decide +kernel
private theorem row13 : countRow 13 = 152605 ∧ totalRow 13 = 69500595 ∧ indexRow 13 = 20427105 := by decide +kernel
private theorem row14 : countRow 14 = 151278 ∧ totalRow 14 = 68904944 ∧ indexRow 14 = 20418160 := by decide +kernel
private theorem row15 : countRow 15 = 149951 ∧ totalRow 15 = 68309065 ∧ indexRow 15 = 20406105 := by decide +kernel
private theorem row16 : countRow 16 = 148624 ∧ totalRow 16 = 67712960 ∧ indexRow 16 = 20390944 := by decide +kernel
private theorem row17 : countRow 17 = 147297 ∧ totalRow 17 = 67116631 ∧ indexRow 17 = 20372681 := by decide +kernel
private theorem row18 : countRow 18 = 145970 ∧ totalRow 18 = 66520080 ∧ indexRow 18 = 20351320 := by decide +kernel
private theorem row19 : countRow 19 = 144643 ∧ totalRow 19 = 65923309 ∧ indexRow 19 = 20326865 := by decide +kernel
private theorem row20 : countRow 20 = 143316 ∧ totalRow 20 = 65326320 ∧ indexRow 20 = 20299320 := by decide +kernel
private theorem row21 : countRow 21 = 141989 ∧ totalRow 21 = 64729115 ∧ indexRow 21 = 20268689 := by decide +kernel
private theorem row22 : countRow 22 = 140662 ∧ totalRow 22 = 64131696 ∧ indexRow 22 = 20234976 := by decide +kernel
private theorem row23 : countRow 23 = 139335 ∧ totalRow 23 = 63534065 ∧ indexRow 23 = 20198185 := by decide +kernel
private theorem row24 : countRow 24 = 138008 ∧ totalRow 24 = 62936224 ∧ indexRow 24 = 20158320 := by decide +kernel
private theorem row25 : countRow 25 = 136681 ∧ totalRow 25 = 62338175 ∧ indexRow 25 = 20115385 := by decide +kernel
private theorem row26 : countRow 26 = 135354 ∧ totalRow 26 = 61739920 ∧ indexRow 26 = 20069384 := by decide +kernel
private theorem row27 : countRow 27 = 134027 ∧ totalRow 27 = 61141461 ∧ indexRow 27 = 20020321 := by decide +kernel
private theorem row28 : countRow 28 = 132700 ∧ totalRow 28 = 60542800 ∧ indexRow 28 = 19968200 := by decide +kernel
private theorem row29 : countRow 29 = 131373 ∧ totalRow 29 = 59943939 ∧ indexRow 29 = 19913025 := by decide +kernel
private theorem row30 : countRow 30 = 130046 ∧ totalRow 30 = 59344880 ∧ indexRow 30 = 19854800 := by decide +kernel
private theorem row31 : countRow 31 = 128719 ∧ totalRow 31 = 58745625 ∧ indexRow 31 = 19793529 := by decide +kernel
private theorem row32 : countRow 32 = 127392 ∧ totalRow 32 = 58146176 ∧ indexRow 32 = 19729216 := by decide +kernel
private theorem row33 : countRow 33 = 126065 ∧ totalRow 33 = 57546535 ∧ indexRow 33 = 19661865 := by decide +kernel
private theorem row34 : countRow 34 = 124738 ∧ totalRow 34 = 56946704 ∧ indexRow 34 = 19591480 := by decide +kernel
private theorem row35 : countRow 35 = 123411 ∧ totalRow 35 = 56346685 ∧ indexRow 35 = 19518065 := by decide +kernel
private theorem row36 : countRow 36 = 122084 ∧ totalRow 36 = 55746480 ∧ indexRow 36 = 19441624 := by decide +kernel
private theorem row37 : countRow 37 = 120757 ∧ totalRow 37 = 55146091 ∧ indexRow 37 = 19362161 := by decide +kernel
private theorem row38 : countRow 38 = 119430 ∧ totalRow 38 = 54545520 ∧ indexRow 38 = 19279680 := by decide +kernel
private theorem row39 : countRow 39 = 118103 ∧ totalRow 39 = 53944769 ∧ indexRow 39 = 19194185 := by decide +kernel
private theorem row40 : countRow 40 = 116776 ∧ totalRow 40 = 53343840 ∧ indexRow 40 = 19105680 := by decide +kernel
private theorem row41 : countRow 41 = 115449 ∧ totalRow 41 = 52742735 ∧ indexRow 41 = 19014169 := by decide +kernel
private theorem row42 : countRow 42 = 114122 ∧ totalRow 42 = 52141456 ∧ indexRow 42 = 18919656 := by decide +kernel
private theorem row43 : countRow 43 = 112795 ∧ totalRow 43 = 51540005 ∧ indexRow 43 = 18822145 := by decide +kernel
private theorem row44 : countRow 44 = 111468 ∧ totalRow 44 = 50938384 ∧ indexRow 44 = 18721640 := by decide +kernel
private theorem row45 : countRow 45 = 110141 ∧ totalRow 45 = 50336595 ∧ indexRow 45 = 18618145 := by decide +kernel
private theorem row46 : countRow 46 = 108814 ∧ totalRow 46 = 49734640 ∧ indexRow 46 = 18511664 := by decide +kernel
private theorem row47 : countRow 47 = 107487 ∧ totalRow 47 = 49132521 ∧ indexRow 47 = 18402201 := by decide +kernel
private theorem row48 : countRow 48 = 106160 ∧ totalRow 48 = 48530240 ∧ indexRow 48 = 18289760 := by decide +kernel
private theorem row49 : countRow 49 = 104833 ∧ totalRow 49 = 47927799 ∧ indexRow 49 = 18174345 := by decide +kernel
private theorem row50 : countRow 50 = 103506 ∧ totalRow 50 = 47325200 ∧ indexRow 50 = 18055960 := by decide +kernel
private theorem row51 : countRow 51 = 102179 ∧ totalRow 51 = 46722445 ∧ indexRow 51 = 17934609 := by decide +kernel
private theorem row52 : countRow 52 = 100852 ∧ totalRow 52 = 46119536 ∧ indexRow 52 = 17810296 := by decide +kernel
private theorem row53 : countRow 53 = 99525 ∧ totalRow 53 = 45516475 ∧ indexRow 53 = 17683025 := by decide +kernel
private theorem row54 : countRow 54 = 98198 ∧ totalRow 54 = 44913264 ∧ indexRow 54 = 17552800 := by decide +kernel
private theorem row55 : countRow 55 = 96871 ∧ totalRow 55 = 44309905 ∧ indexRow 55 = 17419625 := by decide +kernel
private theorem row56 : countRow 56 = 95544 ∧ totalRow 56 = 43706400 ∧ indexRow 56 = 17283504 := by decide +kernel
private theorem row57 : countRow 57 = 94217 ∧ totalRow 57 = 43102751 ∧ indexRow 57 = 17144441 := by decide +kernel
private theorem row58 : countRow 58 = 92890 ∧ totalRow 58 = 42498960 ∧ indexRow 58 = 17002440 := by decide +kernel
private theorem row59 : countRow 59 = 91563 ∧ totalRow 59 = 41895029 ∧ indexRow 59 = 16857505 := by decide +kernel
private theorem row60 : countRow 60 = 90236 ∧ totalRow 60 = 41290960 ∧ indexRow 60 = 16709640 := by decide +kernel
private theorem row61 : countRow 61 = 88909 ∧ totalRow 61 = 40686755 ∧ indexRow 61 = 16558849 := by decide +kernel
private theorem row62 : countRow 62 = 87582 ∧ totalRow 62 = 40082416 ∧ indexRow 62 = 16405136 := by decide +kernel
private theorem row63 : countRow 63 = 86255 ∧ totalRow 63 = 39477945 ∧ indexRow 63 = 16248505 := by decide +kernel
private theorem row64 : countRow 64 = 84928 ∧ totalRow 64 = 38873344 ∧ indexRow 64 = 16088960 := by decide +kernel
private theorem row65 : countRow 65 = 83601 ∧ totalRow 65 = 38268615 ∧ indexRow 65 = 15926505 := by decide +kernel
private theorem row66 : countRow 66 = 82274 ∧ totalRow 66 = 37663760 ∧ indexRow 66 = 15761144 := by decide +kernel
private theorem row67 : countRow 67 = 80947 ∧ totalRow 67 = 37058781 ∧ indexRow 67 = 15592881 := by decide +kernel
private theorem row68 : countRow 68 = 79620 ∧ totalRow 68 = 36453680 ∧ indexRow 68 = 15421720 := by decide +kernel
private theorem row69 : countRow 69 = 78293 ∧ totalRow 69 = 35848459 ∧ indexRow 69 = 15247665 := by decide +kernel
private theorem row70 : countRow 70 = 76966 ∧ totalRow 70 = 35243120 ∧ indexRow 70 = 15070720 := by decide +kernel
private theorem row71 : countRow 71 = 75639 ∧ totalRow 71 = 34637665 ∧ indexRow 71 = 14890889 := by decide +kernel
private theorem row72 : countRow 72 = 74312 ∧ totalRow 72 = 34032096 ∧ indexRow 72 = 14708176 := by decide +kernel
private theorem row73 : countRow 73 = 72985 ∧ totalRow 73 = 33426415 ∧ indexRow 73 = 14522585 := by decide +kernel
private theorem row74 : countRow 74 = 71658 ∧ totalRow 74 = 32820624 ∧ indexRow 74 = 14334120 := by decide +kernel
private theorem row75 : countRow 75 = 70331 ∧ totalRow 75 = 32214725 ∧ indexRow 75 = 14142785 := by decide +kernel
private theorem row76 : countRow 76 = 69004 ∧ totalRow 76 = 31608720 ∧ indexRow 76 = 13948584 := by decide +kernel
private theorem row77 : countRow 77 = 67677 ∧ totalRow 77 = 31002611 ∧ indexRow 77 = 13751521 := by decide +kernel
private theorem row78 : countRow 78 = 66350 ∧ totalRow 78 = 30396400 ∧ indexRow 78 = 13551600 := by decide +kernel
private theorem row79 : countRow 79 = 65023 ∧ totalRow 79 = 29790089 ∧ indexRow 79 = 13348825 := by decide +kernel
private theorem row80 : countRow 80 = 63696 ∧ totalRow 80 = 29183680 ∧ indexRow 80 = 13143200 := by decide +kernel
private theorem row81 : countRow 81 = 62369 ∧ totalRow 81 = 28577175 ∧ indexRow 81 = 12934729 := by decide +kernel
private theorem row82 : countRow 82 = 61042 ∧ totalRow 82 = 27970576 ∧ indexRow 82 = 12723416 := by decide +kernel
private theorem row83 : countRow 83 = 59715 ∧ totalRow 83 = 27363885 ∧ indexRow 83 = 12509265 := by decide +kernel
private theorem row84 : countRow 84 = 58388 ∧ totalRow 84 = 26757104 ∧ indexRow 84 = 12292280 := by decide +kernel
private theorem row85 : countRow 85 = 57061 ∧ totalRow 85 = 26150235 ∧ indexRow 85 = 12072465 := by decide +kernel
private theorem row86 : countRow 86 = 55734 ∧ totalRow 86 = 25543280 ∧ indexRow 86 = 11849824 := by decide +kernel
private theorem row87 : countRow 87 = 54407 ∧ totalRow 87 = 24936241 ∧ indexRow 87 = 11624361 := by decide +kernel
private theorem row88 : countRow 88 = 53080 ∧ totalRow 88 = 24329120 ∧ indexRow 88 = 11396080 := by decide +kernel
private theorem row89 : countRow 89 = 51753 ∧ totalRow 89 = 23721919 ∧ indexRow 89 = 11164985 := by decide +kernel
private theorem row90 : countRow 90 = 50426 ∧ totalRow 90 = 23114640 ∧ indexRow 90 = 10931080 := by decide +kernel
private theorem row91 : countRow 91 = 49099 ∧ totalRow 91 = 22507285 ∧ indexRow 91 = 10694369 := by decide +kernel
private theorem row92 : countRow 92 = 47772 ∧ totalRow 92 = 21899856 ∧ indexRow 92 = 10454856 := by decide +kernel
private theorem row93 : countRow 93 = 46445 ∧ totalRow 93 = 21292355 ∧ indexRow 93 = 10212545 := by decide +kernel
private theorem row94 : countRow 94 = 45118 ∧ totalRow 94 = 20684784 ∧ indexRow 94 = 9967440 := by decide +kernel
private theorem row95 : countRow 95 = 43791 ∧ totalRow 95 = 20077145 ∧ indexRow 95 = 9719545 := by decide +kernel
private theorem row96 : countRow 96 = 42464 ∧ totalRow 96 = 19469440 ∧ indexRow 96 = 9468864 := by decide +kernel
private theorem row97 : countRow 97 = 41137 ∧ totalRow 97 = 18861671 ∧ indexRow 97 = 9215401 := by decide +kernel
private theorem row98 : countRow 98 = 39810 ∧ totalRow 98 = 18253840 ∧ indexRow 98 = 8959160 := by decide +kernel
private theorem row99 : countRow 99 = 38483 ∧ totalRow 99 = 17645949 ∧ indexRow 99 = 8700145 := by decide +kernel
private theorem row100 : countRow 100 = 37156 ∧ totalRow 100 = 17038000 ∧ indexRow 100 = 8438360 := by decide +kernel
private theorem row101 : countRow 101 = 35829 ∧ totalRow 101 = 16429995 ∧ indexRow 101 = 8173809 := by decide +kernel
private theorem row102 : countRow 102 = 34502 ∧ totalRow 102 = 15821936 ∧ indexRow 102 = 7906496 := by decide +kernel
private theorem row103 : countRow 103 = 33175 ∧ totalRow 103 = 15213825 ∧ indexRow 103 = 7636425 := by decide +kernel
private theorem row104 : countRow 104 = 31848 ∧ totalRow 104 = 14605664 ∧ indexRow 104 = 7363600 := by decide +kernel
private theorem row105 : countRow 105 = 30521 ∧ totalRow 105 = 13997455 ∧ indexRow 105 = 7088025 := by decide +kernel
private theorem row106 : countRow 106 = 29194 ∧ totalRow 106 = 13389200 ∧ indexRow 106 = 6809704 := by decide +kernel
private theorem row107 : countRow 107 = 27867 ∧ totalRow 107 = 12780901 ∧ indexRow 107 = 6528641 := by decide +kernel
private theorem row108 : countRow 108 = 26540 ∧ totalRow 108 = 12172560 ∧ indexRow 108 = 6244840 := by decide +kernel
private theorem row109 : countRow 109 = 25213 ∧ totalRow 109 = 11564179 ∧ indexRow 109 = 5958305 := by decide +kernel
private theorem row110 : countRow 110 = 23886 ∧ totalRow 110 = 10955760 ∧ indexRow 110 = 5669040 := by decide +kernel
private theorem row111 : countRow 111 = 22559 ∧ totalRow 111 = 10347305 ∧ indexRow 111 = 5377049 := by decide +kernel
private theorem row112 : countRow 112 = 21232 ∧ totalRow 112 = 9738816 ∧ indexRow 112 = 5082336 := by decide +kernel
private theorem row113 : countRow 113 = 19905 ∧ totalRow 113 = 9130295 ∧ indexRow 113 = 4784905 := by decide +kernel
private theorem row114 : countRow 114 = 18578 ∧ totalRow 114 = 8521744 ∧ indexRow 114 = 4484760 := by decide +kernel
private theorem row115 : countRow 115 = 17251 ∧ totalRow 115 = 7913165 ∧ indexRow 115 = 4181905 := by decide +kernel
private theorem row116 : countRow 116 = 15924 ∧ totalRow 116 = 7304560 ∧ indexRow 116 = 3876344 := by decide +kernel
private theorem row117 : countRow 117 = 14597 ∧ totalRow 117 = 6695931 ∧ indexRow 117 = 3568081 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 118, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 + f 77 + f 78 + f 79 + f 80 + f 81 + f 82 + f 83 + f 84 + f 85 + f 86 + f 87 + f 88 + f 89 + f 90 + f 91 + f 92 + f 93 + f 94 + f 95 + f 96 + f 97 + f 98 + f 99 + f 100 + f 101 + f 102 + f 103 + f 104 + f 105 + f 106 + f 107 + f 108 + f 109 + f 110 + f 111 + f 112 + f 113 + f 114 + f 115 + f 116 + f 117 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 10882727 ∧ (∑ j ∈ source.E, j.q) = 4969732191 ∧ (∑ j ∈ source.E, j.v) = 1797070675 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1, row30.1, row31.1, row32.1, row33.1, row34.1, row35.1, row36.1, row37.1, row38.1, row39.1, row40.1, row41.1, row42.1, row43.1, row44.1, row45.1, row46.1, row47.1, row48.1, row49.1, row50.1, row51.1, row52.1, row53.1, row54.1, row55.1, row56.1, row57.1, row58.1, row59.1, row60.1, row61.1, row62.1, row63.1, row64.1, row65.1, row66.1, row67.1, row68.1, row69.1, row70.1, row71.1, row72.1, row73.1, row74.1, row75.1, row76.1, row77.1, row78.1, row79.1, row80.1, row81.1, row82.1, row83.1, row84.1, row85.1, row86.1, row87.1, row88.1, row89.1, row90.1, row91.1, row92.1, row93.1, row94.1, row95.1, row96.1, row97.1, row98.1, row99.1, row100.1, row101.1, row102.1, row103.1, row104.1, row105.1, row106.1, row107.1, row108.1, row109.1, row110.1, row111.1, row112.1, row113.1, row114.1, row115.1, row116.1, row117.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1, row30.2.1, row31.2.1, row32.2.1, row33.2.1, row34.2.1, row35.2.1, row36.2.1, row37.2.1, row38.2.1, row39.2.1, row40.2.1, row41.2.1, row42.2.1, row43.2.1, row44.2.1, row45.2.1, row46.2.1, row47.2.1, row48.2.1, row49.2.1, row50.2.1, row51.2.1, row52.2.1, row53.2.1, row54.2.1, row55.2.1, row56.2.1, row57.2.1, row58.2.1, row59.2.1, row60.2.1, row61.2.1, row62.2.1, row63.2.1, row64.2.1, row65.2.1, row66.2.1, row67.2.1, row68.2.1, row69.2.1, row70.2.1, row71.2.1, row72.2.1, row73.2.1, row74.2.1, row75.2.1, row76.2.1, row77.2.1, row78.2.1, row79.2.1, row80.2.1, row81.2.1, row82.2.1, row83.2.1, row84.2.1, row85.2.1, row86.2.1, row87.2.1, row88.2.1, row89.2.1, row90.2.1, row91.2.1, row92.2.1, row93.2.1, row94.2.1, row95.2.1, row96.2.1, row97.2.1, row98.2.1, row99.2.1, row100.2.1, row101.2.1, row102.2.1, row103.2.1, row104.2.1, row105.2.1, row106.2.1, row107.2.1, row108.2.1, row109.2.1, row110.2.1, row111.2.1, row112.2.1, row113.2.1, row114.2.1, row115.2.1, row116.2.1, row117.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2, row30.2.2, row31.2.2, row32.2.2, row33.2.2, row34.2.2, row35.2.2, row36.2.2, row37.2.2, row38.2.2, row39.2.2, row40.2.2, row41.2.2, row42.2.2, row43.2.2, row44.2.2, row45.2.2, row46.2.2, row47.2.2, row48.2.2, row49.2.2, row50.2.2, row51.2.2, row52.2.2, row53.2.2, row54.2.2, row55.2.2, row56.2.2, row57.2.2, row58.2.2, row59.2.2, row60.2.2, row61.2.2, row62.2.2, row63.2.2, row64.2.2, row65.2.2, row66.2.2, row67.2.2, row68.2.2, row69.2.2, row70.2.2, row71.2.2, row72.2.2, row73.2.2, row74.2.2, row75.2.2, row76.2.2, row77.2.2, row78.2.2, row79.2.2, row80.2.2, row81.2.2, row82.2.2, row83.2.2, row84.2.2, row85.2.2, row86.2.2, row87.2.2, row88.2.2, row89.2.2, row90.2.2, row91.2.2, row92.2.2, row93.2.2, row94.2.2, row95.2.2, row96.2.2, row97.2.2, row98.2.2, row99.2.2, row100.2.2, row101.2.2, row102.2.2, row103.2.2, row104.2.2, row105.2.2, row106.2.2, row107.2.2, row108.2.2, row109.2.2, row110.2.2, row111.2.2, row112.2.2, row113.2.2, row114.2.2, row115.2.2, row116.2.2, row117.2.2]
end Koala7000.ScalarCore
