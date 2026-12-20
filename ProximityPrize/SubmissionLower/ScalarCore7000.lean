import ProximityPrize.SubmissionLower.HallCut
import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false



namespace Koala7000.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨146, 198, 63, 29, CJ0.fullBox 198 63 29⟩
def cut (_q : ℕ) := 63
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 209
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 63)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (64 - (u + b)) / 2
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 30 (min (q - b + 1) ((63 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 63 + 1)) × Fin (colLenCut q u b)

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
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 63 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 146 q ((u : ℤ) - 63)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 63)) :
    b < min q 63 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 198 63 29 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 146 q ((u : ℤ) - 63)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 63)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 146 q ((u : ℤ) - 63))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 63))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 63)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 63) =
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
  have hmem := mem_fullBox (B := 198) (J := 63) (C := 29) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 198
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

private def runLength (c b : ℕ) := 198 - (b + c) + 1
private def bRange (c : ℕ) := range (63 - 2*c + 1)
private theorem explicit_box : source.E = (range 30).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 198 63 29).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 30, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 30, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 30, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 10720 ∧ totalRow 0 = 1219200 ∧ indexRow 0 = 315840 := by decide +kernel
private theorem row1 : countRow 1 = 10385 ∧ totalRow 1 = 1181751 ∧ indexRow 1 = 317657 := by decide +kernel
private theorem row2 : countRow 2 = 10050 ∧ totalRow 2 = 1144240 ∧ indexRow 2 = 318680 := by decide +kernel
private theorem row3 : countRow 3 = 9715 ∧ totalRow 3 = 1106669 ∧ indexRow 3 = 318913 := by decide +kernel
private theorem row4 : countRow 4 = 9380 ∧ totalRow 4 = 1069040 ∧ indexRow 4 = 318360 := by decide +kernel
private theorem row5 : countRow 5 = 9045 ∧ totalRow 5 = 1031355 ∧ indexRow 5 = 317025 := by decide +kernel
private theorem row6 : countRow 6 = 8710 ∧ totalRow 6 = 993616 ∧ indexRow 6 = 314912 := by decide +kernel
private theorem row7 : countRow 7 = 8375 ∧ totalRow 7 = 955825 ∧ indexRow 7 = 312025 := by decide +kernel
private theorem row8 : countRow 8 = 8040 ∧ totalRow 8 = 917984 ∧ indexRow 8 = 308368 := by decide +kernel
private theorem row9 : countRow 9 = 7705 ∧ totalRow 9 = 880095 ∧ indexRow 9 = 303945 := by decide +kernel
private theorem row10 : countRow 10 = 7370 ∧ totalRow 10 = 842160 ∧ indexRow 10 = 298760 := by decide +kernel
private theorem row11 : countRow 11 = 7035 ∧ totalRow 11 = 804181 ∧ indexRow 11 = 292817 := by decide +kernel
private theorem row12 : countRow 12 = 6700 ∧ totalRow 12 = 766160 ∧ indexRow 12 = 286120 := by decide +kernel
private theorem row13 : countRow 13 = 6365 ∧ totalRow 13 = 728099 ∧ indexRow 13 = 278673 := by decide +kernel
private theorem row14 : countRow 14 = 6030 ∧ totalRow 14 = 690000 ∧ indexRow 14 = 270480 := by decide +kernel
private theorem row15 : countRow 15 = 5695 ∧ totalRow 15 = 651865 ∧ indexRow 15 = 261545 := by decide +kernel
private theorem row16 : countRow 16 = 5360 ∧ totalRow 16 = 613696 ∧ indexRow 16 = 251872 := by decide +kernel
private theorem row17 : countRow 17 = 5025 ∧ totalRow 17 = 575495 ∧ indexRow 17 = 241465 := by decide +kernel
private theorem row18 : countRow 18 = 4690 ∧ totalRow 18 = 537264 ∧ indexRow 18 = 230328 := by decide +kernel
private theorem row19 : countRow 19 = 4355 ∧ totalRow 19 = 499005 ∧ indexRow 19 = 218465 := by decide +kernel
private theorem row20 : countRow 20 = 4020 ∧ totalRow 20 = 460720 ∧ indexRow 20 = 205880 := by decide +kernel
private theorem row21 : countRow 21 = 3685 ∧ totalRow 21 = 422411 ∧ indexRow 21 = 192577 := by decide +kernel
private theorem row22 : countRow 22 = 3350 ∧ totalRow 22 = 384080 ∧ indexRow 22 = 178560 := by decide +kernel
private theorem row23 : countRow 23 = 3015 ∧ totalRow 23 = 345729 ∧ indexRow 23 = 163833 := by decide +kernel
private theorem row24 : countRow 24 = 2680 ∧ totalRow 24 = 307360 ∧ indexRow 24 = 148400 := by decide +kernel
private theorem row25 : countRow 25 = 2345 ∧ totalRow 25 = 268975 ∧ indexRow 25 = 132265 := by decide +kernel
private theorem row26 : countRow 26 = 2010 ∧ totalRow 26 = 230576 ∧ indexRow 26 = 115432 := by decide +kernel
private theorem row27 : countRow 27 = 1675 ∧ totalRow 27 = 192165 ∧ indexRow 27 = 97905 := by decide +kernel
private theorem row28 : countRow 28 = 1340 ∧ totalRow 28 = 153744 ∧ indexRow 28 = 79688 := by decide +kernel
private theorem row29 : countRow 29 = 1005 ∧ totalRow 29 = 115315 ∧ indexRow 29 = 60785 := by decide +kernel

private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 30, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 175875 ∧ (∑ j ∈ source.E, j.q) = 20088775 ∧ (∑ j ∈ source.E, j.v) = 7151575 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1, row15.1, row16.1, row17.1, row18.1, row19.1, row20.1, row21.1, row22.1, row23.1, row24.1, row25.1, row26.1, row27.1, row28.1, row29.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1, row15.2.1, row16.2.1, row17.2.1, row18.2.1, row19.2.1, row20.2.1, row21.2.1, row22.2.1, row23.2.1, row24.2.1, row25.2.1, row26.2.1, row27.2.1, row28.2.1, row29.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2, row15.2.2, row16.2.2, row17.2.2, row18.2.2, row19.2.2, row20.2.2, row21.2.2, row22.2.2, row23.2.2, row24.2.2, row25.2.2, row26.2.2, row27.2.2, row28.2.2, row29.2.2]
end Koala7000.ScalarCore

namespace Koala7000.ScalarCore

open CJ0 (Jet blockEntry)
open CJ1 (total total_eq_sum)
open scoped BigOperators
open Finset

def rowCoverLen (q u t a : ℕ) : ℕ :=
  min (rowLen q u a) (q + 1 - (a + rowLo q u a + t))

def colCoverLen (q u t b : ℕ) : ℕ :=
  min (colLenCut q u b) (t - colLo u b)

theorem card_cover_rows (q u t : ℕ) (ht : 0 < t) :
    ((univ : Finset (Row q u)).filter
        (fun r => t ≤ (rowJet q u r).c)).card
      = total (rowCoverLen q u t) (q + 1) := by
  classical
  let lhs : Type := {r : Row q u // t ≤ (rowJet q u r).c}
  let rhs : Type := (a : Fin (q+1)) × Fin (rowCoverLen q u t a)
  have test (r : Row q u) : t ≤ (rowJet q u r).c ↔ r.2.val < rowCoverLen q u t r.1 := by
    unfold rowCoverLen
    change t ≤ q - (r.1.val + (rowLo q u r.1.val + r.2.val)) ↔ _
    have hi := r.2.isLt
    omega
  let e : lhs ≃ rhs :=
    { toFun := fun r => ⟨r.val.1, ⟨r.val.2, (test r.val).mp r.property⟩⟩
      invFun := fun r =>
        let i : Fin (rowLen q u r.1) :=
          ⟨r.2.val, r.2.isLt.trans_le (min_le_left _ _)⟩
        ⟨⟨r.1,i⟩, (test ⟨r.1,i⟩).mpr r.2.isLt⟩
      left_inv := by rintro ⟨⟨a,i⟩,h⟩; rfl
      right_inv := by rintro ⟨a,i⟩; rfl }
  calc
    _ = Fintype.card lhs := by rw [Fintype.card_of_subtype]; simp
    _ = Fintype.card rhs := Fintype.card_congr e
    _ = _ := by
      simp only [rhs, Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun a ha => by simp [Finset.mem_range.mp ha]

theorem card_cover_cols (q u t : ℕ) :
    ((univ : Finset (ColCut q u)).filter
        (fun c => (colJetCut q u c).c < t)).card
      = total (colCoverLen q u t) (min q 63 + 1) := by
  classical
  let lhs : Type := {c : ColCut q u // (colJetCut q u c).c < t}
  let rhs : Type := (b : Fin (min q 63 + 1)) × Fin (colCoverLen q u t b)
  have test (c : ColCut q u) :
      (colJetCut q u c).c < t ↔ c.2.val < colCoverLen q u t c.1 := by
    unfold colCoverLen
    change colLo u c.1.val + c.2.val < t ↔ _
    have hi := c.2.isLt
    omega
  let e : lhs ≃ rhs :=
    { toFun := fun c => ⟨c.val.1, ⟨c.val.2, (test c.val).mp c.property⟩⟩
      invFun := fun c =>
        let i : Fin (colLenCut q u c.1) :=
          ⟨c.2.val, c.2.isLt.trans_le (min_le_left _ _)⟩
        ⟨⟨c.1,i⟩, (test ⟨c.1,i⟩).mpr c.2.isLt⟩
      left_inv := by rintro ⟨⟨b,i⟩,h⟩; rfl
      right_inv := by rintro ⟨b,i⟩; rfl }
  calc
    _ = Fintype.card lhs := by rw [Fintype.card_of_subtype]; simp
    _ = Fintype.card rhs := Fintype.card_congr e
    _ = _ := by
      simp only [rhs, Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
      exact Finset.sum_congr rfl fun b hb => by simp [Finset.mem_range.mp hb]

def coverPrice (q u t : ℕ) : ℕ :=
  total (rowCoverLen q u t) (q + 1) + total (colCoverLen q u t) (min q 63 + 1)

theorem rank_le_coverPrice (q u t : ℕ) (ht : 0 < t) :
    (packetCut q u).rank ≤ coverPrice q u t := by
  classical
  let rows := (univ : Finset (Row q u)).filter (fun r => t ≤ (rowJet q u r).c)
  let cols := (univ : Finset (ColCut q u)).filter (fun c => (colJetCut q u c).c < t)
  have hz (r : Row q u) (c : ColCut q u) (hr : r ∉ rows) (hc : c ∉ cols) :
      packetCut q u r c = 0 := by
    have hm : ¬ (colJetCut q u c).c ≤ (rowJet q u r).c := by
      simp only [rows, cols, Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
      omega
    simp [packetCut, blockEntry, hm]
  have h := ProximityPrize.Scalar.rank_le_cover (packetCut q u) rows cols hz
  simpa only [rows, cols, card_cover_rows q u t ht, card_cover_cols, coverPrice] using h

end Koala7000.ScalarCore
