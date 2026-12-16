import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.DdA3

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Core rank-witness & Hall-cut infrastructure for the trimmed 69.88 order-two scalar source
(`m = 77, B = 105, J = 32, C = 14`, constant cap). -/

namespace Koala6978.ScalarCore
open CJ1 (Block total total_eq_sum entryZ fastChoose right_witness)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨77, 105, 32, 14, CJ0.fullBox 105 32 14⟩
def cut (q : ℕ) := min 32 (79 - q / 2)
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q ∧ (j.c ≤ 10 ∨ j.b + 2*j.c ≤ 31)}

theorem rank_le_full (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 32)).rank ≤
      (blockMatrix fullSource q ((u : ℤ) - 32)).rank := by
  let incl (x : ↥(blockCols source q ((u : ℤ) - 32))) :
      ↥(blockCols fullSource q ((u : ℤ) - 32)) :=
    ⟨x.val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).1, (Finset.mem_filter.mp x.property).2⟩⟩
  have he : blockMatrix source q ((u : ℤ) - 32) =
      (blockMatrix fullSource q ((u : ℤ) - 32)).submatrix id incl := rfl
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 109
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 32)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (33 - (u + b)) / 2
def colHiFull (q b : ℕ) := min 15 (min (q - b + 1) ((32 - b) / 2 + 1))
def colLenFull (q u b : ℕ) := colHiFull q b - colLo u b
def colHiCut (q b : ℕ) := min (if b ≤ 10 then (31-b)/2+1 else 15) (min (cut q + 1 - b) (min 15 (min (q - b + 1) ((32 - b) / 2 + 1))))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColFull (q u : ℕ) := (b : Fin (min q 32 + 1)) × Fin (colLenFull q u b)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 32 + 1)) × Fin (colLenCut q u b)

def rowAt (q u h i : ℕ) : CJ0.Jet :=
  let d := rowLo q u h + i
  ⟨q - (h + d), d, h⟩
def rowJet (q u : ℕ) (r : Row q u) : CJ0.Jet := rowAt q u r.1 r.2
def colAt (q u b i : ℕ) : CJ0.Jet :=
  let c := colLo u b + i
  ⟨c, b, q - (b + c)⟩
def colJetFull (q u : ℕ) (s : ColFull q u) : CJ0.Jet := colAt q u s.1 s.2
def colJetCut (q u : ℕ) (s : ColCut q u) : CJ0.Jet := colAt q u s.1 s.2

def packetFull (q u : ℕ) : Matrix (Row q u) (ColFull q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJetFull q u s)
def packetCut (q u : ℕ) : Matrix (Row q u) (ColCut q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJetCut q u s)

def rows (q u : ℕ) := total (rowLen q u) (q + 1)
def colsFull (q u : ℕ) := total (colLenFull q u) (min q 32 + 1)
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 32 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

def outer (onRows : Bool) (q : ℕ) := if onRows then q + 1 else min q 32 + 1
def fiber (onRows : Bool) (q u : ℕ) := if onRows then rowLen q u else colLenCut q u
abbrev Axis (onRows : Bool) (q u : ℕ) :=
  (i : Fin (outer onRows q)) × Fin (fiber onRows q u i)
def orientedEntry (onRows : Bool) (q u i k b t : ℕ) : ℤ :=
  if onRows then entryZ (rowAt q u b t) (colAt q u i k)
  else entryZ (rowAt q u i k) (colAt q u b t)
def dot (q u : ℕ) (z : Block) (j i k : ℕ) : ℤ :=
  total (fun b => total (fun t =>
    let w := z.coeff j b t
    if w = 0 then 0 else orientedEntry z.bank.onRows q u i k b t * (w : ℤ))
    (fiber z.bank.onRows q u b)) (outer z.bank.onRows q)
def Dots (q u : ℕ) (z : Block) : Prop :=
  ∀ j < z.free.length, ∀ i < outer (!z.bank.onRows) q,
    ∀ k < fiber (!z.bank.onRows) q u i, dot q u z j i k % (CJ0.p : ℤ) = 0
def VectorDots (q u : ℕ) (z : Block) (j : ℕ) : Prop :=
  ∀ i < outer (!z.bank.onRows) q,
    ∀ k < fiber (!z.bank.onRows) q u i, dot q u z j i k % (CJ0.p : ℤ) = 0

private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 77 q ((u : ℤ) - 32)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_full (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols fullSource q ((u : ℤ) - 32)) :
    b < min q 32 + 1 ∧ colLo u b ≤ c ∧ c < colHiFull q b ∧ q - (b + c) = a := by
  change (⟨c, b, a⟩ : Jet) ∈ (CJ0.fullBox 105 32 14).filter _ at hs
  rw [Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hs
  unfold colLo colHiFull
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 32)) :
    b < min q 32 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 105 32 14 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  split <;> omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 77 q ((u : ℤ) - 32)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexFull (q u : ℕ) :
    ↥(blockCols fullSource q ((u : ℤ) - 32)) → ColFull q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_full q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiFull q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 32)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 77 q ((u : ℤ) - 32))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_full (q u : ℕ) (s : ↥(blockCols fullSource q ((u : ℤ) - 32))) :
    colJetFull q u (colIndexFull q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_full q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 32))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_full (q u : ℕ) :
    (blockMatrix fullSource q ((u : ℤ) - 32)).rank ≤ (packetFull q u).rank := by
  have he : blockMatrix fullSource q ((u : ℤ) - 32) =
      (packetFull q u).submatrix (rowIndex q u) (colIndexFull q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJetFull q u (colIndexFull q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index_full q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 32)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 32) =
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

theorem card_col_full (q u : ℕ) : Fintype.card (ColFull q u) = colsFull q u := by
  simp only [ColFull, Fintype.card_sigma, Fintype.card_fin, colsFull, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem card_col_cut (q u : ℕ) : Fintype.card (ColCut q u) = colsCut q u := by
  simp only [ColCut, Fintype.card_sigma, Fintype.card_fin, colsCut, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

theorem rank_le_nominal_cut (q u : ℕ) : (packetCut q u).rank ≤ nominalCut q u :=
  le_min ((packetCut q u).rank_le_card_height.trans_eq (card_row q u))
    ((packetCut q u).rank_le_card_width.trans_eq (card_col_cut q u))

def cutRowLen (q u t h : ℕ) :=
  min (rowLen q u h) (q + 1 - (h + t + rowLo q u h))
def cutColLen (q u t b : ℕ) :=
  min (colLenCut q u b) (t - colLo u b)
def cutRows (q u t : ℕ) := total (cutRowLen q u t) (q + 1)
def cutCols (q u t : ℕ) := total (cutColLen q u t) (min q 32 + 1)

private theorem card_sigma_fin {n : ℕ} (f : ℕ → ℕ) :
    Fintype.card ((i : Fin n) × Fin (f i)) = total f n := by
  simp only [Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem card_cut_rows (q u t : ℕ) :
    Fintype.card {r : Row q u // t ≤ (rowJet q u r).c} ≤ cutRows q u t := by
  rw [cutRows, ← card_sigma_fin]
  let f (r : {r : Row q u // t ≤ (rowJet q u r).c}) : (i : Fin (q + 1)) × Fin (cutRowLen q u t i) :=
    ⟨r.val.fst, ⟨r.val.snd, by
      apply lt_min r.val.snd.isLt
      have h := r.property
      change t ≤ q - (r.val.fst.val + (rowLo q u r.val.fst + r.val.snd.val)) at h
      have hi := r.val.snd.isLt
      have hd := r.val.fst.isLt
      unfold rowLen rowHi at hi
      omega⟩⟩
  apply Fintype.card_le_of_injective f
  intro ⟨⟨i, k⟩, hi⟩ ⟨⟨j, l⟩, hj⟩ h
  have h₁ : i = j := congrArg Sigma.fst h
  subst j
  have h₂ := (Sigma.mk.inj_iff.mp h).2
  have h₃ : k.val = l.val := congrArg (fun z : Fin (cutRowLen q u t i) => z.val) (eq_of_heq h₂)
  have h₄ : k = l := Fin.ext h₃
  subst l
  rfl

private theorem card_cut_cols (q u t : ℕ) :
    Fintype.card {s : ColCut q u // (colJetCut q u s).c < t} ≤ cutCols q u t := by
  rw [cutCols, ← card_sigma_fin]
  let f (s : {s : ColCut q u // (colJetCut q u s).c < t}) :
      (i : Fin (min q 32 + 1)) × Fin (cutColLen q u t i) :=
    ⟨s.val.fst, ⟨s.val.snd, by
      apply lt_min s.val.snd.isLt
      have hs := s.property
      change colLo u s.val.fst + s.val.snd.val < t at hs
      omega⟩⟩
  apply Fintype.card_le_of_injective f
  intro ⟨⟨i, k⟩, hi⟩ ⟨⟨j, l⟩, hj⟩ h
  have h₁ : i = j := congrArg Sigma.fst h
  subst j
  have h₂ := (Sigma.mk.inj_iff.mp h).2
  have h₃ : k.val = l.val := congrArg (fun z : Fin (cutColLen q u t i) => z.val) (eq_of_heq h₂)
  have h₄ : k = l := Fin.ext h₃
  subst l
  rfl

theorem rank_le_cut (q u t : ℕ) : (packetCut q u).rank ≤ cutRows q u t + cutCols q u t := by
  apply (Beyond70Hall.rank_cut (packetCut q u) (fun r => t ≤ (rowJet q u r).c)
    (fun s => (colJetCut q u s).c < t) ?_).trans
    (Nat.add_le_add (card_cut_rows q u t) (card_cut_cols q u t))
  intro i j hi hj
  have h : ¬ (colJetCut q u j).c ≤ (rowJet q u i).c := by omega
  simp [packetCut, CJ0.blockEntry, h]

theorem full_shape : ShapeOK fullSource := by
  have hmem := mem_fullBox (B := 105) (J := 32) (C := 14) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 105
  unfold Jet.q at hq
  omega

theorem native_shape : ShapeOK source := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro j hj
    exact full_shape.support j (Finset.mem_filter.mp hj).1
  · intro j hj hp
    obtain ⟨hm, hcut⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨full_shape.lower j hm hp, ?_, hcut.2⟩
    replace hcut := hcut.1
    change j.b + j.c ≤ cut ((j.a - 1) + j.b + j.c)
    change j.b + j.c ≤ cut (j.a + j.b + j.c) at hcut
    unfold cut at *
    omega

private def runLength (c b : ℕ) := min 105 (159 - 2 * (b + c)) + 1 - (b + c)
private def bRange (c : ℕ) := range ((if c ≤ 10 then 32 else 31) - 2*c + 1)
private theorem explicit_box : source.E = (range 15).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 105 32 14).filter
       fun j => j.b + j.c ≤ cut j.q ∧ (j.c ≤ 10 ∨ j.b + 2*j.c ≤ 31)) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  split <;> omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 15, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 15, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 15, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 2940 ∧ totalRow 0 = 175134 ∧ indexRow 0 = 43608 := by decide +kernel
private theorem row1 : countRow 1 = 2770 ∧ totalRow 1 = 165505 ∧ indexRow 1 = 44330 := by decide +kernel
private theorem row2 : countRow 2 = 2598 ∧ totalRow 2 = 155652 ∧ indexRow 2 = 44574 := by decide +kernel
private theorem row3 : countRow 3 = 2424 ∧ totalRow 3 = 145573 ∧ indexRow 3 = 44342 := by decide +kernel
private theorem row4 : countRow 4 = 2248 ∧ totalRow 4 = 135266 ∧ indexRow 4 = 43636 := by decide +kernel
private theorem row5 : countRow 5 = 2070 ∧ totalRow 5 = 124729 ∧ indexRow 5 = 42458 := by decide +kernel
private theorem row6 : countRow 6 = 1890 ∧ totalRow 6 = 113960 ∧ indexRow 6 = 40810 := by decide +kernel
private theorem row7 : countRow 7 = 1710 ∧ totalRow 7 = 103170 ∧ indexRow 7 = 38760 := by decide +kernel
private theorem row8 : countRow 8 = 1530 ∧ totalRow 8 = 92361 ∧ indexRow 8 = 36312 := by decide +kernel
private theorem row9 : countRow 9 = 1350 ∧ totalRow 9 = 81535 ∧ indexRow 9 = 33470 := by decide +kernel
private theorem row10 : countRow 10 = 1170 ∧ totalRow 10 = 70694 ∧ indexRow 10 = 30238 := by decide +kernel
private theorem row11 : countRow 11 = 905 ∧ totalRow 11 = 54485 ∧ indexRow 11 = 23900 := by decide +kernel
private theorem row12 : countRow 12 = 724 ∧ totalRow 12 = 43600 ∧ indexRow 12 = 19868 := by decide +kernel
private theorem row13 : countRow 13 = 543 ∧ totalRow 13 = 32707 ∧ indexRow 13 = 15458 := by decide +kernel
private theorem row14 : countRow 14 = 362 ∧ totalRow 14 = 21808 ∧ indexRow 14 = 10674 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 15, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 25234 ∧ (∑ j ∈ source.E, j.q) = 1516179 ∧ (∑ j ∈ source.E, j.v) = 512438 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1, row13.1, row14.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1, row13.2.1, row14.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2, row13.2.2, row14.2.2]
end Koala6978.ScalarCore
