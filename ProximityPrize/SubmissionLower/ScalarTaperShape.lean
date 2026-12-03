import ProximityPrize.SubmissionLower.Z6969Pack0795
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false
namespace Koala6971.ScalarTaper
open CJ1 (total total_eq_sum)
open CJ0 (Jet blockRows blockCols blockMatrix)
open scoped BigOperators
def cut (q : ℕ) := 26 - (q-76)/2
def source : CJ0.Source := {R6970Scalar84Rank.source with
  E := R6970Scalar84Rank.source.E.filter fun j => j.b+j.c ≤ cut j.q}

theorem rank_le_old (q u : ℕ) :
    (blockMatrix source q ((u : ℤ)-26)).rank ≤
       (blockMatrix R6970Scalar84Rank.source q ((u : ℤ)-26)).rank := by
  let incl (x : ↥(blockCols source q ((u : ℤ)-26))) :
      ↥(blockCols R6970Scalar84Rank.source q ((u : ℤ)-26)) :=
    ⟨x.val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).1, (Finset.mem_filter.mp x.property).2⟩⟩
  have he : blockMatrix source q ((u : ℤ)-26) =
      (blockMatrix R6970Scalar84Rank.source q ((u : ℤ)-26)).submatrix id incl := rfl
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _
def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 88
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 26)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (27 - (u+b)) / 2
def colHi (q b : ℕ) := min (cut q+1-b) (min 12 (min (q-b+1) ((26-b)/2+1)))
def colLen (q u b : ℕ) := colHi q b - colLo u b
abbrev Row (q u : ℕ) := (h : Fin (q+1)) × Fin (rowLen q u h)
abbrev Col (q u : ℕ) := (b : Fin (min q 26 + 1)) × Fin (colLen q u b)
def rowAt (q u h i : ℕ) : CJ0.Jet :=
  let d := rowLo q u h + i
  ⟨q - (h+d), d, h⟩
def rowJet (q u : ℕ) (r : Row q u) : CJ0.Jet := rowAt q u r.1 r.2
def colAt (q u b i : ℕ) : CJ0.Jet :=
  let c := colLo u b + i
  ⟨c, b, q - (b+c)⟩
def colJet (q u : ℕ) (s : Col q u) : CJ0.Jet := colAt q u s.1 s.2
def packet (q u : ℕ) : Matrix (Row q u) (Col q u) (ZMod CJ0.p) :=
  fun r s => CJ0.blockEntry (rowJet q u r) (colJet q u s)
def rows (q u : ℕ) := total (rowLen q u) (q+1)
def cols (q u : ℕ) := total (colLen q u) (min q 26 + 1)
def nominal (q u : ℕ) := min (rows q u) (cols q u)
private theorem row_bounds (q u c d h : ℕ)
    (hr : (⟨c,d,h⟩ : Jet) ∈ blockRows 62 q ((u : ℤ)-26)) :
    h < q+1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q-(h+d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega
private theorem col_bounds (q u c b a : ℕ)
    (hs : (⟨c,b,a⟩ : Jet) ∈ blockCols source q ((u : ℤ)-26)) :
    b < min q 26 + 1 ∧ colLo u b ≤ c ∧ c < colHi q b ∧ q-(b+c) = a := by
  obtain ⟨hE,hq,hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase,hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c,b,a⟩ : Jet) ∈ CJ0.fullBox 84 26 11 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  unfold colLo colHi
  omega
private def rowIndex (q u : ℕ) :
    ↥(blockRows 62 q ((u : ℤ)-26)) → Row q u
  | ⟨⟨c,d,h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h,H.1⟩, ⟨d-rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private def colIndex (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ)-26)) → Col q u
  | ⟨⟨c,b,a⟩, hs⟩ =>
    let H := col_bounds q u c b a hs
    ⟨⟨b,H.1⟩, ⟨c-colLo u b, by
      change c - colLo u b < colHi q b - colLo u b
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 62 q ((u : ℤ)-26))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c,d,h⟩,hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q-(h+(rowLo q u h+(d-rowLo q u h))),rowLo q u h+(d-rowLo q u h),h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]
private theorem colJet_index (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ)-26))) :
    colJet q u (colIndex q u s) = s.val := by
  rcases s with ⟨⟨c,b,a⟩,hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds q u c b a hs
  change (⟨colLo u b+(c-colLo u b),b,q-(b+(colLo u b+(c-colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]
theorem block_rank_le (q u : ℕ) :
    (blockMatrix source q ((u : ℤ)-26)).rank ≤ (packet q u).rank := by
  have he : blockMatrix source q ((u : ℤ)-26) =
      (packet q u).submatrix (rowIndex q u) (colIndex q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJet q u (colIndex q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _
theorem card_row (q u : ℕ) : Fintype.card (Row q u) = rows q u := by
  simp only [Row, Fintype.card_sigma, Fintype.card_fin, rows, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
theorem card_col (q u : ℕ) : Fintype.card (Col q u) = cols q u := by
  simp only [Col, Fintype.card_sigma, Fintype.card_fin, cols, total_eq_sum,
    Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
theorem rank_le_nominal (q u : ℕ) : (packet q u).rank ≤ nominal q u := by
  exact le_min ((packet q u).rank_le_card_height.trans_eq (card_row q u))
    ((packet q u).rank_le_card_width.trans_eq (card_col q u))
def cutRowLen (q u t h : ℕ) :=
  min (rowLen q u h) (q+1-(h+t+rowLo q u h))

def cutColLen (q u t b : ℕ) :=
  min (colLen q u b) (t - colLo u b)

def cutRows (q u t : ℕ) := total (cutRowLen q u t) (q+1)
def cutCols (q u t : ℕ) := total (cutColLen q u t) (min q 26+1)

private theorem card_sigma_fin {n : ℕ} (f : ℕ → ℕ) :
    Fintype.card ((i : Fin n) × Fin (f i)) = total f n := by
  simp only [Fintype.card_sigma, Fintype.card_fin, total_eq_sum, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem card_cut_rows (q u t : ℕ) :
    Fintype.card {r : Row q u // t ≤ (rowJet q u r).c} ≤ cutRows q u t := by
  rw [cutRows, ← card_sigma_fin]
  let f (r : {r : Row q u // t ≤ (rowJet q u r).c}) : (i : Fin (q+1)) × Fin (cutRowLen q u t i) :=
    ⟨r.val.fst, ⟨r.val.snd, by
      apply lt_min r.val.snd.isLt
      have h := r.property
      change t ≤ q - (r.val.fst.val + (rowLo q u r.val.fst + r.val.snd.val)) at h
      have hi := r.val.snd.isLt
      have hd := r.val.fst.isLt
      unfold rowLen rowHi at hi
      omega⟩⟩
  apply Fintype.card_le_of_injective f
  intro ⟨⟨i,k⟩, hi⟩ ⟨⟨j,l⟩, hj⟩ h
  have h₁ : i = j := congrArg Sigma.fst h
  subst j
  have h₂ := (Sigma.mk.inj_iff.mp h).2
  have h₃ : k.val = l.val := congrArg (fun z : Fin (cutRowLen q u t i) => z.val) (eq_of_heq h₂)
  have h₄ : k = l := Fin.ext h₃
  subst l
  rfl

private theorem card_cut_cols (q u t : ℕ) :
    Fintype.card {s : Col q u // (colJet q u s).c < t} ≤ cutCols q u t := by
  rw [cutCols, ← card_sigma_fin]
  let f (s : {s : Col q u // (colJet q u s).c < t}) :
      (i : Fin (min q 26+1)) × Fin (cutColLen q u t i) :=
    ⟨s.val.fst, ⟨s.val.snd, by
      apply lt_min s.val.snd.isLt
      have hs := s.property
      change colLo u s.val.fst + s.val.snd.val < t at hs
      omega⟩⟩
  apply Fintype.card_le_of_injective f
  intro ⟨⟨i,k⟩, hi⟩ ⟨⟨j,l⟩, hj⟩ h
  have h₁ : i = j := congrArg Sigma.fst h
  subst j
  have h₂ := (Sigma.mk.inj_iff.mp h).2
  have h₃ : k.val = l.val := congrArg (fun z : Fin (cutColLen q u t i) => z.val) (eq_of_heq h₂)
  have h₄ : k = l := Fin.ext h₃
  subst l
  rfl

theorem rank_le_cut (q u t : ℕ) : (packet q u).rank ≤ cutRows q u t + cutCols q u t := by
  apply (Beyond70Hall.rank_cut (packet q u) (fun r => t ≤ (rowJet q u r).c)
    (fun s => (colJet q u s).c < t) ?_).trans
    (Nat.add_le_add (card_cut_rows q u t) (card_cut_cols q u t))
  intro i j hi hj
  have h : ¬ (colJet q u j).c ≤ (rowJet q u i).c := by
    omega
  simp [packet, CJ0.blockEntry, h]


open CJ0 (ShapeOK mem_fullBox fullBox Surplus SilentTail RankCertificate)
open Finset
theorem native_shape : ShapeOK source := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro j hj
    exact R6970Scalar84Rank.native_shape.support j (Finset.mem_filter.mp hj).1
  · intro j hj hp
    obtain ⟨hm,hcut⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨R6970Scalar84Rank.native_shape.lower j hm hp, ?_⟩
    change j.b+j.c ≤ cut ((j.a-1)+j.b+j.c)
    change j.b+j.c ≤ cut (j.a+j.b+j.c) at hcut
    unfold cut at *
    omega
private def runLength (c b : ℕ) := min 84 (129-2*(b+c)) - (b+c) + 1
private def bRange (c : ℕ) := range (26 - 2*c + 1)
private theorem explicit_box : source.E = (range 12).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c,b,a⟩ := x
  change (⟨c,b,a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 84 26 11).filter
       fun j => j.b+j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega
private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b+c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b+2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 12, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 12, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 12, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 1928 ∧ totalRow 0 = 92155 ∧ indexRow 0 = 23232 := by decide +kernel
private theorem row1 : countRow 1 = 1791 ∧ totalRow 1 = 85907 ∧ indexRow 1 = 23671 := by decide +kernel
private theorem row2 : countRow 2 = 1652 ∧ totalRow 2 = 79477 ∧ indexRow 2 = 23725 := by decide +kernel
private theorem row3 : countRow 3 = 1511 ∧ totalRow 3 = 72863 ∧ indexRow 3 = 23396 := by decide +kernel
private theorem row4 : countRow 4 = 1368 ∧ totalRow 4 = 66063 ∧ indexRow 4 = 22686 := by decide +kernel
private theorem row5 : countRow 5 = 1224 ∧ totalRow 5 = 59160 ∧ indexRow 5 = 21624 := by decide +kernel
private theorem row6 : countRow 6 = 1080 ∧ totalRow 6 = 52240 ∧ indexRow 6 = 20240 := by decide +kernel
private theorem row7 : countRow 7 = 936 ∧ totalRow 7 = 45305 ∧ indexRow 7 = 18538 := by decide +kernel
private theorem row8 : countRow 8 = 792 ∧ totalRow 8 = 38357 ∧ indexRow 8 = 16522 := by decide +kernel
private theorem row9 : countRow 9 = 648 ∧ totalRow 9 = 31398 ∧ indexRow 9 = 14196 := by decide +kernel
private theorem row10 : countRow 10 = 504 ∧ totalRow 10 = 24430 ∧ indexRow 10 = 11564 := by decide +kernel
private theorem row11 : countRow 11 = 360 ∧ totalRow 11 = 17455 ∧ indexRow 11 = 8630 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 12, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 13794 ∧ (∑ j ∈ source.E, j.q) = 664810 ∧ (∑ j ∈ source.E, j.v) = 228024 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2]


end Koala6971.ScalarTaper
