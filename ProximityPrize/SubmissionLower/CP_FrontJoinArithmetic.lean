import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.Beyond70Slice
import ProximityPrize.SubmissionLower.FrontBranch3
import ProximityPrize.Benchmark.TargetLower
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Z6970RankFourBank
import ProximityPrize.SubmissionLower.HighCore82258Pairs
import ProximityPrize.SubmissionLower.PortHighFinish
set_option Elab.async false

-- merge9 module Z6969Pack0795
section Merged_Z6969Pack0795

section ZMerged_Beyond70Hall
set_option Elab.async false

namespace Beyond70Hall

open scoped BigOperators

theorem rank_cut {F M N : Type*} [Field F] [Fintype M] [Fintype N]
    (A : Matrix M N F) (r : M → Prop) (c : N → Prop)
    [DecidablePred r] [DecidablePred c]
    (zero : ∀ i j, ¬ r i → ¬ c j → A i j = 0) :
    A.rank ≤ Fintype.card {i // r i} + Fintype.card {j // c j} := by
  classical
  let I := { i // r i } ⊕ { j // c j }
  let left : Matrix M I F := fun i k => Sum.elim
    (fun h : {i // r i} => if i = h.val then 1 else 0)
    (fun h : {j // c j} => if r i then 0 else A i h.val) k
  let right : Matrix I N F := fun k j => Sum.elim
    (fun h : {i // r i} => A h.val j)
    (fun h : {j // c j} => if h.val = j then 1 else 0) k
  have hprod : left * right = A := by
    ext i j
    change (left * right) i j = A i j
    rw [Matrix.mul_apply]
    dsimp only [I]
    rw [Fintype.sum_sum_type]
    simp only [left, right, Sum.elim_inl, Sum.elim_inr]
    have hrow : (∑ x : {i // r i}, if i = x.val then A x.val j else 0) =
        if r i then A i j else 0 := by
      split_ifs with hr
      · rw [Finset.sum_eq_single (⟨i, hr⟩ : {i // r i})]
        · simp
        · intro x _ hne
          have hx : i ≠ x.val := fun h => hne (Subtype.ext h.symm)
          simp [hx]
        · simp
      · apply Finset.sum_eq_zero
        intro x _
        have hx : i ≠ x.val := fun h => hr (h.symm ▸ x.property)
        simp [hx]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [hrow]
    by_cases hr : r i
    · simp [hr]
    · by_cases hc : c j
      · simp only [hr, ite_false, zero_add]
        rw [Finset.sum_eq_single (⟨j, hc⟩ : {j // c j})]
        · simp
        · intro x _ hne
          have hx : x.val ≠ j := fun h => hne (Subtype.ext h)
          simp [hx]
        · simp
      · simp only [hr, ite_false, zero_add, zero i j hr hc]
        apply Finset.sum_eq_zero
        intro x _
        have hx : x.val ≠ j := fun h => hc (h ▸ x.property)
        simp [hx]
  rw [← hprod]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa [I] using left.rank_le_card_width)

local instance : Fact (Nat.Prime CJ0.p) := ⟨KoalaBear.is_prime⟩


end Beyond70Hall

end ZMerged_Beyond70Hall

section ZMerged_R6970Scalar84RankRows
set_option Elab.async false

-- merged module R6970Scalar84RankDefs
section Merged_R6970Scalar84RankDefs

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace R6970Scalar84Rank
open CJ1 (Block total total_eq_sum entryZ)
open CJ0 (Jet blockRows blockCols blockMatrix)
open scoped BigOperators
def source : CJ0.Source := ⟨62,84,26,11,CJ0.fullBox 84 26 11⟩
def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 88
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 26)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (27 - (u+b)) / 2
def colHi (q b : ℕ) := min 12 (min (q-b+1) ((26-b)/2+1))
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
def outer (onRows : Bool) (q : ℕ) := if onRows then q+1 else min q 26+1
def fiber (onRows : Bool) (q u : ℕ) := if onRows then rowLen q u else colLen q u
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
  change (⟨c,b,a⟩ : Jet) ∈ (CJ0.fullBox 84 26 11).filter _ at hs
  rw [Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hs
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
open CJ1 (fastChoose right_witness)
open scoped BigOperators
local instance : Fact (Nat.Prime CJ0.p) := ⟨KoalaBear.is_prime⟩
def Guard (q u : ℕ) (z : Block) : Prop :=
  total (fiber z.bank.onRows q u) (outer z.bank.onRows q) ≤ z.cap + z.free.length ∧
  (∀ j : Fin z.free.length,
    z.free[j].1 < outer z.bank.onRows q ∧
    z.free[j].2 < fiber z.bank.onRows q u z.free[j].1) ∧
  ∀ j k : Fin z.free.length, z.coeff k z.free[j].1 z.free[j].2 = if j = k then 1 else 0
instance (q u : ℕ) (z : Block) : Decidable (Guard q u z) := by
  unfold Guard
  infer_instance
private theorem entryZ_cast (r c : CJ0.Jet) : (entryZ r c : ZMod CJ0.p) = CJ0.blockEntry r c := by
  unfold entryZ CJ0.blockEntry
  split <;> simp [fastChoose, ← Nat.choose_eq_descFactorial_div_factorial, *]
private def oriented (side : Bool) (q u : ℕ) :
    Matrix (Axis (!side) q u) (Axis side q u) (ZMod CJ0.p) :=
  fun r c => (orientedEntry side q u r.1 r.2 c.1 c.2 : ZMod CJ0.p)
private theorem oriented_rank (side : Bool) (q u : ℕ) :
    (oriented side q u).rank = (packet q u).rank := by
  cases side
  · have he : oriented false q u = packet q u := by
      ext r c
      exact entryZ_cast _ _
    rw [he]
    rfl
  · have he : oriented true q u = (packet q u).transpose := by
      ext r c
      exact entryZ_cast _ _
    rw [he]
    exact Matrix.rank_transpose _
private def vectors (q u : ℕ) (z : Block) :
    Matrix (Axis z.bank.onRows q u) (Fin z.free.length) (ZMod CJ0.p) :=
  fun c j => (z.coeff j c.1 c.2 : ZMod CJ0.p)
private theorem sum_axis {α : Type*} [AddCommMonoid α] (side : Bool) (q u : ℕ) (f : ℕ → ℕ → α) :
    (∑ x : Axis side q u, f x.1 x.2) =
      total (fun i => total (f i) (fiber side q u i)) (outer side q) := by
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, total_eq_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [total_eq_sum, ← Fin.sum_univ_eq_sum_range]
private theorem mul_eq_dot (q u : ℕ) (z : Block) (r : Axis (!z.bank.onRows) q u)
    (j : Fin z.free.length) :
    (oriented z.bank.onRows q u * vectors q u z) r j = (dot q u z j r.1 r.2 : ZMod CJ0.p) := by
  rw [Matrix.mul_apply, dot, ← sum_axis, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (orientedEntry z.bank.onRows q u r.1 r.2 c.1 c.2 : ZMod CJ0.p) * (z.coeff j c.1 c.2 : ZMod CJ0.p) = _
  by_cases hh : z.coeff j c.1 c.2 = 0 <;> simp [hh]
theorem rank_of_dots {q u : ℕ} {z : Block} (hg : Guard q u z) (hd : Dots q u z) :
    (packet q u).rank ≤ z.cap := by
  obtain ⟨hsize, hfree, hid⟩ := hg
  let f (j : Fin z.free.length) : Axis z.bank.onRows q u :=
    ⟨⟨z.free[j].1,(hfree j).1⟩, ⟨z.free[j].2,(hfree j).2⟩⟩
  have hm : oriented z.bank.onRows q u * vectors q u z = 0 := by
    ext r j
    rw [mul_eq_dot, Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (hd j j.isLt r.1 r.1.isLt r.2 r.2.isLt)
  have hi : (vectors q u z).submatrix f id = 1 := by
    ext j k
    change (z.coeff k z.free[j].1 z.free[j].2 : ZMod CJ0.p) = _
    rw [hid]
    by_cases h : j = k <;> simp [Matrix.one_apply, h]
  have hr := right_witness (oriented z.bank.onRows q u) (vectors q u z) f hm hi
  have hc (side : Bool) :
      Fintype.card (Axis side q u) = total (fiber side q u) (outer side q) := by
    cases side
    · exact card_col q u
    · exact card_row q u
  rw [hc, oriented_rank] at hr
  exact Nat.le_of_add_le_add_right (hr.trans hsize)

namespace Fast
open CJ1 (Block total)
open CJ6.Packed
def point (row : Bool) (q u i k : ℕ) : CJ0.Jet := if row then rowAt q u i k else colAt q u i k
def inputs (q u : ℕ) (z : Block) (j : ℕ) : List Input :=
  axisList (outer z.bank.onRows q) (fiber z.bank.onRows q u)
    (fun i k => (point z.bank.onRows q u i k, z.coeff j i k))
def outputs (q u : ℕ) (z : Block) : List CJ0.Jet :=
  axisList (outer (!z.bank.onRows) q) (fiber (!z.bank.onRows) q u) (point (!z.bank.onRows) q u)
private theorem dot_eq (q u : ℕ) (z : Block) (j i k : ℕ) :
    dot q u z j i k = ((inputs q u z j).map (intTerm z.bank.onRows (point (!z.bank.onRows) q u i k))).sum := by
  rw [inputs, CJ6.Packed.sum_axis, dot]
  congr 1
  funext b
  congr 1
  funext t
  by_cases h : z.coeff j b t = 0
  · simp [h, intTerm]
  · cases hs : z.bank.onRows <;> simp [h, intTerm, point, orientedEntry]
theorem vector {q u : ℕ} {z : Block} {j : ℕ} (bands : List Band) (bs : List Bucket)
    (hi : (inputs q u z j).all (fun v => v.1.q == q) = true)
    (hc : (outputs q u z).all (covers z.bank.onRows q bands) = true)
    (hp : pack z.bank.onRows q (inputs q u z j) = bs)
    (hb : bands.all (checkBand z.bank.onRows bs) = true) : VectorDots q u z j := by
  intro i hᵢ k hₖ
  rw [dot_eq]
  subst bs
  apply int_sum_zero hi _ hb
  apply List.all_eq_true.mp hc
  exact mem_axis hᵢ hₖ

def vectorOK (q u : ℕ) (z : Block) (j : ℕ) (bands : List Band) : Bool :=
  let side := z.bank.onRows
  let xs := inputs q u z j
  xs.all (fun v => v.1.q == q) && (outputs q u z).all (covers side q bands) &&
    bands.all (checkBand side (pack side q xs))

theorem cell {q u : ℕ} {z : Block} (bands : List Band) (guard : Guard q u z)
    (cert : (List.range z.free.length).all (fun j => vectorOK q u z j bands) = true) :
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank ≤ z.cap := by
  apply (block_rank_le _ _).trans
  apply rank_of_dots guard
  intro j hj
  have h := List.all_eq_true.mp cert j (List.mem_range.mpr hj)
  simp only [vectorOK, Bool.and_eq_true] at h
  exact vector bands _ h.1.1 h.1.2 rfl h.2

def bands (xs : List (ℕ × ℕ × ℕ)) : List Band :=
  xs.map fun (a,lo,n) => (a, List.range' lo n)

end Fast

open CJ0 (ShapeOK mem_fullBox fullBox Surplus SilentTail RankCertificate)
open Finset

theorem native_shape : ShapeOK source := by
  have hmem := mem_fullBox (B := 84) (J := 26) (C := 11) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj hpos
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a-1 + j.b + j.c ≤ 84
  unfold Jet.q at hq
  omega
private def runLength (c b : ℕ) := 84 - (b+c) + 1
private def bRange (c : ℕ) := range (26 - 2*c + 1)
private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b+c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b+2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 12, countRow c := by
  simp only [source, fullBox, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 12, totalRow c := by
  simp only [source, fullBox, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 12, indexRow c := by
  simp only [source, fullBox, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 1944 ∧ totalRow 0 = 93465 ∧ indexRow 0 = 23634 := by decide +kernel
private theorem row1 : countRow 1 = 1800 ∧ totalRow 1 = 86650 ∧ indexRow 1 = 23900 := by decide +kernel
private theorem row2 : countRow 2 = 1656 ∧ totalRow 2 = 79810 ∧ indexRow 2 = 23828 := by decide +kernel
private theorem row3 : countRow 3 = 1512 ∧ totalRow 3 = 72947 ∧ indexRow 3 = 23422 := by decide +kernel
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
theorem moments : source.E.card = 13824 ∧ (∑ j ∈ source.E, j.q) = 667280 ∧ (∑ j ∈ source.E, j.v) = 228784 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2]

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


end R6970Scalar84Rank

end Merged_R6970Scalar84RankDefs

-- merged module R6970Scalar84RankRows
section Merged_R6970Scalar84RankRows
set_option Elab.async false

namespace R6970Scalar84Rank.CompactRows

def z (n : Nat) : List Nat := List.replicate n 0

def u (before after : Nat) : List Nat :=
  List.replicate before 0 ++ (1 :: List.replicate after 0)

def r (n : Nat) (row : List Nat) : List (List Nat) := List.replicate n row

private def digit (c : UInt8) : Nat :=
  let v := c.toNat
  if v = 99 then 57 else v - 35

private def words : List UInt8 → Nat → Nat → List Nat
  | [], _, _ => []
  | c :: cs, w, scale =>
    let w' := w + digit c * scale
    let next := 64 * scale
    if next < 2147483648 then
      words cs w' next
    else
      (w' % 2147483648) :: words cs (w' / 2147483648) (next / 2147483648)

def a (text : String) : List Nat := words text.toByteArray.data.toList 0 1

end R6970Scalar84Rank.CompactRows

end Merged_R6970Scalar84RankRows

end ZMerged_R6970Scalar84RankRows

section ZMerged_Bundle6970_a1fecc36884a8483
section Pack_R6970Scalar84RankCells0

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace R6970Scalar84Rank
open CompactRows

private def b42_20 : CJ1.Block where
  bank := .rightLow
  cap := 174
  free := [(21,0),(22,0),(23,0),(24,0),(25,0),(26,0)]
  vectors := [
    [a "###################[2bbbRb^bbBbZbbbacbbb`&###_*",[0,0,0x7efffffb,0x7effffec,0x7effffed,10,30,19,4],a "##########+bbb^:abbZ28####B$###*%###A####Wabb^BbbbZ2",a "#####=bbb`*'####F###CI###CM`bBbOcbba&^bb`Bbbb^J#####",a "#####Gbbb`:-###K2####Z_bRB#YbBbOcbbaZ,###'1###;'#######SB",a "^bbba.(###'Ebb^Z/`bZRW###CZ5###+?###Y,###?]bb^*`bbZ2",a "####bB%###O1bb^*7###S?2##CZ<###JRbba>aab`.5bb^:cbbZR$####",a "2####-Tbb`&%%###<(###.QbRbY&bBbX8bbaT5###'@###C*####",a ";abba&Y###3,`b^*^QbZ2L`bRb#]###X,$##U<###3`bb^:abbZ2",a "**###1``b`RO###C0=##S?F##C*VbBbE4bba>Ibb`&_bb^*",a "OMbbab=&##CH(##[QMbZ2;1bRB_GbBb3(###/*###3$####",a "^Q###U(_b`R>Vb^JZ&##SZC###[?###E+###K#####",a "WTaba6Q%##?M1##;Y-###B[bRBVWbBba^bbaHbbb`&",a "FG$##1Hbb`VDXb^2*VbZ2T^bRBF####8#####",a "A>aba0Eab`./'##C])##3J&##CW####)#####",a "01$##+`$##WRbb^25abZR(bbRbYbbBb",a ")4bbacJab`>6bb^:abbZB$#######Cb",[1365,1274,405,60,5],a "][bba@Wbb`Zcbb^babbZ2#####",[105,64,10,0],a "Ubbbacbbb`&##########",u 0 2,z 3,z 2,z 2,z 1,z 1],
    [a "###############3abbZBPbbRbVabBbH`bbaH`bb`*bbb^*",a "##########?]bb^b:bbZBSabRB'$###-*###7,####'####",a "###########Ubb^BDbbZbX'###W9###JD###W+####Pbb^2WbbZ2",a "#####MYbb`V]###S8+###.-##C_@bBb,AabaJRab`ZWbb^*+####",a "######cbb`F;%###,'##SU4bRBEG`Bb85abaT0%##K?&##[*$##3_bbRB",a "JabbaP/$##'6cb^R`7bZR=(###Z<'##C`)##3P%##_Pab^B0bbZ2",a "UbbbaXG###SMWb^*'%##CDH&##BD)##-]_baF=Sb`2<Wb^b(abZB;####",a "C&###YF_b`&1@###&9$#3T*_Rb0HTBbcTWbaDK&##C&*##S_$###",a "LJbba8;/##K`;b^2R_^ZBBUaRB&.0##B15##[&*##ODbb^BDbbZ2",a "#L$##)=Eb`..&###Kb(##L#,#CX)aBbN.Xba&Dcb`*cab^*",a "0*^ba(JS##O6?$#+Y?^ZBa*WRb.J[BbTM###3O$##_7####",a "CM-##)2-b`:5b_^*M8###X;*##<-*##_9%##S0####",a "c<QbaHBE##?S:&##2`%#3/QaRb&?`BbQaaba^Zbb`&",a "#99##1Hbb`R:P`^21Y_ZB(QaRBF####-'####",a ":#MbaB?Ib`J:W###[G$#CK]###T1###R$####",a "CS3##?6A##C8%##+<MbZBRUbRbF`bBb",a "<1YbabWNb`VBVb^2T`bZBVbbRbXbbBb",[17472,17654,6270,1056,92],a "PMabaRN`b`.Mab^2QbbZB#####",[1120,694,100,0x7efffffd],a ",abba2bbb`>##########",[0,0x7efffffd,0],u 0 2,z 2,z 2,z 1,z 1],
    [a "###############+TbbZRI`bRB-YbBbWNbba8Nbb`JZbb^*",a "##########'6bb^*[]bZB>XbRbI*###%]###G0$###E####",a "##########G2ab^ZZ^bZB%I###.]%##L>'##/8$###I`b^2=abZ2",a "#####%Xab`R)*##3G&$#CR<$#C9c^Bb8@Vba:5Xb`Z8ab^*'$###",a "#####U*bb`RW5##K8G##C;9]Rba#OBb7DSba`U3##SL?##[U,##3AbbRB",a "TWbba^C,##GJ/b^:[D]ZBU[bRb5[E##;4]##O];##?/Yb^B-cbZ2",a ",abbabG'###bIa^R4bbZBE7?#CU4Z##]<Pba.Z%a`2U?a^B(QbZB3&###",a "c>###YUGb`68D&##<2.##@4FRbH-.Ab8=?aaT(9##3Uc##S04###",a "La_baX)D$#KDC^^21ABZRSPTRb3'H$#;F:%#AO#$##)ab^:W^bZ2",a "S_/##Y;=_`R7Ob^**HQ#3K</$C+[cBb-ENaa^P+b`>QXb^*",a "LL<baP/V(#_#4/#KFcAZR6?CQBSA`Ab>2###/20##7]%###",a "W(6$#)QSc`J1SJ^2cWaZB5TZ##N;^##QP8##[;%###",a ",%[`aHWP&#'[0=#SB)=##MOcRBaJOBb(=Zba0Xab`&",a "C^M%#']?##GRaQ^2X;IZ2VSVRb_`aBb6:####",a "<W<`aNKF_`:K<(#C7`.#S9L*#Cb+%##&4####",a "QK_$#?GU&#3*[##+FZ`ZR9BaRbBObBb",a "cT[aaB@H``6]5a^2<DbZ2NcbRB%abBb",[123760,129038,48990,9128,851],a "c^YbaZ0Sb`^RYb^R)abZb(####",a "GR$##Oa$###<###+ZbbZ2",a "<Xbba2bbb`R'#######[2",[0,0x7effffe7,3],[0,0x7efffffe,0],u 0 1,z 2,z 1,z 1],
    [a "###############+NabZB3UbRB$*bBbV,aba8(ab`*0bb^*",a "##########'$_b^2AEbZB%$bRB_H###-/(##W**###/&###",a "##########G%Yb^2-JbZ2L6&##;S3##38=##GZ+##C6Ub^2?YbZ2",a "#####%:cb`&'J###L%)##AJ+#C3NLBbcCZaaJOba`Z%Xb^*;)###",a "#####5$^b`&AL$#S;@&#3HOCRb`0/AbLWAaa0'<$#[IJ%#[3_##3W_bRB",a "4#bbaDFX##GVJ^^2TJCZB>7^RBUU%&#SP9(#SPB%#_(/b^B:9bZ2",a "<XbbaDW<##7O2[^2GMaZ21-A%#5R*(#bW[aa&EaW`:EOY^b'-aZBQ6###",a "C@%##U<J``F/76##CU$$3U3LPb98I8b$c<Ya$c4$#C/.(#S3N$##",a "5#Rba8X?+#[J:K^2HZ*XbWW;QBC4D+#/WT0#C,?)#'A%##+4IbZ2",a "#D+$#Y*0O`2T)^^*$(#'#O#&*#'`0##LFW[a6QY]`*`_a^*",a "L8M_aX1GB#_0<+$+M,8XBN3HJbOYF<b41EbaDa)$#355###",a "C//*#9AYA`ZMVYc21:JZ2'aI'#3b8(#K.-%##+5###",a "P.7WaHD?5#78%3%#B>@%S]%TRbMB>AbF%1ba6<[b`&",a "#9G1#'VI'#_@0I]2,?RXBMVTQbACVBbGS####",a "LJaTa*@NN`B=:<##S2b##+LN##]E0##1Y$###",a "CQ;-#':18##,3*#+G_YZB]O[Rb9=aBb",a "Z(-]ab@^U`&,&Y^2F@_Zb2#bRb/SbBb",a "#<>%#?c+(#[]b&##RG$##+7###",a "<N5baBOTa`>.7b^2E[bZ2($###",a "C:+##__+##SN###+UabZ2",a "03bba2bbb`B:###+`bbZ2",[0,0x7effffe7,50],[0,0x7effffe7,1],[0,0x7effffff],u 0 1,z 1,z 1],
    [a "###############K$]bZBH$bRbS]^Bb5?ZbaP#Zb`Z0_b^*",a "##########G'Qb^R/c`ZB';^RbO6%##-D:##O*D###,2###",a "##########7.6b^R@-aZ2-J1##)>/$#SG^$#'^P##CB%b^2H5bZ2",a "#####E*Eb`VbM%##5<>##.CL#CCZBAb,VW]a:22^`:1*b^*5A###",a "#####MHLb`VW8*#C&C3#S/4YPbTSP:b$&F[aL-U(#SQ(/#;9H'#3ZSbRB",a ",D^bacFR&#'/aO^B:ETXBbI=RBA/@0#C.X;#GQC/#_]N_^b;Z_Z2",a "03bbaLPV$#'NI@^RI-XZ23`_-#)E[:#Zc5`aVb$2`:R%7^bV?YZBKA$##",a "G%.##%E:X`6_?7$#;9R'3/a-Iba$/Ta,LT4a$IF%##92:#SV3+##",a "0$Waa^T?H#;_F?]2[F)NB@#>JBDb8G#S3ba#K&#C#SB6$#CS%aZ2",a "`]%(#)<bK_R1FA^*U:A4C,7KC#S7)'#P8@DaFW$K`^=I]^*",a "`S/Ta@2*,%OH&2(K.3$PB;IG-b-I'$b(FN^acJC'#S]=$##",a "GUPB#YEbU^*I,=U2aK2X2&K36#G:$;#OCK-##3M$##",a "`)T/a8MN,$WKBW,#1_C.#4K0#C^MQ<bFNC_aVX;b`&",a "+H>b#72F>#?*^(Y2?`aPbD['Mb1]MAb80^ba$",a "H_?&aB+@E_2+=B$C@=+'#OZb%#]&$$#A+-###",a "/P<O#G?^@$36MJ#+?:EZB%ZHRbY6]Bb",a "H48JaNGN*`F0(6^2I#QZB.YcRb.@aBb",a "]X(-#/UD8#;;[3##=H)#C98$##",a "8A*`a:^&^`N`9`^R#RbZ2b+###",a "O*D##?&E##Ca###+ScbZ2",a "8-`ba2bbb`2M###K=bbZ2",[0,0x7effffe7,350],[0,0x7effffe7,25],[0,0x7effffe7],[0,0x7f000000],u 0 0,z 1],
    [a "###############K5LbZB_3_RbK1SBbDIAba`C?b`*ZSb^*",a "##########GZ^a^22cZZB3RPRB#>*##ES<$#'L$%##G_###",a "##########WM8`^2XP[Z2&EY##SLH'#,=J*#'8(&#3-;_^27-`Z2",a "#####E?1a`&Dc,##&RK$#_'J%CO2F=bL`)Oa:V%P`Z`,_^*+c$##",a "#####=XMa`&'L>##-U$$3E%#Kb2Z'#b<CCDa<_$7#KCXQ#;UT5#3?&bRB",a "c`QbaT?,1#'3_c]2U(BRB,8]OB%B+U#CVKC$S.2W#?YbW^B/5VZ2",a "8-`ba4(Y)#WPaac2C-*ZRU.bK#5=;@$2c]`a&*@,^BE.5cbWC9ZB6a(##",a "CXL##5/^:`&_R['#^D9531R50b))RQ_TZ@)_F5?``F4V9$S45E##",a "<`C^aT:;/%KCA?Y2R43*BT7,.BI+K%%3C(T&#/]&%SH'-#[TaZZ2",a "#Pb5#)K._[2`7@c*%)D#$Y:Aa$Sa(=#T<G6`&<4F_J#JK^*",a "EZB+aHV#c*/#V57+UIO4bND%G`+5[G`c]HJa$S>1#GL_(##",a "C[<Y$ID*%Y:LUX:2(0;M2#,[&$[J'=$#2aM#SW%+##",a "L3P$_(B5^&GOV1G#(UYO#5BW'CS,7.bb-<VaV09``&",a "#10M&W7>_$_V+[I2OBO5B#@A;bEAE<bXV&ba$",a "(AbD^:c%;[RLMT'#OII1C03_-#UI[&#QRQ###",a "CA@D%7/AA(C(/L%+`3SYBQJVQb92WBb",a "LH/J`Z)8U]6N[9c2LXZYBcKHRb)aZBb",a "#8[F#/O[/$[S9_##5Z9##IL&##",a "*-]XaR5YQ`.W,Z^2EDbZR<]###",a "CFT$#OET$#34$##+TSbZ2",a "<EYba2bbb`b_###+^]bZ2",[0,0x7effffe7,650],[0,0x7effffe7,325],[0,0x7effffe7],[0,0x7effffe7],z 1,u 0 0]]
theorem rank_42_20 : (CJ0.blockMatrix source 42 ((20 : ℤ)-26)).rank ≤ 174 :=
  Fast.cell (z := b42_20) (Fast.bands [(0,17,26),(1,18,24),(2,19,22),(3,20,20),(4,21,18),(5,22,16),(6,23,14),(7,24,12),(8,25,10),(9,26,8),(10,27,6),(11,28,4),(12,29,2)]) (by decide +kernel) (by decide +kernel)
private def b46_16 : CJ1.Block where
  bank := .rightLow
  cap := 160
  free := [(25,0),(26,0)]
  vectors := [
    [[0,0,0,0,0,0x7f000000,0x7f000000],[0,0,0,0,0x7efffff7,0x7efffffc,4],[0,0,0,0,0x7effffd4,15,40,0x7efffffb],[0,0,0,0x7effff89,195,120,0x7effffa7,4],a "###############[HbbZR^%###/bbBbI[bbab%#######_*",a "##########7Sbb^Z/&##3?cbRBK[bBbQ.###Cabb`&",a "##########_Ubb^ZC'##38NbRBG)###$L###WObb`N#####",a "#####5_bb`^+%##+`PbZ2AD###3=###-0bba,+####",a "#####Kabb`2:$##;$ObZR04$#CM9bBb8&aba^'$##3`bb^*",a "Zbbbab4###WU[b^:UY##3Q6aRbM9bBb3&%##/Jbb`&",a "####b:'###WO_b^ZSP##3La_RBI:%##C?&##5I`b`F*####",a "2####%Gbb`NV.##K7BaZ26C&#######<N_baTS####",a ";abba^Q$##[:Fb^R*1%#3H@`RbQ6aBb1S$##Acbb`&",a "**###I5^b`ZGT##+&P`Z2,Y###5O$##ZBbba$",a "OMbba:5,##/-$b^J=K$#C86##CZ,bBb_&####",a "^Q###-7Ub`VL]##+I4bZbTBbRB?1###",a "WTabaN52##[/;b^R&+##CS3##C:abBb",a "FG$##Y#Vb`JY5##CZ&##SM^bRB",a "A>abaV6+##G=]b^b#`bZ2A####",[5005,0x7effe0b9,650,420],a ")4bbaB5$##//###C]bbZ2",a "88###aQbb`V]bb^*",[0x7efffe3a,49,10],[105,4],a "Ubbba$###a&",u 0 0,z 1],
    [[0,0,0,0,0,0x7efffff2,0x7efffff1],[0,0,0,0,0x7effff6b,0x7effffab,64],[0,0,0,0,0x7efffd5e,170,655,0x7effffa1],[0,0,0,0x7efff8f9,2760,2130,0x7efffa4d,64],a "###############;YcbZ2MM##CQ_bBbV&ababR###'bbb^*",a "##########W6_b^J(R##3[JaRb/Y`Bba#&##9Jbb`&",a "##########/^_b^JT%$#S-=^RB3=###A$.##a(^b`*-####",a "#####U*bb`FSB##K7]^Z2'X)##+=+##cMUba0'%###",a "#####_Mbb`F47##K;>^Z2`S4#C%&^BbT+@bacX4##?5bb^*",a "N`bbaX.'##'X8a^*85/#39#MRb'0RBbC4F##5Jcb`&",a "UbbbaX#$###/2b^*-<-#S6#9RB_N:##'c$$#%@:b`Z]$###",a "C&###YCcb`6]O%#+P?MZ2'^P##G01##4O'baTP/###",a "LJbba8C<##;_Dc^*4WA#312FRbWT=Bb-:A##56ab`&",a "#L$##I6^a`>1$.#+_EDZ2G;&##9,C##P?Zba$",a "0*^ba(^(%##C9U^*?W6#C>..#CATSBb5%$###",a "CM-##)A`_`FJ6/#+,*cZB]*XRBM_&##",a "c<QbaH28&##.*[^28<bZ24%(#CUFbBb",a "#99##aJ2``>M8&##]#%#3USaRB",a ":#Mba@CO$#;J5b^2]`aZR7+###",a "CS3##A)3b`:-]b^*.3###",a "<1Yba`_0##_%*##+:abZ2",a "#4'##1``b`R&ab^*",a "PMabaRZbb`Z/####",[1120,214],a ",abba2bbb`&",z 1,u 0 0]]
theorem rank_46_16 : (CJ0.blockMatrix source 46 ((16 : ℤ)-26)).rank ≤ 160 :=
  Fast.cell (z := b46_16) (Fast.bands [(0,21,26),(1,22,24),(2,23,22),(3,24,20),(4,25,18),(5,26,16),(6,27,14),(7,28,12),(8,29,10),(9,30,8),(10,31,6),(11,32,4),(12,33,2)]) (by decide +kernel) (by decide +kernel)
private def b47_17 : CJ1.Block where
  bank := .leftLow
  cap := 152
  free := [(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [a "?&,(T,TCbC,J%IWG]UR;aR+_a$.96#:^?&DJG`@J/.BNW_9?DIE;9DYM$SXD$N;QXMT1Z>*Wc9,^<Ta)<QJF=>D>VX26`2U*D1X>1c+L3OT.OMWEPN+XNUO1P8G_",a "7^-8CKON'D9Y(7@L8_>+^)*9+KF>171YNQ)(K877#KG).Y@F=,5bX%F-@L/ERTQP1ac?DXVL0,?JTFZIAb+/`<6[R2O?cQT%-EHFPR5T@;bP``R$F,",a "G$J4&6R&C>*]P_:9`>.O/0SO8&C;a*.M.*-A`YIN7O,[=7W[%7?'2+cX.cO`R9TI^*QB]INR%S%D/]$#0A62a6#?YWS&AU3^I8F/2HP&",a ".9@]=^E.*9$83R:T+N<YO3PRD0C?WMH6?Z/A=E#$cZHQZ$YI033(N4PK5^+S:0S7bZJcIBH&]JF?Y1`4EEOV$MU(^D4CE",a ",cP2J<THR5P%[GO64C4bUV2HW_K+_'<2/*JA2/AL<<aV/:CM&1MS`KOTN(HLS?'%*MA(4T??RXb-=F=O'M+",a "AM;4KD'X1:+:H#F%X?/(%]EZ;I#[C1b0_+BOFGA[E$`>AOS=,XZ5L>K7@=[Y:44[GI,IaV:H#",a "-M@b@.)?=H.b02O1=^48:.5G:8TE+I$:X%)VGDU_%/$YKK^1O/YJ:Q=&6PSR7c",a "0[_<+*C`**##@*U_T@Y6[NI1-=&H2WL9),9/PF)'-=[cY:L+[X].",a "J7YCJ3_^/]]ZU,&`^]]'4P<VV.Z56L>+QA.JKQY6#&",a "<b,7]<']A+@@HCE>,PN7U8`bRB;%:G>",a "D[ZV%<E=VT*##########",z 2],
    [a "55QaB@)1OUHA<<4@_:^Y^T)[G#D/.[1C#DGDNJ?0995_,?`&*;?PB:6:F6Bc]_=+aY*2b6:*+Dc:[B7C7-&J(;Z[V/=Y[AaLA2^$K=/]VG(&c:.@:,XNAO@3%J20",a "a?*SWXT_b#CA(7]ZQT$<**7b//3;GO8`_H^`^A<4[TS%K13?4cJJ*NM#8CZ?R56/&.*-aYG[6]3^JGDZJc[(W$KSXZOD@6B]*K.>V34<J)5P8<;I:,",a "?&G]JJ]'/RDD&*:Wb'Z:50I?$PE)8,55>>_]53a^^F,=GO5([B(JCOa][1`^NCZDSEMU%)H&cQ::H6&WSb+c><NKU=@%`T@ZDVU3@O*&",a "O('Ac%]4]-I'Y^*F+=X55$'1KE[E<@R;31V^_aW96;;KC0T)RS.KPI+O74''S$c06GV-_=-5,3M];31^D/Z;*VP+=Z_@]",a "RFJ=K>,2WB?b48)KF@7%<J2_-GHDIW6A9`<`L:97AX.':Q*ML?G_a&YKc-=;>-V->K4=ATYSR_>Q@U0M#>&",a "G@1SX(%KFXZGA2<=a/832TL(&=Q`6_G>>.LQ>$=/HW6:2$,E7Q.4MO@P6?`/```^[5aLFE%Y%",a ".V[AD2`*U>.EXbC_LG0LAS0*G[WVPO68QQ9]<T3F22-<+RMJ3<36,@DI%_GULT",a "GGIIN/7=,?Qb%82?O/7//:HD6=T8JR*7*.;-O#HE-?;,$YN[^H@-",a "ST:*64C-6%OC(:J55)OOE%8^1`]VO@:U1&_^I)7>9$",a "Q=/$<T]&c82&1J`Fb;STO6####Z:2NN",a "AB'7`]_TGI&####+#####",z 2],
    [a "K[*&$B%U'D5UH9+]JLE$C(c&@#8P#R)]'-Y4*b+2/X6*'2W>N<-1>*C6@Wb].C-V-2]=;HK5>C:>Q*Y()8?D#JM>PR),aKLB[*ODC)TOHS9;JcT'8A`,AbU'M-]_",a "_`F$C2M7)%9+AK3?.LS4'-KD..V%_.Pa=&VD++#(J)B[N>J4]QWEbY:[[G'0`['<=GX9^/J,IN73Z@>:4a^?B#(NAMc]@Qc*:*,W'T`_<B`a(FYS6$",a "S=,MW=+__`ON*T9<35HWH[;UKO*1OL:U,)+-%6<F_='>8]:ZaU[SE*c-+'>10';cNSF7HR<ZYaK;.J368IIA;M;9-,ZI0QJEREbJ/O'#",a "(2[_`#3SN71SGa`S?_-.@RH3EV/)+#'a)-9$T]cW##*5GBI+I%$B.(HO]S/DD/7?U`cY+(FS7Z-%#bK4O7:I?J&XO(J7;",a "^=Sc^^V[8-X@;5HQVXVL7O#/P5>EEO5T*S*@B4[H/>S1GF11DP9%$B,;;5X0AW(cT;%PO79@%3Y>)YO2+M(",a "4aTCR*J@aAKSIDR4@81>HGN3IK94cOGRPFA;7KOC0$P:DPb771ZKGWb;X@.7TV?;4Z2C56T#&",a "*c_T;E?IK52<W7JP01cV8H[3b0bc`AMY3(H.<G'WVRK8%3b-[_IVM8,JBYQb0b",a "B.4PX**>:N#_)+F,/$;HYa5U=/USY+[V8-:I)4Q03N`M$3C4c8X.",a "9XQ5,W<&1H&U'.HK=3JTC]2a8=G,8ST/5+ST6cX]S%",a "RY8E3H*J2)6+XCR$@T3)&=*8#CARAIC",a "K2)?08&1B1%##########",u 0 1],
    [a "WOS76@M8E2B`2,'L6$`^*@V*RB0ITB/7?PD_8@2NGFcO%B[<G-]?Y8[ZAb')+-GMMON$IcXP?8C9T9W03=JW6a_FBM*H/*Z_[L#T>$@)bVAB%&&<b@]2b9][#9E-",a "T_TCRTL*&#^bK5)9a?3']U34=HVM%b67T;XSb4LE<K^9A44G@bWS_PZ4T`DC<'MZ5GP4]-$Y&(]^c#@;E2X2EOE4NFR=U>A1UBJHSJ`))H+_S289C(",a "JN'8=/;%;[/NR`1)%8>BW0=#/)T2?PLY?:M+9V;ZN,7SXWCYZI^MW97E^(444JTc]?:C($Q'5-*6RY3c*c?7`SME;P@OGY;N^K2W:W5$",a ";cKT4<_?RE&;UG'];^2HIaT-NLSB`R6BGbJM.,#a5ZQ?]-[<ODVNO?T3FW*#([B<&H>[B>O1:2*LZ)+IUCbTb#Jc&*&+J",a "%IAY:W?Q:TT'FK3*1XM3]3JB-c*>CZD[=Y5T=[I[(90-YXaLS2=BL+-U8)@PF4`-2;O>=8[L[;'L8I4#9N%",a "JTHFM,#1B198:SZ;8'@P%1:>+7RT`WG8]J7(P$U[J2/A-#_D;Y+Gc'4OU%BCK@[MX4@cBD2P%",a "(?a[.cO57KN6+MTaF3YXM]T_X9%1W[7^>]XD/XJF7LM;DW5^F77*bb+,IG)aW;",a "@HKY]IL6(R#R5-81)T1[W,F>'9@/>Z>7>FI@_<4-)[G`3(=^(5E$",a "R0G?Z]_J#0K_Y.[$cXT7;0BC-0b],.U';M['U:)F##",a "^7TM$<PI7S?Z;SZC#T*F4?6bRB1_=P_",a "$^2D<H$J2*$##########",u 1 0]]
theorem rank_47_17 : (CJ0.blockMatrix source 47 ((17 : ℤ)-26)).rank ≤ 152 :=
  Fast.cell (z := b47_17) (Fast.bands [(21,21,1),(22,22,2),(23,23,3),(24,24,4),(25,25,5),(26,26,6),(27,27,7),(28,28,8),(29,29,9),(30,30,10),(31,31,11),(32,32,12),(33,33,12),(34,34,12),(35,35,12),(36,36,12),(37,37,11),(38,38,10),(39,40,8),(40,42,6),(41,44,4),(42,46,2)]) (by decide +kernel) (by decide +kernel)
private def b49_15 : CJ1.Block where
  bank := .leftLow
  cap := 147
  free := [(9,3),(9,4),(9,5),(10,0),(10,1),(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [a "B<,PD?$5.:)<#Q@WB-:W'-X<U@9CG@I$+*7:9QOP/V:YSS?=ZQA8W4@?]bBDbHaa:,@V>EKN<L#>IE.0<F7,;DA%'=$XLb+&(.M(H3J)P*@PXDJE>&H/U_,E*3[#",a "$CU?:/aI:0S[Ha_F;(XR#b>;)<T/2^ZO/+B^`P)NU/M0W<4ONACBL(>>4Z+V_E[-GJYHDDY`1I,3a/1bHC`XPBD/^1>79:L0[CbX=NW:7XM/4SC=S#",a "N_L1>%Bb#9QS&'?A61QD00?LU#0?O8ZBRQZHP`.RGMb_C^C;FD1%6=O5O5?TH=-0R6Q*=/60GL[-:6S0/@B@+;)A2#3SU[-<*07<1@-&",a "XF,V=PDD85@,L9)P'918L^.7.M%Z8F8HW;K[2_=M%.0<4;G7>GV'W38EP+)H$>a6%L(JH#1^PM=0a(PZ^LOH[]>HNU6A-",a "X/_*CWIL.^I,@D16c@(aLLNBSHB@5ZJ&=+[ORV40ER$^W@@W7E#[N=)T;U_.=c=?0#G*aBIQCZW-b@[=S$$",a "'U`:/Z6C`G=I,+#&9<=X&R7S^aIM9L=G'8;%VL=VUYE[0ZYIN5`HKXD?7(G>RI8TObOZ/MT=#",a "[3>^@.X2GRGKGK`EKFFK.TbHG7[-@Q*%LXccQD(YYN^KBH91+<-,0:+FLF,N2a",a "KLU:O*C<6aQ'<[-'$F&S46M$,E=(R2`Lc++'@5DC&UCc_:#P-G`&",a "MbUBM[7.WZ>JPa2<3XI_S&[FbMX@X?KFc[`?&&Z5G$",a "9<?6FTCX#YIXML_0###############",z 4,z 2],
    [a "Zb4`3E9=T4UC0IPD#P5Qc/P#NWRC7U*NE:b4<=ZWKD0@=`O[NG8`=.@B(_8.P=IPL'/$;^U,E0:7;C6WK>=B2:1X`']>U[)(SJ6X76aU<7c-/cE>43$C2(>T][*+",a "c]I2a/`K0(VJ?R$^2'9WLQ;Z?>UBX&>>.M</>Z9U-aA0BFNBO.M(/1V_aTWA1`P^VAZN*[2'(Y<@S)F(_@a6(4&]a.VJB4]S5S^KKaP@^2G,5K_=#1",a "2C8[0/@36R;N)BORH]MN?)4JU*&16>W#0*JJcL6Fb56b3P>@Q5E0b9WWTO-)H161K12$[_]WQS9;1YO2#_GY40EMQ<-6X'U-aS8?UZK$",a "CDTY>6UYB)NVcV?YD=_FW$_>[ZXU12+KL^6=GD/ZK&R[O3#7aA:*K^V>A%[MFT;'UP_WS^>0A(9:P6KR^`]T4RM</4KcK",a "2>VPNL#;%]TU68N+V8?5(7'A<E6.4R^9LI)]^b$/1*7.`7]^)@I84D4[Z&;4,0_ATY7L5NR_U+AMEcbS6V+",a "#8[FF,J::[;/.,I475LM,=&@^KQRR.+3LEaY]+[)MG>J6_6c]TK+RUPNI`IPFW[Q2<71W#=O#",a "9$%&1@T4H.ORSbP^X`1/9/$?;Zb%bC7`3AWASac]KW/*/-IA2(<<F(:V30&N.E",a "V`Y;=+MO[N3(,Y#?5/[M5JZGY][_$Z3T<3]MAB9DTPW+a,$BR50'",a "c5E9>SOL#9_RaQ4^G'-/7aZHObDGBG/3U)%IFL@cV%",a "+WV3,'[YM>-DO$I(####3##########",z 4,z 2],
    [a "P^O$2Q2L'YTLbTcU<<QXNL88^AMOE.85R#BPTDUTQ/4bZE&-&:S/G1ORc28>'#@9KS,]>IH8^K37+L<K-Q)&^^>abV/5`K@GVBKa`V0:1K19Q8033BA<BW5TQ$-%",a "$PY%ab@R0?NC>?QW@1X8D`N@][['=#KV;U^'O0O-/6c)BWB@&O)3[,269aK*5Fa=cH6.F*b(KE@]]_9MF/&^(NM><CJF9Vb--4,N5X/9`E(4.cZZ8-",a "*^_`I:);cQ&A[#W6,R5I65`40Y#23-?/XK8a/#Q@DOK7GY%-YT;Ub[6AR/0F^WV9a;JG]1(L+^3]8QA16F7/^]$:I'6@WXJ=J50,XRD#",a "5QA/#0RISQ%XSb^TKEXU0MZF^%@7M;QRGM#/8JB9Fc&@>&2P)FNEb%L-L7(@+%-1;V.X%Zb-+HMF/A]AcVb*#b/:;@;:[",a "?TbC&8L4*D-QbRA<J'?'ELG^b;$Q)6P.[9I03]T?3CLG0A%C_G'S&%bT=2E=U?%W_3-G#VWRP]_E4R/['*0",a ")5+*QV87$YS*'P[]4@+C(?`150N)7B:`,&<QA[1a-$Cb9%II&_0S3$DY^5b4]/M@P=?D/DMF$",a ":#HF$W.%;IK67(Z;TC9Z'>%,&3,.>BQ)IF['F/G@_NO*S;6EM;[3DO7+/&PVZ'",a "%2*W`Ha;b<JTD++FGa*'-YRcUAW]-WOB;3I-]c-B;)]X$.&_)]b$",a ">VG2O]E6N0VIPY5;:,>63X)YV/^ISO+<<P``GB*$S%",a "F([H6=8_7PN502](#########C#####",z 4,z 2],
    [a "1`KKc:=`[/J[/U=-P+`WYE:Y>:0B7a*6/)a=KCEPYcI5B#PbWH<$#MC_67?KB/TJF;%M(@X8J#J]*,?)0:1cVMH0Q2S2@%%(G^7bT`7B$'85VWYBB%]2^]2+Y]ZU",a "[R-AZ#4U>8,U3%bK6+$R,K=LBTILQK]Q)X/=@J_0KWHT)6&V;6`ELSE&@%$@V48$.McS17V#%%=)-aHLL*GSFL_AZHW-GV*a4SIMCM%U<4`'U%<A;.",a "FQ&G'+1D$HAO88(=V*9L=bW1a6Wa<,(/L^#&-`'SUP8@Z6'1C0U-9Q`II*:0HQ=>>FU@M$DYTR'JG3Z>8+c>0SMPC/6V-RJ^BG@9^4B#",a "X;<*ZBcSD(HS7<S[]L4'PL#S^EOF-aB/cQ%9=LO#GN)c.CUW3&B.*6U>6N0G<PQ9HWT=)/.YM33C2MGEW/JRJ._405%>T",a "/W=/Z%)8&=I=D'0'c;N]*L>:?6;&XW^S0T<9(+#+2C]6E6>@8G)9aO+J6?A;`MHL+YS.W45@<C*c_a>B'6*",a "*OCQXFYQ7A<T,$^-8Q>G]a)9L?()-M6?);U5YE-T4_F#C`OE9+U:I^EQ./X-0Eb2M8Z2VI4E&",a "`40CX0EO'57FY(@M.4U0'/>`QS[a[>FP,&DJUY54-B(MbO_J2aT`</LTV37MVW",a "%@/.)7cL=S8I->LGU.5MQ@3Z+=J3+N6OU_-W*^$K[>'KbPO[T740",a "KM63&],32JB_$1cL(?%]TC3Q:.%B$JS(N,F-<'N9U#",a "^`D*;8'YG-S?323################",u 0 3,z 2],
    [a "?La&A6,5<-D[K^E<89O+BMX<MCaW4*U51K;F$%;[aW;&8S[G4/S1(MO_>>PL0$UYOW3<<[#c3B&I-.8MTQ.1`L=:1_*`<3Y2a:@^WE8#+I7@aC4H3c.8MUP.TJ.K",a "I2-&=2U+Bc(J`cKRUQ8-W'DNY2/I#L?5KD?B2(8A8&WG0LLGcJG7`=C)*@)S#22X0T;C<.GOHY=&,?$0P=IH7)+S,I?Z[bR):=,*L6cV0()+2R`9(1",a "a=?JR<^K;:VGV*U7*)[X]M2UV@GAQO]XI$;CKRP;#37c&(MIMa$Aa:_'4-a1U$$9.'0<cQD%/$O,7M+?99Y0+/44#H9.N<B;_1OTZJ/$",a "S+J99:?C?EQ*XA']5>2CV=FSE.;S3SA)EK15[X1cDTQ+6NU%Y#NBb6=[R[)P*8K]W4PF+[)%P[5?&3^$Q^)2SM?=^]]&_",a "YO7BK8`7@CU%OK>a(6.B#,_1[U3;-R+(CG3,c/G0:`#<'AA3XU-2<b[Y`VX]>7/M'[PC?@2N9'',85;0PC*",a "XT*cH#7S3_)YOUbL0-TG7;].cUU@V1</`#KZU/WXQB%6Ba7<UXF]b9'J]W)J[**.B.ZVRM5.&",a "$<>'SO#P9@%5:YE5c8P'bA*LLF]%BUQFA%T&3:aa/4'`*E'^`,G/aD3DB^Hc3V",a "<]E-14NECb7.OY>=E2?3LZFT_Cb`V?8V=FTQ4=1?,,$/[=H#].$+",a "L'M`M0C5;-UD;UK+*+8*ZT,2$Pb*J:8]RNVb%J$,]&",a ",`W[8GPV*RB[XMI%###############",u 1 2,z 2],
    [a "LD[9-F?8MALII,$AK_^c(T41+KFM`^a:)HB5&E&_:;CE3>74C[_T+YNZ6WACcF142?7VR*,D$NO2C/WX>HJ-%=%T7Y$+.+/QG^HU>Pc1/[W%NCR),#CWT[V[`OKO",a "AW=SIb0b1N%S2R6Y^*MZN/)%ENUI`@4-IXA#B2%T>=IH&$GZR]7$#J<#aQGZa[/$RB>R:,_&80MF@38`QWI=IH'?GHSE;^*C.>N2(00cU*9'CG`7P+",a "#,=R_+32Q;4X#3+WGa^6T%-FbUG=(4JaV='9G+=)+F$I,MT5L3cL0;*,,OB5-8'S%09E+DO1J/#SO%$c>';^7J4>:aI(W;A:(PV?LR^$",a "/A%^Q.>,_5P/LaR84Jc7>*ZM%.K>FB'J&%:VBYWa799([.LcQTQ='5F9E;.#;>ABKM_L(;.#2?Z_X_XK)V,Pa188@a>B<",a "H^@K<HL90C-/`B9&P27HHa;RP`72AL74M7F::+aP;]_#K/&2T(GIM;0M<E1?Ha]-YJa4KR[G`D?MY12>>V.",a ";TW]1YD:.]S+b?Q`&=X@U-^,#-$;W=Z1K36KMMUSA829_-:8@I6CKKU'&-YB1%OHF14AMC`T$",a "?;0F96#ZKAF?;>0<&V6G;0*_+(T@S_aT:35RD2.bS,@'7[S6U@$c/FPP<)JW7B",a "05O#V=#`8W.U%_M^N](3-J1Z5<B%IIBFbCG0A@bJ,7bAJ'O2?E_,",a "V+7C=X)DW<H9$C])#M--97W)%3%NYP*ZJ*&@KSW&.#",a "_Q(`_W-@/a[3MV3)###############",u 2 1,z 2],
    [a "UQ4P?/%,<WB?'_*,ab/B.8^T#4NPTN3HJ;I]#QLY>8<U#337.WL'K*@9OUY<DC7*()b[>b?NWMJ720cOP1F@Q#B3H4MFTJK:^9T@2baP7(GH%]B7([ED0`;&VQ?N",a "^FG>;`IS^C58A.a?<LSb1R_5U-&ZbXHW)R(OU;VD&M`a6>SF,#+4?=,DC)+8R5(Z*M[EX>`HAZ07Kb&7+DIR+FO^[<UU?(.^O_2FbA^Z`MP[E,2Nc(",a "?XF:@L4^4XS)K+a?>O)N##L[3FPG,J?(CFFSW*9&=$&7/F9Y=M>JKQ7cL,'W/.8Q5M5?%C`=BYGL)<Y+JPCIC'R]aMKF_3/2^YQ*;MC%",a ",XSC[V2Uc?,IH<1#>&U`H0440B8_WA_9EXYV<S6c-G4G)CA3b`[9-73^GH$Q=Jc6#:AMZF]D*`9=c5L.EG'V5)N>U*:,2",a "=W,=6`'1cBVaOB%/N@;O?6NbQGEa`8cB-K#>#=,YW$1EA8/?67^K.OKRPW/BE)A<1HV`5,@8?c1I'LK_H1(",a "1'--TVQ7>6+(A%'/P.;V(5:G@/X0U[&,V09FY8+<ER'<^/b6;`-Z21D&R:YI6+/aUB33W;c5#",a "*XL=UCLZ0a?4H,8*UQZ/*F)/=NO%X*R&c*a);SXN(Yac&GPU@4+*8X8(8XDIc^",a "2:a;3RVTa9?#-)C>AX+$)RA?.ACIH]@T=1=L'*^<UQLQ/X,]Vc5&",a "6]cXDZUHcK[^+.'(+RZ1;'-U[M@W2?]`?GCX(P(48%",a "IPN(;.Z^'+4LcWR(###############",u 3 0,z 2],
    [a "2G&Y&>8/9BBE,&*N87@+44_07&5A42LYV4IH6:[-7=F`*4V*cQ(0cA]%_9E:,:KE`B:CC'1,^P07CZSQbX17MDJ4>DWUJ3J45LMNV20FPL<[Z59HMDF-C%>]JcN9",a "CAO4)^IX1<.Wa0*8E5F+::,L+;H.PD(SH8+Q;a>UZ5G-a]BB$<P?+BS]C=JQ.6KW0'_7U,]Z<PZ1.(TM)2@<;^N%WCB*1SM'DG$?>&49%U.H@`4G^,",a "C1DAJX;<:C^XZ[$M:[#_V2HEbIB8``Ka_/PD98:/8=K<cS9BI9S/JacKPN3?>;_ZbcIS#TCM'72A0Y?O5NE3`U#'.J&YZFZ+?$A$/<>$",a "%;JZ#Q>8.(.NDJ$&/[N^F$BZ%[T9YAPA,<C,<=]`Z8T'E$8QTN'cV=+M:W[5C+#+;N_&UB.8G#SP$.D:6J/Bc3=A3AP_>",a "`M]a]'=6TNN4'VJ/2<OSRL$5@<&XJ*35?Z-TTG^[ONV2Ra>OO)>NE)K8Q$U&A8N)M]?)F8MZNAL5/*^]QW,",a "'&0@8##NY7OYK*,E)$<5]AW.&Ib(W>5W3c&XX[H?0bR3+4*I)_MWWR;]23?-7?bR5Z@A[^MC#",a "1K)%BD&'N;W?V?OA?PE9.SX`)BNa@c+GE&'^-ST((=7N2Tb_'92B)]>2A>,IBY",a "2Q(G_+O[^X1TR+/O@<VHRZ+1CER.9:GPEMCSN;-E5I_NYY[)@@T)",a "aWA#F#>ZR7454Q0*J-E1DQ'CXIXBQZ)HJ')+B9+^^$",a "5K?>=^5HE$VHI(7$###############",z 4,u 0 1],
    [a "6&aObS2Xa[/`01.MR>#G)/4PXH9I:=GDD%V_J#US?+4NR#0K59#3Q[(5&T1RX`]PY7`LOW17YOA2/6=YV%+P8M^&QX6W[/_9L.:TL@@JW]B^^;>]KJW-JB:78#R5",a ")'?/XOJc]Ja0P+*[$a.RVb'4>923`TV3(^$*#@Ic+--J/61Wb#VTC3#@07H71.Y6+FJN=KE+6)+;`N(4N4(25Y8ED#a(31;+-CaL[PV+7XHJ7*YcL/",a ".NET%<EZ-0&?846Zb-.`>J?II$T[20*7)W)_S?4>NG]#6RXDU3c^E`6`EGPVCT[aYW=Q)EFJ/2RDc9&W;P-I8F/@S#a.?LN3:ZR@0@]&",a "@%;Y$0H$$G+38AJ*)#9CaP.D9WJ61I]:U/X@].8%,*.:VJFS$B]X9))-IY%]&)_cQ44V'`O#1?A78FB>6C02D17/TSMW.",a "F)3I#*:*24C1&XTLAE%%G%H0OG,'H`OG%X*7%6LY+D@.'0,X4&](OAJ#Z*9CGI]5RO3&D6#5=T/07K.?MP1",a "RIO`%SH.=8b2cV1V,1&E4=a5AU<X+Q^RM$acHEN%/Y^?],,/>O*^M+)R;G'^LOK_SZ&N2_P8#",a "#(@M#M-=1^P>.H*'*9BDCB'PTI,#F>:.-%*:)_X5TAF2S8=EGX7<`670,MF/)P",a "#YA.JF3aUZME]=I)UBT<EB@PHO)I1cON3'D>@-Y%WGM#'+;0690.",a "%$`S>7;[`E^]D6@3%G:;*Q3K`1)'I0:6D1;]F=_B1&",a ",C3?W?AWJ@Z_CJ%)###############",z 4,u 1 0]]
theorem rank_49_15 : (CJ0.blockMatrix source 49 ((15 : ℤ)-26)).rank ≤ 147 :=
  Fast.cell (z := b49_15) (Fast.bands [(23,23,1),(24,24,2),(25,25,3),(26,26,4),(27,27,5),(28,28,6),(29,29,7),(30,30,8),(31,31,9),(32,32,10),(33,33,11),(34,34,12),(35,35,12),(36,36,12),(37,37,12),(38,38,12),(39,40,10),(40,42,8),(41,44,6),(42,46,4),(43,48,2)]) (by decide +kernel) (by decide +kernel)
private def b51_13 : CJ1.Block where
  bank := .rightLow
  cap := 140
  free := [(22,2),(24,1),(26,0)]
  vectors := [
    [[0,0,0,0,0x7f000000],[0,0,0,0,0x7efffff8,4],[0,0,0,0x7effffdd,45,0x7efffffb],[0,0,0,0x7effffad,216,0x7effffa7,4],a "##########/[bb^J,$##3c`bRBP########b$",a "##########/[bb^*a$##3*cbRBK(###7bbba$",a "#####=`bb`^)$##+*cbZ2B.##CU^bBb,#####",a "#####]abb`FW###+,ZbZ2G>##C%LbBb;&####",a "[bbba</###W6_b^*N7##3F@bRBU0###@bbba$",a "####b<&###7'ab^*O6##3b$bRB+Z###XYbba$",a "0####APbb`6V(##+F@bZ2$a##C?GbBb7$####",a "#####I`bb`V^$##+VKbZ2O5$#C7PaBbS2####",a "#####_+###KL^b^*BC##3)^aRB?F###&abba$",a "##########;6bb^*^0##3%baRBS1$##6Qbba$",a "##########?3$##KSRbZ2=Q##CAEbBba$####",a "##########W7ab^*^0##3VKbRBG)###",a "##########3N$##36ZbZ2R*##C9bbBb",a "##########KRab^JZ&##3@abRB",[0,0,715,0x7efffdaf,36],[0,0,0x7efffee3,108],[0,0,78,0x7efffff8],[0,0,0x7efffff4],u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,0,0x7efffff7],[0,0,0,0,0x7effffa7,39],[0,0,0,0x7efffe99,440,0x7effffc8],[0,0,0,0x7efffcb9,2115,0x7efffca5,37],a "##########7Tab^*3.##CUNbRBG)###[bbba$",a "##########7Tab^Z46##3]`aRBRW###Jcbba$",a "#####UHbb`&X-##[``aZ2WN$#C8<bBb3$####",a "#####UWbb`^b*##+9NaZR<%'#C'P_Bb2A####",a "Jabba$[$##O^?b^*_#&#S.'^RBS^$##)^bba$",a "Zbbba:C###GXPb^**Y%#3a-ZRBXP*##<Raba$",a "[$###[8`b`&RW##+^,^Z23J+#CX1_Bb3.####",a "####b>Nbb`Z]3##+)W_Z2D6.#C;VWBbE)%###",a "0####S'$##SR>b^*K6'#36YYRB3N'##JRbba$",a "#####I`bb`R-^b^Z0Q$#3?OZRBO,-##8Q`ba$",a "#####_+####R*##[.)aZ2KP(#CS6_BbS2####",a "#####OLbb`JaYb^:JE$#313`RBZU###",a "#####1K####R*##Kb(bZ23[##C(^bBb",a "#####=-bb`R-^b^b-;##31XbRB",[0,1716,2200,0x7efff278,240],a "#####W:bb`Z9bb^2,$###",[0,715,120,0x7effffd4],a "#####)Zbb`Bbbb^*",[0,78,0],[0,0x7efffff4],u 1 0,z 1,z 1],
    [[0,0,0,0,0x7effffca],[0,0,0,0,0x7efffe12,209],[0,0,0,0x7efff845,2365,0x7efffed7],[0,0,0,0x7effedf5,11385,0x7effee58,189],a "##########_1cb^JH_##3?8aRbTD###7bbba$",a "##########_1cb^:TJ$##7F]RB>3'##PBbba$",a "#####MR`b`^/]##+`F]ZBDP+#C'__Bb/)####",a "#####-%bb`.ZM##;,&cZR.Y7#C(5RBb<9%###",a "5[bba<b,##WW+`^:NB2#3G$JRB.K,##`Jbba$",a "-bbba.M%##/1Ea^*JB1#SJH6RBV6I##GXcba$",a "@,###)KUb`^^*'#+V]JZR&?M#C;KPBb,Y####",a "YbbbaDDab`Z:4$#+#ESZ2^ZY#CJ],BbE'-###",a "'%###I>'##K1<`^*;67#3UG7RBB-9##NUaba$",a "####b:Lbb`R4Qb^:8H*#3N^<RB?,R##@<Xba$",a "0####K.$##+W;##KM`ZZ2`B<#C=/RBb/+$###",a "Vabbac8`b`b.Jb^:33)#36%WRB<F&##",a "A'###33'##;Q4##CV?_Z2TR&#C9MbBb",a "YWbba>%^b`^+Zb^2Y>$#S[5bRB",a "*7###33'##'`%##;ZIbZRZ&###",a "0Hbbac8`b`6=bb^2/'###",[1716,2420,55,0x7effff5c],a "]Nbba:Lbb`&#####",[715,132,0],a "F^bbaPbbb`&",[78,0],a "Wbbba$",u 0 0]]
theorem rank_51_13 : (CJ0.blockMatrix source 51 ((13 : ℤ)-26)).rank ≤ 140 :=
  Fast.cell (z := b51_13) (Fast.bands [(0,28,24),(1,29,22),(2,30,20),(3,31,18),(4,32,16),(5,33,14),(6,34,12),(7,35,10),(8,36,8),(9,37,6),(10,38,4),(11,39,2)]) (by decide +kernel) (by decide +kernel)
private def b53_12 : CJ1.Block where
  bank := .rightLow
  cap := 132
  free := [(20,3),(22,2),(24,1),(26,0)]
  vectors := [
    [u 4 0,[0,0,0,8,0x7efffffd],[0,0,0,28,0x7effffd9,6],[0,0,56,0x7effff59,80,0x7efffffd],[0,0,70,0x7efffe79,420,0x7effffb1,1],a "#####S$###'@bb^*6%##3W`bRB7####",a "#####[####GCbb^*X&##39[bRB5&###cbbba$",a "+####5Zbb`&a$##+9[bZ2M*##COabBb",a "$####5`bb`V1$##+WYbZ2,6##CWYbBb?#####",a "XbbbaT0###'Q_b^*U0##3OSbRB'&###",a "#####'%###GPab^*B.##3?GbRB72###,bbba$",a "#####-cbb`&H%##+1UbZ2;5##CK^bBb",[0,0,495,0x7efff191,5880,0x7efff821,70],a "##########G1bb^*1*##3[UbRB_&###",[0,0,0,924,0x7efff5b1,1260,0x7effffc9],[0,0,0,0x7efffce9,1320,0x7efffee9],[0,0,0,495,0x7efffe49,28],[0,0,0,0x7effff25,88],[0,0,0,66,0x7efffff9],[0,0,0,0x7efffff5],u 3 0,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,0,9],[0,0,0,72,0x7effffde],[0,0,0,252,0x7efffea2,51],[0,0,504,0x7efffa3d,684,0x7effffe0],[0,0,630,0x7efff28d,3600,0x7efffd67,8],a "#####S2###_/^b^*O6##3QPbRBE%###",a "#####[*###?O^b^ZQC##3$#bRBQ=###%bbba$",a "+$###]Vab`&R3##[3#bZ29a##CIXbBb",a ",####=Kbb`F8-##+0WaZR%>%#C-ZaBb;&####",a "AabbaDS$##'>Hb^*3Q$#S=*aRBK:###",a "$####A2###WaXb^*H<$#3<M_RB,X$##@cbba$",a "XbbbaL4bb`&b5##+L;aZ2W,%#CDBbBb",a "#####'%###Kc%##+V0bZ2;H%#CW0aBb[*####",a "#####-cbb`2_^b^*3R##3?HaRBG>###",[0,0,495,4158,0x7effc0b9,8316,0x7efffe87],a "##########G1bb^b/]bZ2E@##C1UbBb",[0,0,924,1485,0x7efff6dd,168],a "##########G1bb^:%bbZ2O$###",[0,0,495,99,0x7effffdd],a "##########7Ubb^*bbbZ2",[0,0,66,0],[0,0,0x7efffff5],u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,0,45],[0,0,0,360,0x7effff57],[0,0,0,1260,0x7efff953,241],a "##########C@%##+_TbZRO/##CWabBb",[0,0,3150,0x7effbe61,17145,0x7efff3ef,36],a "#####S1$##WJKb^*S@$#3^MaRBB.###",a "#####;J###7(Nb^Z?>%#399^RBLc$##L^bba$",a "K(###E3]b`Vb1$#+O;^Z2I>'#CI4bBb",a "P####E2ab`>/S##K$G]ZR:`-#CK^]BbT1####",a "b[bba$a*##'2+a^JNO*#3VMZRB+J$##",a "-####5b###GS7b^*A))#3T@TRB`]*##cFbba$",a "6abba6:`b`&&1$#+I.cZ2P,,#C/Y`Bb",a "$####/4###K1,##++^_Z2HH-#CEH[BbWC####",a "XbbbaB/bb`:^Wb^*/T%#3':]RB1S$##",a "#####'%###31&##3@5##3/?_RBM_&##<Kbba$",a "#####-cbb`:B^b^2@XbZ2MI$#CC.bBb",[0,495,4620,2025,0x7effe111,630],a "#####5Jbb`ZT_b^b*bbZ2K(###",[0,924,1650,45,0x7effff89],a "#####5Jbb`R@bb^*#####",[0,495,110,0],a "#####-cbb`Bbbb^*",[0,66,0],[0,0x7efffff5],u 1 0,z 1,z 1],
    [[0,0,0,0,165],[0,0,0,1320,0x7efffda4],[0,0,0,4620,0x7effe828,836],a "##########C$,##KQ0bZR3O##Ca^bBb",a "##########[4.##KO-aZb`L&##IPaBb[$####",a "#####SC'##/EOa^*>*(##c?^RBCI###",a "#####;3%##OFXa^*=@+#C5)SRbK;)##HTbba$",a "K7###MONb`6=4'#+E5SZ28Z1##JI`Bb",a "H%###-[cb`>NG%#;&MPZRLFG#C(5RBb+S####",a "WKbba4>=##_=Vc^*1;<#S7PGRB-2(##",a "Z####Kc%##?%Z`^Z`K6#S/&4RBEE<##UHaba$",a ">Zbba^1cb`&/P&#[8HMZ2X%@#CQ,cBb",a ".####90$##;67##+CaYZR=GC#CFWKBb+J$###",a "+abbaVT_b`RONb^*7c*#S-_QRBC=(##",a "$####]5###[4.##C'>##30&YRB:U.##XZaba$",a "Xbbba8*bb`Z@Ub^R<WbZ2I>'#CVG`Bb",a "%$###?T$##[4.##Kc%##3^MaRB?1###",a "H_bba2D`b`JFcb^JNbbZ2A2###",[495,5082,2475,0,0x7efffeb7],a "LVbbaJ1ab`R@bb^*#####",[924,1815,55,0],a "LVbba,Pbb`&#####",[495,121,0],a "H_bbaPbbb`&",[66,0],a "Xbbba$",u 0 0]]
theorem rank_53_12 : (CJ0.blockMatrix source 53 ((12 : ℤ)-26)).rank ≤ 132 :=
  Fast.cell (z := b53_12) (Fast.bands [(0,31,23),(1,32,21),(2,33,19),(3,34,17),(4,35,15),(5,36,13),(6,37,11),(7,38,9),(8,39,7),(9,40,5),(10,41,3),(11,42,1)]) (by decide +kernel) (by decide +kernel)
private def b55_12 : CJ1.Block where
  bank := .leftLow
  cap := 119
  free := [(9,2),(10,0)]
  vectors := [
    [a "6?P>Z2:@QXCCW=]Q?'TOPOEWc^8cM8^%`9A-;?6O`@1L?=IV39LF6+R:J9F`;#4K7%81FJ(IEYG:80X`TF_PV$=#B#J+0`C424'-Z=;=8ZW#&",a "Ac+/[,CL`+AFG2`&V76[?=_NUN['b+]4'V`VC]W##2E,[BRTRb/`WJD3->6*-[(X4;cGQ_E`4&HQ'#@H*E&C<b;_N6GJ$?)Q9C$",a "L9G_[:W*.<*^,?6O<S9aO$#HX,;#7Z/>@J0OFUW[N2C/`#RPRT_LH8:Y`I0V3cY%%]CD/'Y0*0b3F2O6^1bD,M*.",a "WVbOcZ6[9K;(Q(-C*=;3^>G#+QT$<=C3B(T@+?;c4Z]M^5Y17'8OI(7RQUY=b(>8&G?]'>F>;BSPG#",a "b3>@]Pa]CUHC=4E21IJJ7<Q<WQ?%>PAXGWY<KH6P/(?-2977O6X4DN91[&:L?G][RB]$",a "-QY0^ZW2LcEM;'TM<](@Xa'K)$.b.&aIFb-6?ZU&IZJQ?BB0K@#_;JaE=",a "8.5a^8YYR`>$UFZDS0Jcc&)EK<G#[-6G'5A4,&KDc?UXc?#",a "CKPQ_(&SW#4&SWaWVKTP`Q=BaQ%/KF>P/I7U#",a "N(,B`.>^Za,1?_6_AH`4/X.^F;",a "YEG2aHa;cc)#####",z 1],
    [a "^EZ-674%)&<?(A2`I&[NK<0YE;Z3JLF/:&2T*9KW;<6H7SV`M_Cc9A%<D7Z3;&M:DNcR,WU&#ca1;ND#Dc0,_FC;A-[^R`R=<374GA#8]SX#%",a "LUa?@:4B1QD*VPU/:Q3[/c@;,c%VJCEC-P+I<O.^>63ZZ8$SJON8>%]GCX,b`X4/Y7@D?'9%^%7^E6OLS70K^5'@KKA.K$cRHa$",a "9%)RKE5B1QDG+$V,,)E59aOS-P7#b*[W7Zc1,;-@>b-TN`,:6;DD:V6FK+.H'&0QF9Nb],Ca'='H28QL;&E9L0b<",a "'50$Vc7%)&`R?T2%]&=HL#5FTMXLFaS%TD-LMN3%Q=V-DY-Q8HNaMRWaR:'U1YGO-WMJ1N[BNS'?&)",a "TD76a=;+XM:I);/_R[E5)5,5U'46$KK=%0O4KOG#_31COW$JR%8OD&QDcRR1c47R)D9#",a "AT>H,'@T>L,'@1O@]0F59LZ(UJI.&K][6<(5;c]c<VIZ_MP;#ZP_YXEX-",a "/$FZ6^E`c]](ZPU?U'a'Q,Q9`:U9,*6%#UO3<]+cS'^1@)*",a "c3M,B]LO2D.KN2BbcY5[?NP8aQ2++D>LR[UT#",a "JCT>L(Ua??:J40c>_8`4/IMXF;",a "7S[PW;^VDO%#####",u 0 0]]
theorem rank_55_12 : (CJ0.blockMatrix source 55 ((12 : ℤ)-26)).rank ≤ 119 :=
  Fast.cell (z := b55_12) (Fast.bands [(29,29,1),(30,30,2),(31,31,3),(32,32,4),(33,33,5),(34,34,6),(35,35,7),(36,36,8),(37,37,9),(38,38,10),(39,39,11),(40,40,12),(41,41,12),(42,43,11),(43,45,10),(44,47,9),(45,49,7),(46,51,5),(47,53,3),(48,55,1)]) (by decide +kernel) (by decide +kernel)
private def b58_10 : CJ1.Block where
  bank := .leftLow
  cap := 108
  free := [(9,0),(9,1)]
  vectors := [
    [a "6bbZ2+^ab`B1/b^bQAIZR#&QQR25'Y_E4#.:4N3Z'G(5V`>L0(Q$P@==/TO&Hc@>5CQ')S;&&#`@3#3A--'CWX.Gc(WbNE]?Y2255HM&",a "<bbba('bb`RR6b^b:GMZbMT8Kb``*9`6PM1BTOZ;TP.Q)L`MH:Y9H'``X]U[SFQAc;RB;7MR2A+=QTGTZJ-`QCa(`A58K",a "Abb*RN/bBbKS=B`?-4Q^:+%TN>/FHcPLN=8Y+K+c,ZX>&8IFG5B/G#I<R^YbSXN2OMM7.QS<4U^4`$_a%F-",a "Fbb2Bb7bBa55Db`NEIT^Z^Z#ZJ$:`C1]]JEN:-RC6;N2:S>?:^7.5U10a69YQA$],3+L^ZH1&",a "Kbb:2`?bbaD8Jba,]HW^J^5)YN3*P?aE`?KS'(0a/$#;6BEQW]==Z1O^I?S.*^",a "PbbBbIGbba<^Ob`^J3Z^*:2%Pb5&3PaK5`ZV8ALK]4Hc(#RUH0F2",a "UbbJR_NbBaY'UB_A#KcZR`HXT:c'b-B@,.,:P+5EA%",a "ZbbRB_UbBbSUYb^B8P^ZB(/DYRN[39B",a "_bbZ2Mcbb`.)^b`6YD`Z2",u 0 1],
    [a "%##+RR$###O5$##3TK##S(X1[2@G2'#VELb#W*aF/+TI7,;0F35G2*&KLT;>[P>JZ&J3L:.S3]CU*FIc_a01^1RA$&,OZ61$W6#ITPD&",a "$####C$###[)$##38E##C=4/##@c?&#)3cU#'M`Z,#9_7L4M#L6bb;&8A?00&?23];F96XE99+4>#/=+QU6VOY/-<FB(F",a "$##[27$#Ca]^#Ca5C?#_:7$-aFX?T]2JM13S_QDN*__))4CRO1B2JA7B4O[b*bL4C@.*8^*AX+KcOFZ0)W'",a "$##SB)$#CbKT##a^2:#_:,&+WZ^>/MR/_:B#U`Qc(WZ_#]95(EJ'G17CWa1N-'Jb*92%FXB*#",a "$##KR]###b,K##`(E5#_:88)Y6,+P$#I*([bAa5A'C41,P<7/>4a5L-XL(,3Wc",a "$##CbQ###b8B##aF71#_*=Y'#CTY5$#Xa*5#)*C8&?0.OB?-BUF/",a "$##;2F##Cb/:#Cb3H-###bG&_JT#`SB-]6`B9B,?%#",a "$##3B<##CaU2###;5*##CSB%[2E%NSB",a "$##+R0#####,##a^<'###",u 1 0]]
theorem rank_58_10 : (CJ0.blockMatrix source 58 ((10 : ℤ)-26)).rank ≤ 108 :=
  Fast.cell (z := b58_10) (Fast.bands [(32,32,1),(33,33,2),(34,34,3),(35,35,4),(36,36,5),(37,37,6),(38,38,7),(39,39,8),(40,40,9),(41,41,10),(42,42,11),(43,44,11),(44,46,10),(45,48,9),(46,50,8),(47,52,7),(48,54,5),(49,56,3),(50,58,1)]) (by decide +kernel) (by decide +kernel)
end R6970Scalar84Rank
end Pack_R6970Scalar84RankCells0

section Pack_R6970Scalar84RankCells1

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace R6970Scalar84Rank
open CompactRows

private def b43_19 : CJ1.Block where
  bank := .rightLow
  cap := 171
  free := [(22,0),(23,0),(24,0),(25,0),(26,0)]
  vectors := [
    [a "###################[BbbbRb`bbBb`bbba$###a&",[0,0,0,0x7efffffa,0x7effffed,0x7efffff3,8,13,4],a "##########Sabb^J`bbZR4####b####c####[bbb`Rbbb^*",a "##########[`bb^Z+###C,$###)$###'`bbaJ]bb`2abb^J#####",a "#####_abb`:2###KA###S7`bRBK[bBb'`bbaZ'###+&#######[2",a "#####;bbb`&8###3#bbZB*cbRBZabBbK:###I<###3%###3_bbZ2",a "]bbbaN*###'Oab^:cabZBR1##C*;###@cbba,Hbb`FYbb^b#####",a "####b`%###'Sab^*/(##S26##CFNbBbPMaba62bb`J2###3/####",a "2####[Pbb`VV&###__bZ2_8bRB_GbBb'^###-$$##W.###C`bbZ2",a ";abba4'$##[O[b^R@YbZbcO###/+$##^'###=Dbb`&Ybb^*",a "**###G5`b`2D+##S[>###=SbRB2`aBb%?bba@####/%####",a "OMbbaX['##_V^b^RL>bZ2TNbRB4<###a9###;'####",a "^Q###;Lcb`bV^b^BB=##SaA##C0'###>^bba`abb`&",a "WTaba<Z(##7A-##+HZbZ2MPbRb9[bBb3bbba$",a "FG$##+?_b`VDXb^R-`bZb>'##C@%###8#####",a "A>abaHa###3,)###.'##3C###CcbbBb",a "01$##5B###'a`b^:0abZRCbbRB`bbBb",a ")4bbaF5bb`2/###C6###3'####",[1365,819,125,6,1],a "][bbaRZbb`b_bb^RbbbZ2",[105,49,6,0],a "Ubbba^bbb`&#####",u 0 2,z 2,z 2,z 1,z 1],
    [a "###############3abbZ2TbbRB5bbBb%bbbaFbbb`&",[0,0,0,0x7effff98,0x7efffecd,0x7effff1e,114,202,64],a "##########;Obb^:8bbZR$'##C32###A1####abb`*]bb^*",a "##########3Bbb^:_$##CF4###I5###P7bba:Mab`ZCbb^*+####",a "#####KRbb`:D&##+Z*##3`;bRB9/aBbZ-bba,,$##_U###+abbZ2",a "#####/Ybb`FZ'##30UbZB99aRB2CbBb;E(##?@)##;R###;$bbZ2",a ";abbabT$##W[Ob^:7NbZBZ;&#C7()##(`aba:@cb`2B`b^21####",a "UbbbaXN###7HPb^*D+$#S5P'#C8`^BbXCNbaV^Ub`V5&##S,&###",a "C&###)V^b`*6Z##+XBbZR9,YRB86[Bb#+0##Q93##?:&##38bbZ2",a "LJbba8M2##/E;a^2V>`ZBQ^,###&5##4O%##]S[b`^8`b^*",a "#L$##AK;b`bOU$#CcT)#CTB`RB/2SBb?<YbaRSbb`:G####",a "0*^ba(_($#G>7b^2XGZZRS+]RBN2(##aP(##[0$###",a "CM-##Y%Ja`N6Qa^ZES(#SbU*#C4L$##Pbaba@Pbb`&",a "c<QbaH.2$##HJ%#+PFaZ2<P^Rb7_`Bb_Rbba$",a "#99##]H6b`>cE`^RKbaZbSZ##CFI###V(####",a ":#Mba@`*##3H9$##V($#3C0##C2bbBb",a "CS3##/S-##SOIb^2]GbZ28ZbRBaabBb",a "<1Ybab9Wb`>;####T&##Sa####",[17472,12194,2525,228,23],a "PMabaR1ab`*1bb^2ZbbZ2",[1120,574,75,0x7f000000],a ",abba2bbb`2#####",[0,0x7efffffe,0],u 0 1,z 2,z 1,z 1],
    [a "###############+TbbZR'abRb$]bBbUZbbaV^bb`&",a "###############+:abZB-YbRbWSbBb=0###'W####E####",a "##########GE`b^R3]bZ2CB###?`$##=_$##SUbb`*0bb^*",a "##########Gc^b^*T1###=1%###H%##$S]baJWWb`ZN^b^*'$###",a "#####U_`b`^N>##C>&$#SK4^Rb[$TBb22[ba0),##_[)##+RbbZ2",a "#####5Tab`FFI##+K<aZBJIURb)8]BbS[N###+Z##[Y*##;GZbZ2",a "cUbbaL,1##'%N`^2;#`Z2V?=##JGV##Dc^ba^6-b`bFLb^2c$###",a ",abbaT?(##G_Q`^*[C+##GQI#CIBHBbD+=`a&N-a`&=9##SG>###",a "c>###)SAb`:#Q)#+%9`ZbY^TQb/_[Ab'<D$#31-%#G9C##+/]bZ2",a "La_ba8#^$#O`NV^2HHLZ21:-$#O]9%##@E##5b)b`J*Kb^*",a "S_/##)O0^`bT%0##_+Z#38GWRbCA&Ab4?Maa&J]b`6#(###",a "LL<ba8;<+#W,9_^2E4aYBQP,RB3/F##;ER###B.###",a "W(6$#9UCX`^>2W^*S,M#C/_#$#)J5##>%cba&;`b`&",a ",%[`aHN&,#;EB8#+T<[ZBOXARbIOPBb@4`ba$",a "C^M%#YE3^`FHYO^2/UXZ2)3(##)X'##AY####",a "<W<`a(]?###V_,##70,##+@%##I'###",a "QK_$#/+G$#C_@`^2AT_Zb`UaRbCXbBb",a "cT[aab[Da`BaUb^*&8###Y)###",[123760,91910,23125,2976,276],a "c^YbabOVb`Z%]b^2UabZ2",a "GR$##?L$##?:###+`bbZ2",a "<Xbba2bbb`.&####",[0,0x7effffe7,1],[0,0x7effffff],u 0 1,z 1,z 1],
    [a "###############+NabZB]WbRB0@bBb=2bbaFIbb`&",a "###############+PYbZB+*bRBLGaBbU)$##WQ'###/&###",a "##########G&Ub^2F@bZ2@Q%##%:.##9S.##3+bb`*1^b^*",a "##########GSKb^*Y2$##<R/##;^2##0:Fba:6aa`Z)Hb^*;)###",a "#####5;Wb`FB=%#SQ6)#S8+IRbEVKAb<S0baTNU##?(M##+=abZ2",a "#####U$cb`&G;&#[QEZZBX;VQb[):Bb#@W&#O'-(#;Z[##;V/bZ2",a "LXaba4P2$#7.*V^R7,PZ23[4%#BMT'#+Y$##%G.^`RSU`^2@.###",a "<XbbaDRA##778V^*'JP##0GB&C)3+AbcQ5Ta&*FW`VUD$#S0M%##",a "C@%##7=(``JM+H#K]/ZZB)#/LbJB#<bO9X*##<R/##a<&##=?bZ2",a "5#Rba8ZP-#_I-`]27-cXRE<,)#'MQ0#[Z.'#%$.^`.MK`^*",a "#D+$#)VDH`RJa&$C_/]'3XALRb7c58b(ESZa.a+b`V,B###",a "L8M_aXJ_P#GT'V^2;R9UBCaOMB'U?%#'J3'#C:/$##",a "C//*#QXA*`.I=Z]J=/=&#%-X(#<O)%#b-Eba.3Rb`&",a "P.7WaH0HR#K>O]$+S5JZbMD2PbUS3Ab4DNba$",a "#9G1#9%GK`V<):]R>X`Y2&*6##SX<##IL(###",a "LJaTa(]?##33VV##WEW##$S4##aT$##",a "CQ;-#SEE,#3X@W^R2=RZB=][Rb(XaBb",a "Z(-]ab2UZ`2+a`^*Wa##CH<###",a "#<>%#/3Q&#GU$%#CTM###b+###",a "<N5baB>%b`*)Fb^2ScbZ2",a "C:+##7@*##/M###K=bbZ2",a "03bba2bbb`^8####",[0,0x7effffe7,25],[0,0x7effffe7],[0,0x7f000000],u 0 0,z 1],
    [a "###############K$]bZBE0bRbOB`Bb]?_ba^)ab`&",a "###############K-9bZBO^^RbG1cBb]H'##_S8###,2###",a "##########W2$b^R6@`Z2Qa.#C-(W##1([##KK`b`J5Lb^*",a "##########7=:a^*b:(##aTc##W'0$#(P'aa:22^`:D^`^*5A###",a "#####-P.b`6LP-#CGN@#S%H2Qb]*R<bLQ%_a`3@&#_?.&#K>[bZ2",a "#####]JCb`&[)2#Ka6?ZBF5HMb;FG?b#YU3#KO5;#[X`'#[`,_Z2",a "8T]ba,TG(#';/*^b++GY278a,#FY29#3.[$#Yc5M`R`#X^R[Y###",a "03bbaTU,%#'GO*^*R*&&#(I]2CaQC<b$W1a`FL0+`Va5'#SJb/##",a "G%.##=GbU`:3@F%K[CRZB#PY4bSX_`aWYBB#K&Q]#CH&5#;?6`Z2",a "0$WaaXJER#_U@AZ23c)Q28OX<#_%Oa#'%E:#E+$O`:*,W^*",a "`]%(#a];._2Qc>'#c#(9CIA^#CQJQTac&O;aVZ$]`JE<%##",a "`S/TaHWE+&WD6D^2>H<BB^ZF9B;<)+#K0S5#344)##",a "GUPB#QSD/]>8PIYJWE&1#<O-=#E%,.#&?[aa>;Na`&",a "`)T/aHWE+&K0'J++[F5ZBRBCGbA*b:b</+aa$",a "+H>b#A+@E_6OB[W2a<aURaSN##/GF$#IP@###",a "H_?&aZE3^`FC7:&#HEK&#Z<=$#1K3##",a "/P<O#ObHO#CXR8^R6-`YBU(ERb_;cBb",a "H48JaB3Z>`2VBW^*KG$##B)###",a "]X(-#WQS2#':c+##L'&#C<]###",a "8A*`aR-)_`ZP2a^2TSbZ2",a "O*D##';?##__###+^]bZ2",a "8-`ba2bbb`NK####",[0,0x7effffe7,325],[0,0x7effffe7],[0,0x7effffe7],z 1,u 0 0]]
theorem rank_43_19 : (CJ0.blockMatrix source 43 ((19 : ℤ)-26)).rank ≤ 171 :=
  Fast.cell (z := b43_19) (Fast.bands [(0,18,26),(1,19,24),(2,20,22),(3,21,20),(4,22,18),(5,23,16),(6,24,14),(7,25,12),(8,26,10),(9,27,8),(10,28,6),(11,29,4),(12,30,2)]) (by decide +kernel) (by decide +kernel)
private def b46_17 : CJ1.Block where
  bank := .rightLow
  cap := 159
  free := [(21,1),(22,1),(23,0),(23,1),(24,1),(24,0),(25,0),(26,0)]
  vectors := [
    [[0,0,0,1,3,3,1],[0,0,0,7,14,3,0x7efffff9,0x7efffffd],[0,0,21,7,0x7effffc2,0x7effffc5,0x7efffffc,6],[0,0,35,0x7effffad,0x7effff36,0,129,40,0x7efffffd],a "#####)$###SSbb^RXbbZb0%###`%###(bbba8abb`*#####",a "#####M####_Nbb^J,$###4'##C&`bBb0Wbba0_bb`&%####",a "*####W[bb`:1$##[VbbZR]XbRb*cbBbE+####)###Kbbb^*",a "$####5`bb`**$##K%^bZ26YbRBO6###-C###C$###Ccbb^*",a "VbbbaZ2###OV_b^BB'##3;:########*Hbba0Ybb`:$####",a "#####Y%###G4ab^RM.##CQ'##CC.bBbL;bba*2###;.####",a "#####MWbb`2&'###EUbZRcJbRB]=###:K###9)###[`bb^*",a "#####5B###'6cb^27+###aB##C?&###`QbbaH]bb`&",a "#####A$bb`B`*##CT###C?LbRBJUbBb7$###)$####",a "#####Y@$##'6cb^*2cbZRW*###M*###7$####",a "#####U7ab`:T&##[K)##S0###C:abBbObbba$",a "#####Y@$##G[ab^JH_bZBPabRB`bbBb",[0,0x7efff82f,0x7effff72,474,113,7],a "#####5B###C6####_bbZb`bbRB",a "#####MWbb`.Zbb^:abbZ2###SB",[0,91,32,3],a "#####Ibbb`^bbb^*#####",u 1 1,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,14,43,44,15],[0,0,0,98,204,52,0x7effff8f,0x7effffc5],a "##########;5###S2###SF_bRB%cbBbJabbaX%####",a "##########KA###+W`bZb@WbRbOabBb%@###;6###7_bb^*",a "#####72###'Q_b^Rb_bZ2YA###5P###OWbbaVHbb`b#####",a "#####/,###WL^b^J^1###ca##CEAbBbT5`ba&#bb`>A####",a "E$###Y>ab`>H3##S8$##S(U`Rb-0aBbWW$##-A$##?cbb^*",a "1####U<bb`^12##+;baZb[L`RBKa&##_I*##3R###O=ab^*",a "a_bbaL=&##;]7b^:MU##C,4(##_P###,acbaB@`b`.7####",a "#####;J###?=Kb^:8<%##bJ$#COWWBbc_XbaXV%##3W%###",a "#####KF`b`>JY##+R:`ZbB/]RBa_'##%B,##_]$##_@bb^*",a "#####GM)##W.Ja^:+;$##[,*##2R$##T6_baBHab`&",a "#####?VUb`&UI$#[GH##SJ5^RbaD_BbO(###C4####",a "#####3F6##/&Pa^B44aZ2X:$##YU$##';####",a "#####;#Mb`^QM##3'D$#CS3##CNMbBbF]bba$",a "#####GY5##''Zb^B'5bZB;LbRb^`bBb",a "######UVb`:a]b^BM-##CL)###b####",[0,12012,5226,38,0x7effff95],a "#####'#ab`Rb`b^R<bbZb]bbRB",[0,910,396,46],a "#####S_bb`Jabb^2#####",[0,0,0x7effffff],u 1 1,z 2,z 2,z 1,z 1],
    [[0,0,0,11,36,39,14],[0,0,0,77,179,66,0x7effffa6,0x7effffca],a "##########?1###+8###C:`bRbNcbBb-abbaF%####",a "##########';###+HabZ2(YbRBQ^bBbL:###_5###S_bb^*",a "#####%/###3K`b^2`^bZb[9###@N###/_bbaPJbb`Z#####",a "#####1*###GT_b^:J+##C'Z##C)]bBbKP`ba^[ab`:>####",a "0$####Xab`26.##SD-###`7aRb%#aBb;1$##;>$##3]bb^*",a ".####=Fbb`BS-##[_=bZR^R`RBW,%##;Y)##-B$##KEab^*",a "U`bbab=%##[YFb^2D,##Sb.'##W,%##<:^baT7`b`b4####",a "$####W=###;5Sb^*W;$#CFA%#CUM[Bb0LXbabZ###;O%###",a "VbbbaR@ab`*VD##+;WaZ2OR]RBY@$##@(+##9C%###Dbb^*",a ">$###UX&##_]0b^ZJ%###V6(#C,6&##DE`ba`Fab`&",a "8]bbaL(cb`R[U##CK1$##&3`RBXC_Bb4Lbba>3####",a "L2###[0,##3)Bb^*6;aZ2L2###L?$##U>####",a "RCbba.UYb`Bb+##[&)$#3IH##C.XbBbM]bba$",a "^Q###=])###C(##CHIbZb&LbRB+_bBb",a "<-bba4-_b`^C[b^RF%##S%(##C%$###",a "^Q###7E$##O`&##3M$##S`bbRB",a "RCbba2Hbb`V[ab^B9bbZRcbbRB",[1001,143,134,32],a "8]bbaPbbb`J####3#####",[91,0,0x7efffffe],[0x7efffff3,0,0],u 0 1,z 2,z 1,z 1],
    [[0,0,0,105,329,344,120],[0,0,0,735,1582,464,0x7efffca1,0x7efffe21],a "##########W,%##[/%##C6IbRbY+bBbcUbbaD9####",a "##########OH&##K6SbZR_IaRb7ObBbS@&###C%##'Ebb^*",a "#####YU$##CXJb^B'HbZB+G&##DQ(##:_aba6M_b`F*####",a "#####]'$##_RBb^:SK$##:K*#CN%`Bb8$NbaF.Zb`&Y&###",a "B.###79Wb`*][$#3[D###NCRRb&ESBbU#0##;6/##G-bb^*",a "L$###UE^b`Z2S$#K`[[ZRG3PRB_`=##EC_##34,##'`Ub^*",a "4Lbba46<##+_)^^B[W'#36WJ##AO-##FY5baPOLb`JG%###",a "#####CG'##GT5`^2A$4#C362#C).SAb<6NaaZG2##[U:###",a "#####%`Pb`6S/)#SV*QZRG85RBY9@##&*-$#)46##+G^b^*",a "#####+[S##G*'Y^2+_*##]&X#C)(7##P&Iba`CVb`&",a "#####E$Ca`FH3.#KO;)#C)CBRBDUEBb&Faba>8%###",a "######T/%#G&1Z^*N/UZRK=*##LO0##/L&###",a "#####%IF``N`/'#;:..#SUA&#C<a`Bb92bba$",a "#####_`&%#G+>b^*N+^ZB>a_RB7EbBb",a "#####E0Oa`J`2b^B3]##3US##C@,###",a "#####C)J##COI##;N*##SZabRB",a "#####%0Vb`:?Ub^*G]bZ2$bbRB",[0,5460,2216,299],a "#####EQbb`Jabb^b%####",[0,0,0x7effffe9],[0,0,0x7f000000],u 1 0,z 2,z 1,z 1],
    [[0,0,0,560,1785,1904,680],[0,0,0,3920,8680,2856,0x7effedf1,0x7efff561],a "###########B.##C<0##3-[`Rb=/^Bb$NabaDb$###",a "###########,6##+JRaZBI=[RbSG`Bb+K5###J1##'9`b^*",a "#####CG,##?/$a^2^?`Z2&M5###BC##b+_baFROb`FM####",a "#####CR(##GL8`^*b0+##MNL#C#.XBbT&1aaV0,b`&&9###",a "3`###=4%b`F`W,#C*>'#3a<LQb/4GAbSGb##+W+$#'1^b^*",a "S+###59Kb`FA0,#+U+?ZB%R:QB;H#%#3T1(##.,$#GcVa^*",a "-*abaT@(%#W[JI^*+%8#CEI6&#[W4$#c,:_aFOX``*c1###",a "######.;##GZWT^*SK9$#5L@$C[XP<b4B;[aDBM##C91%##",a "#####E%Da`FG-C#K^>KYB=L)OB'QY$#C0/)#[[(%#GYHb^*",a "#####CMb&#GS'0^*.XC##;&7'#S(+%#<Y+aaV%Ua`&",a "#####-@0[`FRP[#C:&L#37ZDPb@^>@bcWKbac*1###",a "######-8.#G:#8^2YKWY2MV=##/_'$#+W;###",a "#####%8EV`FQ76#CSBc##MP:#CaUcBbc/^ba$",a "#####CQ;-#G4Fa^26OKZB'MRRb'c^Bb",a "#####aECc`J9H^^JWD&##[7&##>#$##",[0,388960,205608,29664,3448],a "#####EG&b`Jcaa^RQHbZB)[bRB",[0,24752,9496,552],a "#####MXab`Jabb^JE####",[0,0,0x7effffe9],[0,0,0x7effffe9],z 2,u 1 0,z 1,z 1],
    [[0,0,0,165,548,603,220],[0,0,0,1155,2748,1086,0x7efffaa3,0x7efffca0],a "##########G;&##[:(##SO;bRbD@aBbJCbbaZJ####",a "##########_K(##KBNbZR6K`Rb%VaBbZI(##SR'##[.bb^*",a "#####AW%##;]?b^2;aaZB;5(#C)P-##aAbba<_cb`Z/####",a "#####5O$##/a2b^Z7c$##5.0#C-YbBb^^?ba.FPb`^T)###",a "&5###WBQb`B^H%#3.Z%##A.JRbaEBBb$84##[):##WFab^*",a "H%###U6cb`JDB%#K1UZZ2P)@RB_I?##KNM$#C<>##CFKb^*",a "CAbbaB)G##;#Fc^2T+$#3_Va##KSI##$)^aa2D6b`*B'###",a "1####/5)##OV9_^*,a6#C_&K#C1?:AbT[<`aF;(##;^N###",a "a_bba:`Kb`>4U*#KB[RZR-HRQB5D/##b%_$#=(O##;,[b^*",a "O6###QIc##'bGW^B^IaZ2U31$CaIc##PY@ba,`Jb`&",a "WTaba`6;a`*8=.#38`6#C%7=RBS6+Bb$VZbaR0'###",a "58&##+3-%#OY[[^:H3JZR@:###JP8##KH*###",a "Q<cba^RX``N?J$#+'b2#3;?-#Cc+aBbUHaba$",a "KT,##)OJ$#C3F$#S_L]ZB<4]RB<VaBb",a "/#Xba8<)b`.C.a^2E2##SJ+$#C05###",[38610,47190,59598,16278,534],a "#ccbaZPcb`bZSb^BBXbZ2#abRB",[12012,2145,1360,408],a "%#bbac]bb`b2####)####",[910,0,0x7effffcf],a ";abba$########_*",z 2,u 0 1,z 1,z 1],
    [[0,0,0,1320,4440,4959,1840],[0,0,0,9240,22425,9440,0x7effd4ff,0x7effe3b9],a "##########C'>###_P##3D+^Rb35VBbEI^baT0(###",a "##########C*P##KND`ZBETORb-XWBbK(P##+DK##G-cb^*",a "#####SF9##'RM^^BI5ZZ2#BL##O:<$#L@bbaHM/b`FN$###",a "#####3E0##?9%]^*?81##YUM$#3J+##bWF^aFb?``^6c###",a ";3%##%FW``6':7##1;<#SM^_Ob[DM>bSYa$#C)*&##XVb^*",a "K7###]H-b`FKR6#Kc9$ZBM/FNB'V(&##)O0#+b,'#GGZ_^*",a "cV^baR5B'#'>80^**;%##O=T*#UDI(#TRKZa&3Yc`&0I###",a "L$###C4U##OB*F^*K6=%C1M2(CC`Q6b$/-Ma67?b`*F`(##",a "4LbbaFM*``:I;`#+B[+YBPE]HB3:;##ODE2#CJ?)#W7_a^*",a "35%##SX/*#G:LI]2%YLZ2-_@,#'Q(+#`W5_aVXL_`&",a "DaYba6B%V`bF+;$#6^H%35bUNb+FT;bNCDaaD]G###",a "'?;###$54#_'E-^2LJ^Wb16LRBS^I%#+S)$##",a "T#3ba&bPQ`:AA-##UGc$#^&A$C[1cBbF8Vba$",a "C;)$#SC`/#SP70#+Pa=ZBV14RbOCVBb",a "$VTaa6-V[`^AIT^2?/bZ2E`*##KM%##",a "aa$$#C8[%#;`X)##YI'#C<S###",a "T)9baFQ0b`FN:a^2VOaZBJNbRB",[80080,17160,5680,1920],a "DIcbaV9bb`ZJ%###.$###",[5460,0,0x7efffea3],a "4Zbba$####Cabb^*",z 2,z 2,u 0 0,z 1],
    [[0,0,0,7480,25440,28815,10880],a "################4I$###c*###%*##:WSba6(Nb`&",a "##########C<<%##(6'#C$RGRbS]XAbM0Gba4[A###",a "##########CMb&#+G>UZB-^4QbG;[Ab;ba&#KEW&#GB:b^*",a "#####3Xb$#G&QJ^b33/Z2=_H&#MB/+#KF7##G=/^`F`,###",a "#####SO/$#'2=A^*G00$#,'E,#3>H$#L6SIaF6)S`>B9(##",a "+U/##UKOV`.cCT$#;&>%SXX(BbSF))bINY,#C(`5#C8Za^*",a "[W$##%a4^`FU]Q$+DHNUBAGA9B[b[1#C8H1$S/4?#GF'P^*",a "L3Kba:C7<#GWCHZR4IRZ2E<;N#Y0;F#D:.6a>SA<`F%I&##",a "S+###C[?'#?`J@c*G^30#1aIACC/#Ba<H<#`V3.W`F.KG##",a "-*abaF>NR`*VF:(+SG+QbN/,Za#<8?b7P_8$S<JM#[JFc^*",a "C(/##3>VK#Wc%2W2'19X2'3NV#O+<T#48NRaVccM`&",a "4D3baV>FY_2D8H*#G5`13?)V=b'F^Ya2_@WaTVG&##",a "3Xb$##>^D$O];BZ2>X]IB++3OB3Q:0#G+6*##",a "HQ)_a&H'A_*$4U##&F/-CVPT+#C'>##b=Raa$",a "#HM(#3G?,$C7F0$+80,XB]T%Ob'CGAb",a "D-TcaVG/:`NQAS]2cHTZ2JVC##?Q4##",a "3:/(#CG73#K_=G##aD=##Q6+##",a "B4S_aF*F^`V*YZ^2=TcZbOO`RB",a "C`A$#SAR##SL5##+5cbZ2",a "4UDba69_b`Jb/###--###",[24752,0,0x7efffd77],a "X=bba$####SNbb^*",z 2,z 2,z 1,u 0 0]]
theorem rank_46_17 : (CJ0.blockMatrix source 46 ((17 : ℤ)-26)).rank ≤ 159 :=
  Fast.cell (z := b46_17) (Fast.bands [(0,22,25),(1,23,23),(2,24,21),(3,25,19),(4,26,17),(5,27,15),(6,28,13),(7,29,11),(8,30,9),(9,31,7),(10,32,5),(11,33,3),(12,34,1)]) (by decide +kernel) (by decide +kernel)
private def b48_15 : CJ1.Block where
  bank := .rightLow
  cap := 152
  free := [(23,1),(24,1),(25,0),(26,0)]
  vectors := [
    [[0,0,0,0,1,1],[0,0,0,0,9,4,0x7efffffd],[0,0,0,36,0x7effffef,0x7effffde,6],[0,0,0,84,0x7effff59,0x7effffb0,80,0x7efffffd],[0,0,126,0x7efffddf,168,360,0x7effffac,1],[0,0,126,0x7efffc11,1344,504,0x7efffdb8,44],a "#####K%###GYab^:L)##3=^bRb[UbBbI*###Sbbb`&",a "#####+$###G+bb^Z>,##3;KbRbWYbBb+E###Gcbb`&",a ",####WUbb`&+'##KYLbZ2N7###-C###<Kbba,$####",a "$####=_bb`V0%##+VKbZ2bb########DYaba44####",a "VbbbaF8###/Y[b^JEM##3[+bRbM9bBbKO###=`bb`&",a "#####Y%###'G`b^*_A##3W9aRB9L###CA$##-Fbb`&",a "#####MWbb`:#)###$4bZ2K9$##O6###Z-bba`&####",a "#####5B###W;Xb^*&V##3O7bRbF@bBbS2####",a "#####A$bb`ZW0##KF;bZ2R*###O6###&abba$",a "#####Y@$##'IUb^J[7###-(##C>]bBb",a "#####U7ab`RK,###2cbZB[^bRBM####",[0,3003,0x7effebe5,396,312],a "#####A$bb`2W$##37###3ZbbRB",a "#####5B###'Ibb^2ZbbZ2",[0,0x7efffe95,39,9],[0,91,4],a "#####Ibbb`&###_*",u 1 0,z 2,z 1,z 1],
    [[0,0,0,0,14,15],[0,0,0,0,126,66,0x7effffc5],[0,0,0,504,0x7effff32,0x7efffde5,90],a "################6%##35ZbRb%XbBb'6###-abb`&",[0,0,1764,0x7effe2f7,1512,5715,0x7efffaf7,15],a "##########3Q$##K^GbZ2_%$##W-$##bT`baX7####",a "#####SG###/+Sb^*I;$#3M9bRb?J_BbZW$##U^bb`&",a "#####S2###GaVb^*ab$#3O;^RbCF_Bb;B+##%@ab`&",a "a$###;+`b`F@[##;;?^Z2Q1&##%X+##c0]ba.4####",a "1####I0bb`VAA##+&+^Z29@/##'[&##4&PbaT.'###",a "a_bba<L'##?RAa^*[O+#3DKYRb+(VBbK/.##E:bb`&",a "#####;J###WKAb^JU@)#3'=NRB;H%##SX<##5Z[b`&",a "#####KF`b`N44$#SO<YZ2/G2##-O,##(-UbaP`####",a "#####GM)##?<U`^*&(-#3/]cRbU;XBb_b&###",a "#####?VUb`&bW%#KaK[ZBI4bRB@@(##DCbba$",a "#####3F6##G'8`^*SA&##E8%#CCDaBb",a "#####;#Mb`.,Y$#SS/bZBAOaRBX-###",a "#####GY5##_.)b^RBZbZ219###",a "######UVb`V>5##S1-##3G`bRB",a "#####;Z(##W)`b^Ra_bZ2",a "#####'#ab`BTbb^B8####",[0,910,186],a "#####S_bb`Jabb^*",z 2,u 1 0,z 1,z 1],
    [[0,0,0,0,11,12],[0,0,0,0,99,55,0x7effffd2],[0,0,0,396,0x7effff72,0x7efffe54,69],a "###############CV$##C>cbRbcYbBbU1###Kabb`&",[0,0,1386,0x7effe9d5,858,4510,0x7efffc2e,11],a "##########K9$##[2NbZRQS##CLa###[5abaB2####",a "#####[?###?WVb^ZZ$$#SEKbRbY8`BbX:$##__bb`&",a "#####;/###/UYb^JLB$#3MQ_RbP#`Bb&A)##-Zab`&",a "F$###UV`b`V,M##KYO_Z28a$##`^)##NO^ba</####",a ".####[<bb`ZH9##;T@_Z22K+##M_&##2NTba^%&###",a "U`bba2;&##K-]a^JH))#3$(]Rb)RXBba1+##-Fbb`&",a "$####W=###_QKb^b+B'#3L,URB#####K<6##)[]b`&",a "VbbbaR@ab`22Y###CHcZ2%W,##S*+##F`Xba8N####",a ">$###UX&##[XHa^:K?)#34U_Rb(&[BbAW%###",a "8]bbaL(cb`BEP$#;bE^ZB<]aRB&c&##:Mbba$",a "L2###[0,##7-Aa^::^$#CQU$#C%baBb",a "RCbba.UYb`*@b##[QMbZBR(bRB1*###",a "^Q###=])##;5Fb^:UYbZRO1###",a "<-bba4-_b`Z,+##K$*##3@abRB",a "^Q###7E$##_'bb^J+abZ2",a "RCbba2Hbb`NTbb^B/####",[1001,143,99],a "8]bbaPbbb`>bbb^*",[91,0],[0x7efffff3,0],u 0 0,z 1],
    [[0,0,0,0,165,190],[0,0,0,0,1485,924,0x7efffd18],[0,0,0,5940,0x7efff958,0x7effe4ef,1095],a "###############C'>##ScDaRbRE`Bb/P&##OLbb`&",a "##########;67##+H@`ZBO5###(',##)._baB(####",a "##########;67##+00^ZR$@-##1L4##=4GbaDZ&###",a "#####+T)##/(.`^J@V1#SL[`RBY.6BbF/9##E1bb`&",a "#####Kc%##WPY`^JKY8#3O#7Rb6K(Bb9]M$#=KPb`&",a "0:###I5Bb`NLP,#K/&4Z2`S4##*a[$#[Ecaa<*&###",a "H%###=(Zb`Rb1(#+cK/Z24cV$#SRA$#V&1_a4KT###",a "CAbba`7U##SR`R^ZRF9$3.ZaQbCC%@bU%,%#WM[b`&",a "1####/5)##7.J]^25($$3U/'PbS,*Bb3;5(#a<Na`&",a "a_bba:`Kb`R/A/##DTGY2X4Z$#+/L%#J*8`aH*.###",a "O6###QIc##'$AN^Z`Q;$3KONRbNLP@b[:R###",a "WTaba`6;a`F_H;#[:C)ZBOR>RB<D'$#(:]ba$",a "58&##+3-%#GGCM^Za^7##bYG#C)DQBb",a "Q<cba^RX``2L>0######S7$RRBQ]$##",a "KT,##)OJ$#W=9]^*`J^Z2a)'##",a "/#Xba8<)b`>c6$#[]6%#S^GbRB",a "5>,##O%:##3C$##S1?bZ2",a "#ccbaZPcb`>>[b^bE&###",[12012,2145,2200],a "%#bbac]bb`:Ubb^*",[910,0],[0x7effff98,0],z 1,u 0 0]]
theorem rank_48_15 : (CJ0.blockMatrix source 48 ((15 : ℤ)-26)).rank ≤ 152 :=
  Fast.cell (z := b48_15) (Fast.bands [(0,24,25),(1,25,23),(2,26,21),(3,27,19),(4,28,17),(5,29,15),(6,30,13),(7,31,11),(8,32,9),(9,33,7),(10,34,5),(11,35,3),(12,36,1)]) (by decide +kernel) (by decide +kernel)
private def b49_16 : CJ1.Block where
  bank := .leftLow
  cap := 142
  free := [(10,2),(11,0)]
  vectors := [
    [a "bC2;X0Ab+:aO5%FE$QZ'0JMHD#>(C_/4'I[XKVH>*<1)Y^RUTSYBTb6LI[CR=`YBTOOBABa&-(_R2cc('1=9.0V:L@SH0M4P%=@9-)*'Y]9K-%?2JcKH(#>",a "3XY>HY=[#>&_3CV^>V=+RWDIUZEGK)Z=5,60+E>VN(VZ11JV;:c]T,X9,(.cE#SKN*^'S)$6Hb&R)*4W+S/2-<,Na`7@';K^.YY2_+-9J]^+'",a "E,AB7<)7MEXYJ=6RT/Nc_27^S]Y)TSD8)@$1HH`1'KSOV-KJXQ+%BPLN1b2XWG+K1O^3'0A-U+[+T@U@PaNB%R3-,)O?1B7T7#$",a "V@(F'WC5(OK3R?b`?a@-P^%5Q'KWI^R?Z4.&*5T7)?A.7M??5TSYbR&JQ'$'9Q/FJR=`JB8-EY&*P1`<&OAN]3A&",a "(UOIV-MV4ZS_a4S[QEW%ROG)c&=3[2(KIIB76#T,O)c3E?DH87B0;E+I065Q`(X2X^Hc2%H(0(S:G(",a ":)7ME>EZ2'IQQH=#SL_#]AR&DX'=ECM4T&P[L>U):3D$+#3B/(N+'VL(#XQa=S*a<_($",a "K=^P5E,Ab7;<9&Z(C<3LPNDG.D^W*%NR,c(:;$b:?H.>4Q;MCS'N8);X(",a "]QET$JBJCH>S09)EX09)UC.8K5+T4Z?<&UKE#_C##W`G8&(",a "/&-XSFG6Vc&JO,cXA[#<:8;W(:+;>UARbU*,$",a "@:T[C9;EZ4@S-,3U#D23)#;W(:",a "RN;_2*^6PL*#####",z 1],
    [a "cbbBbKGK.QC/(]GbJbH>A@U`'ZM&X/K='38_(T`Pb[4V&$]1=A3C%^$IZ^?J,bY=OK@>/+%A*[U;#b2bD_N?XO>$QS-a&H$'([-+@U)9U,IJ?IA`N`X'-30",a ":4:W3,`?4(40F.QKVD&87D)</7O40;.*'YEC]=C$KbTF0Y'A*c16F+I/5.Z]&[):]](=^$J0*T$AWGXF*FZ.0Z^RXB:W4+8c>7UO[:6I7/V^$",a "XEQ+ET2W(:7[LKBA7;8?$$<-[%@W-&QQ7_FOCSa&KQKL`_+3E&5.<'ME+&<S@M6],>$@c^6FO+$&3c9>,126%QB](0FEZEM*^O$",a "6W(@VF?QKD-BS(8_J]2b/:C]64:2+EE4[E<DA]DJ-C9:cV/Da#2VST5XN:.bS%-06<PLa6']-:6$20']#0N+R$?#",a "S(@T(?F.]I>61:=P?Z>T8/^@0J,D+8K]J30D<$OJ)2,=bP1EB*c)CUF:(J_NY;&4=ENU$CXYV7/TO%",a "1:W(:AG.]INI=4&PU79?42Y4a<IVBV?WW<1J6)58Z*8@8'R=NCGL<1]=:J3_?b<.ZIQ$",a "OK.=KKBQKDEMOKBa]R3bO*5c7'Y99]V4OFCa&5Z3cb#`]7R>>CC>.YH='",a "-]EQc]7W(:GS>4&0:`3b/0,=ac7K(Ab$c*MaF,XP]ZM('D*",a "K.]%.:'@4(@-bb`F]+4b?>8]Rb3HRAb8_=Ta$",a ")@4:?^PK.QS,QKB1LXbZB+Y_RB",a "GQKNPL4:W2&#####",u 0 0]]
theorem rank_49_16 : (CJ0.blockMatrix source 49 ((16 : ℤ)-26)).rank ≤ 142 :=
  Fast.cell (z := b49_16) (Fast.bands [(23,23,1),(24,24,2),(25,25,3),(26,26,4),(27,27,5),(28,28,6),(29,29,7),(30,30,8),(31,31,9),(32,32,10),(33,33,11),(34,34,12),(35,35,12),(36,36,12),(37,37,12),(38,38,12),(39,39,11),(40,41,9),(41,43,7),(42,45,5),(43,47,3),(44,49,1)]) (by decide +kernel) (by decide +kernel)
private def b51_14 : CJ1.Block where
  bank := .leftLow
  cap := 138
  free := [(9,3),(9,4),(10,0),(10,1),(10,2),(11,0)]
  vectors := [
    [a "&<DOTa[YV0&J8U*Vb9>5V/*48>Z%<8F(+#*O_,;94[3[-[=GIKG;P)I+#7S1S(WN?:^c#?7_24*';GH_,PNa<<I@=;FG^VDU@R_YV5UASMEG:^6[O2Z,[T6",a "6Q`?VCT>.B&JATAD?04V<bC3<N_JH&2OU7;[QS4VK=QA+A<aMcDA$BS'4U0Q/JQ$5F%*U?WEGTHa00XH53')bH;D@9`$^AAb[YK&Y2'($SP%$",a "'J_UT_.UC??06V99W81''E`7*`+8>P2K.H[1@Nc<F2S[NG-,V>#Q`(6:;#GUIOa6V;PcRVU+,&P&+.#.&&R7+$F60aIB=2*98M#",a "3ba62$'SMLU75HZ*H0aUN?P;DH9%Z=N`$-]N>'^JHLL<5V>8cSN9TH5GP->K*42G@YSS-W(@T-KI[<MTMVL6A:7%",a "SUHHR'Y&W>5'@4($TD;>@3OCY<c.0#$^HTDRaH/`1?A1Y1J-*GTI3V8KbX<(ZQ?8@NY]HcS927(^1)",a "B`40W<B7>N>/_]JJ6bY$4XSJWKK-6(%]$Z2#@F`=cT5DbP>J%_AG778AR<@S7M7)MR8$",a "8>GS$^@$6a0EH]%%HP[2_T>?`>Ua9-LNGAU_cC1]+A)GKA3KC208Ob+Y&",a "0+aWcASEDB/?D>['16V5QO2$Z>Oc)DM-RNVJLJU^`1@ZaL&",a "#####MY+D&U0SZ',.HT'6NbbRbaH3Y;W,$<F$",a "La-ZXUS_b.PFR75,##########",z 3,z 1],
    [a "(#7-E9C*[2%[*5JTZ^2;;@bXP[EN&4/<:?b)`=-A*XVB_5%LO1$;[T*A&9IYK$A&'P7BV=3'-/4b-#/.4'L>ZW#?bS5/=]9FWA@+:.1UI(N'F_N/2Z%NRU;",a "%ac[MSN:?Q4M=?D`@MU6_IDH^1%,8ANcH#6^3@bNDaUEU/8^V8`]/:%<RK6%<=I3I1+#KP5UX#I..I%^%%ZD?%?.0>;HOR'%^MPW8F-W68BK)",a "^.(K._+^LS#`_?.F+*2_ICSN*]TS05JB=7Q':Q%@2/?&Bac5XP/WG7]4%HLGC`Z-91H^EbQ<F2WS]&_^<KD&4HcN)Z5S73,^_V$",a ":5&E7(7&4)N(7^ZV*N5S@HL`%7Q3^E@S74#8<_:4X6cQ5UU)^K<Q>N-%@Jc7E`F531S8_OOWACZP*,*-&APcE*;*",a "]c$T;AG7S<5&9U09$5T5LaEJ=^Z:<.6&Z<.@KK1c,FV%*3H';A>YI+6D&8>YY+EJ7-9``a7=(1-R0%",a "/N1BJZ/I7)AYMK]#Q8NCNK#*5JKH3;a.A],=*b62,NA=4AFL*3K<03TS^H4;N1UA72S$",a "T1ZY6,>%c@.c0,8@[GT(_HC%Z'^02Q.Z/4;>,OL8O_EW-;:a_%)0(-GQ6",a "30,%QB;)*NX8R>R5_VIR[K49K>8?ZP#TZ#W;Q&R9a3_5`G$",a "125.+<,E9LPB8@P3KKbA=EJ0-/`2B=25[YQ5$",a "5`B?UHP;P/)-a;*%####3#####",z 3,z 1],
    [a ">NR_MR>ICWaLQN(IMS--:*':)c7^]JW9+5WX>(c#OC,ZV@9YNN*;G->:Hc;TGSc;4bG)ARJ1;WB[+cTF`Y:V[OYZ&)JBC:*@a?RAE`,['<*,(G91'&>0OI8",a ";22S*9JZSA78]7QHLD]:F/$;.JAb^S_(00RG76OT%='aJc^$XFA>:/DFD,LacHUBVb,'4QL=6D_*I3U0FFK>;,*>ca_;>/A'`OV][?<1CK.Q#",a "J>:]77-CPG0;&OKO(HYC^&:EFW[>$8X^4G4INGAIHJ^C[Q))9B+5,S8:@E)#WZ*RI[A=AT`2[cU-+XC:B,T`C[3C#WGc;N-cRS$",a "Z;?J?X<a@W73YULO)@'^I:5SWa`.R#'T/<>[_FR7Y.Q4`&67+LXA''B#SIXC`_=F<Q?ST$T1QcT=><N_$JEZT@^6",a "Y2U&M/H2JK&Zb7/]P%QJ/E/ZF#[/O':9W>C91$7R&;&#QZGU@]M4UWC2EP_OHc5&'^_00Y4?J(J^L&",a "8,P>(TXR.7]aU73%^TBc4_bXV))$R^9>ZH-$7>4[cC5&;YN)H*YDLcWL,c_#R6_-A,,$",a "&1D^[$2=NW>TPZMK^B7WQ/H?/8&I6P,D3'T96'$F34CG/ZTJKO29#RRN>",a "QIER2=QK&#I/bU$IE^19O[H_V;[O_HW%[0*`92L-6X'#[A(",a "+?('4J.7R;DC/;&9MZCc*:TVZ5M52*PQQ'O)$",a "aY@(,1;WI80PY$=(##########",u 0 2,z 1],
    [a ";FW:1_2[UF_]%R.3cKO:*(J?DD,B0,#VG*FH`5K`<2@=b5]GK[FG*D3]3YY_SH$EUF;YF,3,C9R`^Z*%0)D*MaEA?X9-1TX</U>6M5A:@8AcF`D;TMB/43;",a "[CEM@[6S1&U0<CQY+'60H1[_JM0_8[>CN_G9]H;=O1,$5`XV,RY7aTaF;3^KD=U^KaEJ;LO&c&TH&[:Y88<&>9KP>WJ:TCR'N:7HY47&KW#a%",a "Y&]/;/'cb@O7?Z]1Z>/c#<$+XKCaL<MX'[^Yb.G09XI$THR^+^_`L]/<B+]3aW$C5.FK6Q[(B8T/]$M+;QA5`[Q1RKOL%*N</?$",a "W3)/612/Z>=(KG+)Z_&C$%K?0RF`Ha]V%.*Q@$AFIZ#UHEBV6`+E+)FCZ3E058XI*I%AFI1FL-DNN_(QE5;LK*66",a "7/5XFaa-_#/K8OIT8:6/I-M=;Zb>R+#'H(JW.=A(?TM9WX;A3-Y5;FJD1&'<*aO]6R'aNMGIB?9R;#",a "[]K8B:c`O@I0YXJ&19V=JKc`B5,6#702D1DcU<[Y4YQ*L$[4=@AAVW2(J_[HA/MC@BU#",a "$D8]>cb7aC[%1=-L(.SI5%5-.]*H0B%#,.+,8W>8D[#c8F,VA9H):.bc)",a "4&FSQ#SJ^(a*2V[1ZQE?#]#>J@GF1)Na=[R1)WWUcbS@8C&",a ".I?(OX%X)GS&7Mc9)ZP^8W:H&'WcU2<CTH[)#",a "210)N50F;D%]=*S(##########",u 1 1,z 1],
    [a "S4BP;C:?aPU#RCXZ;/ZH)YKU^0?2*SY;CNUEF-Z=4Q#b#@K9:J)[N[6:0F(UWM:Q[I4>0=Z1PV,%UH:A.Q.QX_H&X/>47WQ#GL7SP.a[a9B/Z&LTU(TBTM3",a "#DAA7$`QIYXB*QLP8aP5W-=K$+2`8VJ1%-H$KNKN5?ND?-cV)G@:K)=^R*^2-)6'IB5C=,-FA)ROQ'3DY8M`.:^>A=(8>1R)J;<20Y.@@+:@%",a "5bJAKWE97&ODF5;,&Q+HEUU+CRZ@MB#8RXHA.2F'T.F,64Z<K.0/S_&AIL`T.FA&b-6Na71%3NP8G53(_C<)XT;PXb>[++S/NY#",a ":M*cDD*.K.Ea-%;c/_(F^)B^T70]9C[R6b]X5I&3a`/&_Y/$$-:SFcKOFM9/)Oa:+%[Q`HUbQX%;Q/?CN'7+>cA9",a "`B,c3L^GL8bO2TO2&%^%,XS-+KFQE;?P#:COZb<S(2UB1#U:<K8VK5DFKTY^T)S]<#_.T;WCRKa*6(",a "W@cL&ZD?)SS*O6A^S^Uc`'8A1&O^A5T+/)`KGG$a0J([J(,$&*.B?E:UK)cY818W[$B$",a "NDF9,aQ-6QTVD?R<=[19.#F]c;_#.DX4Z&C68/N9OcL9PV21GE284,<75",a "6L6-RXLK-U.(;`#2I2LAC0R_W>UK?4Y@TKACMXE^.ZX[.:%",a "<U83)4N21KaG]HK+R?]&X/30-/)3P1PK%H.;#",a "Q]XV>6AcH&3Z:&C(##########",u 2 0,z 1],
    [a "P8LJY83M`-S6b.HQ[Y-<U?P#G,PL;%-F8]IG?C?c99D)-+@.#TWPW<`W#(O==/LK*8%#Y0KD6L)X%]9TL.*#$ObT0TS:>9;F_%)WCZ=V`PU5[BO205AV?J7",a "cM]Sb;PV^%%LL`-^8G$S5INGSC,ZFIS>4Y9H]LHM?KUQH5'/>*>)'U7^?L.R1L'Oc7$O?AWUATV2cI$*-#&E&>L)9>`[&,H=Q+A4U?3#YN2b(",a "7Cc7`]&5,FMVXVK7>>`?&(cHZ>UKI<X-GUO`D0%=_W[P,0_9KH^]YAU)ME/G@:T>>X/SLQ`^a:*Q-EXWE^acL9<KU=N+X+*4DP#",a "A3ROJL^O-YJHR6BCIIZ]_L+-;9,TNZ(#O)6N1_F99/.'b3ZF<U(]ESa))OWP7TQJP(G9L0P[J4Q[KI&L>$A[A.33",a "Y8H4[/KC>*c8[QY?_Q3-R:44]J2O^WBB^Q8VJ.J^X$H=bZO0U:_;R%/%`<];JJ$&2C3KB.:+7A&+H$",a "`-H?I9,a0<=GbS)74^&'3'XEB%(a0M)Xc]*9L-%CcM;;Y#N[E+$G[ONbUC^YIXI:>[*$",a "6-[IMQ-.NU'A^0MZ$0EP/JY(H0$%*9DGZ.RR03](_?K%ZYA$MTL4KJR14",a ";QJ,`%'%V4YCDREVc=98bM:HE^T#$W;VY)4,21b/PE3=S^'",a "O4`@9^[4?ZTbAF340LT<9bXF59&`9.-(OUH>$",a "R1%`Q&<A7@*J4,1&##########",z 3,u 0 0]]
theorem rank_51_14 : (CJ0.blockMatrix source 51 ((14 : ℤ)-26)).rank ≤ 138 :=
  Fast.cell (z := b51_14) (Fast.bands [(25,25,1),(26,26,2),(27,27,3),(28,28,4),(29,29,5),(30,30,6),(31,31,7),(32,32,8),(33,33,9),(34,34,10),(35,35,11),(36,36,12),(37,37,12),(38,38,12),(39,39,12),(40,41,11),(41,43,9),(42,45,7),(43,47,5),(44,49,3),(45,51,1)]) (by decide +kernel) (by decide +kernel)
private def b53_13 : CJ1.Block where
  bank := .leftLow
  cap := 128
  free := [(9,2),(9,3),(10,0),(10,1)]
  vectors := [
    [a ".D2=c<B?:ME2_%9KNW&&?+MP623]'U^3`M;'a:9YTW%%L_U&%//:B-c_G'0FT;[N1Y*YI*2>bM+Z2;D<6M&RWP@C^YJIP#8C(I-7+F6`Q(L6(G3Bb)",a "IF%H6^%OV`9YK7*KF=4ZMVIEFR.+;@-(^3M-[bEWTH552(R`%:#$Y,.;YU[[HU&c2,G1+0:J>X7P.E.a'$NI'&RN8=cDL#3/)9-1Z3Q%",a "PQ4QQ@GUGGL5QG=1J0)0[FI*G@0a-3@<J8,/8;IKZa4B,J/>4`4<NFFE+*C:X<4+T933R^[=XM8_VB.[XJ`C33LB#)%/S",a "B%`X.^2*W73^RD(41'PWB?)V3<V/9=a<1WNJAAH`3+WDDZ[08T?US0EK$BH??RB%4FUDN/D:LH<&SF<D;6+",a "`A'_L44$N'L:W709>416O>b,0B_>#(LEXPC]ACV>U+@,`-3L;P+/G5PIb[V&FAVUU$L&ZVAZ#",a ")'K#-<WZ5O0BHDQO'=OO'cCQIO*H$^I@AB./:Aa$;^4+6T(04PJJI09ac]?%5)",a "^TJ&N0(%X&[<3)`Na,$Y=KN[S9IQ/#CPY,JJ7PI(KZ6/HUE#QFM#",a ">K&(1N2Z=bcBH>WF',]Y<?0[M]X/<*J>F<[Z4_WZU$",a "JJ^'UNBQ0<P<[7VOESXVF3`bRB`1&[:",a "AR2&;,$b9*'##########",z 2],
    [a "]X;/EG8]93#8XPB>.S(@bE2LN$5&V=V=4L&U'F_(E-4@`O/.>Q+/G@J0=F.=c3AU`MP3<S4IKM41A&NU6bUbF/K+R(b$'UA?JHa%6L5.]YHF@2@B;0",a "P?LbLHGa'-XQ?8%:X9DAOb,+MQVLa`,UQ`=8Z.3%O9;+@R=>5VB$G#aXWA8]WYPFSIcOU7W7^>OCK(4+N`MW8&.O=-4O/N$AC<4M$7C%",a ";=2J<OP:L$PacV,4'IS9O.;8EL=HL,JBB'?aP4&%_RN_R)RZH?_^YSNM,?<=JBM]]N<W_.Wc+bL`D;6_P7>+B#]@NT(>R",a "`Q-&RIJ(-15L+3J@M[A.?$,VI-c$G$^_1'OY0AL9XD=MO2[O3:*-ET]bIYB00N_=_/,JI2HNQ7$+1'[G:0#",a ">=>6N]++P+:['<^IL&C>A2Y>_c)M8F?^]+S#RTU1.6=<UPZ77-XOOF@4`&,H+G4ZH/(P^J^0&",a "U?$;13+B;-5>NHaXNL8X-`Xc1X2.1:b[&7VU1D&-aE`H1RD#90KT/C4@4(6D`4",a "&Y_3:6?-5McIcW+5?1WXP*52<8MWMD4JUL&&(+-U83ETECZ#a4H+",a "/I0a*K^,C$C8PP04bLKQ[U(QE9%G33#;J?DS6>ETc#",a "2PVBAa?@+H^)(BC*.?`_C5###C:P=_^",a "..RX>[Y'4U%####+#####",z 2],
    [a "&&###;V@IH<5@?99=FA/F9P1AV3GJ,P@H76*PT5=>=/S^&0@7]95<:>[c'J@7Fa$5$]F1_RI$S.=R4R?J[(^7'%=NAa1-Ea%bJ3FO>B7/3ONJ@a2K&",a "+-(1PB#E77K8/%#C`USP_9@&6*Zc+7S]=UI:[;HRXY<B@L)?T1*$Pa2-^a,GT_*:M(SOJPCLT^M;OI%9+UP_AE<E05]['(%2A647'A+%",a "=P*((+_bKK3$-PJR:RRbI?Y%K<IbcMGVP)-7B%?-7>[B@RGV:0:&A7X)U4FI5;CF*^J^KNEGOO1>P(7G3.b,YHb[T2>^V",a "_O*H'b_)QOU^BcWY@XO.Vcb506K-PX9*D?Kb5KR?P&%88WK5_*D+,LB?aA>@JQ:6V@Hc42+UF]?S:JS%B@)",a "O+(QPI<)QO=4==993+_Dc7a-@IELKYOB1$R0@+H#UbNX:?/%1;8+4_L?Y?c)^<6Q#+-6906U%",a "N##CbKK0VUWV*=99K@J9)M5O=Ic<>S0/O@T05JM&#'-T+;LW_Y1*#$8M'V;J,:",a "c7[]cR#O**4]c<9Y(ND9Y(VEc97E_KD'/#428]Z'>T59T=JIPb`%",a "8(Qa@D[SXV>D'52`?UcVFW`M29A+S<(1J,6C3HCP3$",a "#5DNMFIN**<.a44TF11.6NHA##]=O#[",a "c]4$DCDN**$##########",u 0 1],
    [a "?]C]JMC@$-XX19T+S2^[[*X>^>W-1OZ9.][>-+@W[USaBPPB(:96cSaC?8N1>3GLGP^IZ?bVVIID*E=K90-H+cDW2@ZWAWVS5KVZ88'A-`Z-Y3$AT(",a "XZ/3IX_<7@'(=ZDS4)WVF+A+GO7?9F9Y=B%Z@+B,9XFMXVZ`NR0RPH;ZF6]YFac;`85M>IE(VDcIGF8&TZM$BMP]*]1P-NP2FR<$H16%",a "YG:cXWHb0[O&cJI=&&Q8+7],(SJ7.28FccFC@$H$LH%.OL]`GFEH[M*-6ZF8`C.*P]3+V2133OJ+;&1[`1%D$90973)0*",a "C$$Y8W`8c[Sb8HDBK`EEEY.5E%K'ACGN<>-&O.5?4*bTD)VH3G'3[N<GTNH%1),5FS['@+S/QIY-6G?#BL-",a "V0,))#JGD^Ia_#'Y6#-8BDL?20M>H:ILM].TODYI'bLTKQ9%4NS:E^@VM28YUc2FM''P@0`G#",a "R,SL)C&V4Cc_>B%.G/$Z;P0/4`]bS1S9)]=U7EGSORZ1?6E*_D@R-:+6YTQ<UA",a "7XXC:EX+8$VQ%c?LDbYbS+[/)YE5/$E0@^;I&-E36/:c'^b'&%T)",a "E3=N[1BPYaHbE<A==Y6001E[c$&N1EEKBL:aP>%J)&",a "<>@,MTEK$X#53C@`aUFE%&)bRBc88;;",a "[8b]O7E$$#%##########",u 1 0]]
theorem rank_53_13 : (CJ0.blockMatrix source 53 ((13 : ℤ)-26)).rank ≤ 128 :=
  Fast.cell (z := b53_13) (Fast.bands [(27,27,1),(28,28,2),(29,29,3),(30,30,4),(31,31,5),(32,32,6),(33,33,7),(34,34,8),(35,35,9),(36,36,10),(37,37,11),(38,38,12),(39,39,12),(40,40,12),(41,42,11),(42,44,10),(43,46,8),(44,48,6),(45,50,4),(46,52,2)]) (by decide +kernel) (by decide +kernel)
private def b56_11 : CJ1.Block where
  bank := .leftLow
  cap := 117
  free := [(9,0),(9,1),(9,2),(10,0)]
  vectors := [
    [a "0Q>.9^?GL3V(J6`825FPC6N:2&Uc7)J,N&%HFc[K:ZDQ0/37+%:C[L.?Na,L4cO3-C.%+X]#:%`/GP`bE@X'DOE_F4;_AEQ8:9SJNYH-c2P2(",a ".;,,5E8/ZO,THMVQ]>A])CSFTAF[+6VLYU]1K_*cMAU$T9-VAK8&.D7@MK/bDJFCa^*-$b=T27,Q98EFO(,*DMP/GVcVRb*_1a#",a "P.###)?3##GI=.`()ZLY=),(Y-_T];8Z-:]4Q>GB*)RFII8Z6*_Hb8TU*FHX.PQZK1,?/HNO,]E@b%2V#N?#-1%/",a "V+#SB5ZcP=<0I=FE_K.ZIZ53E7'Z(+XMGY_/&DG%WF':GEMI,E.S+[b)_8*`KS>]E8H11S@$55.ZA'",a "@2,<TRP4L48U';D)D:?RTYGbUK?$+:A>3Oa--`N<V%4NE)5EbMVOAWU=JCV^H#_<I)J#",a "MB>^X*)D>X9*1BVITPN$#3;L:;N/S:,1U#4&3F7`?Y@D_I#0_+8)UVMc=",a "=cY9P%*TP=TFXI*NMbG*X$H+F^4`:`L/6;2E_KM+BPZ1OG)",a "Q?>N91Z-,5?'-$`(.QVEGA5:&3H3K?S73T)O$",a "I,,cT9@Z9O=.Y>W':.KXUE^^A7",u 0 2,z 1],
    [a "SOP@]:,F'+)@aa_P7-M-ab5-HB'(Y>V&Y43V41VS=R2$SHOX[1`HPHC8'6>F?6(41E,DB_KQ^#L=D(+]T+=:`18TaNQ-.Q%WRD>;2=YE#+65*",a "VFGG+T6=>X)(^O<6L-98^2a$(-')#(EW)869&G0PLb22Y.0I($$[/KSbF%B-:*#50<*@S/NIWI-[Z@c/8F1$?YOaX;=Ua>6)E-#",a "=bbba2,bb`>]<b_(%4?6RL`9?GD9XJ<#R8Q+X[ZURO);3(/*QPZE45>^EXMD`M,:I0F,5Z$(:X,1^,@cZ[]?&1Q&",a "FbbRB?1YYNF?P+5C9/D8^;ZLIH$HDKAQE@)39AH8'T]@MH_3X#SIG]6J^/'?@2?$;:]KC/V=:%U>4'",a "3GGWK)+G',;[X+3OYV5T-,?+cJ<IG*2Z;A`WC7;ARH.52Q.)RG.`5^+@>,4IAA#=D/E$",a "CPP0>a=PP<^*DP<6A<]Z2_',UZ#YM#bS)M.[*M^&Y&IQE.7WTDPX[O=Y4",a "7>>^XPNYYN6U-5D1,_1GC&=RHPF6-Y4*]Hc').]:AJ#SXB#",a "MPP`]aAGG*Z._b_P*=*4E#&=ZRZa&4Y'Gc,`#",a "GGG7KF<>^W.9OP=c4&P::GBc3%",u 1 1,z 1],
    [a "JGG7K2cY9OQN$#`8JCQ:J*W4##7,'15+[EZCM]*;A*2FUVY,8C0(SPU@B..JD4?ON&UF*E`4W+cEX6_O7,V<1WZ;+RO2WW5Q(''DTMQP.[2L%",a "cYYYO$.,,4UZHG+44.H',7&^4VKX&BYb8/@5L:,,QG0ATbAQ^4A_MUA*)@Uc9TISP/M`#];V^RcH.29`1+<%D#3[Q'N;7YI<O4#",a "$####=$###Ka##`H3$H%P>.HN994/*,C;)XB<1>?)8Y&U*,*SS,]EO&NJ6Z5=0>1/=USXVL]NZJ4./b7>.D.Q>*'",a "$##SB9655F5>QP=c-cG'L+0<9?ISXTBP/V,CO74U'SWU@H(D:H#[aMbLO^1%M_#O)M86WT7B@.>]V&",a "[YY)0JZY9P?0QP;@8:,2IFQ'_*<c2c2FP<TbW#UBI]3A$%2/TUQ4bI6PJND.T2[/_4S#",a "HGG','HGG+8cGG+42,##3<'&W:2VV##T'5.#)V-_Q$XU)#a9/COS?-A::",a "-,,L4J555FYJ>>YK`C>X%O+7E'Q001>86U@P7?=#?,^]Q%&",a "HGGWK%ZYYN>)##`PISP8N9b#[R-A=,5M#^Fb#",a "ZYYI01,,L3bIGG(ZOHG)X;+Q8.",u 2 0,z 1],
    [a "+65E'CL?^XD&[#bD4:4PD205,CC2bK.9I'N(77b(;>%@0<bDG40Ab7BQ#H&+&3<EJG'80$E`%/-TcE;*;5ST'$cUR+QZ#['-A6X>W<G4[VPA$",a ")?>>YWCHG+$Y_5EWT)IE'cZOL8,U5(@T&<_FS;`,=*E+:UD7;X9;]@QQ0_R(S&?P<]U:8QZ9/((?9^:JT4(+)DTPRY,)7>J2G@#",a "C#####P####8B#bcFNCG#S_J5>]$*JH5B1JUMPDTF=NP$/P_4]-&FB7PB/HS@MYKMB/B-3H9^]O+baDVGRLW#A,-",a ";##3B<L,,5/$0ZLb$:?E'4%F+]),9MCcT>+O(C2.=5(&b@).OZDb@<'#M4aV2N.H--b9Q#U3+1-bQ*",a "O>>.94T>^WZP(ZN&05N)HNF3Y:EOH1SIR$#+VIVNZ(P09T#AK.<XcE%b,c?<]Y3/IL@$",a "@55UFZB55G/D>5E'=.'#S/6=`*`/1;#c77:(EX,YXJ.3V9,9-?bXaP8S;",a "MGG',E3,,53WUP=4`&S6B*V_,5^-aGP#5+*c(`FQ77:5?W(",a "855%'JA>>Y[5%#b$Y`ZI`WH<[2KO[.,,$(1$$",a "?>>N97HG',O^55D9>L5CKY7#B@",z 3,u 0 0]]
theorem rank_56_11 : (CJ0.blockMatrix source 56 ((11 : ℤ)-26)).rank ≤ 117 :=
  Fast.cell (z := b56_11) (Fast.bands [(30,30,1),(31,31,2),(32,32,3),(33,33,4),(34,34,5),(35,35,6),(36,36,7),(37,37,8),(38,38,9),(39,39,10),(40,40,11),(41,41,12),(42,43,11),(43,45,10),(44,47,9),(45,49,8),(46,51,6),(47,53,4),(48,55,2)]) (by decide +kernel) (by decide +kernel)
private def b59_9 : CJ1.Block where
  bank := .leftLow
  cap := 106
  free := [(8,2),(8,3),(9,0),(9,1)]
  vectors := [
    [a ")/=V):C)Q381O+ZK:L)SA^.,bQR)8_3S9?=T:(JE1,5*E7MSK(X=9c1O;7;JI+WE8cO_aM[&b7(I/V908%Y1L/)`9aX]E8P;#357RRW$",a "C_CTAa`OHZ46V8^<RM)ZSBOH+CO]]7EX%BV#H2MW-W:MV@_-AZWaP+M/]E`6D>WRS1^0#6R,0.`-NRB8L96([M1-(8.D$",a "WX[?6B]a1=3//G@OKT>OC_K(-8?3)D=WD^4#<:X+SG*SR-$;2RO2K'M`#E3b=KVb=-+IV2U5&CV5BF5D0[%",a "$[DXHDC8=)SHQb&aZI%Y]:EDc>FIbcF?,]bAR/b-RI#W-DH8#=2^4)#+%3&05<^`O&5AT/c8#",a "*&?^8P],[.ODPU8:^,PI86&aJ#+b1R343:SIbUJPY:5K%6VDPKJ1IU,1-,X$H#",a "):JQFO6X;[B:Z(bFV8@H>3Y/1KIG8+H(:N8R?9R70X9Xc`aL/?@#",a "bV&21(YSOBaV8#LM^HbO:KP`UM=/LN<]*D4>7SUc0#",a "T<T?9DO8G0JcPJ$(%>(NBb_b]L5]@Rc",a "?+S:_I$`R6(##########",z 2],
    [a "VT%@EO23A-4YXA4@GE`795)aLDHC4ELD[Cc?_C$J.1>:;BO/OE-XH#CNNEb],H*_0URN>4##F]6&c0XcD),V=RAZ(HPV,SGM`A8)?2Q#",a "2(@3+7'KW/.X/:IC&.W.BPX10#N;ZNX+L8&8%14P0*9)7?RHE%4?WDZE.#SE@OF'>=c?Y^)[UZ%6K_)L)6^HL3:55JKCJ",a "F<>GK3cbRXDED4cI&CG+>8V<GI;&8(88G>H<P_5:TR>NC/12>J3A.[71M_[EG'O$<&9OY86GSERV+2:)R_1",a "QQ`;'9Lb/C:@K0ZW?,CS:IWD&0B9&)+$@P]J`T'0V8KW*5_Z^9^,+bc@Y.-77OD2OEbMS#V=%",a "T''Q=922+PI<Y;(P;$8L@&$*5F>_4_#J$F+HG9LBZ,(B7[D]P/L/$)O[Vc5bC1",a "O>QFN(I9Ac`B#1<[.6C[IE25Sa>2HMOF_93;:'4(QK_aDaAP?`[.",a "AV_cZ8K`.E.1?8GX4=DUWJI*YK#H*+F':F?JY(33A#",a "*/RSbY3O0+=9bGS,)$0MY5##`(%DV0/",a "KH(+%B=-C+#####+#####",z 2],
    [a "KF6MV=D_TO^0`-?/VRWYN]O._X`:cK)7*Z7GW*WH2[D`LUICE6L3]ELHEQ^0bJM5AY8@&+Y;D]VJ-D10GXF(L6b`_^E_I,:XUUTUM0^%",a "*RECTA1$V4<BCH<J4aDYNK9UaZ>>6(LL;-5#QI:JIc06V34M^N2HTA4>1V0GKRLO/HO<JT(G'R:U7=C>]=^8RN6*Ma&$H",a "`GP5<1U%PNV6$;RKb/;N:S%bGF%<,EH*8EIW,/CCNFOHQ(/#a2[CJ'D84:`G*G-&Kb6c9B.&SQa.GZMM2V-",a ".(W#M>1>['X8+48:SSC9TZ'6^Ob?b1</Z*U_Wb=4@bI,-KO8#E1_F0Q]L_1X08'?HJ:''38U#",a "R2YMH_GGP@R+Y@(-UATMa08[-$C[9X4/ZJ-4D=0,a52].9Q@=-$ObZ6*41Q`@c",a "N'W3-HZ[G#H+FL/BU*ULX#R>+$RP)+^^)YWA`))cc93TJP'Z/*7,",a "aFPU;0+UYP&Mb`XO#V$4JM@Z&.L^30B>-cS86]4<6$",a "KPE34H;M^R@]6&N+4<_)OV[O[2]O$0?",a "LD6MVGM^.,$##########",u 0 1],
    [a "a/?E#aY.RWW;G;G^4YQFO=WGN+&;%XIX()%,bR0/(J/0KAH`cIP*6b`X;cC8W84WE2M(8**^5^<VE/a7K:;E1+I')O/(R+&3P(Zb<7Z&",a "3c+,NLM@4NRUQG0)R5RKU<<LYI@DKL:2AR=NJ<7)LFMH.]CIM@6NQ;IA*S)MIU-:DA:JHU9)[O-FEFD)4#'5%Q.a1L5JK",a "S')aPQK+?&5KVBX&L2QUGUJ/c^FB%IH_4ITU]GO3B^IJHAI*6E%76P^5K;6EG9GV?7U/H9`*2L'2RI.c[@2",a "CR6$*cXLcR>A,UH^E=VT[OYb$EC#DDBA+07,]b+.(]3BMUL)V7Fb8/:Q4)1J'VVJ;#XKD_%P#",a "BcT5ZI9A7NKJ5=408]F1T5KcK'ZD'&-N<T9E%[$?IK?-?,HMBJ&^.8&2:R46;P",a "QECU`D2&:K3'`O7c-K0SS^3-YFQM*.W?RCT$'#@C%K2INNENLI2#",a ".NBC?-HXN@>E%8L;AKUMPF61R=6J4,Q8SO?)(E'5I#",a "[5R?4'?5`(X@K6UOXF7HX+Va[0O@F+.",a "X<2J?Z[YX6$##########",u 1 0]]
theorem rank_59_9 : (CJ0.blockMatrix source 59 ((9 : ℤ)-26)).rank ≤ 106 :=
  Fast.cell (z := b59_9) (Fast.bands [(33,33,1),(34,34,2),(35,35,3),(36,36,4),(37,37,5),(38,38,6),(39,39,7),(40,40,8),(41,41,9),(42,42,10),(43,44,10),(44,46,10),(45,48,9),(46,50,8),(47,52,7),(48,54,6),(49,56,4),(50,58,2)]) (by decide +kernel) (by decide +kernel)
end R6970Scalar84Rank
end Pack_R6970Scalar84RankCells1

section Pack_R6970Scalar84RankCells2

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace R6970Scalar84Rank
open CompactRows

private def b44_18 : CJ1.Block where
  bank := .rightLow
  cap := 168
  free := [(23,0),(24,0),(25,0),(26,0)]
  vectors := [
    [a "########################SBbbbBbabbba$###a&",[0,0,0,0x7efffff9,0x7efffff0,0x7efffffb,7,4],[0,0,0,0x7effffe5,0x7effffed,63,71,10,0x7efffffb],[0,0,0x7effffc9,84,280,63,0x7effff7d,0x7effffcf,4],a "##########O^bb^ZN###C,$##C(^bBb-ZbbaB####''#######[2",a "#####5abb`NH###KYabZbQ[bRB#####T1###W)###S`bb^*",a "#####-bbb`VG###;^^bZbU^bRBG>###CB###_Sbb`NQbb^*$####",a "cbbbaL-###G9`b^:6)###';##C3SbBbD.bbaPWbb`&,####",a "####b>&###[-ab^bU0###9###C;LaBb(5bba<($##3I###K_bbZ2",a "2####IMbb`b$)##K[MbZB/=bRB/+$##?E$##5_bb`ZObb^*",a ";abbaB5$##/^Ub^:I2###R,$#CU[bBb0Xaba.Mbb`F&####",a "**###]J_b`>46##C))##38[aRbO7bBb?8###3/####",a "OMbbaN9)##C,Pb^:/FbZR5E###*M###I'###Y`bb`&",a "^Q###a/Zb`:A-###%E##CI###C-RbBb>^bba$",a "WTabaB#,#######+.MbZb3XbRBL$###[#####",a "FG$##%6cb`J=]b^*1*##C_(###[####",a "A>abab=&##O-(##3XbbZBTabRbUbbBb",a "01$##A$bb`ND`b^R/bbZBbbbRB",a ")4bba0`bb`NK###34####%####",a "88###;.###__bb^RabbZ2",a "][bba$^bb`.bbb^*###[2",[105,34,3],a "Ubbba`bbb`&#####",u 0 1,z 2,z 1,z 1],
    [a "####################C_bbRbLbbBb5bbbaFbbb`&",a "###############+TbbZBaabRb0bbBbM$####%####",a "###############K.bbZBOabRB7*###E4###A(###']bb^*",a "##########G.bb^*6%###[3###/,###FCbba>Ibb`&'####",a "##########?aab^J#-##C/6##CWZaBbJT`ba`####_$$##+abbZ2",a "#####UHbb`FO+##KRSbZB@2aRb[UbBb;G&##?W$##O=bb^*",a "#####]Ubb`&E+##+4(bZB0WaRBF9)###0+##MS_b`BB^b^23####",a ",abba4A%##'/<b^*D7$##b](#C#&`BbD%Vba6J_b`>6%###",a "UbbbaXU###;aGb^*T(&#CWV##CKONBbHLUbaD&3##'0-##+*bbZ2",a "C&###9%^b`._:$#+4A^ZB_-YRB/G2##;1<##3=###'b]b^*",a "LJbba8_5##CF'`^*EY%##&W4##7N###<]PbaFUcb`Vc####",a "#L$##YY1b`V[/'##Q>%#37MRRb;WVBb+A'###5&###",a "0*^ba(4>$#[-)_^2^A[ZREY)##UP-##ML$##5>bb`&",a "CM-##IY&a`^OY$##</+##=2$#C9&_Bb8Paba$",a "c<QbaHZ^$#_=B##+C)^ZB'__RBU0###)2####",a "#99##IIJa`*@>a^*O;$##MC$##Q4###",a ":#Mba@AL##?O4$##Z+##SBQbRb'_bBb",a "CS3##a/Zb`b*?b^2BSbZB[abRB",a "<1Ybab[_b`Z^*###='###J####",a "#4'##?5&##Wcbb^2QbbZ2",a "PMabaRTab`FMbb^2`bbZ2",[1120,454,50],a ",abba2bbb`*#####",[0,0x7effffff],u 0 1,z 1,z 1],
    [a "####################3EbbRB(`bBb]cbbaV^bb`&",a "###############++abZRCZbRbc[bBb50####4####",a "###############+?cbZBDWbRBMc###Q5%##AU###'0bb^*",a "##########'?cb^J14###W,%##M:$##>%_ba^C_b`&E####",a "##########'VZb^Z81$#CDI%#CY2ZBbD+Pba&1bb`B[+##+RbbZ2",a "#####%Q_b`^O'$#K16aZB]LTRb#Q_BbA'@##OA3##/b]b^*",a "#####%:ab`6N&$#K:][ZB15XRBV=T##KG*$#5?Lb`2:;b^2-%###",a "$Tbba,M6##'U2^^J>E,##*US#COHQBbDE7aa.1Ab`^$7###",a ",abbaF7)##KWM_^JRS:##3`-#C>*C@b0W$aaT)^$#C@?$##6[bZ2",a "c>###9P;b`>AQ-#+[CAZb_6OQBGMR$##H:&##=3##KG6b^*",a "La_baXc7%#3#AL^Jac4##202%#3:;##@ZQ`aN7'b`6]*###",a "S_/##9b#]`FIHB##?a;#3E#'Qb?83Ab7G?##C[@###",a "LL<ba`Fb-#+>^F^R&R#Z27bN##`_<$#Qa5##]Z]b`&",a "W(6$#IY3T`.:=.##KT#$C'A5#C%*EBbcLVba$",a ",%[`aHE<1#/A;)#KZ`>ZB0#GRb7ObBbA-%###",a "C^M%#I.'Y`:aCU^*_0+##:</##9_%##",a "<W<`aD.9'#/(&-#CUA%#3S.aRb4=bBb",a "QK_$#aN8b`RK_^^2KR`Zb>ObRB",a "cT[aaB7Ab`*UQ##CVE###8)###",a "S0A##_R=###6'##+'bbZ2",a "c^Yba*/Zb`6N_b^R=bbZ2",[7140,2694,350],a "<Xbba2bbb`J$####",[0,0x7effffe7],[0,0x7f000000],u 0 0,z 1],
    [a "####################39`bRb+RbBb-?bbaFIbb`&",a "###############+;XbZBK1bRbP6bBb]-$###I$###",a "###############+W=bZB#]aRba#(##]B0##Q)(##'1^b^*",a "##########'W=b^*[>$##a;/##W_+##&JLba>HMb`&/&###",a "##########'D4b^*7V)#C[O2#C7*3Bb0^2aa*NXb`B%Y##+=abZ2",a "#####%=Pb`&#$)#K^:ZZBVQPQbSKGBb[BH%#?+L$#OJDb^*",a "#####%PYb`&K_(#;Y'<ZB.M`QB`R1'#C_T)#a9<a`b--_^2&0###",a "$Naba$UQ$#GbEH^*D/T##T7<'C+]aAb437YaV?8_`>`]$##",a "<XbbaDMF##;`9P^**%%%#0#5$C]+.5bH^:VaDT%-#3V1,#[_3bZ2",a "C@%##Y=F_`N/B^#+Ua1XB-V5KB/HS+#+PY6##<c%#G1M^^*",a "5#Rba8ca/#C_I']*EN2$C>2H/#?1J&#(GGVa&`Oc`Z_S###",a "#D+$#9AYA`63JL%#0LF%3'DNHbG;18b3$I$#S(#&##",a "L8M_aX#8_#[&$Rc2Pa3U2-?$&#'Pb*#]'7%#5NBb`&",a "C//*#)0*S_>c5U##W1H(#GR0%CI.P@b0VOaa$",a "P.7WaHcP/$?#4P#+_b(Xb.U:PbQcPBbE$1###",a "#9G1#I4D/`J2ET]*L'D##]6%$#]Y8##",a "LJaTa(:18#?@ZY##Ta5#3XVcRb5#_Bb",a "CQ;-#AQY``B(<N^25#VZB5^_RB",a "Z(-]ab$L_`ZW&&##UC%#C?Q###",a "#<>%#_I6%#3+H###N+###",a "<N5baB-6b`F$Rb^2^]bZ2",[34272,12214,650],a "03bba2bbb`:7####",[0,0x7effffe7],[0,0x7effffe7],z 1,u 0 0]]
theorem rank_44_18 : (CJ0.blockMatrix source 44 ((18 : ℤ)-26)).rank ≤ 168 :=
  Fast.cell (z := b44_18) (Fast.bands [(0,19,26),(1,20,24),(2,21,22),(3,22,20),(4,23,18),(5,24,16),(6,25,14),(7,26,12),(8,27,10),(9,28,8),(10,29,6),(11,30,4),(12,31,2)]) (by decide +kernel) (by decide +kernel)
private def b46_18 : CJ1.Block where
  bank := .leftLow
  cap := 154
  free := [(11,0),(11,1)]
  vectors := [
    [a "OabRBW8ab`b>aa`>FHHZb;'/SRWL3O`^5(-LB?6cC_XP)X6@2^<`VU6a[;W2.:VS>X;M5<O:L._^>M5/@]$#@A#:4=Z;5/[.GP@U:I?7MAIE-`*8.3=WVT3:D6-A",a "WabBb[Daba(5*b^REOLZ2#]FLB-9Z%a@-XXPVOb>70R+8<X<8SDE#IXFY*LC#'Y/JHc[@3NJ]./&@K:MK_H=]GL1H]@>G_T<+:(/FAQ.C?R)aU-=a.",a "_ab2BBPaba(A2b_(_:PZR,'SQZ,]ZHA=DE=5M[97`8V_:36FR+3;=`8a2&%0NLF2LT%'9.0Q/P._[8b?>1TDARJDA9O.Ib$S/VG.G9c%",a "'bbbaJ[ab`B$:b`FHLS^:JNTNB`<RHaR-N3X?Z0@A;4KWPV9Gc1]CCC9U,`Kc?WFcLWM+DJXcW0GGNH%36a_W93T91@/R",a ".bbRB1&bb`R`@b^J4FVZRAWL[*0,[Ua-HLRZUJMAYI<]/'J-I15&U5F3WD9bY]A*FM?E56FT/Z]UPF[I_W*",a "6bbBb90bba07Gb^2Q)YZ26A<X26YL0B$5^0cF.<S,R-HIKL.;^?(7K;`I%c5P[Xb>?S^99EX%",a ">bb2B$:bba<)MbacH8[Z22G$YR5X<)bbT)T]6=U>;&c21BFM8=FU9+<&:R'^@N",a "Fbbba0Cbb`Z8Rb`6B4]^:1`EQb;->0bP+$a^NGX@F*>LXXWQ9GT.",a "MbbRB[Kbb`^&Wb`.`^^Zb)?aQb+Wa5b$+V[_6DXKN&",a "UbbBb'Tbba(5[b^2A9`ZBVR7Rb1X6:b",a "]bb2BV[bbaT$_b_8@EaZ2",u 0 1],
    [a "&##SBA&###+,%#a63Z##3193[2a5U&#C8RP#O4*2*K5:L`-FaU9:W?3^#E*Ub@N$H#9.Z96B`N/N%:TFFc?=UWA%NQL/BDa1O=cH&:C%3Y&JAG.'K`+:+3^CBT)@",a "&##Cb)&##bTY$###QQ##3EB0#CQ1&&#;IaF#+3IF(O1V_O_#067`6TF[EQb6#*XF]RVX@a.0O<X&cC0Z/GBC)7(*=1+>Y4E+9)2]@,NYR+AW:KJ%@*",a "&##3BR%##bXH$#``'J###'$.WZ(K>UBI0#/C;431';2IXC791:c6CJ3A;THH',W2*8JA`?@+V,*%<WV2*H:I>$']E=7]E)J.V:)4=AG&",a "%####9%###+9$#a.4C#_:?[+##YE]$##KEXbM@).%%bXG<CYYTUERFb*T?bV9@,)?4&&);EA%b^I61PWGT0.P?U=G0Cc7",a "%##SB#%###O*$##[1=##SA&*_JD+B$#T@9SbSSS9%/N%G5#FLWa$C-6Z.]:DSaLSQ,L#(&'CZX,AF,Z88),",a "%##CbO$##bD]###S]7##S*C([RaJ+TB381/##)<Q$;PW60SQRa;$O(R++O'G#M44]A$RQR1;#",a "%##3B<$##bDQ##b443##S?/'[2%8Y##QIa+#3$J2$OJW=,3/=Q`3F'DD(30HY>",a "$####'$###KF##a.2/#_*O)&##/KJ##W3@)#;V>[#39OG)#EY7M#",a "$##SBU####W<##a&T+##C/0%##3a>##[PD'#3[1J##",a "$##CbE###b$4####W(###@A$##%[5##",a "$##3B6###b4,##`08&###",u 1 0]]
theorem rank_46_18 : (CJ0.blockMatrix source 46 ((18 : ℤ)-26)).rank ≤ 154 :=
  Fast.cell (z := b46_18) (Fast.bands [(20,20,1),(21,21,2),(22,22,3),(23,23,4),(24,24,5),(25,25,6),(26,26,7),(27,27,8),(28,28,9),(29,29,10),(30,30,11),(31,31,12),(32,32,12),(33,33,12),(34,34,12),(35,35,12),(36,36,11),(37,37,10),(38,38,9),(39,40,7),(40,42,5),(41,44,3),(42,46,1)]) (by decide +kernel) (by decide +kernel)
private def b48_16 : CJ1.Block where
  bank := .leftLow
  cap := 150
  free := [(10,0),(10,1),(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [a "7VTbab4@Q`F0*7T2D)'INZ.[<7/1U%YGS]P-Ac9_=:&B:<Z$T+7>%<XEY&QV>I8S9N0]c00Z`I41bN4IYW,.#@:'*DTXY@*O;88@b6C0^6B5<:/+TGLHS&Q`?#>E",a "N5XbaZY&V`VTSN1QMM9,C*/P+*XBX)_[2<=`RJ;I%I`[aI419/?F^HVJV(%@V0VE<FD?XNA2O8J5Z<*];IK/FC,/)/)&[H<-bAWC#+J)<,F=-B;b('",a "YFA<<A883;I_$/C,RHMU0AO?><G9Z(^6^YL4KUP#T)`[F^'a,^?Z$3B86+]KU<N?P7[cBLHK&[(K*JH'GKX$URHG_#O`[Y95DH/93N3$",a "RMP//.5VOUGZG8[JNQ/7.KSX]<]L6/$S)4,GcW610L]+>'`3)`H3UbTW/2@=1AZ`P@?[RXGHN6+#$UF6(G[?cO-@JQ31b",a "/NE<<1UaQU[>P1F,VZV5UDJ?B9]9[b+(D=VF_32#N&AC(N+H6+;R>0X)I5U^4(AS>-DbQ6$?2+WOaV>LG,.",a "*L`bab>;``ZP>F]R6#'9221VV__Sa[_/:)8<YP1SG*:*DJ(VW-a[SX52<-WCW0DM^;IGNH75%",a "9KabaN9Ca`.:AH81/?4[ELT8I=T[X7ZZ?N_^1<3PADAX(EC2Z]$bLS_D;/ZAK)",a "TOH<<I-Y;;I%8/HL=UFQB#T..`P'5WWT_=AR:96-&J2QAK^'@c`#",a "5]U//*$cUUSY5X^J=T[K_b%Q`TK;W]RW8%%X4>%68$",a "R7I<<AG*VUWSCFHLcc)-6BB%%)HB]D7",u 0 3,z 2],
    [a "?;$CbA0P$#W-C%$+UAK=#T<:_]3$6PY,/4b]YBa]ZY[A+UC`ROU.YN,'LD_Z?[+#DUR/UZZEUOQWa$>TA;Y?Q*RHS8&C;+I<SKJ-W_N5A8O7$)Y%]_FG%/B+TZ`c",a "F%$Cb[:3$b`VP_.>Bb<W<>(a@(D'?^3JCR^7@3',%5Aa'7&Y9+EB_/<TQBW=9`%F=[$H@FJ0J#&>^8W$,S>cSND7[?9J5X/4D;W_#GCQ+-55@b5/M(",a "<`V//(0)WUK8DD#CUYc/CD2YNF-0LIK)ZK`<WH>MDNL5Q&WU_]`1]_6I<JZ5Y6P+0(J.BWZZ],PI)JK<HB*9bMOE1)A_L*ARWS`XMZP#",a ";80VUGP=0.>GJ9a^NW_=Q0$8V^^V`1E+MCOQ*<@;8DPOM$=7B;)<$P#N=#J5IBN9VJOC3,]3J]X?UFO%T'c20ZJAV<N*<",a "^9#CbC9#=;Q(U$T'EC$JcI*9N'?&43^KT9T4]_+_.>5%M0V'32F-N1E-RA$OR4/=/NI(DcD3S,6bIE)ES,.",a "?1#CbU$3#bX#Z+##,'3&3<11''C3D/O[T3*4YCX1:AL*OER35DOI<CA.GFN%+b8]XZY[X74)&",a "8+###a(,##7RS4.NYZ<FL+JABC7;XY)+Wb@2&VK>FVY?%(7$30$Z)P)2_7L`)c",a "%4V//<94VU3P@%a.G2c_:_cL2CI%R+37#R5K%70]S[EYcL:+=@>0",a "_W/6Ub%X/.b,#$#;R+T9)-_,Cc*-YGJ=QNL'T7/Rc%",a "@##Cb;[I<<C[@VS_;cODcEL)(VTUPFI",u 1 2,z 2],
    [a ">]bBbM)cb`J5V^^bT<7YBITCYHY/>%[ZPS'F;=C#]#b<E17@c^V=;X?N>+8ZQHD^C3#?P/+%_'%#,.Y2H%+O^J+^[)A??`?6&*D$)WO1]/2PP./AG]-FW0JC%IZ*",a "W^bBbU^]baH+H999V_#-&;<_<B89E>]*B^H$:-?ULJ',:c#K8bF?S>/^W1L59T6IG$Y4QCPUG*Z;4+W-I1QIQY+_K9(/5@+YJVMZ$R$]Q-W>VA3)5#",a "F9I<<SHR/.J4O-..J&/Zb_>-DbT,QREYYU;SHZU<J`G9L4;_8*-W2<QKQ>JaOQ=bH046Naa)F=^.>)b^F0FL2I(935F$/4@>I.-=0']$",a "'T/VU/QS/.R.Ha`6&Z3S70-FcU#Z.F-1Y.U/3X6##-P%T6]P^-%`D3]<_6O%ScL^%.HJ=2D?2OV^TSJ(K,*D0K=0Rb`&.",a "UT/6U:..VU+1BHHL^'Z-F=3;+Y+@,.a3Z&9F%?T>-6V=:>I495U</<X?AS-:S?N;'I8>HC:C$P(7aK>S;)'",a "*bbBb+#bba<M?b^Z:$VZB(QX-YJ&0aA9/LaX(@?]GUT:6_V8SNG.5/Q1BJUN4cT?-W:Z[H</$",a "Cbbbab>bb`^O5<9Q'K(.6]K%QbU8L'b]R<%]2EQ0J`GG8BG8OQ1`-84(M3+'AS",a "9<I<<]]U/.BAL/,bF@_^*b]$Rbc&_.<)HJ5S)%I,bXc'MAW@4a$(",a "*V/6UL(V/.b'_b^Z7STO/B_U%6Ec9PUL)(c`&7Q>U&",a "/V/6U<T/VT=G;IHT]</.6),59IP'I'I",u 2 1,z 2],
    [a ".####I0##b$4+#bDV6&#3?Ta[RH0O1#Y9#8%cISA@[@X7,?PCGc;`GbM1DA[-I^+K/S%-(`(Vc/$(`JJaV:-EK]O06Mc#HBX#_bT$V`;H.+^c(3OP8<N'*a),ZI'",a ",##3Bb,#Cb#_(#a.+8%_:I:N[2L)acB.*V[$]/::6[cLNOC:E6`;aFS,D1*S-DZ@&X.S*6*8*O:FMW&(>YOP[D>E*RK:3#,G]8]KJ28DF9XGGKRT:-",a ")####CP<IHP8Z/.NaH$#SL+@W:JOH)#BY$XIH'3K:VJ/SLbSM>&PD0NM,B]#@`R(:G#O;X]S2-M?NBH)(KP_.%LC]O](9/62$QF>bO<$",a "[/V//([/VU#U%#`P6&$]^$^5##+-$T/E#cW67(]3)b8@1$(FY=&C8_?FLaV5,9=/S>)/0-#]1%b08SE1:EO)KK@V.Xb>W",a "3V/VU/&##b0U$#`HBM##32U.[R0#V(6?%61CO$DO''_#;IW&W4TGM')#PAC9=%]V(+AW4.`W?Rb1[R`T(=$",a "%##SBa$#Caa'$#a&8<#_*+`)WZP:Dc291MTbE*IQ$AT>=:+6BXSECI0FUMI?#S@#73B<<2Y<%",a "$####)$###7I##a>`0##35W&WZI;X##0UOLb#25C$KN_a/C[ONEDZ=K=-)O_^a",a "$##CbaI<IGNBV//,Z)#]>K[$[RQI=SB+/)[U3LT:IcZIT)S(5>W#",a "W/V//@V/VTI*##bDU%##3(U#[R$`G)I>KS><CHI9##",a "0V/&6'##Cb#%##aNS##_J=1###']L<<",u 3 0,z 2],
    [a ".@`BbQ3Z_`FR_(]R>M.*b77A_--LGLH$73Y%'R(-W).Q<4)aN]X*XO8)I?;3cSXC,'cL4.I<BJ/V?RR%CbC=?b*R4Oa]IcR+;aFVa[+E=bH,3I8,WK[33WO?C+8J",a "<)aBb%:P`a8H)2G$2QG-OA.CV87C^3O%K'$*/<5L73>8@`9$7'/I5FHL'PH[]C.NMFN+F?QXB_9/JBF58C>]]a4[H0D$]2EPG2bbWHM`H=L)-WSWa#",a "=1;IHJHa:;a(@&^2$DPCbD&B)<OYX0[=@KO*&-`E;3Z:;#+G?D+:EZB[MJ,O1E,;2XJ17/1`<$67]`VS4XRTQZ)]<149J/:_G@T/AZ0&",a ";?H<<[c5HH0:G:`Nc_]ZM&X%=+X144%*AC;X_W2S:'SF&V%QTJ]8>2&Y]?)BW/R2,B`EZSG;>=:D;,Yb$D;B^BBP;K$>5",a "C:bBb#;(/.&&Zb89E81F?GGNZ):,T90L]6/73*SV']XS<YK.]=9YDYVR1T0Qa@aF(R;H03=39HQVVDN@$N,",a "_IbBbK-Gba`XIS^2H$9URG6/aJYOKb,-O43$G7@*IG^0&5P/OaMYW'QH&'W@:7ZY^.aH5Y9*%",a "[Tbba*FSb`>a_@HD2%QL_+<&]aC.LOV%;IEWbF;<'+?8AD-%Tc:79#M1/KC+XO",a "AB<IH4cA<;QN]^`F[KC]:OKS8bJJ36C`D+D]W>8F5WB,IVB]M7'(",a "]9Ic;LN9IHcO<a^RN]I-FZ0,E/-2);S1EXT]H`)G'&",a ":bbBb7BU//TR/<9I:5LO/-GL9<O@((U",z 4,u 0 1],
    [a "-(###O9)##K0Z&##@ZE$#QcZY<M8-Y)'U877.#WTWP6Q]D?b(9F`Oa3bIQ)O2$.OC:R81ZB*R^-Y9#+1P6P/'OY`P>3MU6IH>HP3H3O6/>AA9+(7RR-VX(T#WQ4?",a "Y&###EK'##7)-LH$4<[P/LZ)7#.8PJ'+a,aZU;$R=^T54<Vb`6<CMUU8]bXH65-7-S4c)G^)R[%)6Y+YB?49;c*C]]cD5W2WVHT4[628;@/bEAS*T&",a "/L<IHN'3VU?_)XS'&bQ##%L=0#c(S>?V>QV-1Y&CSL[bND%<YHPWXR;6OT70#`S[)3=/[;Z48A[S[)OAI]E`/6)%=)N[S4%U4MF;/B;$",a "R1V//@$2VU394$#3&FN.F/9?XON@EQWcMG*SAR=>F>a602-VL*<LG<_&?[_cPR$0]C;*2$LaHB[4^IU;ZJ:B1*GL@RJB8",a "(1V//PKW/.^#==9)7=)PORD^A<c22.$H1U^<0TUZEWE)W3Z[8N^(YH^(;8,4:$,&3Y`/:4YM7c4ATEbXKG#",a "U####EZ###SQA##376.#CB4P?cI5HN#S+'^*#C(F1@9'3KUIb_1-S^_LbE&'-5@A$;Ha#DVb%",a "?####KA###7:MIH$R7cO/6?N$#3BF:#3V]5'W`M=3=<-aJU0XHE_XQ+_1--J/S",a "KI<IH`$0VU?X7VS?/_%##G_V#CBN]4IJ^181HAA1^$R5+b=<WT;*",a "c/V//Z[/VUK)&##K,`0.F1*+POQ-HT/3MP]##FaN,#",a "X/V//.1V/.6-J<9IUBVO/$*O<<c?#><",z 4,u 1 0]]
theorem rank_48_16 : (CJ0.blockMatrix source 48 ((16 : ℤ)-26)).rank ≤ 150 :=
  Fast.cell (z := b48_16) (Fast.bands [(22,22,1),(23,23,2),(24,24,3),(25,25,4),(26,26,5),(27,27,6),(28,28,7),(29,29,8),(30,30,9),(31,31,10),(32,32,11),(33,33,12),(34,34,12),(35,35,12),(36,36,12),(37,37,12),(38,38,11),(39,40,9),(40,42,7),(41,44,5),(42,46,3),(43,48,1)]) (by decide +kernel) (by decide +kernel)
private def b50_14 : CJ1.Block where
  bank := .rightLow
  cap := 144
  free := [(21,2),(22,2),(23,1),(24,1),(25,0),(26,0)]
  vectors := [
    [[0,0,0,0,0x7f000000,0x7f000000],[0,0,0,0x7efffff9,0x7efffffe,4],[0,0,0,0x7effffe5,20,30,0x7efffffb],[0,0,0x7effffc9,140,48,0x7effffbb,4],a "##########O^bb^:R###32bbRba`bBb.$#######a&",a "#####5abb`^F###+%abZB2bbRB?&###=bbba$",a "#####-bbb`6D###+'_bZ2I'###M*###0]bba4#####",a "cbbba<,###'W`b^*F*#######C5XbBbC%####",a "####bb%###7Hab^JM-##3^RbRb1UbBb72###-bbb`&",a "0####]Rbb`6('##+IRbZ2c)###;5###8]bba$",a "#####I`bb`^L$##+ESbZ2-C###/,###<KbbaT$####",a "#####_+###79_b^**7##3KPbRb_QbBb[*####",a "##########;6bb^2=.##3]>bRBG)###M8###Y`bb`&",[0,0,1287,0x7effe639,5544,840,0x7efffe4f],a "##########W7ab^JG-##34[bRbE]bBb[#####",[0,0,1716,0x7efff3a1,220,224],a "##########KRab^2A%###D###CUbbBb",a "##########OO###K<bbZBTbbRB",[0,0,0x7efffee3,30,8],[0,0,78,4],a "##########3bbb^*###[2",u 2 0,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,0,0x7efffff4,0x7efffff3],[0,0,0,0x7effff99,0x7effffd1,56],[0,0,0,0x7efffe95,224,435,0x7effffad],[0,0,0x7efffd29,1736,840,0x7efffc19,56],a "##########/*bb^J9,##39[bRb;DbBbL3###Ibbb`&",a "#####5Lbb`F-*##+;KbZB-RbRB7U###<Zbba$",a "#####MWbb`&N)##[$2bZ2_P###C]$##$OabaF&####",a "<abbaT[$##G;Gb^*3<$##G>##CO@`Bb[F####",a "Wbbba8I###'`Pb^*3&%#38;`Rb_*_BbKE&##EVbb`&",a "K%###UT_b`F+V##+=a_Z2G>####I'##cOaba$",a "#####SCbb`6^7##KC%`Z2+@(##AV&##T8]ba<<####",a "#####ST$##'@5b^*1Q&#3WF`RbC2^Bb+Y$###",a "###########0Zb^ZI.%#3SNcRbC.bBb=C(##MBbb`&",a "###########L2##+9I`Z2G;&##'G%##,9aba$",a "##########3ANb^*.c$#3Z,bRb;>aBb90####",a "###########*7##+B`aZBaVbRB7@###",a "##########K8Tb^Z=:###?1##CC_bBb",a "##########CW*##+&_bZB=^bRB",a "##########;'`b^RIbbZ2F####",[0,0,728,160],a "##########;]bb^B`bbZ2",z 3,u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,0,0x7efffff7,0x7efffff6],[0,0,0,0x7effffb1,0x7effffd9,43],[0,0,0,0x7efffee9,155,340,0x7effffc2],[0,0,0x7efffdd1,1280,705,0x7efffd09,41],a "##########77bb^:a)##3-^bRb.KbBb9/###Qbbb`&",a "#####EQbb`&:(##[.RbZB7TbRBcH###Tcbba$",a "#####5Zbb`>b'##+G?bZRP?###7B$##;%bbaD%####",a "Tabba$=$##/aNb^*O`##CP?##CS)aBbP<####",a "Zbbba6?###GbUb^*[>$#399aRbT__Bb;G%##5Zbb`&",a "[$###3Q`b`&FF##+<a`Z2#####0=&##4(bba$",a "####b>Nbb`*+1##+?$aZ20=&##+-&##V_^baD4####",a "0####S'$##KQEb^*[:%#3JRaRb3A_Bb%5$###",a "#####I`bb`R-^b^*(8$#3/0_RbWZaBb'[&##-Mbb`&",a "#####_+####R*##[OJaZ2+Y$##O_$##4[aba$",a "#####OLbb`JaYb^:)$$#3]MbRbF]aBbS+####",a "#####1K####R*##;+BbZBCVbRB,6###",a "#####=-bb`R-^b^20-###Y,##CW`bBb",a "#####KX###C,%##CWabZB/`bRB",a "#####W:bb`Z9bb^ZJbbZ27####",[0,715,120,85],a "#####)Zbb`Bbbb^babbZ2",[0,78,0],[0,0x7efffff4,0],u 1 0,z 2,z 1,z 1],
    [[0,0,0,0,0x7effff75,0x7effff5e],[0,0,0,0x7efffba1,0x7efffd81,638],[0,0,0,0x7efff0b1,1855,5160,0x7efffc59],a "##########'9[b^*ID###_P##CKIaBbE,####",a "##########G>Yb^:GB$#3[2bRBC0]Bb7c%##;^bb`&",a "#####%._b`&&-$#KaG_ZB7Z^RBO&,##4Eaba$",a "#####E(ab`^2($#+ID[Z2*B'##3^:##1:TbaDH####",a "DQbbaDG6##GRP^^*S;/##LZ,#CK<EBb;()###",a "X`bbaF-)##'A/`^:[16#3G&QRbC7/BbCLJ##O^`b`&",a "3=###a:Cb`&TG*#++`HZB[2[RB1]Y##T]Tba$",a "Wbbba6B^b`6Z%&#+ADHZ2&MJ###Q^##H*#baD.'###",a "K%###C%2##OYRc^*GVA#3O)[Rb#5'BbOb6###",a "#####SCbb`Z7_a^RH^4#3SL4RbU&CBb[*b##aO]b`&",a "#####ST$###5O$#K<TPZ2K'6##3CG##T(Qba$",a "#####CI^b`*N$a^*-a/##'1##C.9PBb3-%###",a "#####CW*###5O$#K=ccZB7Y]RB/`'##",a "#####+RXb`Z7_a^B:F$##;`%#C@?bBb",a "#####C&-###(A##SU%##371bRB",a "#####WM[b`JaYb^RZWbZ27(###",[0,8008,1680,1730],a "#####/Eab`:Zbb^*LbbZ2",[0,728,0],[0,0x7effffa6,0],z 2,u 1 0,z 1,z 1],
    [[0,0,0,0,0x7effffca,0x7effffbf],[0,0,0,0x7efffe49,0x7efffeee,252],[0,0,0,0x7efff9fd,605,2079,0x7efffe98],[0,0,0x7efff3f9,6380,5060,0x7effee84,230],a "##########?2_b^*)G###/WbRb8N`BbW)$##7abb`&",a "#####UBab`^*?##+MUaZRT.aRB-D&##`?bba$",a "#####]2bb`>7=##;Y4`ZRc)$##@I,##)@]baT0####",a ",cbba<=*##GE>a^:V0'##BK'#CNGWBb;3%###",a "-bbbaX6%##/Haa^J7R)#S.'^Rb`(NBb&c1##]2bb`&",a "@,###-QWb`^<L%#+;>ZZb.'^RB_)8##-X]ba$",a "YbbbaDDab`R#%$#+<.ZZ2P?.##RZ;##^1Kba4C$###",a "'%###I>'##?Kb`^*SM,######Cb%LBb'3*###",a "####b:Lbb`R4Qb^2(>(#3VRURb+*TBb'2:##Q*ab`&",a "0####K.$##+W;##+#Y]Z2P1'##G01##`Icba$",a "Vabbac8`b`b.Jb^Z]:&##(8$#CN0cBb+S####",a "A'###33'##;Q4##K&JaZBLX`RBOQ$##",a "YWbba>%^b`^+Zb^J%2##C7'$#CaVbBb",a "*7###33'##'`%##CH(##S2RbRB",a "0Hbbac8`b`6=bb^*W^bZ2Q$###",[1716,2420,55,550],a "]Nbba:Lbb`&####3cbbZ2",[715,132,0],a "F^bbaPbbb`&#####",[78,0],[0x7efffff4,0],u 0 0,z 1],
    [[0,0,0,0,0x7efffcc8,0x7efffbf7],[0,0,0,0x7effe639,0x7effee63,3958],[0,0,0,0x7effa5c5,7590,33132,0x7effe9cd],a "##########G[5b^*AW%##Q.(#CN7ZBbQ[####",a "##########OI*b^J;7+##5MaRb%;=BbcF4##YGbb`&",a "#####5?Lb`6UD)#K7$RZBS=CRB3C[##,6Zba$",a "#####-QWb`6D+)#+J9;Z2=@+#C:JA%#*/JaaL=&###",a "c;aba$ZQ$#'FWK^J*@]##6#9$C'c(@b#)G###",a "+Vbba0LE##_>US^*?ND$3AN/Rb_O?=b()T&#%aVb`&",a "M1%##1a9``FB&J#+UT+YB`>6QB11A(#,EOaa$",a "J`bba.FLb`VT=2#[SVbX2a--%#%_])#,Rcca&3;###",a "[?###?_&$#_G-E^*;7+%#K&L#C-Q[<bO>Y$##",a "Wbbba>%^b`64P^^Z9]2$3.H5Pb+/>>bA$()#M;Db`&",a "K%###SE3##3_()#K$;XY2/1H##78`&#<a8aa$",a ";SbbaZT=b`*aUc^*N#R##_,J#C-%.Ab'=/###",a "[[###CF^##SNE'#K;EQZB+U8RB[7@##",a "3V`ba6D]a`^8L`^:G3$#C076#C[X_Bb",a "3]&##CF^##+.X##S@:%#3)=^RB",a "GZ]baZT=b`Z.Wb^R0OaZRL@###",[20592,33880,1430,10230],a "=8_ba>%^b`N_bb^B'abZ2",[8008,1848,0],a ")4bba2^bb`&#####",[728,0],[0x7effffa6,0],z 1,u 0 0]]
theorem rank_50_14 : (CJ0.blockMatrix source 50 ((14 : ℤ)-26)).rank ≤ 144 :=
  Fast.cell (z := b50_14) (Fast.bands [(0,27,24),(1,28,22),(2,29,20),(3,30,18),(4,31,16),(5,32,14),(6,33,12),(7,34,10),(8,35,8),(9,36,6),(10,37,4),(11,38,2)]) (by decide +kernel) (by decide +kernel)
private def b52_13 : CJ1.Block where
  bank := .rightLow
  cap := 135
  free := [(19,3),(20,3),(21,2),(22,2),(23,1),(24,1),(25,0),(26,0)]
  vectors := [
    [[0,0,0,1,1],[0,0,0,7,2,0x7efffffd],[0,0,21,0x7effffec,0x7effffe8,6],a "##########/%###+UbbZ2^bbRBA####`bbba$",[0,35,0x7effff0c,196,175,0x7effffc0,1],[0,21,0x7efffedb,700,0,0x7efffec6,34],a "*####Ocbb`b%$##K(abZb(abRb+%###]bbba$",a "$####M`bb`RY###+R^bZR]$###+)###-abba$",a "XbbbaP.###3Y`b^Z-(##C]$##C=^bBb8#####",a "#####'%###7^ab^:a)##3*cbRb9[bBbC&####",a "#####-cbb`*)%##;E[bZR,$###A(###Abbba$",[0,0,495,0x7efff4a9,2646,504,0x7effff0c],a "##########G1bb^J=(##Sc^bRBG_bBbF#####",[0,0,0,924,0x7efff8c9,105,154],[0,0,0,0x7efffce9,825,105,0x7effffec],[0,0,0,495,0x7effff25,0x7effffd0],[0,0,0,0x7effff25,22,7],[0,0,0,66,4],[0,0,0,0x7efffff5,0x7f000000],u 3 0,z 4,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,12,13],[0,0,0,84,32,0x7effffcd],[0,0,252,0x7effff21,0x7efffead,78],a "##########3=###+B`bZB:abRB3)###0bbba$",a "#####+0###O/`b^*X&###Y,##C5cbBb0#####",a "#####[*###'J_b^*72###I'##C)AbBb#*####",a "7$###UWab`V&/##+ZObZB;DbRB[?###Habba$",a "/####UFbb`Va,##+S3bZ2M*###W;$##(Jbba$",a "U`bbaD,%##'<Jb^*XW###*M##CObaBb;'####",a "#####;;###GEVb^**0$#3[+bRbC(aBb+S####",a "#####IRab`6Y:##+]TaZB1UbRB_3$##H[bba$",a "##########CH(##+)$bZ2AC$###7$##8,bba$",a "###########0Zb^*Sc##3SHbRb])bBbM*####",[0,0,0,10296,0x7effb7d1,0x7efff7cd,2352],[0,0,0,0x7effde7d,7260,2520,0x7efffecd],[0,0,0,5148,0x7efffad9,0x7efffc9d],[0,0,0,0x7efff7a0,0x7effff51,112],[0,0,0,572,136],[0,0,0,0x7effffb3,0x7effffed],z 4,u 3 0,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,9,10],[0,0,0,63,27,0x7effffda],[0,0,189,0x7effff68,0x7efffefc,57],a "##########O6###K/abZ2GabRBL'###?bbba$",[0,315,0x7efff7e2,1260,1935,0x7efffd94,9],a "#####](###GE`b^:H-###^'###&JbBb^'####",a "b####G,bb`B>+##;_VbZb0KbRbI7###%bbba$",a ",####UNbb`b_)##+CCbZ2#####a#$##QQbba$",a "Aabba`@$##SGRb^ZQC###@E##CQ5bBb`%####",a "$####A2###G]Zb^:aS##3?GbRb>IaBbWC####",a "XbbbaL4bb`JK1##;B4bZbTQbRB*[###)^bba$",a "#####'%###Kc%##+Q>bZRNV####b###I>bba$",a "#####-cbb`2_^b^J#B##SLYbRB+<bBb^'####",[0,0,495,4158,0x7effdc91,0x7efff7e2,1512],a "##########G1bb^b/]bZB+/##C50###'`bba$",a "##########Sc###Kc%##3IabRB]^bBb",a "##########G1bb^:%bbZb:bbRbB####",[0,0,495,99,72],a "##########7Ubb^*bbbZ2abbRB",[0,0,66,0],[0,0,0x7efffff5,0],u 2 0,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,117,138],[0,0,0,819,414,0x7efffde6],a "##########G<%##CE_bZBDTbRb-)###",a "##########_b&##+:LbZ20KbRB3$$###[bba$",a "#####ab$##;)Ib^*3=##S]Q$##$_aBb`$####",a "#####U/$##/;Cb^:O$%##?E$##T<]Bb]'$###",a "V/###/$Xb`*3M$#;Va`Zb74]Rb+H'##2Ubba$",a "X$###]c^b`2R;$#+($]ZBS4aRB?b1##]-_ba$",a "]NbbaX[5##CXT_^ZAN(##P,,#C?QXBbTL####",a "/####),&##7W;a^:48,#3R6`Rbb9MBbC;*###",a "U`bbaTGYb`*?[%#;3KZZb#IcRBN*0##Acaba$",a "#####;;###+PH##+Fb[ZR@]*##'N3##EJZba$",a "#####IRab`R0.b^JJU(#C23###1?YBbZ*$###",a "##########CH(##SGL$#35WcRB:2]Bb5K(###",a "###########0Zb^bHWaZB4R$#CWJ&##Q6bba$",[0,0,10296,19305,1260,0x7effdec8],a "##########WJZb^Z>VbZb%SbRbP*###",[0,0,5148,1287,1332],a "###########]`b^JTbbZ2=bbRB",[0,0,572,0],[0,0,0x7effffb3,0],z 3,u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,45,55],[0,0,0,315,180,0x7effff30],[0,0,945,0x7efffdb8,0x7efffa3e,298],a "##########?E$##+VZbZB@XbRB(<###'`bba$",a "#####1T###S@Yb^JJ*##S*O###HIbBbP#####",a "#####E@###_6Wb^:PO###[Q###3Z`Bb-<####",a "^'###W_^b`b@H##K(>bZb^O`RbKO$##)^bba$",a "P####=Cab`J4B##KC$aZB.YaRBOO(##>Jaba$",a "b[bba0D)##Cb]a^:(L$#CbT&#CI1_BbT1####",a "-####5b###7>Ab^:?^%######C:TZBbSK%###",a "6abba6:`b`Z5[##;XJ`ZbC%`RB-T'##=Jbba$",a "$####/4###K1,##+R#aZR)P$##A>)##9&`ba$",a "XbbbaB/bb`:^Wb^JaB$#C*P####G_BbJ;####",a "#####'%###31&##3@5##3=JaRBJI`Bb%_$###",a "#####-cbb`:B^b^2@XbZBL2##CY5$##3Tbba$",[0,495,4620,2025,1980,0x7efff4ee],a "#####5Jbb`ZT_b^b*bbZb$]bRb@%###",[0,924,1650,45,420],a "#####5Jbb`R@bb^*#####XbbRB",[0,495,110,0],a "#####-cbb`Bbbb^*#####",[0,66,0],[0,0x7efffff5,0],u 1 0,z 2,z 1,z 1],
    [[0,0,0,630,805],[0,0,0,4410,2790,0x7efff405],a "##########[]/##[STbZBbLaRb4E###",a "##########+E8##+?3aZbc9`RBRW(##>7bba$",a "#####'T-##W8_`^*06$#S#C-#C/)]Bb=-####",a "#####?@)##'H@`^*F6,##1B/#C,VBBb'Y(###",a "]'$##)C*b`^a#+#;cJcZBJ&?RB3B<##RYaba$",a "Y,###5(Nb`.8T)#K(XHZB?^KRB+<:$#*2Nba$",a "[?aba,,>$#GW2T^*7;6#CVP`#C_H)BbB@&###",a "%%####'1##'/O[^JB&J##R(.#C+Ia@b;bJ###",a "NLbba4)=b`^J-/#K86EZBI2.RB^c,$#:.]ba$",a "/####?B&##3A)%#+)]GZ20c1##%6L$#*K5ba$",a "U`bbaRDXb`bQ>`^*^S6##AH4#CJ3,Bb9c(###",a "#####;;###3cL###F;'#3[;RRb^=8Bb'@A###",a "#####IRab`:9(b^b[<`ZR04$##TF8##N<_ba$",a "#####SU%##SL]##S]$$##=X%#CP;]Bb",a "#####CI^b`Z)9b^JRRbZB$6aRB;J###",[0,10296,21450,1080,7200],a "#####]V^b`2$cb^J]bbZb'`bRB",[0,5148,1430,0],a "######`ab`bZbb^*#####",[0,572,0],[0,0x7effffb3,0],z 2,u 1 0,z 1,z 1],
    [[0,0,0,165,220],[0,0,0,1155,825,0x7efffcd3],a "##########G;&##C)`bZRHKbRBZ+###",a "##########_K(##K^GbZbQ0bRb&E$###Xbba$",a "#####AW%##K5Bb^JI.##CJY%##-BaBbH%####",a "#####5O$##7<:b^J9*%#3GX&#C.HZBbY@$###",a "&5###OcTb`b+c$#Kb(bZb1/YRB(B)##aPbba$",a "H%###%Y]b`*LI$#;-9]ZB4,[RBLS9##-X]ba$",a "WKbba`)8##[DP_^Z$.&##P*4#C[BTBb,Y####",a "Z####Kc%##/B=a^*E#+#C&9)#CO7ABbLZ,###",a ">Zbba^1cb`:>@%#+FZ]Zb?KSRB_D5##UHaba$",a ".####90$##;67##+R`]Z2#####bG>##%^Wba$",a "+abbaVT_b`RONb^JE2&##%0)##9;UBb2=$###",a "$####]5###[4.##C'>##3N$aRBCDWBb18*###",a "Xbbba8*bb`Z@Ub^R<WbZRF?bRb(8(##[,bba$",a "%$###?T$##[4.##Kc%###Q[###/NaBb",a "H_bba2D`b`JFcb^JNbbZb^GbRb$,###",[495,5082,2475,0,1650],a "LVbbaJ1ab`R@bb^*#####:bbRB",[924,1815,55,0],a "LVbba,Pbb`&##########",[495,121,0],a "H_bbaPbbb`&#####",[66,0],[0x7efffff5,0],u 0 0,z 1],
    [[0,0,0,2475,3410],[0,0,0,17325,13200,0x7effce81],a "##########?SU##SL<bZbS2]RB@-%##",a "##########'I7$#+aUcZB-/VRB%(;##56`ba$",a "#####%6M##3Z<[^*PL$##PAP#CL.KBbFK####",a "#####1;<##/.DY^*'@A##48#$CC:]@bY*:###",a "P1'##[CO_`2;b>#K32ZZ22*DPBE[I$#[E^ba$",a "NI###=8Ua`2*b:#+8`QYB,KXPB]DP(#;_Paa$",a "WA]ba@[a'##^22^*5UH###I>'C*T:?b2?0###",a "%/###/`O##W:$K^J'^V$#)ca$CYT=:b3]@%##",a "Y)aba^N7a`*<&H#KNc^YB+'[NBC9O'#4?Lba$",a "2%####/4##+J.(#+4*XYBV]JRBKR.*#3_/`a$",a "?Jbba0N4b`RYI]^JP;Q##(TU$#CGB?bLS9###",a "/####UX&##S9G%##4J*#3-[KRBZUc?ba*[$##",a "U`bbaPAWb`R1Z_^RX>_Z2](URbSa<$#Q.Uba$",a "//###O%:##C?N%#;P%$##6<3##8ZLBb",a "V:bbaBRBb`2B=a^J:XbZb8G[RbU8%##",[5720,66066,41250,330,28380],a "3V`ba:`Kb`.'Yb^*#####&XbRB",[10296,23595,1320,0],a "`c`ba4-_b`N_bb^*#####",[5148,1573,0],a "CAbbaH^bb`&#####",[572,0],[0x7effffb3,0],z 1,u 0 0]]
theorem rank_52_13 : (CJ0.blockMatrix source 52 ((13 : ℤ)-26)).rank ≤ 135 :=
  Fast.cell (z := b52_13) (Fast.bands [(0,30,23),(1,31,21),(2,32,19),(3,33,17),(4,34,15),(5,35,13),(6,36,11),(7,37,9),(8,38,7),(9,39,5),(10,40,3),(11,41,1)]) (by decide +kernel) (by decide +kernel)
private def b54_12 : CJ1.Block where
  bank := .leftLow
  cap := 126
  free := [(9,0),(9,1),(9,2),(9,3),(10,0),(10,1)]
  vectors := [
    [a "&CAWKOYc,F)&]=-WB<E1WX?RR%4:ObDOZNa?C5BOGKUV$5`F$VPY4$S$A_Z8CDc[[D^T8VN3A)[2`C%K7H&$(G3RB9P<9#cY$H'OCLcCDJ@N)74*9)",a "(=UYOLJNJ<6F6;R)IL%WNM3,.89``P]QZVb/(E>C4Y*A.46LMGc?T[%X>7LKP8P8b<RJ3Hb]BT3EX:A,88P(0aK_RTR=0MWH6U/B8G:$",a ">DJM7&^V^`N``1c2MR:(GXA$^c2<aBAM:61CI;]b,?C4;?N+L[R53N7T1EZ19+4%+5K)M6M7*C>4W.V#L0EF@/FP]7Z.9",a "4[`ba(-1``Z'YS'0N9a['2KEQ2L$MRZB%La43I$AE*(F2O2RFbR?U6>)R+7B`CZBBFC.[+9][K@8PE-*Bc+",a "SCXI0E?XE*.($7X[EUD<2MJ?-)%.ZRCADAAEV%Laa[Wa:??<cBb^_M$<@]<b>CZZEK4XPGC<$",a "(@12A]KGF+8^PUUAP&'7=R=R3]B[K^Q@L`N/Mb47b1TTZ==N-O$?:bcW^P<I)X",a "=R+L4:79YO$N9N^Z8X(A@I)_4Zb>.O=c05=4[SZ`_M9;cSLP:ZI2",a "c<GG+JU'5GSXD#21*9QN10N_^3;MU(<A66%1K-X`'&",a "PADTE+)MP=LT&<YKF.VH`;[E]U--4/3",u 0 3,z 2],
    [a "Q'H7K8:O#b$8#/>TF-UAUA]@X:*GL05$8C3%%EQE>]1@HSG4)@'^T'D^4,&.:c8(2PEaACF>WE*(F;(R_53H/b=_()6@:b]PBY%,W>+T=&_T]SM+O#",a "0(QP=V<'H+TQCA4%TCSN'0'1//VCMR)%YE,6`(>T<X5D@`[?LO';5RAVPSQ>Ca[U[7OGW/[_5.8RN,29I-:$>BADV$BP`)a`WCG=*+Y#",a "0^MM74$9##7)F1#K/B$<8]5W'6aO**E]YB_L5b:P[_=+S0SF)>I`&YM+6#;?.9VMXTC%YEFCS65H[KSaTAVW&Z$E6T5GP",a ").###QE1###$8#PD2Y:E?PZ*7D8,2C8([S)H7$6FT?[:<aYRb]2>c^7^MG(R9_+W9U30_5W'(F7><R-7%R.",a "5<5E')SYP=`@);FEX9TG':=L4aZ[J]/:^XSQVE6#;9`--8)4c#Z)2^G25E*+DG14AUN)G:Y_#",a ",-))//[UP<NH#T<>=5$,RGCG?C<:+KWD5K13X9H<#6NJZ*+TY9&D3N2@B3KN2+",a "'%#CbOI%##7<_6E7ZBbE7J;0C6)a2(T8HX=C62K6F=`HT2M^c])#",a ">HGG+8'$##?E<Q:RG(?0-DH]6^(U$^HJQ4_]>UbaX$",a "J;;+3LYGG*b$8,5;?K:EG8N=%TNAA=U",u 1 2,z 2],
    [a "=*,4%OR)L449CJ1J71OQQ'-:b(RTF6<05ZLE-WP'FG_6BaOZ<*_W,:JAA&$8RT?QcQX`0*ON7P$-794*X]6Y8TG=b>9GY/76;[B?bS.&H_NX#][KE/",a "Sabba^bNP<6N4=VaG,9I@Q_^%^S.6JV[73N;]^=EWA_'[I;`%3/O:16ELcI(:DN^0XUC/A'T[[))cZ1<N(U+U+E/?:SC-?aE@<`L6RS$",a "ULM-85Wab`:^0b`&CT758(ZH3J#J6M`b)LF^a-1S;&<cYX*/@%2&B?5M@8ODI;5=_2:M7L=@`#IJP88L`?>N,Z%[Z0)c`",a ">bbba01bb`:('G(ROWKOTSUAVRF>aHAPMBWRAFQ0+RQ?,C^Qc#.FI_=BVH763+ZCCMKPX$^S73?'Q$ILU##",a "CYYQ_&;Y9PS4XK1:.^5VYW0G>ObXL&BJ+G[8^CZ?YYA#5<Z7FZ'N1L&>YEHKF973N-+K@5?_#",a "c()I.<HYYNN(*5GC7bN?,7?AQB6ZNN+1<b5&$TZ(7TOXR6]**FF-#5R83N2.*Z",a "AGGWKO5>>X5X8>X%P@WI`DZ:1IV6ZJK9:U(I+?B697/JZ8YNX7U(",a "*,,L4J(,,5GY),5#Q>=T=2.W+5B[54P$?U:/%ObYI$",a "MMM5(WOP0=5W=^WN&HYM8VCJ2:M@MT)",u 2 1,z 2],
    [a "TPP(NMKG'+]T%C_Y*3$_*ZU=U>$&)b287+^3J*#^=T0T?L6T(AJ9C)[6,TR?$>RO0-9WVcZDC[#U$'#C0?$X[SDC2_PS)Q)a84)(<R])N</B9ZB(V&",a "A>>>Y]%###__$##C>Z##3G45#C5JT'#KI]D#<'60A'U9:]DR?P-$A5a%+'Z[:*<;KH%4__NcDLQ6QcX`#I+LK5+R2)<C[.4ZE]L0LPS%",a "%##Cb#%###O7$#a>%H##3S&/a&_=*&#W=HM#a[<Q*3'SP/>XHCRM:AP#X#:5[;8KKY(2-MY/Y-@,9`O[0L1'.Yc3*R]A2",a "$####7$###WY##b<O:#]^SK*[RM2`TB/cF]bI4JU&=SV`R[:FFI)7<0^^3_b2A8]K07B?,LaM.ABGaR8>b#",a "$##KROZY9OIM,L4cIC5E7??^M(5]-TB8.YbBICQY%#=YLHC029PA2U(K;]*WDFHUSZLIH:*:#",a "HGG',9ZYYN>ZGG)86=5A?-G%#CW`L##O@]+#[E(8>Z'EY9H[Q3MHU-7GRQF5]A",a "655%'bPPP<N>55G3#'##3P5$U^*<8SBc'JWBWG1PO2+(::R2^MX1",a "QPP0>OGGG*Z&##b4M$#]^)F##CL9,##*B(5B4GM%4&",a "?>>6)&##Cb'$#C_Q@##_*<-#YVGa%KR",u 3 0,z 2],
    [a ":bX9P#BVa`N[:S(P@Q0a=/%W(T$GG7S$:HCF?M6-2$?WQA3M*]+TD;_R?X&[2H1INb/5.T7Ya9/2-2PK>9ZX9RL718TL;>DOEFVU<C>_,]2T_4KJ4#",a "K_FG+FR#YO(G<,<.+W7F9Z0)6+J%Kc$CN4(NKcGJ(&[4,TQ/8?1AQ>'?XV.L$/L#GC,$`YL&O;95I^BcLDE+J=%N.#8D2N<MVM3TW8c&",a "Qc78MU0>b`:YNJ^ZFEO=]Q$)$]ET`+)PBa46#T#H/[%2J%A]K&;<'=JN-*C2V.3))P0O6,0)9)DG03TVSN4CCB%ZM?+[9",a "cPbbaF1Kb`2QT%EWMbPOY-@<H`>7Q]>%>S]:U.].Q2$UIJ<CO1R=/(Uc.&?%TS]8V<-270`L?-BY$#`7GO$",a "93>^XV/9G+L>,5XM(:?R)0F;3F6H=EM]TA.C>BJD85J5#8a&cZ^=cK#N>J==^4#P$MXT4R-I&",a "7;AA_SL?G+H#BB+4PG]&?<Y,&B+[#T;Bc=Y([Z3?UCZ8#F<O.S_&G02GFMNAAY",a "&`bbaV/_b`6Ua;VQ+X:UIZQII;8C_FA?U0P6Rc?KUY^LMST2/0`(",a "SXYYO:Fab`.]JF+D)_58NZPJ^+P`&$W]GOI61MA58%",a "Mcc<V+DYYODZAP:BTC7V9aT;?@JNLB=",z 4,u 0 1],
    [a ";[YQ_@^[9Oa54;PC#60,$BAAQ<bG$KHG.-A7Z-OXa`HSV7/*MGT,:3<*Qc]`^Hc[)<$/AS%CS&EGYR,%N0EA.[WN-Y<,K^588+/Y%06=+8+0YIP3J+",a "($###SR65GK6FH+T9aG4%HY@N'8Z4A.)24PCHaHX+_4$@2H]]`O^;6H(SJQN:88)8c0K+^.D8)K[]+c'FZ[1JP.'@?FYB9Q#KJ<=ZV8&",a "S##Cb5b###CYL#a.N75#CUK3A[b>#F$XSQ/8QX`cYN<3^2L6-]H_)WacEATNRa%N?LR$0;O.aX((EE`ME*6OcE5ZG%Z[6",a "B####OK###WbX>Y#QL7.a%(Q^20&1PC%X6E/0MC.;KEU/cb1cD<9ZSJ).-K&.;19-5a3I#:K-]?Z:-]`TO'",a "?,,4%ID,L3*M):P#M:N'LTQc66Sa]6CIH4<JOO:?WC)K+J(0;[8?.ZCA5'@3EB'A'04I^<^Q&",a "RGG',A9,,5+6YP:JT3K+4`./$C,='RYc7UK]5/>*Aa;Z,ZV._4#$91;[aI.9G:",a "D>>.9cMGG+@LKG)P8]-4E;Y>D<'U*X9VX[5;FD]YC^AZ%G#?;S6$",a "cYY9P1cYYNR<[YLBK3H)(aQ(J0Z&/05JO$7UL;]E6%",a "$##;2X55UFP^G'*_,7,0],69C+0QSP[",z 4,u 1 0]]
theorem rank_54_12 : (CJ0.blockMatrix source 54 ((12 : ℤ)-26)).rank ≤ 126 :=
  Fast.cell (z := b54_12) (Fast.bands [(28,28,1),(29,29,2),(30,30,3),(31,31,4),(32,32,5),(33,33,6),(34,34,7),(35,35,8),(36,36,9),(37,37,10),(38,38,11),(39,39,12),(40,40,12),(41,42,11),(42,44,10),(43,46,9),(44,48,7),(45,50,5),(46,52,3),(47,54,1)]) (by decide +kernel) (by decide +kernel)
private def b57_10 : CJ1.Block where
  bank := .rightLow
  cap := 115
  free := [(16,5),(18,4),(20,3),(22,2),(24,1)]
  vectors := [
    [u 3 0,[0,0,6,0x7efffffd],[0,0,15,0x7effffe3,6],a "#####K####?]bb^J*###3bbbRB",[0,15,0x7effff75,225,0x7effffc5,1],a ")####5_bb`6=###K=bbZR*####",a "$####9abb`6=###KKabZB[###C`bbBb",a "ZbbbaT)###G.bb^J:$##SLbbRB",a "#####=$###GCbb^:&%##3:abRb*####",a "#####5_bb`6R###+:abZ2F####",[0,0,210,0x7efffd0d,420,0x7effffed],a "##########7Sbb^*b###3EbbRB",[0,0,0,210,0x7effff29,15],[0,0,0,0x7effff89,54],[0,0,0,0,45,0x7efffffb],[0,0,0,0,0x7efffff7],u 5 0,z 5,z 5,z 4,z 4,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,7],[0,0,42,0x7effffe6],[0,0,105,0x7effff36,39],a "#####;'####=bb^*T####]bbRB",a "#####5&####(bb^ZZ%##SDabRB&####",a "M####[Ibb`NM%##[6_bZRP####",a "*####[Wbb`BK%##3@ZbZB8(###RbbBb",a "%bbba$M###Ca]b^*0+###``bRB",a "$####[*###7+`b^R`.##CGYbRBM####",a "ZbbbaNPbb`6$'##3]YbZR#&###",a "#####=$###+Z###;E[bZBJ+###/bbBb",a "#####5_bb`b+bb^*I'##CN`bRB",[0,0,210,588,0x7efffc65,70],a "##########7Sbb^RCbbZRW####",[0,0,0,210,63,0x7effffec],[0,0,0,0x7effff89,0x7efffffa],[0,0,0,0,45,0],[0,0,0,0,0x7efffff7],u 4 0,z 4,z 4,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,28],[0,0,168,0x7effff99],[0,0,420,0x7efffcf1,145],a "#####C4###'P`b^*Z%##SLbbRB",a "#####+0###G?_b^*Q-##3M]bRb-####",a "K%###UBab`Fc,##+MUbZ2C%###",a "?####%9bb`^K,##+;DbZ2P5##C'bbBb",a "D_bbaT7%##7:Qb^*??##3#cbRB",a "+####C;###G>Yb^:8K##35CbRB/%###",a "cabba&2bb`FK/##+AEbZ2Y,###",a "$#####,###C]$##+VLbZR'>##C;`bBb",a "Zbbba&Nbb`*Aab^*$0##3c[bRB",[0,45,1008,784,0x7efff629,210],a "#####5_bb`*$bb^2GbbZ2/%###",[0,0,210,672,28,0x7effffc9],[0,0,0x7effff05,0x7efffee1,0],[0,0,0,210,72,0],[0,0,0,0x7effff89,0x7efffff9],[0,0,0,45,0],[0,0,0,0x7efffff7],u 3 0,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,84],[0,0,504,0x7efffed5],[0,0,1260,0x7efff725,405],a "#####CW###W9cb^*$+###&bbRB",a "#####;J###WRXb^J$A##C=TbRB?####",a "[*###=O^b`&G>##KL>bZRN)###",a "7$###],ab`.@=##+7PaZ2UT###F`bBb",a "XYbbaT,)##?:4b^*W-$#3QPbRB",a "G####+Z###?#Kb^*:J$#36QaRBK(###",a "D^bba.Gab`64A##+.YaZ2_;###",a ",####CB###SZ%##;G/bZR?%$#C?cbBb",a "Sabba&$bb`Z4ab^*E@##STQbRB",[1,324,2520,588,0x7effe9db,504],a "Zbbba>Kbb`*%ab^RXbbZ2^'###",[0,45,1134,1008,0,0x7effff83],a "#####5_bb`2cab^2?bbZ2#####",[0,0,210,756,36,0],[0,0,0x7effff05,0x7efffebd,0],[0,0,210,81,0],a "##########G[bb^*bbbZ2",[0,0,45,0],[0,0,0x7efffff7],u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,210],[0,0,1260,0x7efffd31],[0,0,3150,0x7effeaad,945],a "#####3&%##7#Sb^*S5##3W`bRB",a "#####?E$##'<Jb^Z+)$#SIAbRBb####",a "O6###URXb`&bb##+%PaZR%2###",a "5&###=O^b`^B_##+a'`ZbJR$#CE]bBb",a "8Obba4E0##'L;a^*_H%#SG:bRB",a "[$###?E$##7F0b^J_B&#3=0`Rb6/###",a "cUbbaV_`b`6T`##+CE`Z2]X###",a "P####S1$##['&##+L;aZR4/%#C_TbBb",a "<]bbaV_`b`:Tab^*'^##3]>bRB",[10,1260,4200,210,0x7effd3b5,1050],a "Jabba6Tab`JE`b^*#####Y,###",[1,360,3150,840,0,0x7effff05],a "ZbbbaVHbb`JE`b^2TbbZ2#####",[0,45,1260,1260,0,0],a "#####5_bb`:Tab^26bbZ2#####",[0,210,840,45,0],a "#####-[bb`JLbb^*#####",[0,210,90,0],a "#####5_bb`Bbbb^*",[0,45,0],[0,0x7efffff7],u 1 0,z 1,z 1]]
theorem rank_57_10 : (CJ0.blockMatrix source 57 ((10 : ℤ)-26)).rank ≤ 115 :=
  Fast.cell (z := b57_10) (Fast.bands [(0,37,21),(1,38,19),(2,39,17),(3,40,15),(4,41,13),(5,42,11),(6,43,9),(7,44,7),(8,45,5),(9,46,3),(10,47,1)]) (by decide +kernel) (by decide +kernel)
private def b60_9 : CJ1.Block where
  bank := .leftLow
  cap := 99
  free := [(9,0)]
  vectors := [
    [a "$####I$###O2$##+NK###.32##%SA'#WXO'$[V5V0K]1W:M6#OU9aKTLB=T=:9%W*?#.[QK'=8X-HH??XA+#CS=I[D=-A**@Q8$",a "$####G$###G/$###5I###J&1##WK%'#/GJ_#CN&].KF*##=/TNUEH)=']2GIQDGN]a^(DcM-56%X2$Y:.b87S</=",a "$####E$###C,$###bF###L^/##ETK&#+$9X#3L:2-+4;DN4M#L6B4(+0^P<9WM,[09IUS@a`ST)[2*",a "$####C$###C)$###UD###([.##;$4&#;aVQ#CORT++[[`<$]1PB?@JP0%V-^;IGE:G;$",a "$####A$###G&$##[MB##3R[-#Cc2^%#HA`K#9RWB*?<2a-,*SS,=2*/M0",a "$####?$###O#$##CL@##3?`,##$8J%#FWQF#3):;)_/D0a#",[1,45,990,14190,148995,0x12a47f,0x7c48a4],[1,44,946,13244,135751],[1,43,903],u 0 0]]
theorem rank_60_9 : (CJ0.blockMatrix source 60 ((9 : ℤ)-26)).rank ≤ 99 :=
  Fast.cell (z := b60_9) (Fast.bands [(34,34,1),(35,35,2),(36,36,3),(37,37,4),(38,38,5),(39,39,6),(40,40,7),(41,41,8),(42,42,9),(43,43,10),(44,45,10),(45,47,10),(46,49,9),(47,51,8),(48,53,7),(49,55,6),(50,57,4),(51,59,2)]) (by decide +kernel) (by decide +kernel)
end R6970Scalar84Rank
end Pack_R6970Scalar84RankCells2

section Pack_R6970Scalar84RankCells3

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace R6970Scalar84Rank
open CompactRows

private def b45_17 : CJ1.Block where
  bank := .rightLow
  cap := 164
  free := [(24,0),(25,0),(26,0)]
  vectors := [
    [a "########################SbbbbBb####b$",[0,0,0,0,0x7efffff8,0x7efffff5,1,4],[0,0,0,0x7effffdd,0x7efffff8,57,25,0x7efffffb],[0,0,0,0x7effffad,120,231,0x7effffdf,0x7effffbb,4],a "##########/[bb^*b###CW####3^bBba_bbaD%#######_*",a "##########/[bb^*a$##SF_bRb[UbBbc)###31###;`bb^*",a "#####=`bb`./$##[NcbZbF_bRB3=###D,###CUbb`J#####",a "#####]abb`F]###;#YbZ2&5###3R###$9bba@4bb`>/####",a "[bbba(1####>^b^:8:#######C7PaBb@cbbaNJ###W`bb^*",a "####bc&###+B`b^J$>##3+%bRb;LaBbW,%##C5$##WBbb^*",a "2####7Jbb`JO+##;G/bZ2%E###I:%##H?bbaN]ab`6(####",a ";abbaPC$##/WNb^J/#$##<@##C'a`BbH?bba4=####",a "**###3`^b`6`C##3(2bZB0WaRB,Y###SG###)_bb`&",a "OMbbaDW*##3I<b^*^0##C;)$#######2Ubba$",a "^Q###GSWb`b=B###^0##S/@bRb.XbBba$####",a "WTabaH,/##G2Rb^2=ObZRA*###I'###",a "FG$##_,Yb`./'##+=.##C#$##C9bbBb",a "A>aba<Z(##?3$##KF_bZB*bbRB",a "01$##KF`b`F=ab^::####,####",[0x7efff446,1274,650,36],a "88###/`bb`J[bb^*bbbZ2",a "][bba6abb`:#####",[105,19,1],a "Ubbbabbbb`&",u 0 1,z 1,z 1],
    [a "####################C_bbRBTbbBbTbbba$",[0,0,0,0,0x7effff7a,0x7effff43,10,64],a "###############K_abZB6bbRBV)###B)###%`bb`&",a "###############KE`bZ2G)###I?###^cbba>?bb`&'####",a "##########_,ab^Z91###22##CWZaBbc-bbaBK###'bbb^*",a "##########_,ab^J%@##3Q5bRb#Q_BbI;$##/P&##O7bb^*",a "#####M;bb`VK4##+THaZbLZaRB73)##SZ%##YD_b`*,####",a "#####-Rbb`&I0##K8Q`Z2JM&##O*/##DaYba>BVb`^,&###",a "]`bbaF4&##7N_a^*#-(#C04$#C9aNBbcC_baT:-##C>bb^*",a "UbbbaXc###_X=b^*_))#S?0VRb'7KBbC#B###?:##KMZb^*",a "C&###I4]b`2,b$#K3MWZ2*`'##CcH##`+^baN8Pb`69$###",a "LJbba819##G$@^^*3E0##-<-#C_EDBbX:WbaD])###",a "#L$##1((b`JQ4*#K7SYZBKONRBXb-##A:-##=aab`&",a "0*^ba(IS$#ODTZ^*[`##C[84##5O$##,4_ba$",a "CM-##9MC``2A;)#C2c'#34,[Rb?J_BbAD####",a "c<QbaHFK%#75b_^2ON]Z2^2$##96$##",a "#99##5J^``R%:##C.V%##[B##CDWbBb",a ":#Mba@b-$#+PH##+/3bZb6QbRB",a "CS3##QLFb`.JEb^J@%###H%###",a "<1Yba`=(###--###[$###",a "#4'##WJ###S>ab^RLbbZ2",a "PMabaR7bb`Bbbb^*",[1120,334,25],a ",abba2bbb`&",[0,0x7f000000],u 0 0,z 1],
    [a "####################3EbbRB$abBbc`bba$",[0,0,0,0,0x7efffbc9,0x7efff9cb,34,544],a "###############+GZbZR,cbRBTY###*c###EIbb`&",a "###############+7ObZ21T###+Q&##FDbba^.^b`&E####",a "##########'2Tb^:aR$##)0%#CU$ZBb.9[bab>(##GZbb^*",a "##########'2Tb^JZG&#3R#^RbSKGBb3J+##_RC##//]b^*",a "#####%(^b`.M.%#KV/XZbQ_WRB3KT##9Z?##1QDb`J0$###",a "#####%c`b`F^N$#+b2QZ24M<##+3I$#4'%baFa0a`>8>###",a ",Rbba>%=##'UQZ^J1.J##`S4#CE#C@b4X3baL/?$#?'^b^*",a ",abba8/*##/J=^^*A9R#3MFGQbOHT?bKVC&##2D&#GSYa^*",a "c>###IM5b`BRE2#++`LYR&W8##/^V'#H?bba&;8``ZS.###",a "La_ba8VQ%#7LY?^*,WE$#_$H$C'H=?bT2%aaT^`###",a "S_/##I5W[`:U7Z#+[(&ZBI*8PBO5#$#-4F$#U]Yb`&",a "LL<baHRH0#_W#&^2GL^Z2C9*%#9,C##`I@ba$",a "W(6$#Y]#P`B#4P##'^P#SZ],Rb)A?BbEQ'###",a ",%[`aH<R6#GN[O^2c:7Z2),&##]F/##",a "C^M%#9WZS`&]`b^*7U7##0^)#C%8aBb",a "<W<`a`?2+#[AO(#+AF^ZB](`RB",a "QK_$#Q2*``^.7_^2CLbZR/<###",a "cT[aa`R=##38)$##J;###",a "S0A##OJ+###b[b^23_bZ2",a "c^Yba2N]b`2Lab^*",[7140,2014,325],a "<Xbba2bbb`&",[0,0x7effffe7],z 1,u 0 0]]
theorem rank_45_17 : (CJ0.blockMatrix source 45 ((17 : ℤ)-26)).rank ≤ 164 :=
  Fast.cell (z := b45_17) (Fast.bands [(0,20,26),(1,21,24),(2,22,22),(3,23,20),(4,24,18),(5,25,16),(6,26,14),(7,27,12),(8,28,10),(9,29,8),(10,30,6),(11,31,4),(12,32,2)]) (by decide +kernel) (by decide +kernel)
private def b47_16 : CJ1.Block where
  bank := .rightLow
  cap := 156
  free := [(22,1),(23,1),(24,1),(24,0),(25,0),(26,0)]
  vectors := [
    [[0,0,0,0,1,2,1],[0,0,0,8,10,0x7effffff,0x7efffffd],[0,0,0,28,0,0x7effffcc,0x7effffed,6],a "##########C&###+UbbZB9bbRB=####_####]bbb`&",[0,0,70,0x7efffe95,0x7effffd7,504,115,0x7effffbb,1],a "#####S$###7>bb^JH$###_&##C'_bBb^]bba0$####",a "#####[####'@bb^:$'##39bbRbKPbBb<`bba.-###Gbbb^*",a "+####%Ybb`F=%##+c[bZBCXbRB;5###+0###5^bb`&",a "$####Y_bb`JJ$##+VVbZ2Y,###_P###XYbba6Jbb`V$####",a "VbbbaP5###7#^b^*]5###Y,##C'5bBb4SbbaD-####",a "#####Y%###W]`b^Z77##3a@bRb5'bBb#M###+E###G_bb^*",a "#####MWbb`V$(##KQFbZ27-####b###K%###%Ubb`&",a "#####5B###_8Zb^bR=###?1##CF@bBb8Vbba0%####",a "#####A$bb`.c-##+$SbZB9MbRBM*###O(####",a "#####Y@$##G_Xb^*+'###S0###L$###,bbba$",a "#####U7ab`&P)###c$##3E^bRbOabBb",a "#####Y@$##?^_b^*P`bZ2A####1####",[0,0x7efff82f,858,500,32],a "#####5B###W_bb^bVbbZBabbRB",a "#####MWbb`Z_bb^J#####",[0,91,18,1],a "#####Ibbb`bbbb^*",u 1 1,z 2,z 2,z 1,z 1],
    [[0,0,0,0,14,29,15],[0,0,0,112,149,0x7effffe9,0x7effffc5],[0,0,0,392,36,0x7efffd09,0x7efffec6,90],a "###########T###K)`bZB-YbRb&(###;1###-abb`&",a "##########3`###[5YbZbG^bRB?[###UA###SAbb`b#####",a "#####C;###?([b^*27###;_##CW/bBbGRaba$5####",a "#####3/###7>[b^JaX##C)'##CGX^Bb$$bba<@%##C[bb^*",a "S$###-X`b`F^C##[cHaZB;8`RB'[&##[<&##'Zab`&",a "1####O6bb`B29##+=@`Z2D@$##AO-##Pbaba6Ycb`V=####",a "a_bba$%'##74_a^*BT&##V,&#C[_XBb$=^ba4G%###",a "#####;J###KDFb^Z11'#3L[cRbO0TBb7c*###Z+##W,bb^*",a "#####KF`b`F_&$#+*6]Z2/J###9>1##3&%##-B_b`&",a "#####GM)##KU/a^2B*(##SC'#C9T[Bb2<_baHE####",a "#####?VUb`F[0%#+46`ZBCH]RBR+$##;B$###",a "#####3F6##[&$a^J65###2+&##MM###VTbba$",a "#####;#Mb`&?3$#C9R##3I)bRb&KbBb",a "#####GY5###KAb^:&<bZ2?%###Q&###",[0,0x7eff9e40,6864,7396,760],a "#####;Z(##O)$##[K`bZB>bbRB",a "#####'#ab`J[ab^2abbZ2",[0,910,291,23],a "#####S_bb`Jabb^*",[0,0,0x7f000000],u 1 0,z 2,z 1,z 1],
    [[0,0,0,0,105,224,120],[0,0,0,840,1176,0x7effff71,0x7efffe21],[0,0,0,2940,504,0x7effe975,0x7efff5b1,720],a "##########CR(##+8NbZB;UaRBOB###CX$##%Tbb`&",a "##########;.*##+V[aZBR4bRB3L)##a8'##%U^b`F*####",a "#####SZ%##G>(b^*@.%##;C*#C;P]Bb,>XbaD4%###",a "#####[>$##GQ*b^J6))##5O$#C_FCBb4^Wba,77##'&bb^*",a "+0###UXRb`&@T&#+B8YZB/-MRB[O=##C$A##5MYb`&",a "L$###5X]b`V-G%#+IRPZR9%*##[W4$#;H%##%X.b`*=&###",a "4LbbaTZ@##'c4[^*0,=##_I?#CKC[AbD06ba4=8###",a "#####CG'##GNQ_^JD6A#3AG<RbG5.Ab3'N##;;1$#Gb[b^*",a "#####%`Pb`FCQ*#+((;ZB[7_RB;_L$#;,A##5cDb`&",a "#####+[S##G-'V^J25E##+3J#CH-4Bbc8@ba<F'###",a "#####E$Ca`F*M2#+OYRZB5;9RBO_$##+80###",a "######T/%#G28U^R)=bZ29X8##Q,+##L'aba$",a "#####%IF``Fc7+##4H)#37#^RbO:_Bb",a "#####_`&%#GFV_^R;>^ZBO@bRBVD###",a "#####E0Oa`F-A###%A$##9F###",a "#####C)J##C)0##K+YbZB5]bRB",a "#####%0Vb`JTZb^2V`bZ2",[0,5460,1656,276],a "#####EQbb`Jabb^*",[0,0,0x7effffe9],z 2,u 1 0,z 1,z 1],
    [[0,0,0,0,11,24,13],[0,0,0,88,129,0x7efffff5,0x7effffce],[0,0,0,308,81,0x7efffda3,0x7efffee0,75],a "##########CI###Kb`bZbEZbRBZ%###?/###Cabb`&",a "##########+S###KX[bZbIcbRb4O###ZA###)Gbb`V#####",a "#####36###?&]b^*O/##CMW##CMBbBbI[abaT1####",a "#####K,###?4]b^JcH##C-8##C8Q_Bb_PabaL(%###]bb^*",a ";$###]9ab`6S:##K3,bZBCE`RB8K%##=-&##]&bb`&",a ".####MAbb`*,3##;+5aZ2X-###3J+##QI###?N]b`F8####",a "U`bba<c%##+14b^*)5%##<F&#CKW[BbB4^baD+%###",a "$####W=###CFOb^b=R%#3S5`RbC:VBbO]&##W]*##77bb^*",a "VbbbaR@ab`VXN##CTI_ZBa>aRB#X-##;2&##I%`b`&",a ">$###UX&##O:]a^Z`J%##HN'#CL>^Bb(F_ba$?####",a "8]bbaL(cb`&22$#;c)bZBAI^RB>+###35$###",a "L2###[0,##+)#b^B/DbZRL.%##EU###>Wbba$",a "RCbba.UYb`&FE##39V##3cCbRb9MbBb",a "^Q###=])##'ZXb^ZFDbZb-`bRB'&###",a "<-bba4-_b`Z9bb^R3,###'&###",a "^Q###7E$##G#%##C_abZBDbbRB",a "RCbba2Hbb`Z,bb^*ZbbZ2",[1001,143,162,20],a "8]bbaPbbb`Jbbb^*",[91,0,0x7f000000],[0x7efffff3,0],u 0 1,z 1,z 1],
    [[0,0,0,0,165,369,205],[0,0,0,1320,2015,0x7effff7a,0x7efffcdc],[0,0,0,4620,1530,0x7effdc07,0x7effedaa,1185],a "##########C$,##K5FbZRS^`RB<F###1*&##WJbb`&",a "##########[4.##[H9aZb?1aRBY@-##4-+##3%cb`^.####",a "#####SC'##OTJa^:7Q%#C8`/##E1cBb_UPba&N&###",a "#####;3%##'OMa^J>I+#CWG)#CF21BbR4Kba,QD##CBab^*",a "K7###MAJb`.c@(#K&6WZB-A;RB>bG##*#X##-cSb`&",a "H%###W/[b`J<R&#+[.JZBH@`RBA>'%#]S7##UKKa`&<(###",a "CAbbaN-N##CP3X^:&NB##b&_#C)G:AbFUOaa>PE###",a "1####/5)##[IB^^RTNJ#38@CRb+%c?bWDL##O/(%#7^Wb^*",a "a_bba:`Kb`NU(-#S^)3ZBL%ARB#>E%#S0$$#a$2b`&",a "O6###QIc##K-+S^*2^E##_W0$CR2%BbZ?&ba<.*###",a "WTaba`6;a`2_U4#[70ZZBJA^Qb00^BbEU8###",a "58&##+3-%#[3#U^b%DXZ2QWB##E12##>a_ba$",a "Q<cba^RX``6F.*#S$B0#S%1]Rb=$]Bb",a "KT,##)OJ$#3O2a^:2J[ZB/FaRBCW###",a "/#Xba8<)b`VAFb^B-&%#C_]###",a "5>,##O%:##_PF##3+YbZB8ZbRB",a "#ccbaZPcb`RLUb^:1_bZ2",[12012,2145,2235,390],a "%#bbac]bb`^`bb^*",[910,0,0x7effffe8],[0x7effff98,0],z 2,u 0 0,z 1],
    [[0,0,0,0,1320,3015,1720],[0,0,0,10560,16680,0x7efffd67,0x7effe599],[0,0,0,36960,14445,0x7efedea1,0x7eff6182,9960],a "###########/+$#+-G_ZB1`QRB#5&##WD=##5W_b`&",a "###########2=$#['&VZB3#SRBU:6$#[;,$#WZ'b`&G$###",a "######)G##')(X^J'*7##?#N$C?>5BbL`D`a0+B###",a "######&5##OV<X^*Q[%$CZKa#C[<W<b:_;_aDVD'##1Vb^*",a "#H%##EL__`F/&N#+MPLYBOEYMBK-,'#KW;*#ERa``&",a "K7###+S$b`F?K@#K7PbWBG20RBY9E3#ST<'#MB'W`&$Q###",a "cV^ba0<:(#GPIN]*4'P&#C8%+COLY6b4*XVa4LO'##",a "L$###C4U##K36?^*(+W'S(,cOb37X)b/H/%#CFL5#;ECa^*",a "4LbbaFM*``VZB2$+.V6UB'N]MBSD=6#S:P-#%D3c`&",a "35%##SX/*#S9]&]*36`&#Qb*-CKPS<bR^,ZaDOa###",a "DaYba6B%V`NcE,%+AX4ZBGaHJb302AbGa'&##",a "'?;###$54#KZW8]2)IAYRD6G&#[L>%#:(Hba$",a "T#3ba&bPQ`F#AW##?&Q$3-6IRbKI*Bb",a "C;)$#SC`/#+`ZW^2,++ZBcGNRB;C*##",a "$VTaa6-V[`Rb?^^*:80##-@,##",a "aa$$#C8[%#/?A'##<(##S]OaRB",a "T)9baFQ0b`Z*Ca^2F1bZ2",[80080,17160,12225,4080],a "DIcbaV9bb`>#$###",[5460,0,0x7efffebc],[0x7efffdd1,0],z 2,z 1,u 0 0]]
theorem rank_47_16 : (CJ0.blockMatrix source 47 ((16 : ℤ)-26)).rank ≤ 156 :=
  Fast.cell (z := b47_16) (Fast.bands [(0,23,25),(1,24,23),(2,25,21),(3,26,19),(4,27,17),(5,28,15),(6,29,13),(7,30,11),(8,31,9),(9,32,7),(10,33,5),(11,34,3),(12,35,1)]) (by decide +kernel) (by decide +kernel)
private def b49_14 : CJ1.Block where
  bank := .rightLow
  cap := 148
  free := [(24,1),(26,0)]
  vectors := [
    [u 5 0,[0,0,0,0,10,0x7efffffd],[0,0,0,0,45,0x7effffcf,6],[0,0,0,120,0x7efffef3,100,0x7efffffd],[0,0,0,210,0x7efffcb9,675,0x7effff9d,1],[0,0,252,0x7efff971,2520,0x7efffc7d,50],a "##########+0###KG^bZ2a9##C/BbBbF-###Qbbb`&",a "#####S&###W_`b^*Q4##3'5bRBWC###V^bba$",a "#####=$###GPab^:@5##37PaRBYU$##L;bba>$####",a "-####-Rbb`F?)##+U1bZ2%_$#C+GaBb+0####",a "$####a^bb`Nc%##+8<bZ24O%#C_*_Bb[>$##5_bb`&",a "Vbbba<;###78Yb^*90$#35T_RB;H%##THbba$",a "#####Y%###70`b^BCN##3?J_RBE;(##4U`baH)####",a "#####MWbb`^a)##+<]aZ2G;&#C+^_Bb?F####",a "#####5B###O>Vb^J04$#37H`RBX,$##(_bba$",a "#####A$bb`FS3##+<]aZ290$#CIRbBb",a "#####Y@$##G2Rb^BCN##31IbRBL$###",a "#####U7ab`>G/##KMObZ2-(###",a "#####Y@$##/$cb^:V(##3EbbRB",a "#####A$bb`VU%##K_abZ2",[0,1001,0x7efffcf5,45],[0,0x7efffe95,130],[0,91,0x7efffff7],[0,0x7efffff3],u 1 0,z 1,z 1],
    [[0,0,0,0,0,11],[0,0,0,0,110,0x7effffd6],[0,0,0,0,495,0x7efffde6,63],[0,0,0,1320,0x7efff49e,1056,0x7effffd8],[0,0,0,2310,0x7effdc8e,7150,0x7efffbf7,10],a "##########3P%##;F?bZR=K$#C`YaBb]*####",a "##########;3%##;.3bZRKV&##=M]Bb>N$##__bb`&",a "#####3L###/cLb^*O^%#SSD[RB-2(##]8bba$",a "#####A2###/,Ub^*]%&#3aGURB&85##GXcbaT0####",a "Q$###G.`b`6N&$#+(&[Z25R6#CJJTBb]#%###",a ".####'8bb`B+A##;JVcZ282>#Ca6<Bb9)1##_>bb`&",a "U`bbaDZ&###DAa^*?(/#3B$CRB#4<##:&_ba$",a "$####W=###OWGb^*<L)#3D#BRB'*W##cUMbac`####",a "VbbbaR@ab`>b#$#;LOXZ29,C#CGcEBb'/(###",a ">$###UX&##C83a^Z>K.#3,LLRB.M-##^>bba$",a "8]bbaL(cb`&V0%#[.:YZ2)[-#C$O`Bb",a "L2###[0,##W5c`^b0W(#S=A_RB?1###",a "RCbba.UYb`NPB$#SAC`Z2XN###",a "^Q###=])###U0b^B(Q##S+_bRB",a "<-bba4-_b`&]5##C_ZbZ2",a "^Q###7E$##O-^b^:L####",a "RCbba2Hbb`.S####",a "L2###A'###K_bb^*",a "8]bbaPbbb`&",[91,0],a "Vbbba$",u 0 0]]
theorem rank_49_14 : (CJ0.blockMatrix source 49 ((14 : ℤ)-26)).rank ≤ 148 :=
  Fast.cell (z := b49_14) (Fast.bands [(0,25,25),(1,26,23),(2,27,21),(3,28,19),(4,29,17),(5,30,15),(6,31,13),(7,32,11),(8,33,9),(9,34,7),(10,35,5),(11,36,3),(12,37,1)]) (by decide +kernel) (by decide +kernel)
private def b50_15 : CJ1.Block where
  bank := .leftLow
  cap := 140
  free := [(10,0),(10,1),(10,2),(11,0)]
  vectors := [
    [a "7C###=BM##_UB>#CAP4PL(0c&`;VR%*0EBGU0#AZb#($;M6AQZC[GRU1b$0]DR9*@CN.J+B'Q1W6c[A&(K+R$)RD;UHB`5bMT%T&?WC*CZ.bc:<?MC/4HG?",a "@=###U280.*-;E.V@*HMLCI)*,D?[VM3;-F:LO?Rc#SYLVT1P_T*X(IPHF*VM^[W8&NIEG4E/@c?]5LJMO.FZPDVbaJ]RJ*PV,//91T9_EZ7)",a "UQI<<_4WIH,=:@.F#A`4F%6G%%J9.N(5BN+DY<KV?LbH*'$b>ZHYY/.5XUc#7UT[0N/?6N,YQXIP7J;,H>^(7S)cIOM<09CXR,$",a "6@V//X+DVUS[TUHDU:`'#=[*AD/+S8,NN$R@D4-2c1BaM8Z9B&.0Z3;+?E<.+`+:CV;.:a2=8Qc.S))C^(/$'^@+",a "bHI<<7:X<;%S8RH<%8D&CEKV$$PF.IK#;PMOH(>QDJU`bRcP<M$aFZ_0G^NU^`Y$92`<-/72:-[:Q)",a "Z+###5C-##7a-)##VQbF,MHX(=91]V9PXH^cZCTaGBZ-Y3)J_&'_SG+M-93KFED,P5X$",a "^(###O)]/.N9V3.F/Y+FLDKIU)bTP=)U=];=+*(2GVA4;JY4S`0`F^JR>",a ".@I<<9P@IH0C-2.^PV)/F_KL3C$J<0@)_aT7'.>6MMQb8G(",a "J1V//0Z1VUSYHJH,AI@#C<KM+#;F^Q1E#Y,/$",a "1=I<<+*J<;EMWIH<@&.#S[a@&#",u 0 2,z 1],
    [a "<688M=T58L1c8a^JMM11'a4V#'8]?0,[H0)_T8FVYaBU[(`:N@?TZ?2Q2]PX4KJU;W+?(+bYW9U%S[[-N'O/;H2UZIAVDWN46b]G?<C:KW#&aXTBI]$;X<1",a ">abbaF,T/.BaB..V;S&D,OOR.I(3R]__PE^4-#JR0.;YH`UV^1#MS,')J?3aaQ.N?GEVA0ADb)$<Y9#;b3,1,+%GS4aJ8Kc.Y,S*UVBLG`T3&",a "8;I<<Ib:IH8N+DWHVQU-6%8+KBQ&,<c(4M_$;[X`[OLLa3<+]H58JV`I1@QWVI59OT=G$/,#K42`6COS)5/C'0Gc&Ua9S=%Gba$",a "-D+EY4]C+?F]LHHcFF:5HYQb'8$G-AT$TCW^;:ITN&0C5W*S)R^:+&7%0^/NDJ%$'C/BLH#`3S'NE>B8Q%XA5+S%",a "Z;I<<'CH<;A/ZHHc/?UZBA:%OB_YaA;_7ELJ5IRTSZ^^E[b-$T7&_>Bb1H:W/70RE^bCE)W&98E,C*",a "BbbbaP:bb`&J`7LEF.@DcMa^9<]BV(/W(3LZDYSWUMGNV)*/E^&cb6`ZK,M(HA,b7S$$",a "b788MO*+EYLXF/.F*BCD<BbO7)Q^2*bV2NE*RJ?L>]NMRaERH`[;S$(??",a "<<I<<Q9<IH8,M/.^=7,.V`[bQbLHc-<*,ZVE,B>@QQ2NX**",a "P/V//<N/VUK;M^1O=1aZbLIARB><4]Y-B_3T#",a "]Q^Q&6O^Q&Lb:IH,YM7HM(c*H-",u 1 1,z 1],
    [a "RMMM7DRMM7X*&##[,<5WQ5ONW1c);V/O)_b8F)+2Fcb@CFKLY&VU(IDMAYW>Q'SED4Y;F*8*..)D-5B1`$2D=Ca'?*?$2,OM:]?F')QUFK+_X,E:^9%CB@:",a "&####O3V/.JLX/.>Z=JDL<NP9)EDZ'#?E.TVM1,0`G:HLY*2+NV83,H;Z--2T*N0&+9)b6?F@a?22LF/06^QNM'^_4YB;K<A9?U.-X^]NH`B'",a "L<I<<?L<IHTRBZDC7G0.&=X1##]'4b3JVX(=YV[)]OTF8VH^&H4K%KAT0A$J:J@>GEV_7O*.b+W[LWL%&$S@*VNc)0C+:.P:.($",a "CZ@ZD/CZ@*5#>IHT9c8H]Q$CH-O1PXU(XPN/24U>@5Y60P;JB53#BR@aMT^X19UFT@8&1K+@c7LA>Z@D]X]?cGP0",a "K<I<<7>I<;5J=IH<G<###GA*##8'8><(c3+V5B<bK@Q8*A[N5[L6YS?>B`-_5=J&K$JDCAA.DWQ`3%",a "$####/$###?:NM5`bMIDL?>N<cBc_P/`2]0#3621%3;]/ccRWR[N^B_T?]SVQ/7:GN6#",a "OMMM74[@ZDWLV/.FTGIDcVV?9)RYQ##OaJ8/RC^I/:WB#UcQQ2FUX2KP7",a "J<I<<[I<IH`@V/.NUc/.FGc$##Q6%=<:VONHL^=&/.?)U5&",a "W/V//@V/VUS<'4[1;&##SNb##C([OZD5@+YU#",a "5'4'Q<'4'PFL<IHc_NM58Q'N-8",u 2 0,z 1],
    [a "AOMM72$PM7,6D$#[5FPL^+8#Q>/<LbXE1:(aND)Q@7YF)SW'%K/@[`WM34XR$EN[],[ZS<N]##SO/@7]O@HJa*JD&`MA8%HM8R*PL2%2LJ/>'K`M4S#,(P7",a "@$###QM1VU[@;WSWU'c9I+U4F<)I,9%0VC(MH3UH3S7:6AC;[``TI@*^@a$80`(^M4@V65VY'*FVC7R3<6F#Y00()'MGc5Z(>+$'S%1``;Q9#",a "GJ<IH2YJ<;5^SA*%IL-P/11(*CVD_](?U1S]*5I.P]GNS9&&URS3C.WAC@&?TJ?34$COFYI?Y08IKG-3Y..QS4^G8]SZ%GBMVM$",a "SAZ@+'`AZDSS3=9Y67IH=33;MMaDI[0IYb>$F'9E#/b[IL`W>ZEX<8>FZF76%_Y(^`a(Kb4.+W;0>.(-8YSIJF^>",a "'J<IHP;=IH,A'=9YKZ.##`GA&CcM#]IP8K&9LV)9#?N1?4YB[2K202J'_:+:+a;42[XSW*8^$^*=C)",a "@####?E###O`aM58bCD9)aHO;)T-$8VbTP=)+%C#%P&R.GZ`M,[06T4E`&:?[;`Cc1R#",a "aMMM7TVZ@*1G<VS7)FA9)'$%><5b&8#MT/VY%@9#?0*:I+/^4-%D?OR]?",a "HI<IHbHI<;Y#7VS'M#YO?>BW#C$UI5ITPZR>=`?6.LVO.4#",a "5V/VUC5V/.2@7'P6^9$##-0=##c:.G+::7@0$",a ")4'4^Q5'4]A@J<9a:+N5HWCW-8",z 3,u 0 0]]
theorem rank_50_15 : (CJ0.blockMatrix source 50 ((15 : ℤ)-26)).rank ≤ 140 :=
  Fast.cell (z := b50_15) (Fast.bands [(24,24,1),(25,25,2),(26,26,3),(27,27,4),(28,28,5),(29,29,6),(30,30,7),(31,31,8),(32,32,9),(33,33,10),(34,34,11),(35,35,12),(36,36,12),(37,37,12),(38,38,12),(39,39,12),(40,41,10),(41,43,8),(42,45,6),(43,47,4),(44,49,2)]) (by decide +kernel) (by decide +kernel)
private def b52_14 : CJ1.Block where
  bank := .leftLow
  cap := 130
  free := [(10,0),(10,1)]
  vectors := [
    [a ")bbbaZPab`^U*b^R`XIZR7DPJbBcU9`]QCbD8(D,UMFU_60:N/,%OS/)68#20DB[Q?I7=c0+S>7O6=*TN7/b=]T$35/XG6<-I.FRM1Y6[N^O]c=C&0",a "/bbbaTZab`2I2b^BaTMZR%N,LB&a]S``/2bJ``0H^^%B7=4MSW+2(J=-WWD$TAc=)E=a8c$'K$+2X:.]J;6M4]@,`*2$%A75>:,c/.#%",a "5bbba6$bb`:Y9b^Rc7QZRM0=MbCG**aD=E_O6Q2R[OY]4[]W*MXE;8.->VM+BWc&7),D%CKRXH3a&=WC(F-=N-#O=6]ZL",a ";bbba@-bb`>G@b^*6CTZb>/CNbP1Y<aF0]#TR:<#KL1**4%$+,:%$IFb=.4-^$7^/_9N/]-?5W_U_.TPG<#",a "Abbba26bb`FTFb^2N8WZbII?ObEcDLaZ]S7WVH#?0%&V]]ZG9L.U1S2J^<WXL&^G;=QVA10?$",a "GbbbaL>bb`ZALb^RBYYZbG:3PbD)FYa`8DbY>P<UM)$X96O=Y2V($J)6?XE)_M",a "MbbbaNFbb`BPQb^2.'cZBb9_Pb-(3$bF=O*c&1)F$J564GJ5'#,#",a "Sbbba8Nbb`FAVb^:(#^ZRZ;DQBa^_,bACaU],JYa5&",a "YbbbaJUbb`.VZb^REN_Z2Q0#Rb0T^3b",a "_bbbaDcbb`BO^b^bW*aZ2",u 0 1],
    [a "PMMM7$PMM7TH$#a&FP###U#2#C7G[&#J_F7#4QR8,_5$'>LCO?B4S[H4CN.NS>U>7])+A$7=K^#T:&%8>H'^S1#T]XO?UTG.C'FXFGXU>+J]>=58>#",a "%##Cb'%##b,P98L5-4N5X=>/[2S_AK-C,?7881A4*CQNVOb'/-;9QDFDE2O0U(:L@b_=BSDF68>?J,c.AcI-Y]?HF&E&4H.+^@2.?S'&",a ":888MU$###/C98J9AX8H-V--[2U$Z:M):.YM[SVI(;F5X@&5$9aNMN?4#^BV=+Gc??J0C73DJ(U>A<Q8EG.R.J&D$G?@5",a "OMM-81OMM6Za##a^)(N1`PZU-XPab$#*5.'8HO,_;0DW3HOX*&FZ6,A,`O`)ZZAP8E@H=c-JC9AJ*ZX+/)*",a "$####5$###',98JA$#N5(=C)#CU;1/8/FZKMS#X0&?$.%@+8CVFV[;8MKW>R#O8(:;C6)>MP%",a ":88XL($##bXa88LMC^M581&(##GcY.85GP1#7MO;%;M/06_Jb7U2M[474<_4<`",a "OMMM7DNMM7,C##aV/E8H-5,<@]7c[##2$ZMbW]=R$;/c407*$I</",a "$##CbK###b`O88J9&WM10+T%[RC,LSB`;WJb?)R2#%",a "9888M=####/H88J):)###=c$#C*B?##",a "NMM-8]MMM6Z+###KS&###",u 1 0]]
theorem rank_52_14 : (CJ0.blockMatrix source 52 ((14 : ℤ)-26)).rank ≤ 130 :=
  Fast.cell (z := b52_14) (Fast.bands [(26,26,1),(27,27,2),(28,28,3),(29,29,4),(30,30,5),(31,31,6),(32,32,7),(33,33,8),(34,34,9),(35,35,10),(36,36,11),(37,37,12),(38,38,12),(39,39,12),(40,40,12),(41,42,11),(42,44,9),(43,46,7),(44,48,5),(45,50,3),(46,52,1)]) (by decide +kernel) (by decide +kernel)
private def b55_11 : CJ1.Block where
  bank := .rightLow
  cap := 123
  free := [(18,4),(20,3),(22,2),(24,1),(26,0)]
  vectors := [
    [[0,0,0,0x7f000000],[0,0,0,0x7efffffa,4],[0,0,0x7effffec,35,0x7efffffb],[0,0,0x7effffde,126,0x7effffbb,4],a "#####_abb`:2###S;bbZR4#######Cb",a "#####;bbb`F4###3GabZ2L$###RbbBb",a "]bbba^(###W%bb^2<%##CTabRb&####",a "####b0%###W3bb^*X&###1^bRBb####",a ".####/Ybb`6Q$##[0^bZbZ%###YbbBb",a "#####7abb`FW###;X]bZ2M*###)abBb",a "#####-(###/Gab^Z-(##3._bRb4####",a "##########?Nbb^J?&##3*cbRB/%###",[0,0,462,0x7efffa43,756,0x7effffde],[0,0,0,0x7efffe33,840,0x7effff44],[0,0,0,330,0x7efffec6,21],[0,0,0,0,0x7effff5c,70],[0,0,0,0,55,0x7efffffa],[0,0,0,0,0x7efffff6],u 4 0,z 4,z 4,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,0x7efffff9],[0,0,0,0x7effffc9,31],a "##########GXbb^*E####XbbRB",[0,0,0x7efffee9,980,0x7efffdf1,29],a "#####5Zbb`&Z$##K9^bZ2#%###`bbBb",a "#####U]bb`N*%##+.XbZ2%/##C'abBb",a ",bbbaDP###OW[b^*C4##33ZbRB;####",a "cbbbaL3###'E]b^:S>##3)AbRBU)###",a "3$###-cab`&3/##;CAbZ2O6##C]abBb",a "####bVWbb`&H(##+U?bZRNV##C7VbBb",a ".#####A###'WYb^*OD##S*JbRBS$###",a "#####7abb`*:ab^*N7##3+8bRBN0###",a "#####-(####a$##+^RbZ2C4##C:abBb",a "##########?Nbb^2Q_bZ2'4##COZbBb",[0,0,462,960,0x7efffa19,112],[0,0,0,0x7efffe33,0x7efffe99,308],[0,0,0,330,80,0x7effffe5],[0,0,0,0x7effff5c,0x7efffff9],[0,0,0,55,0],[0,0,0,0x7efffff6],u 3 0,z 3,z 3,z 2,z 2,z 1,z 1],
    [[0,0,0,0x7effffdd],[0,0,0,0x7effff05,135],a "##########W3bb^J7%##S3bbRB",a "##########7Tab^J:+###3ZbRb^####",a "#####M;bb`V*+##K2ObZb3+##CUbbBb",a "#####=Kbb`N1,##+'5bZ2UT###0[bBb",a "(_bbac'&##WQDb^*/+$#3P?bRbA$###",a "@bbbac)$##/2Lb^Z?T$#3XZ`RBQ=###",a "'(###]D^b`.)T##+*^`Z2*0$#CU^bBb",a "[bbbaF:bb`&88##;]Z`ZR8*&#C?2bBb",a "=$###CA$##GOAb^:S`$#3BEaRBG)###",a "####b<Vbb`JG^b^*0*$#S`G`RB0U###",a ".####SD###C>'##+..bZRD`##C)]bBb",a "#####7abb`b,ab^2)]bZ2WX##C@FbBb",[0,165,2268,1296,0x7effedf5,378],a "##########?Nbb^b6_bZBRabRB1*###",[0,0,462,1080,36,0x7effffad],[0,0,0x7efffe33,0x7efffe6c,0],[0,0,330,90,0],a "##########SXbb^*bbbZ2",[0,0,55,0],[0,0,0x7efffff6],u 2 0,z 2,z 2,z 1,z 1],
    [[0,0,0,0x7effff89],[0,0,0,0x7efffcb9,435],a "##########GE`b^*C*##CN`bRB",a "##########Gc^b^J'>##S@GbRBY%###",a "#####U_`b`&3=##KT$bZ2<<##C9bbBb",a "#####5Tab`.R@##+KR`Zb)<%#CBKbBb",a "cUbba$Y,##?@Da^*3@&##M8aRB;'###",a ",abba,B&##7Zca^*E;(#3QJcRb)2$##",a "#2###]MUb`F.5%#+3YcZ2[E&##PVbBb",a "7bbba&:ab`^B_##KRYcZR7%,#C;V`Bb",a "8)####5&##_FHa^*;E(#S<X^RBS5###",a "Zbbba>0bb`*VZb^ZJ]%#3V6cRB)0%##",a "G$###+Y$###G)##[&c`Z29J%#CIRbBb",a "####bbTbb`R@]b^2?cbZR9*%#C1VaBb",[11,1200,5670,960,0x7effd2e3,1008],a "#####7abb`Z_`b^RJ[bZBEbbRB&5###",[0,165,2520,1620,0,0x7effff2f],a "#####QXbb`Z_`b^J0bbZ2#####",[0,462,1200,45,0],a "#####ITbb`bFbb^*#####",[0,330,100,0],a "#####[]bb`Bbbb^*",[0,55,0],[0,0x7efffff6],u 1 0,z 1,z 1],
    [[0,0,0,0x7efffeb7],[0,0,0,0x7efff6fb,1155],a "##########_1cb^Za6##3bcbRB",a "##########/QWb^*/+$#C@[aRB1*###",a "#####):]b`N^($#;1A`ZbM#$#C:abBb",a "#####AJ_b`.`1$#[D,]ZB_()#C&(bBb",a "^>bba8_<##G:/_^Z;T+#3IX^RBX-###",a "Z]bbaD$,##?U0`^*3E0#C5)SRbC&&##",a ")G###I5Bb`.BK(#K8XSZBDP+#C^DbBb",a "?`bbaBJ_b`N*1%#KE/TZRU^8##=M]Bb",a "K7###_K(##'4U_^J.*0#3K#YRb*P###",a "-bbbaNR`b`2QWb^ZaB)#S<9SRB-2(##",a "R*###SC'##+T)##K19^ZR#')#C8<bBb",a "Ybbba.%bb`2QWb^BB^bZRTL'#C,2`Bb",[110,4620,9240,330,0x7eff9cbf,2310],a "####bHSbb`b1cb^RaYbZ2#####PJ###",[11,1320,6930,1320,0,0x7efffe33],a "-bbbaZZab`:B^b^JNbbZ2#####",[165,2772,1980,0,0],a "Z]bbaZZab`.Dbb^*#####",[462,1320,55,0],a "V[bbaHSbb`&#####",[330,110,0],a "?`bbaPbbb`&",[55,0],a "Ybbba$",u 0 0]]
theorem rank_55_11 : (CJ0.blockMatrix source 55 ((11 : ℤ)-26)).rank ≤ 123 :=
  Fast.cell (z := b55_11) (Fast.bands [(0,34,22),(1,35,20),(2,36,18),(3,37,16),(4,38,14),(5,39,12),(6,40,10),(7,41,8),(8,42,6),(9,43,4),(10,44,2)]) (by decide +kernel) (by decide +kernel)
private def b57_11 : CJ1.Block where
  bank := .leftLow
  cap := 109
  free := [(9,1)]
  vectors := [
    [a "J<I$,Z/V?O3K<IHcO0VO/)^<19LJ5&6%S^=<MU.@.RV>5H2$K5*L+#8=,YFC#,$FF;F&9-VC4T<<aC3[.F')BE@&3#G7N?GFHD.S8I^&",a "J<I$,N<I<;%X/VS_%W/.6#6#[2L$5VUTO:WU+<?WH@$FL<7aDb6#/_8UKANW^Y(/]CW^`8TXDXPY1PH?A`,^HH52=W;R/",a "J<I$,@I<9)+K<)GWU##^,>4#U^VA4R].RW8_W]U+N^.`:bOIJ20)bOY*?D4*/a'LN+ZXNaB(]@SY&cL^SX*",a "J<I$,4V/6UL$#CbCR##_*_2#]N^a3^E8T5BX.;0-#G>E&bORE+*_BJHcFD%_;Y$GV9-UF:US$",a "J<I$,(##3AJ$##b<O##a6F1#a&XD3b=NPTCbY_L+bcD1U#cN(G(=+?@A24-$?:",a "J<I$,Z/V//`J<IER?0VS7MV</=D]?)IM[Z6UH.]C;Y-=S.794&Q$",a "J<I$,N<I,[MW/6U<VV//D&/#WZ=E?aXXVa9)]F_U.%",a "J<I$,@I<)ISJ<)I[F###S^-#W:F/?9)",a "J<I$,4V/&59$##a>D##_*",[0x49066667,1]]]
theorem rank_57_11 : (CJ0.blockMatrix source 57 ((11 : ℤ)-26)).rank ≤ 109 :=
  Fast.cell (z := b57_11) (Fast.bands [(31,31,1),(32,32,2),(33,33,3),(34,34,4),(35,35,5),(36,36,6),(37,37,7),(38,38,8),(39,39,9),(40,40,10),(41,41,11),(42,42,12),(43,44,11),(44,46,10),(45,48,9),(46,50,8),(47,52,6),(48,54,4),(49,56,2)]) (by decide +kernel) (by decide +kernel)
private def b61_8 : CJ1.Block where
  bank := .leftLow
  cap := 97
  free := [(8,1),(8,2),(9,0)]
  vectors := [
    [a "2,%C/7S+J]<ANb-Z;W8T2PU7EK[VK/;(]/0]T_H/bL);6A?+%L=`9&?;%G_*S]$F6YMTPC6U)(:+,R>-_[;ccQTI?*>QDZO^`K#",a "3S3MD:/?4`[=8FN+-7CX-TF*'INHaR,L-c]&>`:%aGZa%BW);YA4;1J0PNND5KY;X$16bOX)(_9Z)a:HUY^CG$<-",a "3:BWZ;/X5JA]@R[2/`Q2a&c$]8G0R_$@:>07J7'^T)Q)=Z2<`]DO;LZ[.1c0CKbU*V#;&[4Q@=6<N$",a "3aPa0;S6N]a3WA'HU`5;T[]S>HaY:DY)6:A]:DDMS1H_cMF,(9?`%VVa:E.T'%HARVS#",a "4H_+F:[Z=ZDU*O33T395#L4E%;6%EDB[=DG@S(1^I5B]'.Y]?;U<J_#+4",a "4/.6c7GDD>6V*5B$?@^6OD9Y879'QGH=#E)8P%#TI7,^>N$",a "4V<@23W3bK2JF.]#IZ`(?8G5[0US4)8aNH'&$",a "5=KJG.K(WBAE-6FQEB4'.2#@/3",[0x3ac77052,1,0],z 1],
    [a "?NK69cD;9AZ_42QHA[FF-)-:N^R$FC`]7M#3/#7C+Lb`3%UK3K<TZ#%c'(-Q]AH+IcIb0H?=38aPK#$cE8$0=5Ma,BDW45XbJX#",a "5V<PQ>.8/>QcFN[>C]M_F+_(3bUG(3CaG:/(6RC$*$9S?`&#LFb-[X5][I(2@`I_5(=WK]bM(5S:FYQ7Q)7S8577",a "*^-*+I80>WBDLRc.PSWRP5R1T.<[T^<AL;GGZMD6A8;_1(QE-+09/V8#KND&V*DV9['3DU-T6GW<''",a "`%_CC=#$&O.5S3=EX*QSaU'R8-L9GU@VD6-.FMH&GP7M:,NL@^c)U]O@*WKPNZC9:,'$",a "V-P][Y.S&%]L('bFR+.94&#.[1cG])-^C,a'.=J+=`1N6@/B2?IO`[)W+",a "L5A74`Z=@WU)Za3H9;*5&@C]9Y+3XZ-5TM5DZ*2?TYVZX1%",a "B=2QLN'$3(Y)5Y[MMZH<).^9WHXTI/WDS6b6$",a "7E#+&%UE>U2+GB>,T&T/Sa5%X7",[0x1b871a8a,0,1],z 1],
    [a "`R2RFPC=2E]1W9YLK[J7G-DM03Q_,6cM>,:W5)_M^>Uc4Rb4)$<$AA)?OIC2J%VNYBPWK9KFMJ(,<YE.(%ba7';<+%71W@ZP3$$",a ";%*X#H1HRD$EKW&,Ob@..D[261B*&6TJ0cS+GYcW*b#?QM&`=BS6D@6K1V&3BZN+:c:#7'`_AY<b(2F88VCP[H91",a "V7a]@SU5[O54P&LLJKYcG'Z&^AGX4O5bMAc=.>=N_:4$.B9]S@V]Mb].]S=^]5%.AWNQ-Kc]?UOS;*",a "2JX#]20FL(Uc<-bG/51LKPJRK/6;[L=HANK=03I`*66,_^)R0DF&7,G2*07`cN]<=9F$",a "McO):$A9&MJ[(2F7aT(;bP$$QO+.%5Gab/b#)6FPML,LS0(a@?</F#1R9",a "(/G/W'HO(?ZM+;QL57%U&TRbD7JW*%b?_;0JV44?U8=LAN)",a "CA>54=EHS>PPcNX05?PRDb9E+P%30cS5KTJ5#",a "_S5;P(9$'J0AS3==Z&Xa9O=3CA",[0x4a78a0d7,0,0],u 0 0]]
theorem rank_61_8 : (CJ0.blockMatrix source 61 ((8 : ℤ)-26)).rank ≤ 97 :=
  Fast.cell (z := b61_8) (Fast.bands [(35,35,1),(36,36,2),(37,37,3),(38,38,4),(39,39,5),(40,40,6),(41,41,7),(42,42,8),(43,43,9),(44,45,9),(45,47,9),(46,49,9),(47,51,8),(48,53,7),(49,55,6),(50,57,5),(51,59,3),(52,61,1)]) (by decide +kernel) (by decide +kernel)
end R6970Scalar84Rank
end Pack_R6970Scalar84RankCells3

end ZMerged_Bundle6970_a1fecc36884a8483

section ZMerged_R6970Scalar84Rank
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace R6970Scalar84Rank
open CJ0 (Surplus RankCertificate)
open CJ1 (total total_eq_sum)
open Finset
open scoped BigOperators

theorem surplus : Surplus 179730 source 253996 := by
  obtain ⟨hT, hQ, hV⟩ := moments
  unfold Surplus
  rw [hT, hQ, hV]
  exact (by decide : 262144*253996+131071*667280 < 62*179730*13824+228784)

private def allowance : ℕ → ℕ → ℕ
  | 14, 49 => 113
  | 15, 47 => 125
  | 15, 48 => 123
  | 16, 46 => 135
  | 16, 47 => 132
  | 17, 45 => 144
  | 17, 46 => 140
  | 18, 44 => 152
  | 18, 45 => 147
  | 19, 43 => 159
  | 19, 44 => 153
  | 20, 42 => 165
  | 20, 43 => 158
  | 21, 41 => 170
  | 21, 42 => 162
  | 22, 40 => 174
  | 22, 41 => 165
  | 23, 39 => 177
  | 23, 40 => 167
  | 24, 38 => 179
  | 24, 39 => 168
  | 25, 37 => 180
  | 25, 38 => 168
  | 26, 36 => 180
  | 26, 37 => 168
  | 27, 35 => 180
  | 27, 36 => 168
  | 28, 34 => 180
  | 28, 35 => 168
  | 29, 33 => 180
  | 29, 34 => 168
  | 30, 32 => 180
  | 30, 33 => 168
  | 31, 31 => 180
  | 31, 32 => 168
  | 32, 30 => 180
  | 32, 31 => 168
  | 33, 29 => 180
  | 33, 30 => 168
  | 34, 28 => 180
  | 34, 29 => 168
  | 35, 27 => 180
  | 35, 28 => 168
  | 36, 26 => 180
  | 36, 27 => 168
  | 37, 25 => 180
  | 37, 26 => 168
  | 38, 24 => 180
  | 38, 25 => 168
  | 39, 23 => 180
  | 39, 24 => 168
  | 40, 22 => 180
  | 40, 23 => 168
  | 41, 21 => 180
  | 41, 22 => 168
  | 42, 20 => 174
  | 42, 21 => 168
  | 43, 19 => 171
  | 43, 20 => 168
  | 44, 18 => 168
  | 44, 19 => 168
  | 45, 17 => 164
  | 45, 18 => 168
  | 46, 16 => 160
  | 46, 17 => 159
  | 46, 18 => 154
  | 47, 16 => 156
  | 47, 17 => 152
  | 48, 15 => 152
  | 48, 16 => 150
  | 49, 14 => 148
  | 49, 15 => 147
  | 49, 16 => 142
  | 50, 14 => 144
  | 50, 15 => 140
  | 51, 13 => 140
  | 51, 14 => 138
  | 52, 13 => 135
  | 52, 14 => 130
  | 53, 12 => 132
  | 53, 13 => 128
  | 54, 12 => 126
  | 55, 11 => 123
  | 55, 12 => 119
  | 56, 11 => 117
  | 57, 10 => 115
  | 57, 11 => 109
  | 58, 10 => 108
  | 59, 9 => 106
  | 60, 9 => 99
  | 61, 8 => 97
  | 63, 7 => 88
  | 64, 7 => 80
  | 65, 6 => 77
  | 66, 6 => 70
  | 67, 5 => 66
  | 67, 6 => 63
  | 68, 5 => 60
  | 69, 4 => 55
  | 69, 5 => 54
  | 70, 4 => 50
  | 70, 5 => 48
  | 71, 3 => 44
  | 71, 4 => 45
  | 72, 3 => 40
  | 72, 4 => 40
  | 73, 2 => 33
  | 73, 3 => 36
  | 73, 4 => 35
  | 74, 2 => 30
  | 74, 3 => 32
  | 75, 1 => 22
  | 75, 2 => 27
  | 75, 3 => 28
  | 76, 1 => 20
  | 76, 2 => 24
  | 76, 3 => 24
  | 77, 0 => 11
  | 77, 1 => 18
  | 77, 2 => 21
  | 78, 0 => 10
  | 78, 1 => 16
  | 78, 2 => 18
  | 79, 0 => 9
  | 79, 1 => 14
  | 79, 2 => 15
  | 80, 0 => 8
  | 80, 1 => 12
  | 81, 0 => 7
  | 81, 1 => 10
  | 82, 0 => 6
  | 82, 1 => 8
  | 83, 0 => 5
  | 84, 0 => 4
  | q, u => nominal q u

private theorem bound (q u : ℕ) : (CJ0.blockMatrix source q ((u : ℤ)-26)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 14 49 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 15 47 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 15 48 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 16 46 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 16 47 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 17 45 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 17 46 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 18 44 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 18 45 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 19 43 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 19 44 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 20 42 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 20 43 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 21 41 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 21 42 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 22 40 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 22 41 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 23 39 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 23 40 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 24 38 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 24 39 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 25 37 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 25 38 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 26 36 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 26 37 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 27 35 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 27 36 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 28 34 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 28 35 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 29 33 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 29 34 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 30 32 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 30 33 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 31 31 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 31 32 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 32 30 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 32 31 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 33 29 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 33 30 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 34 28 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 34 29 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 35 27 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 35 28 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 36 26 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 36 27 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 37 25 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 37 26 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 38 24 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 38 25 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 39 23 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 39 24 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 40 22 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 40 23 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 41 21 (by decide)).trans (by decide +kernel)
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 41 22 (by decide)).trans (by decide +kernel)
  · exact rank_42_20
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 42 21 (by decide)).trans (by decide +kernel)
  · exact rank_43_19
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 43 20 (by decide)).trans (by decide +kernel)
  · exact rank_44_18
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 44 19 (by decide)).trans (by decide +kernel)
  · exact rank_45_17
  · exact (Beyond70Slice.block_rank_le_slices_nat source native_shape 45 18 (by decide)).trans (by decide +kernel)
  · exact rank_46_16
  · exact rank_46_17
  · exact rank_46_18
  · exact rank_47_16
  · exact rank_47_17
  · exact rank_48_15
  · exact rank_48_16
  · exact rank_49_14
  · exact rank_49_15
  · exact rank_49_16
  · exact rank_50_14
  · exact rank_50_15
  · exact rank_51_13
  · exact rank_51_14
  · exact rank_52_13
  · exact rank_52_14
  · exact rank_53_12
  · exact rank_53_13
  · exact rank_54_12
  · exact rank_55_11
  · exact rank_55_12
  · exact rank_56_11
  · exact rank_57_10
  · exact rank_57_11
  · exact rank_58_10
  · exact rank_59_9
  · exact rank_60_9
  · exact rank_61_8
  · exact (block_rank_le 63 7).trans ((rank_le_cut 63 7 2).trans (by decide +kernel))
  · exact (block_rank_le 64 7).trans ((rank_le_cut 64 7 1).trans (by decide +kernel))
  · exact (block_rank_le 65 6).trans ((rank_le_cut 65 6 3).trans (by decide +kernel))
  · exact (block_rank_le 66 6).trans ((rank_le_cut 66 6 2).trans (by decide +kernel))
  · exact (block_rank_le 67 5).trans ((rank_le_cut 67 5 4).trans (by decide +kernel))
  · exact (block_rank_le 67 6).trans ((rank_le_cut 67 6 1).trans (by decide +kernel))
  · exact (block_rank_le 68 5).trans ((rank_le_cut 68 5 3).trans (by decide +kernel))
  · exact (block_rank_le 69 4).trans ((rank_le_cut 69 4 5).trans (by decide +kernel))
  · exact (block_rank_le 69 5).trans ((rank_le_cut 69 5 2).trans (by decide +kernel))
  · exact (block_rank_le 70 4).trans ((rank_le_cut 70 4 4).trans (by decide +kernel))
  · exact (block_rank_le 70 5).trans ((rank_le_cut 70 5 1).trans (by decide +kernel))
  · exact (block_rank_le 71 3).trans ((rank_le_cut 71 3 6).trans (by decide +kernel))
  · exact (block_rank_le 71 4).trans ((rank_le_cut 71 4 3).trans (by decide +kernel))
  · exact (block_rank_le 72 3).trans ((rank_le_cut 72 3 5).trans (by decide +kernel))
  · exact (block_rank_le 72 4).trans ((rank_le_cut 72 4 2).trans (by decide +kernel))
  · exact (block_rank_le 73 2).trans ((rank_le_cut 73 2 7).trans (by decide +kernel))
  · exact (block_rank_le 73 3).trans ((rank_le_cut 73 3 4).trans (by decide +kernel))
  · exact (block_rank_le 73 4).trans ((rank_le_cut 73 4 1).trans (by decide +kernel))
  · exact (block_rank_le 74 2).trans ((rank_le_cut 74 2 6).trans (by decide +kernel))
  · exact (block_rank_le 74 3).trans ((rank_le_cut 74 3 3).trans (by decide +kernel))
  · exact (block_rank_le 75 1).trans ((rank_le_cut 75 1 8).trans (by decide +kernel))
  · exact (block_rank_le 75 2).trans ((rank_le_cut 75 2 5).trans (by decide +kernel))
  · exact (block_rank_le 75 3).trans ((rank_le_cut 75 3 2).trans (by decide +kernel))
  · exact (block_rank_le 76 1).trans ((rank_le_cut 76 1 7).trans (by decide +kernel))
  · exact (block_rank_le 76 2).trans ((rank_le_cut 76 2 4).trans (by decide +kernel))
  · exact (block_rank_le 76 3).trans ((rank_le_cut 76 3 1).trans (by decide +kernel))
  · exact (block_rank_le 77 0).trans ((rank_le_cut 77 0 9).trans (by decide +kernel))
  · exact (block_rank_le 77 1).trans ((rank_le_cut 77 1 6).trans (by decide +kernel))
  · exact (block_rank_le 77 2).trans ((rank_le_cut 77 2 3).trans (by decide +kernel))
  · exact (block_rank_le 78 0).trans ((rank_le_cut 78 0 8).trans (by decide +kernel))
  · exact (block_rank_le 78 1).trans ((rank_le_cut 78 1 5).trans (by decide +kernel))
  · exact (block_rank_le 78 2).trans ((rank_le_cut 78 2 2).trans (by decide +kernel))
  · exact (block_rank_le 79 0).trans ((rank_le_cut 79 0 7).trans (by decide +kernel))
  · exact (block_rank_le 79 1).trans ((rank_le_cut 79 1 4).trans (by decide +kernel))
  · exact (block_rank_le 79 2).trans ((rank_le_cut 79 2 1).trans (by decide +kernel))
  · exact (block_rank_le 80 0).trans ((rank_le_cut 80 0 6).trans (by decide +kernel))
  · exact (block_rank_le 80 1).trans ((rank_le_cut 80 1 3).trans (by decide +kernel))
  · exact (block_rank_le 81 0).trans ((rank_le_cut 81 0 5).trans (by decide +kernel))
  · exact (block_rank_le 81 1).trans ((rank_le_cut 81 1 2).trans (by decide +kernel))
  · exact (block_rank_le 82 0).trans ((rank_le_cut 82 0 4).trans (by decide +kernel))
  · exact (block_rank_le 82 1).trans ((rank_le_cut 82 1 1).trans (by decide +kernel))
  · exact (block_rank_le 83 0).trans ((rank_le_cut 83 0 3).trans (by decide +kernel))
  · exact (block_rank_le 84 0).trans ((rank_le_cut 84 0 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans (rank_le_nominal _ _)

private def grade (q : ℕ) := total (allowance q) (88-q)
private def gradeTable : Fin 85 → ℕ := ![62, 183, 360, 590, 870, 1197, 1568, 1980, 2430, 2915, 3432, 3978, 4500, 4998, 5472, 5922, 6302, 6615, 6864, 7052, 7182, 7257, 7280, 7254, 7182, 7067, 6912, 6720, 6528, 6336, 6144, 5952, 5760, 5568, 5376, 5184, 4992, 4801, 4611, 4423, 4237, 4054, 3868, 3689, 3514, 3343, 3166, 3001, 2839, 2680, 2527, 2378, 2233, 2092, 1958, 1825, 1700, 1577, 1461, 1348, 1241, 1137, 1040, 946, 857, 772, 693, 617, 548, 481, 421, 364, 313, 265, 223, 184, 150, 120, 94, 72, 54, 39, 27, 18, 11]
private theorem grade_0 : grade 0 = 62 := by decide +kernel
private theorem grade_1 : grade 1 = 183 := by decide +kernel
private theorem grade_2 : grade 2 = 360 := by decide +kernel
private theorem grade_3 : grade 3 = 590 := by decide +kernel
private theorem grade_4 : grade 4 = 870 := by decide +kernel
private theorem grade_5 : grade 5 = 1197 := by decide +kernel
private theorem grade_6 : grade 6 = 1568 := by decide +kernel
private theorem grade_7 : grade 7 = 1980 := by decide +kernel
private theorem grade_8 : grade 8 = 2430 := by decide +kernel
private theorem grade_9 : grade 9 = 2915 := by decide +kernel
private theorem grade_10 : grade 10 = 3432 := by decide +kernel
private theorem grade_11 : grade 11 = 3978 := by decide +kernel
private theorem grade_12 : grade 12 = 4500 := by decide +kernel
private theorem grade_13 : grade 13 = 4998 := by decide +kernel
private theorem grade_14 : grade 14 = 5472 := by decide +kernel
private theorem grade_15 : grade 15 = 5922 := by decide +kernel
private theorem grade_16 : grade 16 = 6302 := by decide +kernel
private theorem grade_17 : grade 17 = 6615 := by decide +kernel
private theorem grade_18 : grade 18 = 6864 := by decide +kernel
private theorem grade_19 : grade 19 = 7052 := by decide +kernel
private theorem grade_20 : grade 20 = 7182 := by decide +kernel
private theorem grade_21 : grade 21 = 7257 := by decide +kernel
private theorem grade_22 : grade 22 = 7280 := by decide +kernel
private theorem grade_23 : grade 23 = 7254 := by decide +kernel
private theorem grade_24 : grade 24 = 7182 := by decide +kernel
private theorem grade_25 : grade 25 = 7067 := by decide +kernel
private theorem grade_26 : grade 26 = 6912 := by decide +kernel
private theorem grade_27 : grade 27 = 6720 := by decide +kernel
private theorem grade_28 : grade 28 = 6528 := by decide +kernel
private theorem grade_29 : grade 29 = 6336 := by decide +kernel
private theorem grade_30 : grade 30 = 6144 := by decide +kernel
private theorem grade_31 : grade 31 = 5952 := by decide +kernel
private theorem grade_32 : grade 32 = 5760 := by decide +kernel
private theorem grade_33 : grade 33 = 5568 := by decide +kernel
private theorem grade_34 : grade 34 = 5376 := by decide +kernel
private theorem grade_35 : grade 35 = 5184 := by decide +kernel
private theorem grade_36 : grade 36 = 4992 := by decide +kernel
private theorem grade_37 : grade 37 = 4801 := by decide +kernel
private theorem grade_38 : grade 38 = 4611 := by decide +kernel
private theorem grade_39 : grade 39 = 4423 := by decide +kernel
private theorem grade_40 : grade 40 = 4237 := by decide +kernel
private theorem grade_41 : grade 41 = 4054 := by decide +kernel
private theorem grade_42 : grade 42 = 3868 := by decide +kernel
private theorem grade_43 : grade 43 = 3689 := by decide +kernel
private theorem grade_44 : grade 44 = 3514 := by decide +kernel
private theorem grade_45 : grade 45 = 3343 := by decide +kernel
private theorem grade_46 : grade 46 = 3166 := by decide +kernel
private theorem grade_47 : grade 47 = 3001 := by decide +kernel
private theorem grade_48 : grade 48 = 2839 := by decide +kernel
private theorem grade_49 : grade 49 = 2680 := by decide +kernel
private theorem grade_50 : grade 50 = 2527 := by decide +kernel
private theorem grade_51 : grade 51 = 2378 := by decide +kernel
private theorem grade_52 : grade 52 = 2233 := by decide +kernel
private theorem grade_53 : grade 53 = 2092 := by decide +kernel
private theorem grade_54 : grade 54 = 1958 := by decide +kernel
private theorem grade_55 : grade 55 = 1825 := by decide +kernel
private theorem grade_56 : grade 56 = 1700 := by decide +kernel
private theorem grade_57 : grade 57 = 1577 := by decide +kernel
private theorem grade_58 : grade 58 = 1461 := by decide +kernel
private theorem grade_59 : grade 59 = 1348 := by decide +kernel
private theorem grade_60 : grade 60 = 1241 := by decide +kernel
private theorem grade_61 : grade 61 = 1137 := by decide +kernel
private theorem grade_62 : grade 62 = 1040 := by decide +kernel
private theorem grade_63 : grade 63 = 946 := by decide +kernel
private theorem grade_64 : grade 64 = 857 := by decide +kernel
private theorem grade_65 : grade 65 = 772 := by decide +kernel
private theorem grade_66 : grade 66 = 693 := by decide +kernel
private theorem grade_67 : grade 67 = 617 := by decide +kernel
private theorem grade_68 : grade 68 = 548 := by decide +kernel
private theorem grade_69 : grade 69 = 481 := by decide +kernel
private theorem grade_70 : grade 70 = 421 := by decide +kernel
private theorem grade_71 : grade 71 = 364 := by decide +kernel
private theorem grade_72 : grade 72 = 313 := by decide +kernel
private theorem grade_73 : grade 73 = 265 := by decide +kernel
private theorem grade_74 : grade 74 = 223 := by decide +kernel
private theorem grade_75 : grade 75 = 184 := by decide +kernel
private theorem grade_76 : grade 76 = 150 := by decide +kernel
private theorem grade_77 : grade 77 = 120 := by decide +kernel
private theorem grade_78 : grade 78 = 94 := by decide +kernel
private theorem grade_79 : grade 79 = 72 := by decide +kernel
private theorem grade_80 : grade 80 = 54 := by decide +kernel
private theorem grade_81 : grade 81 = 39 := by decide +kernel
private theorem grade_82 : grade 82 = 27 := by decide +kernel
private theorem grade_83 : grade 83 = 18 := by decide +kernel
private theorem grade_84 : grade 84 = 11 := by decide +kernel
private theorem grade_table (q : Fin 85) : grade q.val = gradeTable q := by
  fin_cases q
  · exact grade_0
  · exact grade_1
  · exact grade_2
  · exact grade_3
  · exact grade_4
  · exact grade_5
  · exact grade_6
  · exact grade_7
  · exact grade_8
  · exact grade_9
  · exact grade_10
  · exact grade_11
  · exact grade_12
  · exact grade_13
  · exact grade_14
  · exact grade_15
  · exact grade_16
  · exact grade_17
  · exact grade_18
  · exact grade_19
  · exact grade_20
  · exact grade_21
  · exact grade_22
  · exact grade_23
  · exact grade_24
  · exact grade_25
  · exact grade_26
  · exact grade_27
  · exact grade_28
  · exact grade_29
  · exact grade_30
  · exact grade_31
  · exact grade_32
  · exact grade_33
  · exact grade_34
  · exact grade_35
  · exact grade_36
  · exact grade_37
  · exact grade_38
  · exact grade_39
  · exact grade_40
  · exact grade_41
  · exact grade_42
  · exact grade_43
  · exact grade_44
  · exact grade_45
  · exact grade_46
  · exact grade_47
  · exact grade_48
  · exact grade_49
  · exact grade_50
  · exact grade_51
  · exact grade_52
  · exact grade_53
  · exact grade_54
  · exact grade_55
  · exact grade_56
  · exact grade_57
  · exact grade_58
  · exact grade_59
  · exact grade_60
  · exact grade_61
  · exact grade_62
  · exact grade_63
  · exact grade_64
  · exact grade_65
  · exact grade_66
  · exact grade_67
  · exact grade_68
  · exact grade_69
  · exact grade_70
  · exact grade_71
  · exact grade_72
  · exact grade_73
  · exact grade_74
  · exact grade_75
  · exact grade_76
  · exact grade_77
  · exact grade_78
  · exact grade_79
  · exact grade_80
  · exact grade_81
  · exact grade_82
  · exact grade_83
  · exact grade_84

theorem prefix_bound : CJ0.prefixRank source 85 ≤ 253996 := by
  change (∑ q ∈ range 85, ∑ u ∈ range (88-q),
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 85, ∑ u ∈ range (88-q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 85, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 85, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 253996 := by decide +kernel

theorem certificate : RankCertificate 179730 source 253996 := by
  refine Or.inr ⟨85, le_rfl, ?_, prefix_bound⟩
  intro x hx hq
  have hb : x.q ≤ 84 := (native_shape.support x hx).1
  omega

#print axioms prefix_bound
end R6970Scalar84Rank

end ZMerged_R6970Scalar84Rank

section ZMerged_Z6970RankThreeBank
-- merged module FrontBranch3
section Merged_FrontBranch3
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_3At6970
noncomputable section
open P1 Polynomial
def leftCoeff {u T R D} (B : RankThree u T R D) (l : Fin 2) : (Polynomial K) :=
  B.a * (B.β l).map twist
abbrev Plane := K1_10.Plane
abbrev Adjugate := K1_10.Adjugate
inductive Bank where
  | st
  | ts
def Bank.first : Bank → ℕ
  | .st => 19
  | .ts => 18
def Bank.second : Bank → ℕ
  | .st => 18
  | .ts => 19
structure ScalarSource (bank : Bank) where
  poly : MvPolynomial (Fin 2) K1_10.SeedPoly
  nonzero : poly ≠ 0
  y_degree : poly.degreeOf 1 ≤ 5
  s_degree : ∀ e ∈ poly.support, (poly.coeff e).degreeOf 0 ≤ bank.first + 5
  t_degree : ∀ e ∈ poly.support, (poly.coeff e).degreeOf 1 ≤ bank.second
  total : ∀ e ∈ poly.support, e 1 + (poly.coeff e).totalDegree ≤ 42
def ScalarSource.atLabel {bank} (A : ScalarSource bank) (γ : K) : MvPolynomial (Fin 2) K :=
  A.poly.map (MvPolynomial.eval ![γ, γ ^ p])
def ScalarSource.atDecoder {bank} (A : ScalarSource bank) (γ : K) (P : (Polynomial K)) : (Polynomial K) :=
  MvPolynomial.aeval ![Polynomial.X, P] (A.atLabel γ)
abbrev cutDegree : ℕ := (2 * (k - 1) - 1) * (42 - 1) + 1
def incidenceRatio : ℚ :=
  (((blockLength - (k - 1)) * cutDegree : ℕ) : ℚ) / ((agreement - (k - 1) : ℕ) : ℚ)
def Bank.graphFee (bank : Bank) : ℕ := bank.first + 5 + p * bank.second
end
end P1_3At6970
end
section
namespace P1_3At6970
noncomputable section
open P1
open scoped BigOperators
open P0_6 (sum_rows ceil_sq_div_eq)
theorem jet_quotient (bank : Bank) :
    K1_10.jetDim 4 bank.first bank.second -
      K1_10.jetDim 3 (bank.first - 1) (bank.second - 1) = 3785 := by
  cases bank <;> decide +kernel
end
end P1_3At6970
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace P1_3_1At6970
noncomputable section
open MvPolynomial K1_11
open K1_10_1 (Contacts relationBounds)
open P0_6_1 (exists_kernel_outside)
abbrev Multipliers (F : Type*) [Field F] (bank : P1_3At6970.Bank) :=
  JetSpace F 2 (bank.first - 1) (bank.second - 1)
variable {F : Type*} [Field F] {N : ℕ} {L : MvPolynomial (Fin 5) F}
variable (bank : P1_3At6970.Bank) (C : Contacts N L) {h : ℕ}
    (hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j)
private theorem first_sub_add (b : P1_3At6970.Bank) : b.first - 1 + 1 = b.first := by cases b <;> rfl
private theorem second_sub_add (b : P1_3At6970.Bank) : b.second - 1 + 1 = b.second := by cases b <;> rfl
def localMultiply (i : Fin N) : Multipliers F bank →ₗ[F] JetSpace F 3 bank.first bank.second where
  toFun Q := ⟨weightedTruncation contactWeight 4 (C.shifted i L * Q.val), by
    simpa only [first_sub_add, second_sub_add] using
      truncated_mul_mem_jet 2 (bank.first - 1) (bank.second - 1) 1 1 (C.shifted i L)
        ((contactShift_parameter_weights _ _ _ _ _ L).1.trans (le_of_eq (hdeg 2)))
        ((contactShift_parameter_weights _ _ _ _ _ L).2.trans (le_of_eq (hdeg 3))) Q⟩
  map_add' Q R := by apply Subtype.ext; simp [mul_add]
  map_smul' a Q := by apply Subtype.ext; simp
abbrev LocalSpace (i : Fin N) :=
  (JetSpace F 3 bank.first bank.second) ⧸ LinearMap.range (localMultiply bank C hdeg i)
theorem local_finrank (i : Fin N) :
    Module.finrank F (LocalSpace bank C hdeg i) =
      J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1) := by
  have hinj : Function.Injective (localMultiply bank C hdeg i) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Q hQ
    by_contra hn
    have hprod : weightedTruncation contactWeight 4 (C.shifted i L * Q.val) = 0 :=
      congrArg (fun x : JetSpace F 3 bank.first bank.second => x.val) hQ
    have horder := C.order_one i
    change (contactLift contactWeight (C.shifted i L)).natTrailingDegree = 1 at horder
    have hL : C.shifted i L ≠ 0 := by
      intro hz
      simp [hz] at horder
    exact contact_product_not_high_order contactWeight 4 (C.shifted i L) Q.val
      horder hL (fun hz => hn (Subtype.ext hz)) (jetSpace_support_bound _ _ _ Q)
      ((weightedTruncation_eq_zero_iff _ _ _).mp hprod)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (localMultiply bank C hdeg i))
  rw [LinearMap.finrank_range_of_inj hinj, jetSpace_finrank, jetSpace_finrank] at hq
  change Module.finrank F (LocalSpace bank C hdeg i) + J 3 (bank.first - 1) (bank.second - 1) =
    J 4 bank.first bank.second at hq
  omega
end
end P1_3_1At6970
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace P1_3_1At6970
noncomputable section
open MvPolynomial
open K1_11 (scalarWeightY scalarWeightYS scalarWeightT scalarWeightTotal scalarImages)
open K1_10_1 (groupSeeds)
open P1 (K p)
open P1_3At6970 (Bank ScalarSource)
open K1_10_1 (grouped_coeff joinExponents joinExponents_apply group_eval)
def toScalarSource {bank : Bank} (Q : MvPolynomial (Fin 4) K) (hn : Q ≠ 0)
    (hy : Q.weightedTotalDegree scalarWeightY ≤ 5)
    (hs : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5)
    (ht : Q.weightedTotalDegree scalarWeightT ≤ bank.second)
    (htot : Q.weightedTotalDegree scalarWeightTotal ≤ 42) : ScalarSource bank := by
  have bounds (e f : Fin 2 →₀ ℕ) (hf : f ∈ ((groupSeeds Q).coeff e).support) :
      e 1 ≤ 5 ∧ f 0 ≤ bank.first + 5 ∧ f 1 ≤ bank.second ∧ e 1 + (f 0 + f 1) ≤ 42 := by
    have he : joinExponents e f ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff, ← grouped_coeff]
      exact MvPolynomial.mem_support_iff.mp hf
    have ⟨h0, h1, h2, h3⟩ := joinExponents_apply e f
    have hy' := (le_weightedTotalDegree scalarWeightY he).trans hy
    have hs' := (le_weightedTotalDegree scalarWeightYS he).trans hs
    have ht' := (le_weightedTotalDegree scalarWeightT he).trans ht
    have htot' := (le_weightedTotalDegree scalarWeightTotal he).trans htot
    simp [scalarWeightY, scalarWeightYS, scalarWeightT, scalarWeightTotal,
      Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_succ,
      h0, h1, h2, h3, smul_eq_mul] at hy' hs' ht' htot'
    omega
  refine ⟨groupSeeds Q, (map_ne_zero_iff (groupSeeds (F := K)).toRingHom
    (groupSeeds (F := K)).injective).mpr hn, ?_, ?_, ?_, ?_⟩
  · rw [degreeOf_eq_sup]
    apply Finset.sup_le
    intro e he
    obtain ⟨f, hf⟩ := support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    exact (bounds e f hf).1
  · intro e _
    rw [degreeOf_eq_sup]
    exact Finset.sup_le (fun f hf => (bounds e f hf).2.1)
  · intro e _
    rw [degreeOf_eq_sup]
    exact Finset.sup_le (fun f hf => (bounds e f hf).2.2.1)
  · intro e he
    have hcoeff := MvPolynomial.mem_support_iff.mp he
    obtain ⟨f, hf⟩ := support_nonempty.mpr hcoeff
    have he' := (bounds e f hf).2.2.2
    have hb : ((groupSeeds Q).coeff e).totalDegree ≤ 42 - e 1 := by
      apply Finset.sup_le
      intro g hg
      have hh := (bounds e g hg).2.2.2
      simp [Finsupp.sum_fintype, Fin.sum_univ_succ]
      omega
    omega
theorem toScalarSource_atDecoder {bank : Bank} (Q : MvPolynomial (Fin 4) K) (hn)
    (hy : Q.weightedTotalDegree scalarWeightY ≤ 5)
    (hs : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5)
    (ht) (htot) (γ : K) (P : Polynomial K) :
    (toScalarSource Q hn hy hs ht htot).atDecoder γ P =
      aeval (scalarImages P γ (γ ^ p)) Q := group_eval Q P γ (γ ^ p)
end
end P1_3_1At6970
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_3_2At6970
noncomputable section
open P1 MvPolynomial
open P1_3At6970 (cutDegree)
open K1_10_2 (Row toGeneric)
open K1_10_2_2 (dx dy flow numerator)
open scoped Polynomial
open K1_10_2_2 (dx_degree dy_degree)
open K1_10_2_2 (clearPower separant taylorNumerator received nodeCut toGeneric_degree order_le_clearPower received_degree)
private theorem separant_degree {g : Row} (h : g.totalDegree ≤ 42) : (dy g).totalDegree ≤ 41 := by
  have := dy_degree g
  omega
private theorem flow_degree {g f : Row} {d : ℕ}
    (hg : g.totalDegree ≤ 42) (hf : f.totalDegree ≤ d) (hd : 0 < d) :
    (flow g f).totalDegree ≤ d + 41 := by
  have ha := separant_degree hg
  have hx := dx_degree g
  have hfx := dx_degree f
  have hfy := dy_degree f
  unfold flow
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    omega
  · apply (totalDegree_mul _ _).trans
    omega
private theorem numerator_degree {g : Row} (hg : g.totalDegree ≤ 42) (n : ℕ) :
    (numerator g n).totalDegree ≤ (2*n+1)*41+1 := by
  induction n with
  | zero =>
    simpa [numerator, totalDegree_neg] using (dx_degree g).trans hg
  | succ n ih =>
    have ha := separant_degree hg
    have hf := flow_degree hg ih (by omega)
    have hfa := flow_degree hg ha (by decide)
    rw [numerator]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      omega
    · apply (totalDegree_mul _ _).trans
      have hc := totalDegree_mul
        (MvPolynomial.C ((2*n+1 : ℕ) : (Polynomial K)) : Row) (flow g (dy g))
      rw [totalDegree_C, zero_add] at hc
      omega
private theorem sep_pow_degree (g : Row) (hg : g.totalDegree ≤ 42) (a : ℕ) :
    (separant g ^ a).totalDegree ≤ a * 41 :=
  (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left a ((toGeneric_degree _).trans (separant_degree hg)))
private theorem taylorNumerator_degree (g : Row) (hg : g.totalDegree ≤ 42) (x : K) :
    (taylorNumerator g x).totalDegree ≤ cutDegree := by
  unfold taylorNumerator
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    exact Nat.add_le_add_right (sep_pow_degree g hg clearPower) 1
  · apply totalDegree_finsetSum_le
    intro n hn
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    apply (totalDegree_mul _ _).trans
    have h1 := sep_pow_degree g hg (clearPower - (2*n+1))
    have h2 := (toGeneric_degree (numerator g n)).trans (numerator_degree hg n)
    have h3 := Nat.sub_add_cancel (order_le_clearPower hn)
    change _ ≤ clearPower * 41 + 1
    omega
theorem nodeCut_degree (u : Words) (g : Row) (hg : g.totalDegree ≤ 42) (i : I) :
    (nodeCut u g i).totalDegree ≤ cutDegree := by
  unfold nodeCut
  apply (totalDegree_sub _ _).trans
  refine max_le (taylorNumerator_degree g hg _) ((totalDegree_mul _ _).trans ?_)
  exact Nat.add_le_add (sep_pow_degree g hg clearPower) (received_degree u i)
end
end P1_3_2At6970
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace P1_3_2At6970
noncomputable section
open P1 MvPolynomial
open P1_3At6970 (ScalarSource incidenceRatio)
open K1_10_2 (Row RegularRoot derivativeOrder toGeneric atTrajectory point)
open scoped Polynomial
open K1_10_2_1 (seedRow seedRow_degree regroup specialize specialize_regroup decoderView decoderView_injective decoderView_degree eval_decoderView exists_simple_derivative eval_specialize specialize_iterate specialize_pderiv)
open K1_10_2_2 (nodeCut eval_nodeCut)
open K1_10_2 (derivativeOrder_degree eval_toGeneric)
private theorem regroup_degree {bank : P1_3At6970.Bank} (A : ScalarSource bank) : (regroup A.poly).totalDegree ≤ 42 := by
  classical
  have hsum : regroup A.poly =
      ∑ e ∈ A.poly.support, regroup (monomial e (A.poly.coeff e)) := by
    conv_lhs => rw [A.poly.as_sum]
    rw [map_sum]
  rw [hsum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [regroup, eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  change (seedRow (A.poly.coeff e) *
    ((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0 * (MvPolynomial.X (0 : Fin 3) : Row) ^ e 1)).totalDegree ≤ 42
  have hx : ((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  calc
    _ ≤ (seedRow (A.poly.coeff e)).totalDegree +
        (((C (Polynomial.X : (Polynomial K)) : Row) ^ e 0) * (MvPolynomial.X (0 : Fin 3) : Row) ^ e 1).totalDegree :=
      totalDegree_mul _ _
    _ ≤ (A.poly.coeff e).totalDegree + e 1 := by
      apply Nat.add_le_add (seedRow_degree _)
      exact (totalDegree_mul _ _).trans (by rw [hx, zero_add, totalDegree_X_pow])
    _ ≤ 42 := by simpa only [Nat.add_comm] using A.total e he
theorem assign_charts {bank : P1_3At6970.Bank} (A : ScalarSource bank) (Γ : Finset K)
    (P : ∀ γ ∈ Γ, (Polynomial K))
    (hF : ∀ γ (hγ : γ ∈ Γ), A.atLabel γ ≠ 0 ∧ A.atDecoder γ (P γ hγ) = 0) :
    ∃ g : Row, g.totalDegree ≤ 42 ∧
      ∀ γ (hγ : γ ∈ Γ), ∃ j : Fin 5, RegularRoot (derivativeOrder g j) γ (P γ hγ) := by
  let g := regroup A.poly
  refine ⟨g, regroup_degree A, ?_⟩
  intro γ hγ
  let Q := P γ hγ
  let specializeLabel := specialize (Polynomial.C γ) (Polynomial.C (γ ^ p))
  have hview : specializeLabel g = decoderView (A.atLabel γ) :=
    specialize_regroup A.poly γ (γ ^ p)
  have hne : specializeLabel g ≠ 0 := by
    rw [hview]
    intro hz
    exact (hF γ hγ).1 (decoderView_injective (hz.trans (map_zero _).symm))
  have hdegree : (specializeLabel g).natDegree ≤ 5 := by
    rw [hview]
    apply (decoderView_degree _).trans
    rw [degreeOf_eq_sup, Finset.sup_le_iff]
    intro e he
    exact (le_degreeOf_of_mem_support 1 (support_map_subset _ _ he)).trans A.y_degree
  have hroot : (specializeLabel g).IsRoot Q := by
    change (specializeLabel g).eval Q = 0
    rw [hview, eval_decoderView]
    exact (hF γ hγ).2
  obtain ⟨j, hj, hz, hsep⟩ :=
    exists_simple_derivative p 5 _ hne hdegree (by decide) Q hroot
  refine ⟨⟨j, hj⟩, ?_, ?_⟩
  · change MvPolynomial.eval ![Q, Polynomial.C γ, Polynomial.C (γ ^ p)]
      (derivativeOrder g ⟨j, hj⟩) = 0
    rw [← eval_specialize, derivativeOrder, specialize_iterate]
    exact hz
  · change MvPolynomial.eval ![Q, Polynomial.C γ, Polynomial.C (γ ^ p)]
      (pderiv 0 (derivativeOrder g ⟨j, hj⟩)) ≠ 0
    rw [← eval_specialize, specialize_pderiv, derivativeOrder, specialize_iterate]
    exact hsep
end
end P1_3_2At6970
end

end Merged_FrontBranch3

end ZMerged_Z6970RankThreeBank

section ZMerged_Z6969Pack0795
set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Profile
section Z6969Source2214
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false

namespace Research6969.Profile
open ProximityPrize.Benchmark ToyProblem CoreDefinitions ProximityGap
open scoped NNReal
abbrev p : ℕ := 2899720025701049676
abbrev q : ℕ := 9223372036854649837
abbrev agreement : ℕ := 179730
abbrev listCap : ℕ := 57502853684523
abbrev scalarCap : ℕ := 274923225257710564

private theorem of_cross_power {x : ℝ≥0} {a d : ℕ} (hd : 0 < d)
    (h : x ^ d * 2 ^ a ≤ 1) : x ≤ (2 : ℝ≥0) ^ (-(a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (NNReal.rpow_le_rpow_iff hd').mp
  rw [← NNReal.rpow_mul, div_mul_cancel₀ _ hd'.ne', NNReal.rpow_natCast,
    NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr h
theorem score :
    (1 - claimedRadius p q) ^ IRSProfile.repetitions ≤ (2 : ℝ≥0) ^ (-((6970 : ℝ) / 100)) := by
  let x : ℝ≥0 := (1 - claimedRadius p q) ^ 128
  have small : claimedRadius p q ≤ 1 := by
    unfold claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - claimedRadius p q = (6323652011153600161 : ℝ≥0) / q := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [claimedRadius]
  have upper : x * 2 ^ 69 ≤ (615295737152 : ℝ≥0) / 1000000000000 := by
    dsimp only [x]
    rw [diff, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (6323652011153600161 : ℕ) ^ 128 * 2 ^ 69 * 1000000000000 ≤
      615295737152 * q ^ 128 by decide +kernel)
  change x ≤ _
  rw [← neg_div]
  apply of_cross_power (a := 6970) (d := 100) (by decide)
  calc
    x ^ 100 * 2 ^ 6970 = (x * 2 ^ 69) ^ 100 * 2 ^ 70 := by
      rw [mul_pow, mul_assoc, ← pow_mul (2 : ℝ≥0), ← pow_add]
    _ ≤ ((615295737152 : ℝ≥0) / 1000000000000) ^ 100 * 2 ^ 70 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left' upper _) (by positivity)
    _ ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast (show (615295737152 : ℕ) ^ 100 * 2 ^ 70 ≤ 1000000000000 ^ 100 by decide +kernel)

theorem admissible : claimedRadius p q ∈ Set.Ioo (0:ℝ≥0) IRSProfile.minRelativeDistance := by
  constructor <;> norm_num [claimedRadius,IRSProfile.minRelativeDistance]

theorem threshold {s:ℕ} (h:(262144:ℝ)*(1-((claimedRadius p q:ℝ≥0):ℝ))≤s) : agreement≤s := by
  have strict:(179729:ℝ)<262144*(1-((claimedRadius p q:ℝ≥0):ℝ)) := by norm_num [claimedRadius]
  exact (show 179729<s by exact_mod_cast strict.trans_le h)

theorem field_budget : (scalarCap+listCap)*2^128≤(0x7f000001:ℕ)^6 := by decide +kernel
theorem reduced : Nat.Coprime p q := by decide +kernel

abbrev errors : ℕ := 262144 - agreement
abbrev link : ℕ := agreement - 131072
abbrev heightCap : ℕ := errors + 1 - link - 2
abbrev rankFee : ℕ := 71921995694573
abbrev anchorFee : ℕ := 71921995975571


theorem rank_fee_exact : link + 0x7f000001 * heightCap = rankFee := by decide +kernel
theorem anchor_fee_exact :
    0x7f000001 * heightCap + 2 * heightCap + 262144 + 2 = anchorFee := by decide +kernel



end Research6969.Profile
end Z6969Source2214

-- Source: ProximityPrize.SubmissionLower.ProfileList
section Z6969Source2215
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000

namespace Research6969.ProfileList
noncomputable section
open i4 PolynomialDifferential
open P5_8 (Equation small bo8 Moments small_shape donor_shape)
open scoped BigOperators
abbrev A := Profile.agreement
abbrev donorMargin : ℕ := 25618278392043340

theorem agreement_ok :aRk A:=⟨by decide,by decide,by decide,by decide⟩
theorem donor_width :bo8.m≤bo8.m*A-N*bo8.B:= by decide
private theorem stack_le {a :ℕ} {s :Source} {r :ℕ} (hs :Rz s)
    (hw:s.m≤ s.m*a-N*s.B) (hr :aWw s (s.B+1)≤ r) (w:Node→K) :
    Vv a s w≤n*r := by
  have ht:axY s (s.B+1) := by
    intro j hj hj'
    have :=(hs.support j hj).1
    omega
  exact (cw9.proof a s hs hw w).trans
    (Nat.mul_le_mul_left _ ((a9M.proof a s (s.B+1) hs hw le_rfl ht).trans hr))
theorem small_equation (w:Node→K) :
    ∃ Q:Equation,ato small Q ∧ ∀ f∈close A w,differentialSpecialization Q f=0:= by
  let s := R6970Scalar84Rank.source
  have hs : CJ0.ShapeOK s := R6970Scalar84Rank.native_shape
  have hw : s.m ≤ s.m*A-CJ0.N*s.B := by decide
  have hrank : CJ0.originRank A s ≤ 253996 := by
    rcases R6970Scalar84Rank.certificate with h | ⟨cut,hcut,htail,hpre⟩
    · exact h
    · exact (CJ0_1.proof A s cut hs hw hcut htail).trans hpre
  have hr := (CJ0_2.proof A s hs hw w).trans (Nat.mul_le_mul_left CJ0.n hrank)
  have hdim := CJ0.source_dimension A s hs hw
  have surplus := R6970Scalar84Rank.surplus
  unfold CJ0.Surplus at surplus
  change CJ0.n*253996 + CJ0.N*(∑ j∈s.E,j.q) <
    s.m*A*s.E.card + ∑ j∈s.E,j.v at surplus
  have hlt : CJ0.stackRank A s w < Fintype.card (CJ0.ColumnIndex A s) := by omega
  obtain ⟨Q,hQ,hwt,hlocal⟩:=CJ0.interpolant hs hw w hlt
  exact ⟨Q,hQ,CJ0.specializes (A := A) (s := s) (w := w) hwt hlocal⟩
theorem donor_surplus (w : Node → K) :
    Vv A bo8 w + donorMargin ≤ Fintype.card (apU A bo8) := by
  obtain ⟨hr, hm⟩ := P5_8_2.of_children qHvCGFa.proof qNtJgmd.proof qZtSHva.proof P6_8_1.proof
  have hR:=stack_le donor_shape donor_width hr w
  have hdim:=cqa A bo8 donor_shape donor_width
  rcases hm with ⟨hT,hS,hV⟩
  rw [hT,hS,hV] at hdim
  have hnum :n*0x62703852f02+donorMargin+N*0x1098bf757c00 =
      bo8.m*A*0x12e20e912+0x5e143ee4d6c:= by decide
  omega


end
end Research6969.ProfileList
end Z6969Source2215

-- Source: ProximityPrize.SubmissionLower.ProfileListCompanion
section Z6969Source2216
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

namespace Research6969.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps bo8 smallCaps donorCaps Gq tariffShape properDegree componentCap)
open scoped Polynomial BigOperators

def DonorSurplus (w:Node→K) :Prop :=
  Vv A bo8 w+donorMargin≤Fintype.card (apU A bo8)
structure Allocation (a :Jn) :Prop where
  total:a.B≤84
  index :a.J≤26
  top:a.C≤11
  top_total:a.C≤a.B
  top_index :2*a.C≤a.J
  index_total:a.J≤a.B+a.C
  capacity :0<a.B→donorMargin≤(gap A+2)*Gq a
structure Companion (Q:Equation) (w:Node→K) where
  common :Equation
  common_ne :common≠0
  allocation :Allocation (caps common)
  jO:Equation
  leftNative :Equation
  azo:Q=jO*leftNative
  removed_support : ∃ l:ℕ,apQ.initial jO∣apQ.initial common^l
  right:BL 2
  right_ne :right≠0
  coprime :IsRelPrime (apQ.initial leftNative) right
  left_band : let s := (smallCaps.wD (caps common)).repair
              apQ.initial leftNative∈aFz.GS s.B s.J s.C
  right_band : let s := (donorCaps.wD (caps common)).repair
               right∈aFz.GS s.B s.J s.C
  roots : ∀ f∈close A w,differentialSpecialization common f≠0 →
    MvPolynomial.eval (apQ.ahT f) (apQ.initial leftNative)=0 ∧
    MvPolynomial.eval (apQ.ahT f) right=0
def Companion.left {Q:Equation} {w:Node→K} (d:Companion Q w) :=
  apQ.initial d.leftNative

end
end Research6969.ProfileList

open _root_ renaming Fin.sum_univ_succ → zCS, Int.reduceAdd → z10, Int.reduceDiv → zS8, Int.reduceMod → z6y, Int.reduceSub → zci, MvPolynomial.eval → zY9, Nat.add_le_add_left → z3b, Nat.sub_le_sub_right → zIu, Polynomial → zM1, Polynomial.C → z1z, Polynomial.coeff_C → zFI, RingHom.injective → zyB, Submodule.subset_span → zBO
section
set_option autoImplicit true
namespace Research6969.ProfileList
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative gR
open aR (ao embed extend af jet Z8 wU)
open i4 (K Node node N gap close)
open P5_8 (bo8 Equation)
open P5_8_3 (rows)
open anj (line bdm bfX)
open bzr (cX8)
open qC8CERb (coeffForm specialize Yw shift_jetDerivative coeff_iterate_zero atJet_eq_const)
def lastCut:ℕ:=bo8.m*A - 1
def step:ℕ:=gap A+2
private def Bounded (F:zM1 (Polynomial ao)) (b:ℕ) :Prop :=
  ∀ j,(F.coeff j).natDegree≤b+step*j
private theorem afg {F G:zM1 (Polynomial ao)} {a b:ℕ}
    (hF:Bounded F a) (hG:Bounded G b) :Bounded (F*G) (a+b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega
private theorem aCs (f :(Polynomial ao)) {a :ℕ} (hf :f.natDegree≤a) :
    Bounded (z1z f) a := by
  intro j
  by_cases h:j=0
  · simpa [h] using hf
  · simp [zFI,h]
private theorem bmr {ι:Type*} (s :Finset ι)
    (f :ι→zM1 (Polynomial ao)) (b:ι→ℕ) (hf : ∀ i∈s,Bounded (f i) (b i)) :
    Bounded (∏ i∈s,f i) (∑ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact afg (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem aMs {f :zM1 (Polynomial ao)} {b:ℕ} (hf :Bounded f b) (n:ℕ) :
    Bounded (f^n) (b*n) := by
  induction n with
  | zero=>simpa using aCs (1 :(Polynomial ao)) (a :=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact afg ih hf
private abbrev weight (i:Fin 3) :ℕ:=N - i.val
private theorem avr (P:af 3) (S U:(Polynomial ao)) (T:ℕ)
    (hP : ∀ e∈P.support,(P.coeff e).natDegree+e.sum (fun i k=>weight i*k)≤T)
    (hS:S.natDegree≤N) (hU:U.natDegree≤A+2) (j:ℕ) :
    ((line P S U).coeff j).natDegree≤T+step*j:= by
  let F (i:Fin 3) :zM1 (Polynomial ao) :=
    z1z (jet S i)+Polynomial.C (jet U i)*Polynomial.X
  have hF (i:Fin 3) :Bounded (F i) (weight i) := by
    intro k
    have hs : (jet S i).natDegree≤weight i :=
      (natDegree_hasseDeriv_le S i.val).trans (zIu hS _)
    have hu: (jet U i).natDegree≤weight i+step:= by
      refine (natDegree_hasseDeriv_le U i.val).trans ((zIu hU _).trans ?_)
      have hi:=i.isLt
      change 179732 - i.val≤(131071 - i.val)+48661
      omega
    change ((z1z (jet S i)+Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree≤weight i+step*k
    rw [Polynomial.coeff_add,zFI,Polynomial.coeff_C_mul_X]
    by_cases h0:k=0
    · simpa [h0] using hs
    · by_cases h1 :k=1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm :=afg (aCs (P.coeff m) le_rfl)
    (bmr m.support (fun i=>F i^m i) (fun i=>weight i*m i)
      (fun i _=>aMs (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
set_option maxRecDepth 12000 in
theorem paid_root {w:Node→K} {T:ℕ} {R:Equation} {i:Fin 3} {r :ℕ}
    (hR:R∈rows w T) (hcut:T+r*step≤lastCut) {f :(Polynomial K)}
    (hf :f∈close A w) :differentialSpecialization (jetDerivative R i r) f=0:= by
  classical
  let P:=coeffForm (MvPolynomial.map embed R)
  let S:=extend f
  have hS:S.natDegree≤N := by
    apply Polynomial.natDegree_map_le.trans
    by_cases h:f=0
    · simp [h]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).2 hf.1)
  obtain ⟨s,hsub,hs⟩:=Finset.exists_subset_card_eq hf.2
  let x (k :Node) :ao:=embed (node k)
  let L:=mL x s
  have horder :wU P S (r+1) := by
    apply bfX P S L (S8 x s).ne_zero
    intro V hV j hj
    have hU: (L*V).natDegree≤A+2 :=
      natDegree_mul_le.trans (by
        change (mL x s).natDegree+V.natDegree≤A+2
        rw [ZQ,hs]
        exact z3b hV _)
    have hd: ((line P S (L*V)).coeff j).natDegree<bo8.m*s.card:= by
      have hle :T+step*j≤lastCut:= by
        rw [Nat.mul_comm r step] at hcut
        exact (z3b (Nat.mul_le_mul_left step (Nat.lt_succ_iff.mp hj)) T).trans hcut
      rw [hs]
      exact ((avr P S _ T (Yw hR) hS hU j).trans hle).trans_lt
        (Nat.sub_lt (Nat.mul_pos (by decide :0<bo8.m) (by decide :0<A)) Nat.one_pos)
    have hx :Function.Injective x :=(zyB embed).comp node.injective
    apply cX8 _ s x hx bo8.m _ j hd
    intro k hk c
    have hhit :=(Finset.mem_filter.mp (hsub hk)).2
    have hag: (S+c•(L*V)).eval (x k)=embed (w k) := by
      have hL:L.eval (x k)=0:=arK x s k hk
      rw [eval_add,eval_smul,eval_mul,hL,zero_mul,smul_zero,add_zero]
      change (f.map embed).eval (embed (node k))= _
      rw [eval_map,eval₂_hom,hhit]
    have hr :R ∈ ⨅ k :Node,(localConstraintAt (d:=2) bo8.m (node k) (w k)).ker :=hR.2
    have hc:SatisfiesLocalConstraints bo8.m (node k) (w k) R :=
      ((Submodule.mem_iInf _).mp hr k)
    rw [bdm,specialize]
    exact X_sub_C_pow_dvd_differentialSpecialization_of_contact _ _ _ _ hag
      (hc.map embed _ _ _ _)
  apply (Polynomial.map_injective embed (zyB embed))
  rw [map_differentialSpecialization,Polynomial.map_zero,← specialize,atJet_eq_const,
    shift_jetDerivative]
  apply coeff_iterate_zero i (Z8 P S) (D:=r+1) _ r 0 (by simp)
  intro e he
  by_contra hne
  exact (not_le_of_gt he) (horder e (MvPolynomial.mem_support_iff.mpr hne))
end
end Research6969.ProfileList
end
section
set_option autoImplicit true
namespace Research6969.ProfileList
noncomputable section
open i4 PolynomialDifferential MvPolynomial Finset ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark UniqueFactorizationMonoid
open P5_8 (Equation small smallCaps bo8 donorCaps donor_shape Jn caps Gq)
open P5_8_3 (rows nativeBand dM powerCaps layerBound layerCost mem_nativeBand actual_caps initial_caps repair_band c54)
open scoped Polynomial BigOperators
open P5_8_3 (mem_rows derivative_band initial_mul)
open P5_8_3 (cofactor_eq group_cutoffs)
open qmRQvQa (matrix_dimension)
open qmRQvQa (S6 telescope caps_pow)
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
private def necessary (w:Node→K) :Set Equation :=
  {P | ∃ (T:ℕ) (R:Equation) (i:Fin 3) (r :ℕ),
    R∈rows w T∧T+r*step≤lastCut∧P=jetDerivative R i r}
private def necessarySpace (w:Node→K) :Submodule K Equation :=
  Submodule.span K (necessary w)
private def powerAt (T:ℕ) :ℕ:=(lastCut - T)/step+1
private theorem choose_row {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (hnonzero : ∃ P∈necessarySpace w,P≠0) :
    ∃ P∈necessarySpace w,P≠0 ∧
      ∀ F:Equation,Irreducible F→F∣Q→0<jetTotalDegree F→F∣P →
        ∀ R∈necessarySpace w,F∣R:= by
  classical
  let S:=necessarySpace w
  let _:StrongNormalizationMonoid Equation :=UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors :=normalizedFactors Q
  let bad:=factors.toFinset.filter
    (fun F=>0<jetTotalDegree F ∧ ∃ R∈S,¬ F∣R)
  have hprod: (∏ F∈bad,F)∣Q :=
    ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Multiset.toFinset_prod_dvd_prod factors)).trans (prod_normalizedFactors hQ.1).dvd
  have hcard:bad.card≤84:= calc
    bad.card = ∑ _F∈bad,(1 :ℕ) := by simp
    _ ≤ ∑ F∈bad,jetTotalDegree F :=
      Finset.sum_le_sum fun F hF=>(Finset.mem_filter.mp hF).2.1
    _≤jetTotalDegree Q :=
      sum_weightedTotalDegree_le_of_prod_dvd jetDegreeWeight bad id hQ.1 hprod
    _≤84:=hQ.2.1
  have hfield :84≤Nat.card K:= by
    rw [Nat.card_eq_fintype_card]
    exact (show 84≤Fintype.card Node by rw [IRSProfile.card_index]; decide).trans
      (Fintype.card_le_of_injective node node.injective)
  let blocked (F:Equation) :Submodule K S :=
    ((Ideal.span ({F} : Set Equation)).restrictScalars K).comap S.subtype
  have hmem (F:Equation) (R:S) :R∈blocked F↔F∣(R:Equation) :=
    Ideal.mem_span_singleton
  have hpick : ∃ P:S,(P:Equation)≠0 ∧ ∀ F∈bad,¬ F∣(P:Equation) := by
    rcases bad.eq_empty_or_nonempty with hbad | ⟨F,hF⟩
    · obtain ⟨P,hP,hP0⟩:=hnonzero
      exact ⟨⟨P,hP⟩,hP0,by simp [hbad]⟩
    · have hproper (G:Equation) (hG:G∈bad) :blocked G ≠ ⊤ := by
        obtain ⟨R,hR,hnd⟩:=(Finset.mem_filter.mp hG).2.2
        intro he
        exact hnd ((hmem G ⟨R,hR⟩).mp (he ▸ Submodule.mem_top))
      obtain ⟨P,hP⟩:=Submodule.exists_forall_notMem_of_card_le bad blocked hproper
        (hcard.trans hfield)
      have hav (G:Equation) (hG:G∈bad) : ¬ G∣(P:Equation) :=
        fun hd=>hP G hG ((hmem G P).mpr hd)
      exact ⟨P,fun hz=>hav F hF (hz ▸ dvd_zero F),hav⟩
  obtain ⟨P,hP0,hP⟩:=hpick
  refine ⟨P.val,P.property,hP0,?_⟩
  intro F hF hdQ hdeg hdP R hR
  by_contra hn
  obtain ⟨G,hG,ha⟩:=exists_mem_normalizedFactors_of_dvd hQ.1 hF hdQ
  have hdegG:0<jetTotalDegree G :=
    hdeg.trans_le (weightedTotalDegree_le_of_dvd jetDegreeWeight ha.dvd
      (ne_zero_of_mem_normalizedFactors hG))
  have hbad:G∈bad:=Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hG,hdegG,R,hR,fun hd=>hn (ha.dvd.trans hd)⟩
  exact hP G hbad (ha.dvd_iff_dvd_left.mp hdP)
private theorem necessary_band (w:Node→K) :necessarySpace w≤nativeBand donorCaps := by
  apply Submodule.span_le.mpr
  rintro P ⟨T,R,i,r,hR,_,rfl⟩
  exact derivative_band ((mem_rows.mp hR).1) i r
private theorem necessary_root {w:Node→K} {P:Equation} (hP:P∈necessarySpace w)
    {f :(Polynomial K)} (hf :f∈close A w) :differentialSpecialization P f=0:= by
  have hle :necessarySpace w≤(differentialSpecializationHom (d:=2) f).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,R,i,r,hR,hp,rfl⟩
    exact paid_root hR hp hf
  exact hle hP
private theorem necessary_nonzero {w:Node→K} (hs :DonorSurplus w) :
    ∃ P∈necessarySpace w,P≠0:= by
  have hp:0<donorMargin:= by decide
  have hr :Vv A bo8 w<Fintype.card (apU A bo8) :=
    (Nat.lt_add_of_pos_right hp).trans_le hs
  obtain ⟨P,hP,hT,hloc⟩:=interpolant donor_shape donor_width w hr
  refine ⟨P,zBO ⟨lastCut,P,0,0,?_,?_,(jetDerivative_zero ..).symm⟩,hP.1⟩
  · exact mem_rows.mpr ⟨mem_nativeBand.mpr hP.2,Nat.le_sub_one_of_lt hT,hloc⟩
  · simp
private theorem bound_cost (a :Jn) (l:ℕ) :layerBound a l≤layerCost a l:= by
  by_cases hf :dM (powerCaps a l) donorCaps
  · simpa only [layerBound,layerCost,ite_eq_left hf] using qfaXGOd.proof (donorCaps.wD (powerCaps a l))
  · simp only [layerBound,layerCost,ite_eq_right hf,le_refl]
private theorem cutoff_cost (a :Jn) (ha :0<a.B) :
    (∑ T∈range (lastCut+1),layerCost a (powerAt T))≤ step*Gq a := by
  rw [cofactor_eq a ha]
  refine group_cutoffs lastCut step (donorCaps.B/a.B) (by decide) (fun i=>layerCost a (i+1)) ?_
  intro i hi
  exact ite_eq_right (fun h=>(Nat.not_succ_le_self i)
    (((Nat.le_div_iff_mul_le ha).mpr h.1).trans hi))
private theorem cutoff_rank (w:Node→K) (G:Equation) (hG:G≠0)
    (hs :DonorSurplus w) (hd : ∀ T≤lastCut,∀ R∈rows w T,G^powerAt T∣R) :
    donorMargin ≤ ∑ T∈range (lastCut+1),layerBound (caps G) (powerAt T) := by
  have h:=matrix_dimension A bo8 donor_shape (by decide) (by decide) w (rows w lastCut)
    (fun _ hc hw hl=>mem_rows.mpr ⟨hc,Nat.le_sub_one_of_lt hw,hl⟩)
  have hdim:=Nat.le_of_add_le_add_left (hs.trans h)
  refine hdim.trans (telescope w lastCut (fun T=>layerBound (caps G) (powerAt T)) ?_)
  intro T hT
  rw [layerBound,← caps_pow G hG]
  exact S6 w T _ (pow_ne_zero _ hG) (hd T hT)
theorem companion_exists (w : Node → K) (Q : Equation) (hQ : ato small Q)
    (hroot : ∀ f ∈ close A w, differentialSpecialization Q f = 0) :
    Nonempty (Companion Q w) := by
  have hs : DonorSurplus w := donor_surplus w
  obtain ⟨P,hP,hPn,havoid⟩:=choose_row hQ (necessary_nonzero hs)
  obtain ⟨d⟩:=qVHZuid.proof Q P hQ.1 hPn
  have hn:d.divisor≠0:= fun hz=>hQ.1 (d.azo.trans (by rw [hz,zero_mul]))
  have hR:d.right≠0:= fun hz=>hPn (d.az7.trans (by rw [hz,mul_zero]))
  have hG:=ne_zero_of_dvd_ne_zero hn d.common_dvd
  have hGQ:d.common∣Q:=d.common_dvd.trans ⟨d.left,d.azo⟩
  have hCaps :dM (caps d.common) smallCaps :=(apQ.eHq hQ hGQ).2
  obtain ⟨hcB,hcJ,hJC⟩:=actual_caps (apQ.initial d.common)
  rw [initial_caps] at hcB hcJ hJC
  have hpower (T:ℕ) (ht:T≤lastCut) (R:Equation) (hR:R∈rows w T) :
      d.common^powerAt T∣R:= by
    apply d.combine
    intro F hF hFQ hFP hpos
    apply qyOiD7d.proof F R (powerAt T) hF hpos (apQ.eHq hQ hFQ).2.1 (mem_rows.mp hR).1
    intro i r hr
    have hmul :=(Nat.le_div_iff_mul_le (show 0<step by decide)).mp
      (Nat.le_of_lt_succ (show r<(lastCut - T)/step+1 from hr))
    have hpaid :T+r*step≤lastCut:= by omega
    exact havoid F hF hFQ hpos hFP _ (zBO ⟨T,R,i,r,hR,hpaid,rfl⟩)
  have halloc:Allocation (caps d.common) := by
    refine ⟨hCaps.1,hCaps.2.1,hCaps.2.2,hcB,hcJ,hJC,fun hb => ?_⟩
    exact (cutoff_rank w d.common hG hs hpower).trans
      ((sum_le_sum fun T _=>bound_cost (caps d.common) (powerAt T)).trans (cutoff_cost _ hb))
  have hl:=(congrArg apQ.initial d.azo).trans (initial_mul _ _)
  have hr :=(congrArg apQ.initial d.az7).trans (initial_mul _ _)
  refine ⟨⟨d.common,hG,halloc,d.divisor,d.left,d.azo,d.support,
    apQ.initial d.right,apQ.b6j hR,q0KdFsb.proof _ _ d.coprime,?_,?_,?_⟩⟩
  · apply repair_band
    rw [initial_caps]
    exact c54 hQ.1 d.common_dvd d.azo hQ.2
  · apply repair_band
    rw [initial_caps]
    exact c54 hPn d.common_dvd d.az7 (mem_nativeBand.mp (necessary_band w hP))
  · intro f hf hgf
    have hg:zY9 (apQ.ahT f) (apQ.initial d.common)≠0:= by
      rw [apQ.bHS]
      exact (map_ne_zero_iff _ apQ.bch).mpr hgf
    obtain ⟨l,hd⟩:=d.support
    have hd' := map_dvd (zY9 (apQ.ahT f)) hd
    rw [map_pow] at hd'
    have hdn:=ne_zero_of_dvd_ne_zero (pow_ne_zero l hg) hd'
    have hzL:=congrArg (zY9 (apQ.ahT f)) hl
    have hzR:=congrArg (zY9 (apQ.ahT f)) hr
    rw [apQ.bHS,hroot f hf,map_zero,map_mul] at hzL
    rw [apQ.bHS,necessary_root hP hf,map_zero,map_mul] at hzR
    exact ⟨(mul_eq_zero.mp hzL.symm).resolve_left hdn,(mul_eq_zero.mp hzR.symm).resolve_left hdn⟩
end
end Research6969.ProfileList
end
end Z6969Source2216

-- Source: ProximityPrize.SubmissionLower.ProfileListTariff
section Z6969Source2217
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Research6969.ProfileList

open i4 Finset
open P5_8 (Jn Gq small smallCaps donorCaps chartCaps tariffShape tW properDegree componentCap)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48661 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨26, 0, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x77c3b8bef6) (cofactor_zero 26) ?_ (by decide)
  exact emptySum (capRow 26 0)
    +[32,0x22b1764fc0] +[32,0x1cbbd5afc0] +[32,0x16c6350fc0] +[32,0x10d0946fc0]
    +[32,0xadaf3cfc0] +[32,0x4fdfe9e6f] +[32,0xe3d5ecc7] +[16,0x2dae500]

private theorem cutoff_1 : (gap A + 2) * Gq ⟨24, 1, 0⟩ < donorMargin := by
  refine excluded (n := 260) (v := 0x7a7717d471) (cofactor_index 24 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 24 1)
    +[32,0x226aeb5208] +[32,0x1c2bc6d908] +[32,0x1648737008] +[32,0x10bebd1708]
    +[32,0xb8c6fce08] +[32,0x6af60c3e9] +[32,0x2637b9980] +[32,0x39e6b100]
    +[4,0x245e0]

private theorem cutoff_2 : (gap A + 2) * Gq ⟨23, 2, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x7776392413) (cofactor_index 23 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 2)
    +[32,0x2205bd59f0] +[32,0x1b3ee415f0] +[32,0x1528a851f0] +[32,0xfbaca0df0]
    +[32,0xaed0949f0] +[32,0x6b72605f0] +[32,0x314a3c3a7] +[32,0x93a38434]
    +[15,0x1aebc98]

private theorem cutoff_3 : (gap A + 2) * Gq ⟨21, 3, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 0x779fb74ef1) (cofactor_index 21 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 21 3)
    +[32,0x21bc824338] +[32,0x1a9a758838] +[32,0x146ddf5d38] +[32,0xf264bc238]
    +[32,0xab346b738] +[32,0x7045c3c38] +[32,0x409185138] +[32,0x1b2906aab]
    +[32,0x411da1fc] +[9,0x2b12c2]

private theorem cutoff_4 : (gap A + 2) * Gq ⟨18, 4, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 0x7962302047) (cofactor_index 18 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 18 4)
    +[32,0x218d574810] +[32,0x1a329c6c10] +[32,0x13fb039010] +[32,0xece8cb410]
    +[32,0xa9537d810] +[32,0x73704fc10] +[32,0x49bf42010] +[32,0x2ac054410]
    +[32,0x14f386810] +[32,0x6dcf0987] +[27,0x76e7e30]

private theorem cutoff_5 : (gap A + 2) * Gq ⟨14, 5, 0⟩ < donorMargin := by
  refine excluded (n := 391) (v := 0x78b44dffb6) (cofactor_index 14 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 14 5)
    +[32,0x217668d2b8] +[32,0x19fc3567b8] +[32,0x13b61c0cb8] +[32,0xe8928c1b8]
    +[32,0xa5a6786b8] +[32,0x70ee45bb8] +[32,0x48bab40b8] +[32,0x2b5c835b8]
    +[32,0x172473ab8] +[32,0xa6344fb8] +[32,0x369b74b8] +[32,0x888a9b8]
    +[7,0xbf516]

private theorem cutoff_6 : (gap A + 2) * Gq ⟨6, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7a020c2306) (cofactor_index 6 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 6 6)
    +[32,0x21c51c2070] +[32,0x1aac175a70] +[32,0x1482079470] +[32,0xf3cccce70]
    +[32,0xad2470870] +[32,0x738564270] +[32,0x464da7c70] +[32,0x24db3b670]
    +[32,0xe8c1f070] +[32,0x2be52a70] +[6,0x31aca6]

private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030]
    +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030]
    +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 26
  | 1 => 24
  | 2 => 23
  | 3 => 21
  | 4 => 18
  | 5 => 14
  | _ => 6

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 6 ∧ b < cutoff j := by
  have hj : j ≤ 6 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 7 ≤ j by omega) cutoff_7
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨21757372, 6422359, 2752440⟩ := by
  have ha : a₀ small = 21757372 := rfl
  have hd : D small = 6422359 := rfl
  have he : e small = 2752440 := by
    have hx : t * (small.C - 1) + k - 2 = 2752440 := rfl
    have hy : D small / 2 = 3211179 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 19563661727807523 := by decide +kernel

private def fee (r n : ℕ) := 82414 * r + 48659 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨21757372, 6422359, 2752440⟩) (componentCap a) + 19563661727807523

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82414 := rfl
  have hgap : gap A = 48659 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 2798031357435233747

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 2798031357435233747)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 26 0 0 :=
  0x1d094926d0dc321 |+| 0x1ceb6f72ace47bb |+| 0x1ccd95be890487b |+| 0x1cafbd241475ce0 |+|
  0x1c91e489a016991 |+| 0x1c740bef2be6e8e |+| 0x1c563354b7e6bd7 |+| 0x1c385aba441616c |+|
  0x1c1a821fd074f4d |+| 0x1bfca9855d0357a |+| 0x1bded0eae9c13f3 |+| 0x1bc0f85076aeab8 |+|
  0x1ba31fb603cb9c9 |+| 0x1b85471b9118126 |+| 0x1b676e811e940cf |+| 0x1b4995e6ac3f8c4 |+|
  0x1b2bbd4c3a1a905 |+| 0x1b0de4b1c825192 |+| 0x1af00c17565f26b |+| 0x1ad2337ce4c8b90 |+|
  0x1ab45ae27361d01 |+| 0x1a968248022a6be |+| 0x1a78a9ad91228c7 |+| 0x1a5ad113204a31c |+|
  0x1a3cf878afa15bd |+| 0x1a1f1fde3f280aa |+|
  done

private theorem cost_1_0 : Band 1 24 1 0 :=
  0x1c5f7895d317597 |+| 0x1c41a57bc566077 |+| 0x1c23d37b6705efc |+| 0x1c06017b08d55cd |+|
  0x1be82f7aaad44ea |+| 0x1bca5d7a4d02c53 |+| 0x1bac8b79ef60c08 |+| 0x1b8eb97991ee409 |+|
  0x1b70e77934ab456 |+| 0x1b531578d797cef |+| 0x1b3543787ab3dd4 |+| 0x1b1771781dff705 |+|
  0x1af99f77c17a882 |+| 0x1adbcd77652524b |+| 0x1abdfb7708ff460 |+| 0x1aa02976ad08ec1 |+|
  0x1a825776514216e |+| 0x1a648575f5aac67 |+| 0x1a46b3759a42fac |+| 0x1a28e1753f0ab3d |+|
  0x1a0b0f74e401f1a |+| 0x19ed3d748928b43 |+| 0x19cf6b742e7efb8 |+|
  done

private theorem cost_2_0 : Band 2 23 2 0 :=
  0x1bb5351d4e47799 |+| 0x1b976ad0b45f000 |+| 0x1b79a0841aa60b3 |+| 0x1b5bd637811c9b2 |+|
  0x1b3e0beae7c2afd |+| 0x1b20419e4e98494 |+| 0x1b027751b59d677 |+| 0x1ae4ad051cd20a6 |+|
  0x1ac6e2b88436321 |+| 0x1aa9186bebc9de8 |+| 0x1a8b4e1f538d0fb |+| 0x1a6d83d2bb7fc5a |+|
  0x1a4fb98623a2005 |+| 0x1a31ef398bf3bfc |+| 0x1a1424ecf47503f |+| 0x19f65aa05d25cce |+|
  0x19d89053c6061a9 |+| 0x19bac6072f15ed0 |+| 0x199cfbba9855443 |+| 0x197f316e01c4202 |+|
  0x196167216b6280d |+|
  done

private theorem cost_2_1 : Band 1 23 2 1 :=
  0x1def9dbe0a41a4b |+| 0x1dd1d3716f50ecf |+| 0x20885bc55b70b13 |+| 0x233ee41947bffa3 |+|
  0x25f56c6d343ec7f |+| 0x28abf4c120ed1a7 |+| 0x2b627d150dcaf1b |+| 0x2e190568fad84db |+|
  0x30cf8dbce8152e7 |+| 0x33861610d58193f |+| 0x363c9e64c31d7e3 |+| 0x38f326b8b0e8ed3 |+|
  0x3ba9af0c9ee3e0f |+| 0x3e6037608d0e597 |+| 0x4116bfb47b6856b |+| 0x43cd480869f1d8b |+|
  0x4683d05c58aadf7 |+| 0x493a58b047936af |+| 0x4bf0e10436ab7b3 |+| 0x4ea7695825f3103 |+|
  0x515df1ac156a29f |+| 0x54147a000510c87 |+|
  done

private theorem cost_3_0 : Band 3 21 3 0 :=
  0x1b0b89cd3b9f408 |+| 0x1aedc6bbae4bb8f |+| 0x1ad003aa2127b62 |+| 0x1ab240989433381 |+|
  0x1a947d87076e3ec |+| 0x1a76ba757ad8ca3 |+| 0x1a58f763ee72da6 |+| 0x1a3b3452623c6f5 |+|
  0x1a1d7140d635890 |+| 0x19ffae2f4a5e277 |+| 0x19e1eb1dbeb64aa |+| 0x19c4280c333df29 |+|
  0x19a664faa7f51f4 |+| 0x1988a1e91cdbd0b |+| 0x196aded791f206e |+| 0x194d1bc60737c1d |+|
  0x192f58b47cad018 |+| 0x191195a2f251c5f |+|
  done

private theorem cost_3_1 : Band 2 21 3 1 :=
  0x2b6b8d0cbbeb16b |+| 0x2b4dc95a3740c35 |+| 0x37c32eea7c09a81 |+| 0x4438947ac102119 |+|
  0x50adfa0b0629ffd |+| 0x5d235f9b4b8172d |+| 0x6998c52b91086a9 |+| 0x760e2abbd6bee71 |+|
  0x8283904c1ca4e85 |+| 0x8ef8f5dc62ba6e5 |+| 0x9b6e5b6ca8ff791 |+| 0xa7e3c0fcef74089 |+|
  0xb459268d36181cd |+| 0xc0ce8c1d7cebb5d |+| 0xcd43f1adc3eed39 |+| 0xd9b9573e0b21761 |+|
  0xe62ebcce52839d5 |+| 0xf2a4225e9a15495 |+| 0xff1987eee1d67a1 |+|
  done

private theorem cost_4_0 : Band 4 18 4 0 :=
  0x1a6199cc3be004d |+| 0x1a43df0f696a6b6 |+| 0x1a262452972456b |+| 0x1a086995c50dc6c |+|
  0x19eaaed8f326bb9 |+| 0x19ccf41c216f352 |+| 0x19af395f4fe7337 |+| 0x19917ea27e8eb68 |+|
  0x1973c3e5ad65be5 |+| 0x19560928dc6c4ae |+| 0x19384e6c0ba25c3 |+| 0x191a93af3b07f24 |+|
  0x18fcd8f26a9d0d1 |+| 0x18df1e359a61aca |+|
  done

private theorem cost_4_1 : Band 3 18 4 1 :=
  0x4346d533452e2b9 |+| 0x43291934851338b |+| 0x59add7a95eef311 |+| 0x7032961e38faae3 |+|
  0x86b754931335b01 |+| 0x9d3c1307eda036b |+| 0xb3c0d17cc83a421 |+| 0xca458ff1a303d23 |+|
  0xe0ca4e667dfce71 |+| 0xf74f0cdb592580b |+| 0x10dd3cb50347d9f1 |+| 0x1245889c51005423 |+|
  0x13add4839ebbc6a1 |+| 0x1516206aec7a316b |+| 0x167e6c523a3b9481 |+|
  done

private theorem cost_4_2 : Band 2 18 4 2 :=
  0x562a898935cf10b |+| 0x560ccea423e5579 |+| 0x55ef13bf121360d |+| 0x76d39e1b8c6d7dd |+|
  0x97b8287807b5329 |+| 0xb89cb2d483ea7f1 |+| 0xd9813d31010d635 |+| 0xfa65c78d7f1ddf5 |+|
  0x11b4a51e9fe1bf31 |+| 0x13c2edc467e079e9 |+| 0x15d1366a2fee0e1d |+| 0x17df7f0ff80a7bcd |+|
  0x19edc7b5c035c2f9 |+| 0x1bfc105b886fe3a1 |+| 0x1e0a590150b8ddc5 |+| 0x2018a1a71910b165 |+|
  done

private theorem cost_5_0 : Band 5 14 5 0 :=
  0x19a16e2cf0072ca |+| 0x1983bbc4d86f815 |+| 0x1966095cc1075ac |+| 0x194856f4a9ceb8f |+|
  0x192aa48c92c59be |+| 0x190cf2247bec039 |+| 0x18ef3fbc6541f00 |+| 0x18d18d544ec7613 |+|
  0x18b3daec387c572 |+|
  done

private theorem cost_5_1 : Band 4 14 5 1 :=
  0x65320571245f7f1 |+| 0x6514500c7a8af09 |+| 0x85a8664c3b31007 |+| 0xa63c7c8bfc06951 |+|
  0xc6d092cbbd0bae7 |+| 0xe764a90b7e404c9 |+| 0x107f8bf4b3fa46f7 |+| 0x1288cd58b0138171 |+|
  0x14920ebcac2fb437 |+| 0x169b5020a84edf49 |+|
  done

private theorem cost_5_2 : Band 3 14 5 2 :=
  0x9fb21537450a035 |+| 0x9f9460ec4966ae9 |+| 0x9f76aca14ddb1c3 |+| 0xd9310c70f589b13 |+|
  0x112eb6c409e25ddf |+| 0x14ca5cc1047afa27 |+| 0x186602bdff226feb |+| 0x1c01a8baf9d8bf2b |+|
  0x1f9d4eb7f49de7e7 |+| 0x2338f4b4ef71ea1f |+| 0x26d49ab1ea54c5d3 |+|
  done

private theorem cost_6_1 : Band 5 6 6 1 :=
  0x912c418df0aef57 |+|
  done

private theorem cost_6_2 : Band 4 6 6 2 :=
  0x103006c828eaae75 |+| 0x102e2bfeb5796f31 |+|
  done

private theorem cost_6_3 : Band 3 6 6 3 :=
  0x120440545b0e564c |+| 0x1202659c82802aa4 |+| 0x12008ae4a9f37b22 |+|
  done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 2798031357435233747 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · have hstop : b < 6 := hb
    omega
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Research6969.ProfileList
end Z6969Source2217

-- Source: ProximityPrize.SubmissionLower.ProfileProtocol
section Z6969Source2218
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

namespace Research6969.ProfileProtocol
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem
open FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
abbrev I := P3.I
abbrev K := P3.K
abbrev Words := P3.Words
abbrev node := P3.node
abbrev k := P3.k
open scoped NNReal

abbrev agreement := Profile.agreement
abbrev radiusNumerator := Profile.p
abbrev radiusDenominator := Profile.q
abbrev listCap := Profile.listCap
abbrev scalarCap := Profile.scalarCap
def queryRadius : ℝ≥0 := claimedRadius radiusNumerator radiusDenominator
def radius : ℝ := queryRadius
def BadFamily (u : Words) (Γ : Finset K) : Prop :=
  ∀ γ ∈ Γ, IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius

theorem agreement_of_threshold {s : ℕ}
    (hs : (Fintype.card I : ℝ) * (1-radius) ≤ s) : agreement ≤ s := by
  rw [IRSProfile.card_index] at hs
  exact Profile.threshold hs
theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 6970 := by
  simpa [queryRadius,claimedError] using Profile.score
theorem query_admissible : queryRadius ∈ Set.Ioo (0 : ℝ≥0) IRSProfile.minRelativeDistance := Profile.admissible
theorem scalar_projection_room : scalarCap + 1 < (0x7f000001 : ℕ) ^ 6 := by decide
theorem list_projection_room : (listCap + 1) ^ 2 < (0x7f000001 : ℕ) ^ 6 := by decide
theorem close_agreement_ge (f w : I → A16)
    (hd : (δᵣ(w,f) : ℝ) ≤ radius) : agreement ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius =
      1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w,f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (agreement_of_threshold hagree).trans hcard
theorem squared_lambda_le (hlist : CJ0.ScalarList agreement listCap) :
    Code.Lambda (squaredCode : Set (I → A16)) radius ≤ (listCap : ℕ∞) :=
  CJ0.squared_lambda_le hlist (Sol1.C64.native_field_card ▸ list_projection_room.le)
    radius close_agreement_ge
def nativeBadSlopes (U : Sol1.C64.NativePair) : Finset K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem native_cap_of_scalar_cap
    (hscalar : ∀ u Γ, BadFamily u Γ → Γ.card ≤ scalarCap) (U : Sol1.C64.NativePair) :
    (nativeBadSlopes U).card ≤ scalarCap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode
    (⊤ : ModuleCode I K K) radius scalarCap
    (by rw [Sol1.C64.native_field_card]; exact scalar_projection_room.le)
    (fun u _ Γ hΓ => hscalar u Γ hΓ) U (by simp) (nativeBadSlopes U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K)
    IRSProfile.code z U radius) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ
theorem mca_error_le_of_scalar_cap (hscalar : ∀ u Γ, BadFamily u Γ → Γ.card ≤ scalarCap) :
    mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
      (scalarCap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes U).card : ℝ) / Fintype.card K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((scalarCap : ℝ) / Fintype.card K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap_of_scalar_cap hscalar U)
        (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
theorem error_budget :
    (scalarCap + listCap) * 2 ^ 128 ≤ (0x7f000001 : ℕ) ^ 6 := Profile.field_budget
theorem gamma_error_le_of_scalar_cap (hlist : CJ0.ScalarList agreement listCap)
    (hscalar : ∀ u Γ, BadFamily u Γ → Γ.card ≤ scalarCap) :
    ToyProblem.certifiedGammaError IRSProfile.code queryRadius ≤ reductionTarget := by
  have hNat := ENat.toNat_le_of_le_natCast (squared_lambda_le hlist)
  have hList :
      ((Code.Lambda (squaredCode : Set (I → A16)) radius).toNat : ENNReal) /
        (Fintype.card K : ENNReal) ≤ (listCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((scalarCap + listCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast (Sol1.C64.native_field_card ▸ error_budget :
      (scalarCap + listCap) * 2 ^ 128 ≤ Fintype.card K)
  have hENN : ((scalarCap + listCap : ℕ) : ENNReal) / Fintype.card K ≤
      (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
  calc
    _ ≤ (scalarCap : ENNReal) / Fintype.card K + (listCap : ENNReal) / Fintype.card K :=
      add_le_add (mca_error_le_of_scalar_cap hscalar) hList
    _ = ((scalarCap + listCap : ℕ) : ENNReal) / Fintype.card K := by
      rw [← ENNReal.add_div, Nat.cast_add]
    _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
    _ = (reductionTarget : ENNReal) := by
      norm_num [reductionTarget, ProximityGap.prizeThreshold]
theorem protocol_claim_of_scalar_cap (hlist : CJ0.ScalarList agreement listCap)
    (hscalar : ∀ u Γ, BadFamily u Γ → Γ.card ≤ scalarCap) :
    ProtocolClaim 6970 radiusNumerator radiusDenominator where
  admissible := query_admissible
  reduction := gamma_error_le_of_scalar_cap hlist hscalar
  score := query_score

/-- The list bound and the uniform bound on bad slopes suffice for the soundness claim. -/
theorem of_bad_slopes (hlist : CJ0.ScalarList agreement listCap)
    (bound : ∀ (u : Words) (Γ : Finset K),
    (∀ γ ∈ Γ, Principal.BadSlope node (u 0) (u 1) k agreement γ) → Γ.card ≤ scalarCap) :
    ProtocolClaim 6970 radiusNumerator radiusDenominator := by
  apply protocol_claim_of_scalar_cap hlist
  intro u Γ hΓ
  apply bound u Γ
  intro γ hγ
  let : NeZero k := ⟨by decide⟩
  exact Principal.isMCA_implies_badSlope node u k agreement radius
    (fun _ h => agreement_of_threshold h) γ (hΓ γ hγ)


theorem bad_mark (u : Words) (γ : K)
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Nonempty (P1.BadMarkAt agreement u γ) := by
  let : NeZero k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope node u k agreement radius
      (fun _ h => agreement_of_threshold h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩

theorem anchored_list_count (hlist : CJ0.ScalarList agreement listCap)
    {u deleted} (M : P1.ModelAt Profile.heightCap u deleted) (Γ : Finset K)
    (F : P1.FamilyAt agreement M Γ) (hw : M.overhead ≤ 0) :
    Γ.card ≤ listCap :=
  P1.anchored_list_count hlist M Γ F hw

end
end Research6969.ProfileProtocol
end Z6969Source2218

-- Source: ProximityPrize.SubmissionLower.ProfileListAssembly
section Z6969Source2219
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

open P6_8 (FactorCharts)

open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
namespace Research6969.ProfileList
noncomputable section
open i4 MvPolynomial Finset Filter
open P5_8 (Jn Equation ProperCharts caps smallCaps donorCaps chartCaps properDegree componentCap)
open P5_8_5
open scoped BigOperators Polynomial
open P5_8_5 (cp0)
open P5_8_5 (within mix_mono mix_symm jetCaps_ok repair_ok bct floor_mix)
open qTS2oyd (addCaps jetCaps_mul)
open i4 (aTZ)
private theorem image_slope {L R:BL 2} (hL:L≠0) (hR:R≠0)
    (hrel :IsRelPrime L R) (F:ProperCharts L R)
    (hd : ∀ i,(affineHilbertPolynomial (F.ideal i)).natDegree=1) :
    (∑ i,affineDegree (F.ideal i))≤ mix (jetCaps L) (jetCaps R) chartCaps := by
  obtain ⟨shift,hshift⟩:=qIWmIFe.proof F
  obtain ⟨hu₁,hu₂,hu₃⟩:=A9
  have hu:=(tendsto_add_atTop_nat shift).eventually
    (qTS2oyd.proof L R hL hR hrel chartCaps hu₁ hu₂ hu₃)
  have he : ∀ᶠ m:ℕ in atTop,∀ i:Fin F.count,
      (affineHilbertPolynomial (F.ideal i)).eval (m:ℚ) =
        (affineHilbertFunction (F.ideal i) m:ℚ) :=
    eventually_all.mpr fun i=>eventually_eval_affineHilbertPolynomial (F.ideal i)
  let s := ∑ i,affineDegree (F.ideal i)
  let t := ∑ i,(affineHilbertPolynomial (F.ideal i)).coeff 0
  let M:=mix (jetCaps L) (jetCaps R) chartCaps
  let B:=boxDifference chartCaps (jetCaps L) (jetCaps R) 0
  have hle : ∀ᶠ m:ℕ in atTop,s*(m:ℚ)+t≤M*(m:ℚ)+(M*shift+B) := by
    filter_upwards [he,hu] with m hm hq
    have hs :s*(m:ℚ)+t=(∑ i,affineHilbertFunction (F.ideal i) m:ℕ) := by
      rw [Nat.cast_sum,zkq,← zfW]
      exact Finset.sum_congr rfl fun i _=>(linear_eval _ (hd i) _).symm.trans (hm i)
    rw [hs]
    refine ((Nat.cast_le (α:=ℚ)).mpr (hshift m)).trans ?_
    rw [boxDifference_linear,Nat.cast_add,mul_add,add_assoc] at hq
    exact hq
  exact cp0 hle
private def sumCaps {ι:Type*} (s :zJe ι) (a :ι→Jn) :Jn :=
  ⟨∑ i∈s,(a i).B,∑ i∈s,(a i).J,∑ i∈s,(a i).C⟩
private theorem eOT {ι:Type*} (s :zJe ι) (p:ι→BL 2)
    (h: (∏ i∈s,p i)≠0) :jetCaps (∏ i∈s,p i)=sumCaps s (jetCaps ∘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [jetCaps,sumCaps]
    rw [← MvPolynomial.C_1,weightedTotalDegree_C]
  | insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rw [jetCaps_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),ih (right_ne_zero_of_mul h)]
    simp [sumCaps,addCaps,hi]
private theorem sum_mix {ι:Type*} (s :zJe ι) (a :ι→Jn) (b u:Jn) :
    (∑ i∈s,mix (a i) b u)=mix (sumCaps s a) b u:= by
  simp only [mix,sumCaps,Nat.cast_sum,zkq,zfW]
private theorem caps_mono {L R:BL 2} (h:L∣R) (hR:R≠0) :
    within (jetCaps L) (jetCaps R) := by
  obtain ⟨V,rfl⟩:=h
  rw [jetCaps_mul (left_ne_zero_of_mul hR) (right_ne_zero_of_mul hR)]
  exact ⟨z8K ..,z8K ..,z8K ..⟩
private theorem left_ne {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w) :
    d.left≠0:= by
  apply apQ.b6j
  rw [d.azo] at hQ
  exact right_ne_zero_of_mul hQ
theorem ePy {Q:Equation} {w:Node→K} (hQ:Q≠0) (d:Companion Q w)
    {F:FactorCharts d.left d.right} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w)
    (hcover : ∀ f∈T,∃ i j,Gp f∈(F.charts i).image j) :
    gap A*T.card≤ offCommonFee (caps d.common) := by
  classical
  let p (i:Fin F.count) :=apQ.initial (F.factor i)
  have hL:=left_ne hQ d
  have hdvd (i:Fin F.count) :p i∣d.left :=
    (dvd_prod_of_mem p (mem_univ i)).trans F.bKQ
  have hn (i:Fin F.count) :p i≠0:=ne_zero_of_dvd_ne_zero hL (hdvd i)
  have hrel (i:Fin F.count) :IsRelPrime (p i) d.right:=d.coprime.of_dvd_left (hdvd i)
  let I:=Σ i:Fin F.count,Fin (F.charts i).count
  let C (i:I) :=(F.charts i.1).ideal i.2
  have dim (i:I) : (affineHilbertPolynomial (C i)).natDegree=1 :=
    (enK (F.charts i.1) i.2).2.trans
      (dOy (hn i.1) (hrel i.1) ((F.charts i.1).minimal i.2))
  let a :=(smallCaps.wD (caps d.common)).repair
  let b:=(donorCaps.wD (caps d.common)).repair
  have hs :jetCaps (∏ i,p i)=sumCaps univ (jetCaps ∘ p) :=
    eOT _ _ (ne_zero_of_dvd_ne_zero hL F.bKQ)
  have ha :within (sumCaps univ (jetCaps ∘ p)) a := by
    rw [← hs]
    exact ⟨(caps_mono F.bKQ hL).1.trans (aFz.aIz.mp d.left_band).1,
      (caps_mono F.bKQ hL).2.1.trans (aFz.aIz.mp d.left_band).2.1,
      (caps_mono F.bKQ hL).2.2.trans (aFz.aIz.mp d.left_band).2.2⟩
  have hb:within (jetCaps d.right) b:=aFz.aIz.mp d.right_band
  have hcount:zhP I≤ componentCap (caps d.common) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ i,(p i).totalDegree*d.right.totalDegree :=
        sum_le_sum fun i _=>component_count (hn i) (hrel i) (F.charts i)
      _=(sumCaps univ (jetCaps ∘ p)).B*(jetCaps d.right).B :=
        (zkq ..).symm
      _≤_:=Nat.mul_le_mul (ha.1.trans (by rfl)) (hb.1.trans (by rfl))
  have hdeg: (∑ i,affineDegree (C i))≤(properDegree (caps d.common) :ℚ) := by
    have hsum: (∑ i,affineDegree (C i))≤ mix a b chartCaps := by
      obtain ⟨_,hc,hj⟩:=A9
      have h₁:=mix_mono ha (jetCaps_ok d.right) hc.le hj.le
      have h₂:mix (jetCaps d.right) a chartCaps≤ mix b a chartCaps :=
        mix_mono hb (repair_ok (smallCaps.wD (caps d.common))) hc.le hj.le
      rw [mix_symm (jetCaps d.right) a,mix_symm b a] at h₂
      calc
        _ = ∑ i,∑ j,affineDegree (C ⟨i,j⟩) :=Fintype.sum_sigma _
        _ ≤ ∑ i,mix (jetCaps (p i)) (jetCaps d.right) chartCaps :=
          sum_le_sum fun i _=>image_slope (hn i) d.right_ne (hrel i) (F.charts i) (fun j=>dim ⟨i,j⟩)
        _=mix (sumCaps univ (jetCaps ∘ p)) (jetCaps d.right) chartCaps :=
          sum_mix _ (jetCaps ∘ p) _ _
        _≤_:=h₁.trans h₂
    choose z hz using fun i:I=>linear_degree_integral (C i) (dim i)
    have hint : (∑ i,affineDegree (C i))=((∑ i,z i:ℤ) :ℚ) := by simp [hz,Int.cast_sum]
    have hfloor :=(Int.floor_mono hsum).trans_eq (floor_mix a b chartCaps (repair_ok _) (repair_ok _) bct)
    rw [hint,Int.floor_intCast] at hfloor
    rw [hint]
    exact_mod_cast hfloor
  let part (i:I) :=T.filter fun f=>Gp f∈(F.charts i.1).image i.2
  have hc:T.card ≤ ∑ i,(part i).card:= by
    apply (card_le_card (t:=univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i,j,hij⟩:=hcover f hf
    exact mem_biUnion.mpr ⟨⟨i,j⟩,mem_univ _,mem_filter.mpr ⟨hf,hij⟩⟩
  have hp (i:I) : (gap A:ℚ)*(part i).card≤(errors A:ℚ)*affineDegree (C i)+gap A :=
    (aTZ (T:=part i) (fun _ hf=>ht (mem_filter.mp hf).1) agreement_ok
      (enK (F.charts i.1) i.2).1 (dim i)
      (fun _ hf=>zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2)).1
  have hq: (T.card:ℚ) ≤ ∑ i,((part i).card:ℚ) := by exact_mod_cast hc
  have hbill: (gap A:ℚ)*T.card≤(errors A:ℚ)*properDegree (caps d.common) +
      gap A*componentCap (caps d.common) := calc
    _≤(gap A:ℚ) * ∑ i,((part i).card:ℚ) :=mul_le_mul_of_nonneg_left hq (zqJ _)
    _ = ∑ i,(gap A:ℚ)*(part i).card:=mul_sum ..
    _≤_:=sum_le_sum fun i _=>hp i
    _=(errors A:ℚ)*(∑ i,affineDegree (C i))+gap A*zhP I:= by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_comm (zhP I:ℚ)]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hdeg (zqJ _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (zqJ _))
  unfold offCommonFee
  exact_mod_cast hbill
end
end Research6969.ProfileList
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace Research6969.ProfileList
noncomputable section
open i4 apQ MvPolynomial PolynomialDifferential UniqueFactorizationMonoid
open P5_8 (small small_shape ProperCharts chartOpen ke)
open scoped Polynomial BigOperators
open cxa (cVd cfE)
local instance :StrongNormalizationMonoid Equation :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
private theorem charts (G:Equation) (R:BL 2) (hG:ato small G) :
    ∃ F:ProperCharts (initial G) R,∀ f :(Polynomial K),f.degree<k →
      differentialSpecialization G f=0 →
      differentialSpecialization (separant G (zym 2)) f≠0 →
      zY9 (ahT f) R=0 → ∃ j,Gp f∈F.image j:= by
  classical
  let S:=(ke (initial G) R).minimalPrimesFinset.filter fun J=>T4 G∉J
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  have he (i:Fin S.card) :=Finset.mem_filter.mp (e i).property
  have hm (i:Fin S.card) : (e i).val∈(ke (initial G) R).minimalPrimes :=
    Ideal.mem_minimalPrimesFinset.mp (he i).1
  let F:ProperCharts (initial G) R := {
    count:=S.card
    component:= fun i=>(e i).val
    distinct :=Subtype.val_injective.comp e.injective
    minimal:=hm
    bY:= fun _=>bY G (initial G)
    den_reg:= fun i h=>(he i).2 ((hm i).isPrime.mem_of_pow_mem t h)
    bands := fun _=> by
      simp only [bY]
      exact ⟨b0p hG,fun j =>
        eFC (G:=G) small_shape hG (cxb.proof small small_shape G hG) j⟩
    recover := fun _ x hx j=>a2o G (initial G) x (fun hz=>hx.2 (by
      change zY9 x (T4 G^t)=0
      rw [map_pow,hz,zero_pow (by decide :t≠0)])) j }
  refine ⟨F,?_⟩
  intro f hf hroot hsep hR
  let ev :=zY9 (ahT f)
  have hL:ev (initial G)=0:= by rw [bHS,hroot,map_zero]
  have hS:ev (T4 G)≠0:= by
    rw [eom]
    exact (map_ne_zero_iff RG bch).mpr hsep
  have hcut:ke (initial G) R≤RingHom.ker ev := by
    simp only [ke,Ideal.span_insert,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hL,hR⟩
  let: (RingHom.ker ev).IsPrime :=RingHom.ker_isPrime ev
  obtain ⟨J,hJ,hpoint⟩:=Ideal.exists_minimalPrimes_le hcut
  let v : ↥S:=⟨J,Finset.mem_filter.mpr
    ⟨Ideal.mem_minimalPrimesFinset.mpr hJ,fun h=>hS (hpoint h)⟩⟩
  let i:=e.symm v
  refine ⟨i,ahT f,?_,dIj G (initial G) f hf hroot hS⟩
  change ahT f∈chartOpen (e i).val (bY G (initial G))
  rw [e.apply_symm_apply v]
  exact ⟨fun _ h=>hpoint h,by
    change ev (T4 G^t)≠0
    rw [map_pow]
    exact pow_ne_zero _ hS⟩
theorem factor_charts {w:Node→K} {Q:Equation} (hQ:ato small Q)
    (d:Companion Q w) :
    ∃ F:FactorCharts d.left d.right,
      ∀ f∈close A w,ae8 Q f→differentialSpecialization d.common f≠0 →
        ∃ i j,Gp f∈(F.charts i).image j:= by
  classical
  have hLn:d.leftNative≠0:= fun h =>
    hQ.1 (d.azo.trans (by rw [h,mul_zero]))
  have hLQ:d.leftNative∣Q:=⟨d.jO,d.azo.trans (mul_comm _ _)⟩
  let S:=(normalizedFactors d.leftNative).toFinset
  let e :Fin S.card ≃ ↥S:=(zFl (Fintype.card_coe S)).symm
  let G (i:Fin S.card) :=(e i).val
  have hG (i:Fin S.card) :ato small (G i) :=
    eHq hQ ((dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (e i).property)).trans hLQ)
  choose C hC using fun i=>charts (G i) d.right (hG i)
  have hprod: (∏ i,initial (G i))∣d.left:= by
    have hs : (∏ g∈S,g)∣d.leftNative :=
      (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hLn).dvd
    have hm:=map_dvd cVd hs
    rw [map_prod] at hm
    change (∏ g∈S,initial g)∣d.left at hm
    have he : (∏ i,initial (G i)) = ∏ g∈S,initial g :=
      (e.prod_comp (fun g : ↥S=>initial g.val)).trans (Finset.prod_coe_sort S initial)
    rwa [he]
  refine ⟨⟨S.card,G,hprod,C⟩,?_⟩
  intro f hf hr ho
  obtain ⟨g,hgi,hgd,hgr,hgs⟩:=hr
  have hgL:g∣d.leftNative := by
    rw [d.azo] at hgd
    rcases hgi.prime.dvd_mul.mp hgd with h | h
    · obtain ⟨l,hl⟩:=d.removed_support
      have hz :=map_dvd (zY9 (ahT f)) ((map_dvd cVd h).trans hl)
      change zY9 (ahT f) (initial g) ∣
        zY9 (ahT f) (initial d.common^l) at hz
      rw [bHS,hgr,map_zero,zero_dvd_iff,map_pow,bHS] at hz
      exact (pow_ne_zero l ((map_ne_zero_iff RG bch).mpr ho) hz).elim
    · exact h
  obtain ⟨g',hmem,hassoc⟩:=exists_mem_normalizedFactors_of_dvd hLn hgi hgL
  obtain ⟨hroot,hsep⟩:=cfE hassoc hgr hgs
  let v : ↥S:=⟨g',Multiset.mem_toFinset.mpr hmem⟩
  let i:=e.symm v
  have hi:G i=g' := congrArg Subtype.val (e.apply_symm_apply v)
  obtain ⟨j,hj⟩:=hC i f hf.1 (by rwa [hi]) (by rwa [hi]) (d.roots f hf ho).2
  exact ⟨i,j,hj⟩
end
end Research6969.ProfileList
end
section
set_option autoImplicit true
namespace Research6969.ProfileList
noncomputable section
open i4 Finset PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps tariffShape)
open scoped Polynomial BigOperators
private theorem add_tail (h:ℕ) :h+h*(h-1)=h^2 := by
  cases h with
  | zero=>rfl
  | succ h=>rw [Nat.succ_sub_one]; ring
private theorem first_order {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:DifferentialPolynomial K 1}
    (hq:bRZ s Q) (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤lowFee s := by
  classical
  let U:=T.filter (ae8 Q)
  let V:=T.filter fun f => ¬ ae8 Q f
  obtain ⟨F,hF,hcov⟩:=byX.proof s hs Q hq
  have hcap:=cOg (T:=U) (fun _ hf=>ht (mem_filter.mp hf).1) ha (Or.inl rfl)
    F (cxe.proof s hs F hF) (fun f hf =>
      hcov f (ht (mem_filter.mp hf).1).1 (mem_filter.mp hf).2)
  have hU:gap A*U.card≤errors A*R₁ s+gap A*F.count:= by
    have hcast:gap A*U.card≤errors A*(1*R₁ s)+gap A*F.count:= by
      exact_mod_cast hcap
    simpa only [one_mul] using hcast
  obtain ⟨G,hG,hd,htail⟩:=cxf.proof s hs Q hq
  have hV:V.card≤H s*(H s-1) := by
    apply (Polynomial.card_le_degree_of_subset_roots (p:=G) ?_).trans hd
    intro f hf
    obtain ⟨hfT,hsing⟩:=mem_filter.mp (show f∈V from hf)
    exact (Polynomial.mem_roots hG).mpr (htail f (ht hfT).1 (hroot f hfT) hsing)
  have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
  calc
    gap A*T.card=gap A*U.card+gap A*V.card:= by rw [← zws,hsizes]
    _≤(errors A*R₁ s+gap A*H s)+gap A*(H s*(H s-1)) :=
      z9f (hU.trans (z3b (zBI _ hF.count) _))
        (zBI _ hV)
    _=lowFee s := by rw [lowFee,add_assoc,← zws,add_tail]
theorem nonregular_count {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q)
    (hroot : ∀ f∈T,differentialSpecialization Q f=0 ∧ ¬ ae8 Q f) :
    gap A*T.card≤lowFee s := by
  obtain ⟨Q₁,hQ₁,hᵣ⟩:=a9N.proof s hs Q hq
  exact first_order hs ht ha hQ₁ (fun f hf=>hᵣ f (ht hf).1 (hroot f hf).1 (hroot f hf).2)
private theorem ceY {s :Source} (hs :Rz s) {w:Node→K} {T:zJe (Polynomial K)}
    (ht: (T:Set (Polynomial K))⊆close A w) (ha :aRk A) {Q:Equation}
    (hq:ato s Q) (hreg : ∀ f∈T,ae8 Q f) :
    gap A*T.card≤ regularFee s := by
  obtain ⟨F,hF,hcov⟩:=apQ.of_children cxa.proof cxb.proof s hs Q hq
  have hcap:=cOg ht ha (Or.inr rfl) F
    (aFz.of_children cxc.proof cxd.proof s hs F hF)
    (fun f hf=>hcov f (ht hf).1 (hreg f hf))
  have hcast:gap A*T.card≤errors A*(2*R₂ s)+gap A*F.count:= by
    exact_mod_cast hcap
  exact hcast.trans (z3b (zBI _ hF.count) _)
private theorem tariff_shape {a :Jn} (ha :Allocation a) :Rz (tariffShape a) := by
  obtain ⟨hB,hJ,_,_,hc,_,_⟩:=ha
  have hbound:max 2 (max a.B a.J)≤84:= by omega
  have hchar :max N (84*(84-1))<p:= by decide
  refine ⟨Nat.zero_lt_one,?_,?_,?_,?_,?_,?_⟩
  · change 0< max 1 a.C
    omega
  · change 2*max 1 a.C≤ max 2 a.J
    omega
  · change max 2 a.J≤ max 2 (max a.B a.J)
    omega
  · exact (max_le_max le_rfl (Nat.mul_le_mul hbound (Nat.sub_le_sub_right hbound 1))).trans_lt hchar
  · intro j hj
    simp [tariffShape] at hj
  · intro j hj _
    simp [tariffShape] at hj
private theorem no_regular_of_zero_top {Q:Equation} (hQ:Q≠0) (hz : (caps Q).C=0)
    (f :(Polynomial K)) : ¬ ae8 Q f := by
  rintro ⟨G,_,hd,_,hs⟩
  have htop:=weightedTotalDegree_le_of_dvd (Pi.single (some (zym 2)) 1) hd hQ
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle] at htop
  change Q.degreeOf (some (zym 2))=0 at hz
  rw [hz] at htop
  change differentialSpecialization (pderiv (some (zym 2)) G) f≠0 at hs
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero htop)] at hs
  exact hs (map_zero (differentialSpecializationHom f))
theorem common_count {w:Node→K} {T:zJe (Polynomial K)} (ht: (T:Set (Polynomial K))⊆close A w)
    (ha :aRk A) {Q:Equation} (hq:Q≠0) (halloc:Allocation (caps Q))
    (hroot : ∀ f∈T,differentialSpecialization Q f=0) :
    gap A*T.card≤ commonFee (caps Q) := by
  classical
  let a :=caps Q
  let s :=tariffShape a
  have hshape :Rz s :=tariff_shape halloc
  have horder :ato s Q:= by
    refine ⟨hq,?_,?_,?_⟩
    · change a.B≤ max 2 (max a.B a.J)
      omega
    · exact le_max_right 2 a.J
    · exact le_max_right 1 a.C
  by_cases hz :a.C=0
  · rw [commonFee,ite_eq_left hz,add_zero]
    exact nonregular_count hshape ht ha horder
      (fun f hf=>⟨hroot f hf,no_regular_of_zero_top hq hz f⟩)
  · let U:=T.filter (ae8 Q)
    let V:=T.filter fun f => ¬ ae8 Q f
    have hU:=ceY (T:=U) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun _ hf=>(mem_filter.mp hf).2)
    have hV:=nonregular_count (T:=V) hshape (fun _ hf=>ht (mem_filter.mp hf).1) ha horder
      (fun f hf=>⟨hroot f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
    have hsizes :U.card+V.card=T.card:=card_filter_add_card_filter_not ..
    rw [← hsizes,zws,commonFee,ite_eq_right hz,add_comm (lowFee s)]
    exact z9f hU hV
end
end Research6969.ProfileList
end
section
set_option autoImplicit true
namespace Research6969.ProfileList
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation small small_shape)
open scoped Polynomial
theorem scalar_list : CJ0.ScalarList A Profile.listCap := by
  change i4.axW A Profile.listCap
  classical
  intro w
  have hfin: (close A w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k≤A from agreement_ok.gt_degree)
  obtain ⟨Q,hQ,hroot⟩:=small_equation w
  obtain ⟨d⟩ := companion_exists w Q hQ hroot
  obtain ⟨F,hF⟩:=factor_charts hQ d
  let T:=hfin.toFinset
  let commonMarks :=T.filter fun f=>differentialSpecialization d.common f=0
  let offCommon :=T.filter fun f=>differentialSpecialization d.common f≠0
  let U:=offCommon.filter (ae8 Q)
  let V:=offCommon.filter fun f => ¬ ae8 Q f
  have ht (f :(Polynomial K)) (hf :f∈T) :f∈close A w:=hfin.mem_toFinset.mp hf
  have hs (f :(Polynomial K)) (hf :f∈offCommon) :f∈close A w:=ht f (mem_filter.mp hf).1
  have hz :=common_count (T:=commonMarks) (fun f hf=>ht f (mem_filter.mp hf).1) agreement_ok
    d.common_ne d.allocation (fun _ hf=>(mem_filter.mp hf).2)
  have hu:=ePy hQ.1 d (F:=F) (T:=U) (fun f hf=>hs f (mem_filter.mp hf).1)
    (fun f hf=>hF f (hs f (mem_filter.mp hf).1) (mem_filter.mp hf).2
      (mem_filter.mp (mem_filter.mp hf).1).2)
  have hv :=nonregular_count (T:=V) small_shape (fun f hf=>hs f (mem_filter.mp hf).1)
    agreement_ok hQ (fun f hf=>⟨hroot f (hs f (mem_filter.mp hf).1),(mem_filter.mp hf).2⟩)
  have hzs :commonMarks.card+offCommon.card=T.card:=card_filter_add_card_filter_not ..
  have huv :U.card+V.card=offCommon.card:=card_filter_add_card_filter_not ..
  have hcard:gap A*T.card<gap A*(Profile.listCap+1):= by
    rw [← hzs,← huv,← add_assoc,zws,zws]
    exact (z9f (z9f hz hu) hv).trans_lt (list_tariff _ d.allocation.capacity d.allocation.top_index
      d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin,by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A) (Nat.succ_le_of_lt h))) hcard⟩
end
end Research6969.ProfileList
end


namespace Research6969.ProfileProtocol

open FrobeniusLocator ProximityPrize.Benchmark



end Research6969.ProfileProtocol
end Z6969Source2219

-- Source: ProximityPrize.SubmissionLower.ProfileFrontMain
section Z6969Source2220
set_option autoImplicit true
-- merged module Front6969Rank2
section Merged_Front6969Rank2

-- merged module R6960Front6969Params
section Merged_R6960Front6969Params

set_option Elab.async false
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Front6969
noncomputable section
open Polynomial Matrix CoreDefinitions Code FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators NNReal
export P0 (K I Words node p blockLength k Frac Bivar TypeAtMostOne coefficientBlocks
  extendSeed IsCommonGCD atSlope seed liftX twist amplitudeDegree sixNorm columnRank
  threeU threeV sameDirection relationOn)
abbrev Rung := P1.Rung
abbrev target : Rung := ⟨179730, 2899720025701049676, 9223372036854649837, 2313, 274923225257710564, 57502853684523⟩
abbrev agreement := target.agreement
abbrev radiusNumerator := target.numerator
abbrev radiusDenominator := target.denominator
abbrev lowCutoff : ℤ := target.lowEnd
abbrev scalarCap := target.mcaBound
abbrev listCap := target.listBound
abbrev t : ℕ := blockLength - agreement
abbrev L : ℕ := agreement - k
abbrev heightCap : ℕ := t + 1 - L - 2
abbrev rankFee : ℕ := 71921995694573
abbrev anchorFee : ℕ := 71921995975571
abbrev budget : ℕ := 274980728111395087
def queryRadius : ℝ≥0 := claimedRadius radiusNumerator radiusDenominator
def radius : ℝ := queryRadius
def BadFamily (u : Words) (Γ : Finset K) : Prop :=
  ∀ γ ∈ Γ, IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius
abbrev BadMarkAt := P1.BadMarkAt
abbrev BadMark := BadMarkAt agreement
def ordinary (u : Words) := hankel node (u 0) (u 1) L t
def twoBlock (u : Words) := stacked p node (u 0) (u 1) L t
def firstRank (u : Words) := GenericLayer.genericRank (ordinary u)
def stackRank (u : Words) := GenericLayer.genericRank (twoBlock u)
def nullity (u : Words) := GenericLayer.genericNullity (twoBlock u)
def Normal (u : Words) (γ : K) : Prop :=
  ((twoBlock u).map (evalRingHom γ)).rank = stackRank u
def normalSlopes (u : Words) (Γ : Finset K) : Finset K := by
  classical exact Γ.filter (Normal u)
def abnormalSlopes (u : Words) (Γ : Finset K) : Finset K := by
  classical exact Γ.filter (fun γ => ¬ Normal u γ)
def HomogeneousPrincipal (u : Words) : Prop :=
  ∃ (a : ℕ) (g : (Polynomial Frac)), g ≠ 0 ∧ g.natDegree ≤ a ∧ a ≤ t ∧
    ∀ P : (Polynomial Frac), P.natDegree ≤ t →
      (((twoBlock u).map (algebraMap (Polynomial K) Frac)).mulVec (fun i => P.coeff i.val) = 0 ↔
        ∃ Q : (Polynomial Frac), Q.natDegree ≤ t - a ∧ P = g * Q)
abbrev coefficientStack (u : Words) := coefficientBlocks p node (u 0) (u 1) L t
def ConstantKernel (u : Words) : Prop :=
  stackRank u = (coefficientStack u).rank
def FrontRemainder (u : Words) : Prop :=
  2 ≤ nullity u ∧ firstRank u = L ∧ ¬ TypeAtMostOne u ∧
    ¬ HomogeneousPrincipal u ∧ ¬ ConstantKernel u
structure TwoActive (u : Words) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a ≤ b
  active : b ≤ t
  inactive : t < c
  top : c ≤ k
  degreeSum : a + b + c = 2 * k + 2
  nullitySum : nullity u + a + b = 2 * (t + 1)
  level : Strata.HasLevelHilbertFunction
    (fun s j => algebraMap (Polynomial K) Frac (Principal.parameterSyndromes p node (u 0) (u 1) s j))
    k a b c
def TwoActive.height {u : Words} (T : TwoActive u) := (k + 1) - T.c
abbrev Relation {u : Words} (T : TwoActive u) :=
  Strata.PolynomialRelationCertificate p node (u 0) (u 1) k T.height
def leftU {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (0, j))
def leftV {u : Words} {T : TwoActive u} (R : Relation T) : Bivar :=
  Principal.assemble (fun j => R.coefficients (1, j))
def fixedNodes {u : Words} {T : TwoActive u} (R : Relation T) : Finset I := by
  classical
  exact Finset.univ.filter fun i =>
    (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0
def FixedLeftGCD {u : Words} {T : TwoActive u} (R : Relation T) : Prop :=
  ∃ G : (Polynomial K), IsCommonGCD (G.map (algebraMap K Frac))
    (extendSeed (leftU R)) (extendSeed (leftV R))
def MovingGCD {u : Words} {T : TwoActive u} (R : Relation T) : Prop :=
  ¬ FixedLeftGCD R ∧ ∃ G : (Polynomial Frac), G ≠ 0 ∧ G ∣ extendSeed (leftU R) ∧
    G ∣ extendSeed (leftV R) ∧ (fixedNodes R).card < G.natDegree
def InvalidLeft {u : Words} {T : TwoActive u} (R : Relation T) : Prop :=
  max (leftU R).natDegree (leftV R).natDegree < T.height ∨
    ∃ G : (Polynomial K), G ≠ 0 ∧ G.map Polynomial.C ∣ leftU R ∧ G.map Polynomial.C ∣ leftV R ∧
      ¬ G ∣ locator node Finset.univ
structure SaturatedAt {u : Words} {T : TwoActive u} (R : Relation T)
    {γ : K} (M : BadMark u γ) : Prop where
  U_ne : atSlope (leftU R) γ ≠ 0
  V_ne : atSlope (leftV R) γ ≠ 0
  degree_eq : max (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree =
    T.height
  gcd_errors : ∃ errors : Finset I,
    (∀ i ∈ errors, M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i) ∧
    IsCommonGCD (locator node errors) (atSlope (leftU R) γ) (atSlope (leftV R) γ)
  fixed_errors : ∀ i ∈ fixedNodes R, M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
  valid : ¬ InvalidLeft R
def NormalSaturation {u : Words} {T : TwoActive u} (R : Relation T) : Prop :=
  ∀ γ, Normal u γ → ∀ M : BadMark u γ, SaturatedAt R M
structure Reduction (u : Words) (T : TwoActive u) (R : Relation T) where
  U : Bivar
  V : Bivar
  output : Bivar
  height : ℕ
  height_eq : height + (fixedNodes R).card = T.height
  max_degree : max U.natDegree V.natDegree = height
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  coprime : IsCoprime (extendSeed U) (extendSeed V)
  U_factor : leftU R = liftX (locator node (fixedNodes R)) * U
  V_factor : leftV R = liftX (locator node (fixedNodes R)) * V
  output_factor : R.output = liftX (locator node (fixedNodes R)) * output
  output_degree : output.degree < (k + height : ℕ)
  deleted_error : ∀ γ, Normal u γ → ∀ M : BadMark u γ, ∀ i ∈ fixedNodes R,
    M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i
structure RankThree (u : Words) (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) where
  rank_eq : columnRank D.U D.V = 3
  α : Fin 2 → (Polynomial K)
  β : Fin 2 → (Polynomial K)
  a : (Polynomial K)
  b : (Polynomial K)
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  α_primitive : IsCoprime (α 0) (α 1)
  β_primitive : IsCoprime (β 0) (β 1)
  first_degree : a.natDegree + amplitudeDegree (β 0) (β 1) ≤ D.height
  second_degree : b.natDegree + amplitudeDegree (α 0) (α 1) ≤ D.height
  same_direction : sameDirection D.U D.V (threeU a β) (threeV b α)
  output : Bivar
  output_degree : output.degree < (k + D.height : ℕ)
  nodes : relationOn u (fixedNodes R) (threeU a β) (threeV b α) output
def Parallel {u T R D} (B : RankThree u T R D) : Prop :=
  B.α = B.β
def Nonparallel {u T R D} (B : RankThree u T R D) : Prop :=
  B.α 0 * B.β 1 - B.α 1 * B.β 0 ≠ 0
def UnitNorm {u T R D} (B : RankThree u T R D) : Prop :=
  sixNorm B.a = sixNorm B.b
abbrev ModelAt := P1.ModelAt
abbrev MarkAt := @P1.MarkAt
abbrev FamilyAt := @P1.FamilyAt
abbrev ModelAt.overhead := @P1.ModelAt.overhead
abbrev ModelAt.label := @P1.ModelAt.label
abbrev ModelAt.amplitude := @P1.ModelAt.amplitude
abbrev ModelAt.decoder := @P1.ModelAt.decoder
abbrev AnchorModel := ModelAt heightCap
abbrev AnchorMark {u deleted} (M : AnchorModel u deleted) := MarkAt (A := agreement) M
abbrev AnchoredFamily {u deleted} (M : AnchorModel u deleted) := FamilyAt agreement M
abbrev AnchorModel.overhead {u deleted} (M : AnchorModel u deleted) := ModelAt.overhead M
abbrev AnchorModel.label {u deleted} (M : AnchorModel u deleted) := ModelAt.label M
abbrev AnchorModel.amplitude {u deleted} (M : AnchorModel u deleted) := ModelAt.amplitude M
abbrev AnchorModel.decoder {u deleted} (M : AnchorModel u deleted) {γ : K} (B : BadMark u γ) :=
  ModelAt.decoder M B
abbrev lowCap : ℕ := 274779381266040420
abbrev highCap : ℕ := 274779381266040420
end
end Front6969
end

end Merged_R6960Front6969Params

-- merged module R6960Front6969Cases
section Merged_R6960Front6969Cases

set_option Elab.async false

section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Front6969
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open K1_8 (seedInclusion seedInclusion_injective extendSeed_injective
  lift_locator_dvd coprime_after_factor)
open K1_8 (certificate_output_zero)
open P1 (eval_liftX constantsInFrac extend_liftX)
private theorem mem_fixed_iff {u : Words} {T : TwoActive u} (R : Relation T) (i : I) :
    i ∈ fixedNodes R ↔ (leftU R).eval (C (node i)) = 0 ∧ (leftV R).eval (C (node i)) = 0 := by
  classical
  simp [fixedNodes]
private theorem fixed_case_maximal {u : Words} {T : TwoActive u} (R : Relation T)
    (hi : ¬ InvalidLeft R) (hf : FixedLeftGCD R) :
    ∀ H : (Polynomial Frac), H ∣ extendSeed (leftU R) → H ∣ extendSeed (leftV R) →
      H ∣ extendSeed (liftX (locator node (fixedNodes R))) := by
  classical
  obtain ⟨g, hg, hgu, hgv, hgmax⟩ := hf
  change g.map constantsInFrac ≠ 0 at hg
  change g.map constantsInFrac ∣ _ at hgu hgv
  change ∀ H : (Polynomial Frac), H ∣ extendSeed (leftU R) → H ∣ extendSeed (leftV R) →
    H ∣ g.map constantsInFrac at hgmax
  have hg0 : g ≠ 0 := by
    intro hz
    exact hg (by rw [hz, Polynomial.map_zero])
  let g₀ := g * C g.leadingCoeff⁻¹
  have hm : g₀.Monic := monic_mul_leadingCoeff_inv hg0
  have hnorm (P : (Polynomial Frac)) (hd : g.map constantsInFrac ∣ P) :
      g₀.map constantsInFrac ∣ P := by
    apply ((Polynomial.map_dvd_map' constantsInFrac).mpr ?_).trans hd
    exact (dvd_mul_leadingCoeff_inv hg0).mp dvd_rfl
  have hlift (P : Bivar) (hd : g.map constantsInFrac ∣ extendSeed P) :
      liftX g₀ ∣ P := by
    apply (Polynomial.map_dvd_map seedInclusion seedInclusion_injective (hm.map Polynomial.C)).mp
    change extendSeed (liftX g₀) ∣ extendSeed P
    rw [extend_liftX]
    exact hnorm _ hd
  have hu := hlift _ hgu
  have hv := hlift _ hgv
  have hdom : g₀ ∣ locator node Finset.univ := by
    by_contra h
    exact hi (Or.inr ⟨g₀, hm.ne_zero, hu, hv, h⟩)
  obtain ⟨S, _, _, t, ht, hS⟩ :=
    Strata.split_divisor_locator_factor node IRSProfile.domain.injective Finset.univ g₀ hm.ne_zero hdom
  have hsub : S ⊆ fixedNodes R := by
    intro i his
    have hz : g₀.eval (node i) = 0 := by
      rw [hS, eval_smul, locator_eval_zero node S i his, smul_zero]
    have hlzero : (liftX g₀).eval (C (node i)) = 0 := by
      rw [eval_liftX, hz, C_0]
    obtain ⟨U, hU⟩ := hu
    obtain ⟨V, hV⟩ := hv
    exact (mem_fixed_iff R i).mpr ⟨by rw [hU, eval_mul, hlzero, zero_mul],
      by rw [hV, eval_mul, hlzero, zero_mul]⟩
  have hg₀dvd : g₀ ∣ locator node (fixedNodes R) := by
    rw [hS, Polynomial.smul_eq_C_mul, (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ht)).mul_left_dvd]
    exact Strata.locator_dvd_of_eval_zero node IRSProfile.domain.injective S _
      (fun i his => locator_eval_zero node _ i (hsub his))
  intro H hU hV
  rw [extend_liftX]
  exact (hgmax H hU hV).trans
    ((Polynomial.map_dvd_map' constantsInFrac).mpr
      ((dvd_mul_right g (C g.leadingCoeff⁻¹)).trans hg₀dvd))
theorem fixed_gcd {u : Words} {T : TwoActive u} (R : Relation T)
    (hu : leftU R ≠ 0) (hm : ¬ MovingGCD R) (hi : ¬ InvalidLeft R) :
    IsCommonGCD (extendSeed (liftX (locator node (fixedNodes R))))
      (extendSeed (leftU R)) (extendSeed (leftV R)) := by
  classical
  let S := fixedNodes R
  let Δ := liftX (locator node S)
  let A := extendSeed (leftU R)
  let B := extendSeed (leftV R)
  have hΔ : Δ.Monic := (locator_monic node S).map Polynomial.C
  have hΔ0 : extendSeed Δ ≠ 0 := (hΔ.map seedInclusion).ne_zero
  have hA0 : A ≠ 0 :=
    fun h => hu (extendSeed_injective (h.trans (Polynomial.map_zero _).symm))
  have hΔA : extendSeed Δ ∣ A := by
    exact Polynomial.map_dvd seedInclusion
      (lift_locator_dvd S (leftU R) (fun i h => ((mem_fixed_iff R i).mp h).1))
  have hΔB : extendSeed Δ ∣ B := by
    exact Polynomial.map_dvd seedInclusion
      (lift_locator_dvd S (leftV R) (fun i h => ((mem_fixed_iff R i).mp h).2))
  refine ⟨hΔ0, hΔA, hΔB, ?_⟩
  by_cases hf : FixedLeftGCD R
  · exact fixed_case_maximal R hi hf
  let G := EuclideanDomain.gcd A B
  have hGA : G ∣ A := EuclideanDomain.gcd_dvd_left _ _
  have hGB : G ∣ B := EuclideanDomain.gcd_dvd_right _ _
  have hG : G ≠ 0 := fun hz => hA0 (zero_dvd_iff.mp (hz ▸ hGA))
  have hGd : G.natDegree ≤ S.card := by
    apply Nat.le_of_not_gt
    exact fun h => hm ⟨hf, G, hG, hGA, hGB, h⟩
  have hΔd : (extendSeed Δ).natDegree = S.card := by
    rw [extend_liftX, natDegree_map_eq_of_injective constantsInFrac.injective, locator_natDegree]
  obtain ⟨q, hq⟩ := EuclideanDomain.dvd_gcd hΔA hΔB
  change G = extendSeed Δ * q at hq
  have hq0 : q ≠ 0 := by intro h; exact hG (by rw [hq, h, mul_zero])
  have hd := congrArg Polynomial.natDegree hq
  rw [natDegree_mul hΔ0 hq0, hΔd] at hd
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hqU : IsUnit q := by
    rw [hqC, isUnit_C, isUnit_iff_ne_zero]
    intro hz
    exact hq0 (by rwa [hz, C_0] at hqC)
  intro H hHA hHB
  have hHG : H ∣ G := EuclideanDomain.dvd_gcd hHA hHB
  rwa [hq, hqU.dvd_mul_right] at hHG
theorem puncture {u : Words} {T : TwoActive u} (R : Relation T)
    (hs : NormalSaturation R) (hw : ∃ γ, Normal u γ ∧ Nonempty (BadMark u γ))
    (hgcd : IsCommonGCD (extendSeed (liftX (locator node (fixedNodes R))))
      (extendSeed (leftU R)) (extendSeed (leftV R))) : Nonempty (Reduction u T R) := by
  classical
  obtain ⟨γ, hγ, ⟨M⟩⟩ := hw
  have h := hs γ hγ M
  let B := fixedNodes R
  let G := liftX (locator node B)
  have hG : G.Monic := (locator_monic node B).map Polynomial.C
  have hGd : G.natDegree = B.card := by
    change ((locator node B).map Polynomial.C).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, locator_natDegree]
  obtain ⟨U, hU⟩ := lift_locator_dvd B (leftU R)
    (fun i hi => (mem_fixed_iff R i |>.mp hi).1)
  obtain ⟨V, hV⟩ := lift_locator_dvd B (leftV R)
    (fun i hi => (mem_fixed_iff R i |>.mp hi).2)
  obtain ⟨W, hW⟩ := lift_locator_dvd B R.output (fun i hi => by
    have hroot := (mem_fixed_iff R i).mp hi
    exact certificate_output_zero R i hroot.1 hroot.2)
  have hu : U ≠ 0 := by
    intro hz
    apply h.U_ne
    rw [hU, hz, mul_zero, atSlope, Polynomial.map_zero]
  have hv : V ≠ 0 := by
    intro hz
    apply h.V_ne
    rw [hV, hz, mul_zero, atSlope, Polynomial.map_zero]
  have hdeg : max (leftU R).natDegree (leftV R).natDegree = T.height := by
    apply le_antisymm (max_le (R.x_degree 0) (R.x_degree 1))
    exact Nat.le_of_not_gt fun hlt => h.valid (Or.inl hlt)
  have hdu := congrArg Polynomial.natDegree hU
  have hdv := congrArg Polynomial.natDegree hV
  change (leftU R).natDegree = (G * U).natDegree at hdu
  change (leftV R).natDegree = (G * V).natDegree at hdv
  rw [natDegree_mul hG.ne_zero hu, hGd] at hdu
  rw [natDegree_mul hG.ne_zero hv, hGd] at hdv
  let H := max U.natDegree V.natDegree
  have hH : H + B.card = T.height := by
    dsimp [H]
    omega
  have hout : W.degree < (k + H : ℕ) := by
    by_cases hzero : W = 0
    · rw [hzero, degree_zero]
      exact WithBot.bot_lt_coe _
    have hRout : R.output ≠ 0 := by rw [hW]; exact mul_ne_zero hG.ne_zero hzero
    have hd := (natDegree_lt_iff_degree_lt hRout).mpr R.output_degree
    rw [hW] at hd
    change (G * W).natDegree < _ at hd
    rw [natDegree_mul hG.ne_zero hzero, hGd] at hd
    exact (natDegree_lt_iff_degree_lt hzero).mp (by omega)
  have hcop : IsCoprime (extendSeed U) (extendSeed V) := by
    apply coprime_after_factor (extendSeed G) _ _ hgcd.1
      (fun hz => hu (extendSeed_injective (hz.trans (Polynomial.map_zero _).symm)))
    intro Q hqu hqv
    apply hgcd.2.2.2 Q
    · rw [hU, extendSeed, Polynomial.map_mul]
      exact hqu
    · rw [hV, extendSeed, Polynomial.map_mul]
      exact hqv
  exact ⟨⟨U, V, W, H, hH, rfl, hu, hv, hcop, hU, hV, hW, hout,
    fun γ hn M => (hs γ hn M).fixed_errors⟩⟩
end
end Front6969
end
section
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
namespace Front6969
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem
open FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
abbrev agreement_of_threshold := @Research6969.ProfileProtocol.agreement_of_threshold
theorem bad_slope (u : Words) (γ : K)
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Principal.BadSlope node (u 0) (u 1) k agreement γ := by
  let : NeZero k := ⟨by decide⟩
  exact Principal.isMCA_implies_badSlope node u k agreement radius
    (fun _ hT => agreement_of_threshold hT) γ hγ
theorem bad_mark (u : Words) (Γ : Finset K) (hΓ : BadFamily u Γ) (γ : K) (hγ : γ ∈ Γ) :
    Nonempty (BadMark u γ) := by
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ := bad_slope u γ (hΓ γ hγ)
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩
end
end Front6969
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Front6969
noncomputable section
open Polynomial Matrix FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators
theorem firstRank_le (u : Words) : firstRank u ≤ L := by
  simpa only [firstRank, GenericLayer.genericRank, Fintype.card_fin] using
    Matrix.rank_le_card_height ((ordinary u).map (algebraMap (Polynomial K) Frac))
theorem actual_stackRank (u : Words) : stackRank u = t + 1 - nullity u := by
  have h := GenericLayer.rank_add_nullity (twoBlock u)
  simp only [Fintype.card_fin] at h
  change stackRank u + nullity u = t + 1 at h
  omega
theorem relation_height_balance {u : Words} (T : TwoActive u) :
    L + T.height + nullity u = t + 1 := by
  exact Strata.relation_degree_nullity_balance k L t (nullity u) T.a T.b T.c
    (by decide) T.top T.degreeSum (by have := T.nullitySum; omega)
theorem relation_height_le {u : Words} (hu : FrontRemainder u) (T : TwoActive u) :
    T.height ≤ heightCap := by
  have h := relation_height_balance T
  have hr := hu.1
  change 48658 + T.height + nullity u = 82415 at h
  change T.height ≤ 33755
  omega
def relation_of_two_active {u : Words} (hu : FrontRemainder u) (T : TwoActive u) :
    Relation T := by
  have hline := Strata.generic_relation_line_of_level p node (u 0) (u 1)
    k T.a T.b T.c T.top T.degreeSum T.ab (T.active.trans_lt T.inactive)
    ((show 1 ≤ t by decide).trans_lt T.inactive) T.level
  have hH := relation_height_le hu T
  apply Strata.polynomialRelationCertificate_of_nullity_one p (by decide)
    node (u 0) (u 1) node.injective Native.native_domain_fixed
    k k T.height (by rw [IRSProfile.card_index]; decide)
    (hH.trans (by decide)) _ hline
  rw [Sol1.C64.native_field_card]
  exact (Nat.mul_le_mul_right p (show 2 * T.height + 2 ≤ 2 * heightCap + 2 by omega)).trans_lt
    (by decide)
theorem rank_fee_exact : L + p * heightCap = rankFee := by decide
theorem anchor_fee_exact : p * heightCap + 2 * heightCap + blockLength + 2 = anchorFee := by
  decide
theorem rank_exceptions (u : Words) (hu : FrontRemainder u) (Γ : Finset K) :
    (abnormalSlopes u Γ).card ≤ rankFee := by
  classical
  have h := Strata.two_block_rank_exception_count p node (u 0) (u 1) L t (nullity u)
    (actual_stackRank u) hu.2.1 (abnormalSlopes u Γ) (fun γ hγ => by
      rw [← actual_stackRank u]
      exact (Finset.mem_filter.mp hγ).2)
  have hs : t + 1 - nullity u - L ≤ heightCap := by
    have hr := hu.1
    change 82415 - nullity u - 48658 ≤ 33755
    omega
  exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left p hs) L).trans_eq rank_fee_exact)
open P0 (type_one_bad_count_of_syndromes)
theorem type_one_count (u : Words) (htype : TypeAtMostOne u)
    (Γ : Finset K) (hΓ : BadFamily u Γ) : Γ.card ≤ 1 := by
  have hk : k ≤ Fintype.card I := by rw [IRSProfile.card_index]; decide
  exact type_one_bad_count_of_syndromes node (u 0) (u 1) node.injective
    k agreement p hk (by decide) htype Γ (fun γ hγ => bad_slope u γ (hΓ γ hγ))
theorem deficient_count (u : Words) (Γ : Finset K) (hrank : firstRank u < L)
    (hΓ : BadFamily u Γ) : Γ.card ≤ 310801 := by
  have h := K1_3.deficient_hankel_count node (u 0) (u 1) node.injective
    k L t (firstRank u) (by rw [IRSProfile.card_index]; decide) hrank rfl Γ
    (fun γ hγ => bad_slope u γ (hΓ γ hγ))
  rw [IRSProfile.card_index] at h
  exact h.trans (Nat.add_le_add_left (Nat.le_of_lt_succ hrank) blockLength)
theorem principal_count (u : Words) (Γ : Finset K) (hprincipal : HomogeneousPrincipal u)
    (hΓ : BadFamily u Γ) : Γ.card ≤ 734151947141614 := by
  obtain ⟨a, g, hg, hga, ha, hkernel⟩ := hprincipal
  have hsum : a + (t - a) = t := by omega
  let φ := algebraMap (Polynomial K) Frac
  have hcertificate : Principal.PrincipalAt
      (fun b j => φ (Principal.parameterSyndromes p node (u 0) (u 1) b j)) k a (t - a) := by
    refine { generator := g, nonzero := hg, degree_bound := hga, kernel_eq := ?_ }
    intro f
    rw [hsum, Principal.recurrence_kernel_iff_matrix, Principal.recurrenceMatrix_parameter]
    change (f.natDegree ≤ t ∧ ((twoBlock u).map φ).mulVec (fun i => f.coeff i.val) = 0) ↔
      ∃ Q : (Polynomial Frac), Q.natDegree ≤ t - a ∧ f = g * Q
    constructor
    · rintro ⟨hf, hker⟩
      exact (hkernel f hf).mp hker
    · rintro ⟨Q, hQ, rfl⟩
      have hdegree : (g * Q).natDegree ≤ t :=
        natDegree_mul_le.trans ((Nat.add_le_add hga hQ).trans_eq hsum)
      exact ⟨hdegree, (hkernel _ hdegree).mpr ⟨Q, hQ, rfl⟩⟩
  have h := Principal.generic_principal_bad_count_coarse φ
    (IsFractionRing.injective (Polynomial K) Frac) p (by decide) node node.injective
    Native.native_domain_fixed (u 0) (u 1) k k a (t - a)
    (by rw [IRSProfile.card_index]; decide)
    (hsum.trans_lt (show t < k by decide)) hcertificate Γ (fun γ hγ => by
      rw [hsum]
      exact bad_slope u γ (hΓ γ hγ))
  rw [IRSProfile.card_index] at h
  exact h.trans ((Nat.mul_le_mul_left p (Nat.add_le_add_left ha blockLength)).trans (by decide))
open P0 (constantRankCount nativeMoments independent_nativeMoments)
theorem constant_count (u : Words) (Γ : Finset K) (hu : ConstantKernel u)
    (hΓ : BadFamily u Γ) : Γ.card ≤ 175602170675695 := by
  let φ := algebraMap (Polynomial K) Frac
  have hrank : ((twoBlock u).map φ).rank = stackRank u := rfl
  have hconstant : (coefficientBlocks p node (u 0) (u 1) L t).rank = stackRank u := hu.symm
  have hcount := constantRankCount φ (IsFractionRing.injective (Polynomial K) Frac)
    p (by decide) node node.injective Native.native_domain_fixed
    (u 0) (u 1) k agreement L t (by decide) (by decide)
    (by rw [IRSProfile.card_index]; decide) (stackRank u) hrank hconstant
    Γ (fun γ hγ => bad_slope u γ (hΓ γ hγ))
  have hr : stackRank u ≤ t + 1 := by
    rw [actual_stackRank]
    exact Nat.sub_le _ _
  exact hcount.trans ((Nat.mul_le_mul_left p hr).trans_eq (by decide))
open K1_1
private theorem locator_matrix (u : Words) :
    Principal.recurrenceMatrix (nativeMoments u) k t =
      (twoBlock u).map (algebraMap (Polynomial K) Frac) :=
  Principal.recurrenceMatrix_parameter (algebraMap (Polynomial K) Frac)
    p node (u 0) (u 1) k t
private theorem locator_nullity (u : Words) :
    sliceDim (nativeMoments u) k (t + 1) = nullity u := by
  rw [sliceDim_succ (nativeMoments u) k t, locator_matrix]
  rfl
private theorem principal_of_one_active (u : Words) (a : ℕ) (ha : a ≤ t)
    (hone : sliceDim (nativeMoments u) k (a+1) = 1)
    (hnull : nullity u = (t + 1)-a) : HomogeneousPrincipal u := by
  have hpos : 0 < sliceDim (nativeMoments u) k (a+1) := by omega
  have hdim : sliceDim (nativeMoments u) k (t + 1) = (t-a)+1 := by
    rw [locator_nullity]
    omega
  obtain ⟨g, hg, hdeg, hfac⟩ := principal_of_slice (nativeMoments u) k a t
    ha (by decide) hpos hdim
  refine ⟨a, g, hg, hdeg, ha, fun P hP => ?_⟩
  rw [← locator_matrix]
  exact hfac P hP
theorem two_active_of_positive (u : Words) (hpos : 0 < nullity u)
    (hind : ¬ TypeAtMostOne u) (hnp : ¬ HomogeneousPrincipal u) : Nonempty (TwoActive u) := by
  obtain ⟨a, b, c, hab, hbc, hc, hsum, hdim⟩ := level_profile
    (nativeMoments u) k (independent_nativeMoments u hind)
  have hloc := hdim (t + 1) (by decide)
  rw [locator_nullity] at hloc
  have hthree : 3 * t < 2 * k + 2 := by decide
  have hinactive : t < c := by omega
  have ha : a ≤ t := by omega
  have hb : b ≤ t := by
    by_contra hb
    have hsmall := hdim (a+1) (by omega)
    exact hnp (principal_of_one_active u a ha (by omega) (by omega))
  refine ⟨⟨a, b, c, hab, hb, hinactive, hc, hsum, by omega, ?_⟩⟩
  exact level_of_profile _ _ _ _ _ hdim
theorem two_active_nullity {u : Words} (T : TwoActive u) : 2 ≤ nullity u := by
  have := T.ab
  have := T.active
  have := T.nullitySum
  omega
open P1 (excludes_full_rank)
private theorem bad_excludes_full_rank (u : Words) (γ : K) (M : BadMark u γ) :
    ((twoBlock u).map (evalRingHom γ)).rank ≠ t + 1 := by
  classical
  let S := Finset.univ \ M.support
  have hs : S.card ≤ t := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index]
    have := M.agreement
    change 179730 ≤ _ at this
    change 262144 - _ ≤ 82414
    omega
  exact excludes_full_rank p node node.injective Native.native_domain_fixed (u 0) (u 1) γ k L t
    (by rw [IRSProfile.card_index]; decide) M.decoder M.degree S hs
    (fun i hi => (M.hits i (by simpa [S] using hi)).symm)
theorem full_column_count (u : Words) (Γ : Finset K) (hfirst : firstRank u = L)
    (hz : nullity u = 0) (hΓ : BadFamily u Γ) : Γ.card ≤ 71926257107439 := by
  have hr := actual_stackRank u
  rw [hz] at hr
  apply (Strata.two_block_rank_exception_count p node (u 0) (u 1) L t 0 hr hfirst Γ ?_).trans_eq
  · decide
  · intro γ hγ
    obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγ
    exact bad_excludes_full_rank u γ M
theorem shortened_guards {u T R} (D : Reduction u T R) (hu : FrontRemainder u) :
    k + 3 * D.height ≤ blockLength - (fixedNodes R).card ∧
    k + D.height ≤ agreement ∧ D.height < p - 1 := by
  have hb := relation_height_le hu T
  have he := D.height_eq
  change T.height ≤ 33755 at hb
  change 131072 + 3 * D.height ≤ 262144 - _ ∧ 131072 + D.height ≤ 179730 ∧ D.height < 0x7f000000
  omega
end
end Front6969
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace Front6969
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open K1_8 (seedInclusion seedInclusion_injective extendSeed_injective extendSeedHom AmplitudeDirection)
open K1_8 (transfer_at)
open K1_8 (threeU_height threeV_height common_multiplier multiplier_degree_zero seed_scalar_coeff descend_scalar proportional_amplitudes rescale_threeU)
open P0_4 (threeU_eq relationOn_eq columnRank_eq)
open P0_4 (sameDirection_eq threeV_eq)
private theorem reduced_scaled_relation {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (e : (Polynomial K)) :
    relationOn u (fixedNodes R) (C e * D.U) (C e * D.V) (C e * D.output) := by
  let G := liftX (locator node (fixedNodes R))
  have hG : ∀ i ∉ fixedNodes R, G.eval (C (node i)) ≠ 0 := by
    intro i hi
    change (K1.liftX (locator node (fixedNodes R))).eval (C (node i)) ≠ 0
    rw [K1_8.eval_liftX, C_ne_zero]
    exact fun hz => hi ((Principal.locator_eval_zero_iff node
      ProximityPrize.Benchmark.IRSProfile.domain.injective _ i).mp hz)
  rw [relationOn_eq]
  exact @transfer_at u K1.p k T.height R (fixedNodes R) G D.U D.V D.output
    hG D.U_factor D.V_factor D.output_factor e
private theorem seed_multiplier {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (P Q : Bivar) (hcross : sameDirection D.U D.V P Q)
    (hp : P.natDegree ≤ D.height) (hq : Q.natDegree ≤ D.height) :
    ∃ e : (Polynomial K), P = C e * D.U ∧ Q = C e * D.V := by
  have hext (F : Bivar) : (extendSeedHom F).natDegree = F.natDegree :=
    natDegree_map_eq_of_injective seedInclusion_injective F
  have hne (F : Bivar) (hF : F ≠ 0) : extendSeedHom F ≠ 0 :=
    fun hz => hF (extendSeed_injective (hz.trans (Polynomial.map_zero _).symm))
  have hxy : extendSeedHom D.U * extendSeedHom Q = extendSeedHom D.V * extendSeedHom P := by
    have h := congrArg extendSeedHom hcross
    simpa only [map_mul] using h
  have hcop : IsCoprime (extendSeedHom D.U) (extendSeedHom D.V) := D.coprime
  obtain ⟨E, heP, heQ⟩ := common_multiplier hcop hxy
  have hEd := multiplier_degree_zero (hne _ D.U_ne) (hne _ D.V_ne) heP heQ
    (by simpa only [hext] using D.max_degree)
    (by simpa only [hext] using hp) (by simpa only [hext] using hq)
  let s := E.coeff 0
  have hE : E = C s := eq_C_of_natDegree_eq_zero hEd
  rw [hE] at heP heQ
  let G := liftX (locator node (fixedNodes R))
  have hLeftU : extendSeedHom (G * P) = C s * extendSeedHom (leftU R) := by
    rw [D.U_factor]
    change extendSeedHom (G * P) = C s * extendSeedHom (G * D.U)
    rw [map_mul, map_mul, heP]
    exact mul_left_comm _ _ _
  have hLeftV : extendSeedHom (G * Q) = C s * extendSeedHom (leftV R) := by
    rw [D.V_factor]
    change extendSeedHom (G * Q) = C s * extendSeedHom (G * D.V)
    rw [map_mul, map_mul, heQ]
    exact mul_left_comm _ _ _
  let F : Fin 2 → Bivar := ![G * P, G * Q]
  let A : Fin 2 × Fin (T.height + 1) → (Polynomial K) :=
    fun j => (F j.1).coeff j.2.val
  have hA : ∀ j, seedInclusion (A j) = s * seedInclusion (R.coefficients j) := by
    rw [Prod.forall, Fin.forall_fin_two]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hc := seed_scalar_coeff j.val hLeftU
      rw [leftU, Principal.assemble_coeff] at hc
      have e1 : A (0, j) = (G * P).coeff j.val := by simp only [A, F, Matrix.cons_val_zero]
      have h3 : seedInclusion (A (0, j)) = s * seedInclusion (R.coefficients (0, j)) := by
        rw [e1, hc]
      exact h3
    · have hc := seed_scalar_coeff j.val hLeftV
      rw [leftV, Principal.assemble_coeff] at hc
      have e1 : A (1, j) = (G * Q).coeff j.val := by
        simp only [A, F, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h3 : seedInclusion (A (1, j)) = s * seedInclusion (R.coefficients (1, j)) := by
        rw [e1, hc]
      exact h3
  obtain ⟨e, he⟩ := descend_scalar R.coefficients A R.primitive s hA
  have hmapC : extendSeedHom (C e) = C s := by
    change (C e).map seedInclusion = C s
    rw [Polynomial.map_C, he]
  refine ⟨e, extendSeed_injective ?_, extendSeed_injective ?_⟩
  · change extendSeedHom P = extendSeedHom (C e * D.U)
    rw [map_mul, hmapC, heP]
  · change extendSeedHom Q = extendSeedHom (C e * D.V)
    rw [map_mul, hmapC, heQ]
private theorem canonical_output {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (P Q : Bivar) (hcross : sameDirection D.U D.V P Q)
    (hp : P.natDegree ≤ D.height) (hq : Q.natDegree ≤ D.height) :
    ∃ W : Bivar, W.degree < (k + D.height : ℕ) ∧ relationOn u (fixedNodes R) P Q W := by
  obtain ⟨e, rfl, rfl⟩ := seed_multiplier D P Q hcross hp hq
  refine ⟨C e * D.output, ?_, ?_⟩
  · have hdeg : (C e * D.output).degree ≤ D.output.degree := by
      simpa only [smul_eq_C_mul] using degree_smul_le e D.output
    exact hdeg.trans_lt D.output_degree
  · exact reduced_scaled_relation D e
theorem rank_three_branch {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (hr : columnRank D.U D.V = 3) (S : AmplitudeDirection D.U D.V)
    (ha : S.a.natDegree + amplitudeDegree (S.β 0) (S.β 1) ≤ D.height)
    (hb : S.b.natDegree + amplitudeDegree (S.α 0) (S.α 1) ≤ D.height) :
    ∃ B : RankThree u T R D, Nonparallel B ∨ Parallel B := by
  have hdir : sameDirection D.U D.V (threeU S.a S.β) (threeV S.b S.α) := by
    rw [threeU_eq, threeV_eq, sameDirection_eq]
    exact S.direction
  have hUdeg : (threeU S.a S.β).natDegree ≤ D.height := by
    rw [threeU_eq]
    exact (threeU_height _ _).trans ha
  have hVdeg : (threeV S.b S.α).natDegree ≤ D.height := by
    rw [threeV_eq]
    exact (threeV_height _ _).trans hb
  obtain ⟨W, hW, hnodes⟩ := canonical_output D _ _ hdir hUdeg hVdeg
  by_cases hd : S.α 0 * S.β 1 - S.α 1 * S.β 0 = 0
  · obtain ⟨t, ht, htβ⟩ := proportional_amplitudes S.α_primitive S.β_primitive (sub_eq_zero.mp hd)
    have htσ : twist t ≠ 0 := fun hz => ht (twist.injective (hz.trans (map_zero twist).symm))
    let a := S.a * C (twist t)
    have heq (i : Fin 2) : (S.β i).map twist = C (twist t) * (S.α i).map twist := by
      rw [htβ i, Polynomial.map_mul, Polynomial.map_C]
    have hU : threeU a S.α = threeU S.a S.β :=
      (threeU_eq _ _).trans ((rescale_threeU S.a S.α S.β (twist t) heq).trans (threeU_eq _ _).symm)
    have hdeg (i : Fin 2) : (S.β i).natDegree = (S.α i).natDegree := by
      rw [htβ i, natDegree_C_mul ht]
    have ha' : a.natDegree + amplitudeDegree (S.α 0) (S.α 1) ≤ D.height := by
      simpa only [a, natDegree_mul_C htσ, amplitudeDegree, hdeg] using ha
    have hdir' : sameDirection D.U D.V (threeU a S.α) (threeV S.b S.α) := by
      rw [hU]
      exact hdir
    have hn : relationOn u (fixedNodes R) (threeU a S.α) (threeV S.b S.α) W := by
      rw [hU]
      exact hnodes
    exact ⟨⟨hr, S.α, S.α, a, S.b, mul_ne_zero S.a_ne (C_ne_zero.mpr htσ), S.b_ne,
      S.α_primitive, S.α_primitive, ha', hb, hdir', W, hW, hn⟩, Or.inr rfl⟩
  · exact ⟨⟨hr, S.α, S.β, S.a, S.b, S.a_ne, S.b_ne,
      S.α_primitive, S.β_primitive, ha, hb, hdir, W, hW, hnodes⟩, Or.inl hd⟩
theorem classify_fixed {u : Words} (hfront : FrontRemainder u) (T : TwoActive u)
    (R : Relation T) (hmove : ¬ MovingGCD R) (hinvalid : ¬ InvalidLeft R)
    (hsat : NormalSaturation R) (hw : ∃ γ, Normal u γ ∧ Nonempty (BadMark u γ)) :
    ∃ D : Reduction u T R, columnRank D.U D.V = 4 ∨
      ∃ B : RankThree u T R D, Nonparallel B ∨ Parallel B := by
  have hu : leftU R ≠ 0 := by
    obtain ⟨γ, hγ, ⟨M⟩⟩ := hw
    intro hz
    exact (hsat γ hγ M).U_ne (by rw [atSlope, hz, Polynomial.map_zero])
  obtain ⟨D⟩ := puncture R hsat hw (fixed_gcd R hu hmove hinvalid)
  refine ⟨D, ?_⟩
  rcases K1_8.rank_cases D.U D.V D.U_ne D.V_ne with hfour | hthree
  · exact Or.inl ((columnRank_eq _ _).trans hfour)
  · obtain ⟨S⟩ := K1_8_1.proof D.U D.V D.U_ne D.V_ne hthree
    have hsmall := (shortened_guards D hfront).2.2
    obtain ⟨ha, hb⟩ := K1_8_2.proof D.U D.V D.height D.U_ne D.V_ne D.coprime D.max_degree hsmall S
    exact Or.inr (rank_three_branch D ((columnRank_eq _ _).trans hthree) S ha hb)
end
end Front6969
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace Front6969
open Polynomial Matrix FrobeniusLocator ProximityPrize.Benchmark
open K1_6 (certificate_shifts_annihilate_generic)
open K1_6 (lift_common_divisor specialize_factor eval_atSlope root_outside_of_dvd_locator common_node_count)
private theorem certificate_shifts_annihilate {u : Words} {T : TwoActive u} (R : Relation T)
    (s : ℕ) (hL : T.height + s = L) :
    (K1_6.shifts (fun b => Principal.assemble (fun j => R.coefficients (b, j))) L s).transpose *
      twoBlock u = 0 := by
  have hsize : k + (48657 + 1) + t ≤ Fintype.card I := by
    rw [IRSProfile.card_index]
    decide
  exact certificate_shifts_annihilate_generic p node (u 0) (u 1) IRSProfile.domain.injective
    Native.native_domain_fixed (algebraMap (Polynomial K) Frac) (IsFractionRing.injective (Polynomial K) Frac)
    k T.height 48657 t s hL hsize R _ (fun _ => rfl)
private theorem moving_has_new_node {u : Words} {T : TwoActive u} (R : Relation T)
    (hMoving : MovingGCD R) {γ : K} {M : BadMark u γ} (hSat : SaturatedAt R M) :
    ∃ i ∉ fixedNodes R,
      (atSlope (leftU R) γ).eval (node i) = 0 ∧ (atSlope (leftV R) γ).eval (node i) = 0 := by
  classical
  obtain ⟨G, hG, hGU, hGV, hg⟩ := hMoving.2
  obtain ⟨D, hD, hd, hDU, hDV⟩ := lift_common_divisor hG hGU hGV
  obtain ⟨A, hA⟩ := hDU
  obtain ⟨B, hB⟩ := hDV
  obtain ⟨hAU, hAUdeg⟩ := specialize_factor hD hA hSat.U_ne
  obtain ⟨hBV, hBVdeg⟩ := specialize_factor hD hB hSat.V_ne
  change atSlope (leftU R) γ = atSlope D γ * atSlope A γ at hAU
  change atSlope (leftV R) γ = atSlope D γ * atSlope B γ at hBV
  change (atSlope (leftU R) γ).natDegree + D.natDegree ≤
    (leftU R).natDegree + (atSlope D γ).natDegree at hAUdeg
  change (atSlope (leftV R) γ).natDegree + D.natDegree ≤
    (leftV R).natDegree + (atSlope D γ).natDegree at hBVdeg
  have hdeg : D.natDegree ≤ (atSlope D γ).natDegree := by
    have hU := R.x_degree 0
    have hV := R.x_degree 1
    change (leftU R).natDegree ≤ T.height at hU
    change (leftV R).natDegree ≤ T.height at hV
    have hMax := hSat.degree_eq
    rcases le_total (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree with h | h
    · rw [max_eq_right h] at hMax
      omega
    · rw [max_eq_left h] at hMax
      omega
  obtain ⟨errors, _, hGCD⟩ := hSat.gcd_errors
  have hDvd := hGCD.2.2.2 (atSlope D γ) ⟨atSlope A γ, hAU⟩ ⟨atSlope B γ, hBV⟩
  have hCard : (fixedNodes R).card < (atSlope D γ).natDegree := by omega
  obtain ⟨i, hiFixed, hi⟩ := root_outside_of_dvd_locator (F := K) (ι := I)
    node IRSProfile.domain.injective errors (fixedNodes R) (atSlope D γ) hDvd hCard
  exact ⟨i, hiFixed, by rw [hAU, eval_mul, hi, zero_mul], by rw [hBV, eval_mul, hi, zero_mul]⟩
open P1 (count_bound)
private theorem normal_growth_count {u : Words} {T : TwoActive u} (R : Relation T)
    (hHeight : ∀ i, (R.coefficients i).natDegree ≤ 6956714330)
    (hMoving : MovingGCD R) (hSat : NormalSaturation R) (Γ : Finset K)
    (hBad : BadFamily u Γ) (hNormal : ∀ γ ∈ Γ, Normal u γ) :
    Γ.card ≤ 1823660921323520 := by
  classical
  let U (i : I) := (leftU R).eval (C (node i))
  let V (i : I) := (leftV R).eval (C (node i))
  have hU (i) : (U i).natDegree ≤ 6956714330 := by
    dsimp only [U, leftU]
    rw [Strata.assemble_nodePolynomial]
    exact Principal.nodePolynomial_natDegree_le _ (fun j => hHeight (0, j)) _
  have hV (i) : (V i).natDegree ≤ 6956714330 := by
    dsimp only [V, leftV]
    rw [Strata.assemble_nodePolynomial]
    exact Principal.nodePolynomial_natDegree_le _ (fun j => hHeight (1, j)) _
  have hNew (γ : K) (hγ : γ ∈ Γ) :
      ∃ i, ¬ (U i = 0 ∧ V i = 0) ∧ (U i).eval γ = 0 ∧ (V i).eval γ = 0 := by
    refine (Front6969.bad_mark u Γ hBad γ hγ).elim (fun M => ?_)
    obtain ⟨i, hi, hu, hv⟩ := moving_has_new_node R hMoving (hSat γ (hNormal γ hγ) M)
    have hNZ : ¬ (U i = 0 ∧ V i = 0) := by
      simpa only [fixedNodes, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    exact ⟨i, hNZ, (eval_atSlope (leftU R) γ (node i)).symm.trans hu,
      (eval_atSlope (leftV R) γ (node i)).symm.trans hv⟩
  exact count_bound (c := Γ.card) (n := Fintype.card I) (n' := 262144)
    (H := 6956714330) (b := 1823660921323520) IRSProfile.card_index
    (common_node_count U V 6956714330 Γ hU hV hNew) rfl
theorem moving_count (u : Words) (front : FrontRemainder u) (T : TwoActive u)
    (R : Relation T) (moving : MovingGCD R) (saturated : NormalSaturation R)
    (Γ : Finset K) (bad : BadFamily u Γ) (normal : ∀ γ ∈ Γ, Normal u γ) :
    Γ.card ≤ 1823660921323520 := by
  let P (b : Fin 2) : Bivar := Principal.assemble (fun j => R.coefficients (b, j))
  let s := L - T.height
  have hP : ∀ b, (P b).natDegree ≤ T.height := R.x_degree
  have hBalance := relation_height_balance T
  have hHeight := relation_height_le front T
  change T.height ≤ 33755 at hHeight
  have hsDef : s = 48658 - T.height := rfl
  have hSum : T.height + s = L := by change T.height + s = 48658; omega
  have hs : 14903 ≤ s := by omega
  have hRank : GenericLayer.genericRank (twoBlock u) + s = 2 * L := by
    change stackRank u + s = _
    rw [actual_stackRank u]
    change 48658 + T.height + nullity u = 82415 at hBalance
    change 82415 - nullity u + s = 97316
    omega
  have hCoordinates : K1_6.pairCoordinates P T.height = R.coefficients := by
    funext i
    exact Principal.assemble_coeff (fun j => R.coefficients (i.1, j)) i.2
  have hPrim : PrimitiveVector.IsPrimitive (K1_6.pairCoordinates P T.height) := by
    rw [hCoordinates]
    exact R.primitive
  have hKernel := certificate_shifts_annihilate R s hSum
  obtain ⟨hMinors, H, hH, rows, hRows⟩ :=
    K1_6_1.proof K T.height L s P hSum (by omega) hP hPrim
  have hBound := K1_6_2.proof K L (t + 1) s p (twoBlock u) (K1_6.shifts P L s)
    (by decide) hRank hKernel (stacked_entry_natDegree p node (u 0) (u 1) L t) hMinors rows
  rw [hRows] at hBound
  have hProduct : 14903 * H ≤ s * H := Nat.mul_le_mul_right H hs
  have hCeiling : L * (p + 1) = 103675913665572 := rfl
  rw [hCeiling] at hBound
  have hCap : H ≤ 6956714330 := by omega
  apply normal_growth_count R _ moving saturated Γ bad normal
  intro i
  rw [← hCoordinates]
  exact (hH i.1 i.2.val).trans hCap
end Front6969
end
set_option backward.isDefEq.respectTransparency false
namespace Front6969
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
def c1 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T), NormalSaturation R
def c2 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) (B : RankThree u T R D),
    NormalSaturation R → Parallel B → ¬ UnitNorm B →
    ∀ Γ, BadFamily u Γ → (∀ γ ∈ Γ, Normal u γ) → Γ.card ≤ t + 1
def c3 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) (B : RankThree u T R D),
    NormalSaturation R → Nonparallel B →
    ∀ Γ, BadFamily u Γ → (∀ γ ∈ Γ, Normal u γ) → Γ.card ≤ 250000000000000000
def c4 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T) (D : Reduction u T R),
    NormalSaturation R → columnRank D.U D.V = 4 →
    ∀ Γ, BadFamily u Γ → (∀ γ ∈ Γ, Normal u γ) → Γ.card ≤ 250000000000000000
def c5 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) (B : RankThree u T R D),
    NormalSaturation R → Parallel B → UnitNorm B →
    ∀ Γ, BadFamily u Γ → (∀ γ ∈ Γ, Normal u γ) →
    Γ.card ≤ anchorFee ∨
      ∃ book : Finset K, book ⊆ Γ ∧ book.card ≤ anchorFee ∧
        ∃ M : AnchorModel u (fixedNodes R), Nonempty (AnchoredFamily M (Γ \ book))
def c6 : Prop :=
  ∀ u deleted (M : AnchorModel u deleted) Γ, AnchoredFamily M Γ →
    1 ≤ M.overhead → M.overhead ≤ lowCutoff →
    Γ.card ≤ lowCap
def c7 : Prop :=
  ∀ u deleted (M : AnchorModel u deleted) Γ, AnchoredFamily M Γ →
    lowCutoff + 1 ≤ M.overhead → M.overhead ≤ (heightCap : ℤ) →
    Γ.card ≤ highCap
theorem mem_normalSlopes {u : Words} {Γ : Finset K} {γ : K} :
    γ ∈ normalSlopes u Γ ↔ γ ∈ Γ ∧ Normal u γ := by
  classical exact Finset.mem_filter
theorem normal_badFamily {u : Words} {Γ : Finset K} (hΓ : BadFamily u Γ) :
    BadFamily u (normalSlopes u Γ) :=
  fun γ hγ => hΓ γ (mem_normalSlopes.mp hγ).1
theorem normal_on_normalSlopes {u : Words} {Γ : Finset K} :
    ∀ γ ∈ normalSlopes u Γ, Normal u γ :=
  fun _ hγ => (mem_normalSlopes.mp hγ).2
theorem add_rank_exceptions (u : Words) (hu : FrontRemainder u) (Γ : Finset K)
    (b : ℕ) (hb : (normalSlopes u Γ).card ≤ b) :
    Γ.card ≤ b + rankFee := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := Γ) (p := Normal u)]
  exact Nat.add_le_add hb (rank_exceptions u hu Γ)
theorem low_with_reserve : lowCap + anchorFee + rankFee = 274923225257710564 := by decide
theorem nonpositive_with_reserve : listCap + anchorFee + rankFee = 201346845354667 := by decide
private theorem coherent_count (h5 : c5) (h6 : c6) (h7 : c7) (hlist : CJ0.ScalarList agreement listCap)
    (u : Words) (hu : FrontRemainder u) (T : TwoActive u) (R : Relation T)
    (D : Reduction u T R) (B : RankThree u T R D) (hsat : NormalSaturation R)
    (hp : Parallel B) (hn : UnitNorm B) (Γ : Finset K) (hΓ : BadFamily u Γ) :
    Γ.card ≤ scalarCap := by
  classical
  let N := normalSlopes u Γ
  rcases h5 u hu T R D B hsat hp hn N (normal_badFamily hΓ) normal_on_normalSlopes with
    hcheap | ⟨book, hs, hb, M, ⟨F⟩⟩
  · exact (add_rank_exceptions u hu Γ _ hcheap).trans (by decide)
  · have htotal : Γ.card ≤ (N \ book).card + book.card + rankFee :=
      add_rank_exceptions u hu Γ _ (Finset.card_sdiff_add_card_eq_card hs).ge
    have hreserve (b : ℕ) (h : (N \ book).card ≤ b) : Γ.card ≤ b + anchorFee + rankFee :=
      htotal.trans (Nat.add_le_add_right (Nat.add_le_add h hb) rankFee)
    have hwmax : M.overhead ≤ (heightCap : ℤ) := by
      have hh := M.height_bound
      change (M.E.natDegree : ℤ) - M.factor.natDegree - amplitudeDegree M.A₀ M.A₁ ≤ heightCap
      omega
    by_cases hw₀ : M.overhead ≤ 0
    · exact (hreserve _ (P1.anchored_list_count hlist M _ F hw₀)).trans
        (nonpositive_with_reserve.le.trans (by decide))
    by_cases hwL : M.overhead ≤ lowCutoff
    · exact (hreserve _ (h6 u _ M _ F (by omega) hwL)).trans
        (low_with_reserve.le.trans (by decide))
    · exact (hreserve _ (h7 u _ M _ F (by omega) hwmax)).trans (by decide)
private theorem scalar_count (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4)
    (h5 : c5) (h6 : c6) (h7 : c7) (hlist : CJ0.ScalarList agreement listCap)
    (u : Words) (Γ : Finset K) (hΓ : BadFamily u Γ) : Γ.card ≤ scalarCap := by
  classical
  by_cases hdef : firstRank u < L
  · exact (deficient_count u Γ hdef hΓ).trans (by decide)
  have hfirst := Nat.le_antisymm (firstRank_le u) (Nat.le_of_not_gt hdef)
  by_cases hz : nullity u = 0
  · exact (full_column_count u Γ hfirst hz hΓ).trans (by decide)
  by_cases htype : TypeAtMostOne u
  · exact (type_one_count u htype Γ hΓ).trans (by decide)
  by_cases hprincipal : HomogeneousPrincipal u
  · exact (principal_count u Γ hprincipal hΓ).trans (by decide)
  by_cases hconstant : ConstantKernel u
  · exact (constant_count u Γ hconstant hΓ).trans (by decide)
  obtain ⟨T⟩ := two_active_of_positive u (Nat.pos_of_ne_zero hz) htype hprincipal
  have hu : FrontRemainder u := ⟨two_active_nullity T, hfirst, htype, hprincipal, hconstant⟩
  let R := relation_of_two_active hu T
  have hsat := h1 u hu T R
  let N := normalSlopes u Γ
  have hN := normal_badFamily hΓ
  have hnormal := @normal_on_normalSlopes u Γ
  by_cases hmoving : MovingGCD R
  · exact (add_rank_exceptions u hu Γ _ (moving_count u hu T R hmoving hsat N hN hnormal)).trans
      (by decide)
  have hnone (he : N = ∅) : Γ.card ≤ scalarCap :=
    (add_rank_exceptions u hu Γ 0 (by rw [show normalSlopes u Γ = ∅ from he]; simp)).trans
      (by decide)
  by_cases hinvalid : InvalidLeft R
  · apply hnone
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro γ hγ
    obtain ⟨hγΓ, hnγ⟩ := mem_normalSlopes.mp hγ
    obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγΓ
    exact (hsat γ hnγ M).valid hinvalid
  by_cases hne : N.Nonempty
  · obtain ⟨γ, hγ⟩ := hne
    obtain ⟨hγΓ, hnγ⟩ := mem_normalSlopes.mp hγ
    obtain ⟨D, hfour | ⟨B, hnp | hpar⟩⟩ := classify_fixed hu T R hmoving hinvalid hsat
      ⟨γ, hnγ, bad_mark u Γ hΓ γ hγΓ⟩
    · exact (add_rank_exceptions u hu Γ _ (h4 u hu T R D hsat hfour N hN hnormal)).trans
        (by decide)
    · exact (add_rank_exceptions u hu Γ _ (h3 u hu T R D B hsat hnp N hN hnormal)).trans
        (by decide)
    · by_cases hn : UnitNorm B
      · exact coherent_count h5 h6 h7 hlist u hu T R D B hsat hpar hn Γ hΓ
      · exact (add_rank_exceptions u hu Γ _ (h2 u hu T R D B hsat hpar hn N hN hnormal)).trans
          (by decide)
  · exact hnone (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- The seven rank and height cases suffice for the protocol at 82,414 errors. -/
theorem of_children (hlist : CJ0.ScalarList agreement listCap) (h1 : c1) (h2 : c2) (h3 : c3) (h4 : c4) (h5 : c5) (h6 : c6) (h7 : c7) :
    ProtocolClaim 6970 2899720025701049676 9223372036854649837 :=
  Research6969.ProfileProtocol.protocol_claim_of_scalar_cap hlist
    (scalar_count h1 h2 h3 h4 h5 h6 h7 hlist)
end
end Front6969

end Merged_R6960Front6969Cases

-- merged module Front6969Rank1
section Merged_Front6969Rank1
set_option Elab.async false
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace Front6969_1
noncomputable section
open Polynomial Matrix FrobeniusLocator Front6969
open ProximityPrize.Benchmark
open P1_1 (eval_atSlope commonGCD_of_roots lift_dvd_atSlope)
private theorem twoBlock_atSlope (u : Words) (γ : K) :
    ((twoBlock u).map (evalRingHom γ)) =
      Strata.conjugateHankel (Strata.twoConjugations (frobenius K p))
        node (fun i => u 0 i + γ * u 1 i) L t := by
  rw [twoBlock, Strata.stacked_eq_frobeniusStacked, Strata.frobeniusStacked_eval]
  have h : (fun b : Fin 2 => iterateFrobenius K p b.val) =
      Strata.twoConjugations (frobenius K p) := by
    funext b
    fin_cases b
    · exact iterateFrobenius_zero K p
    · exact iterateFrobenius_one K p
  rw [h]
private theorem rank_at_normal {u : Words} (T : TwoActive u) {γ : K} (hγ : Normal u γ) :
    ((twoBlock u).map (evalRingHom γ)).rank = L + T.height := by
  change _ = stackRank u at hγ
  rw [hγ, actual_stackRank]
  have h := relation_height_balance T
  omega
private theorem error_rank {u : Words} {γ : K} (M : BadMark u γ)
    (E : Finset I) (hE : E.card ≤ t)
    (hEagree : ∀ i ∉ E, u 0 i + γ * u 1 i = M.decoder.eval (node i)) :
    ((twoBlock u).map (evalRingHom γ)).rank =
      (Strata.errorTwoMatrix (frobenius K p) (fun i : E => node i.val)
        (fun i : E => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)) L).rank := by
  have hfix : ∀ b i, Strata.twoConjugations (frobenius K p) b (node i) = node i := by
    intro b i
    fin_cases b <;> simp [Strata.twoConjugations, frobenius_def, Native.native_domain_fixed]
  have h := Strata.conjugateHankel_error_rank
    (Strata.twoConjugations (frobenius K p)) node (fun i => u 0 i + γ * u 1 i)
    IRSProfile.domain.injective hfix M.decoder k L t M.degree
    (by rw [IRSProfile.card_index]; decide) E (hE.trans (Nat.le_succ t)) hEagree
  rw [Strata.conjugateErrors_two] at h
  rw [twoBlock_atSlope]
  exact h
private theorem valid_of_saturation {u : Words} {T : TwoActive u} (R : Relation T)
    (γ : K) (S : Finset I)
    (hdegree : max (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree = T.height)
    (hG : IsCommonGCD (locator node S) (atSlope (leftU R) γ) (atSlope (leftV R) γ)) :
    ¬ InvalidLeft R := by
  intro hinvalid
  rcases hinvalid with hlow | ⟨G, _, hGU, hGV, hbad⟩
  · have hle : max (atSlope (leftU R) γ).natDegree (atSlope (leftV R) γ).natDegree ≤
        max (leftU R).natDegree (leftV R).natDegree :=
      max_le_max Polynomial.natDegree_map_le Polynomial.natDegree_map_le
    omega
  · have hS : locator node S ∣ locator node Finset.univ :=
      ⟨locator node (Finset.univ \ S),
        (Principal.locator_mul_sdiff node S Finset.univ (Finset.subset_univ S)).symm⟩
    exact hbad ((hG.2.2.2 G (lift_dvd_atSlope γ hGU) (lift_dvd_atSlope γ hGV)).trans hS)
theorem proof : Front6969.c1 := by
  classical
  intro u hfront T R γ hγ M
  let U := atSlope (leftU R) γ
  let V := atSlope (leftV R) γ
  let E : Finset I := Finset.univ.filter (fun i => M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i)
  let e : E → K := fun i => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)
  let x : E → K := fun i => node i.val
  have hEagree (i : I) (hi : i ∉ E) : u 0 i + γ * u 1 i = M.decoder.eval (node i) := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h⟩)
  have hEcard : E.card ≤ t := by
    have hsub : E ⊆ Finset.univ \ M.support := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => ?_⟩
      exact (Finset.mem_filter.mp hi).2 (M.hits i hs)
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      IRSProfile.card_index] at h
    exact h.trans (Nat.sub_le_sub_left M.agreement blockLength)
  have hheight : T.height ≤ heightCap := relation_height_le hfront T
  have hH : T.height < L := hheight.trans_lt (by change 33755 < 48658; decide)
  have hfit : k + T.height ≤ M.support.card :=
    have hcap : k + heightCap ≤ agreement := by
      change 164827 ≤ 179730
      decide
    ((Nat.add_le_add_left hheight k).trans hcap).trans M.agreement
  have hfix (i : I) : frobenius K p (node i) = node i := Native.native_domain_fixed i
  obtain ⟨hpair, hrel⟩ :=
    Strata.certificate_specializes p node (u 0) (u 1) k T.height R γ
  have hUle : U.natDegree ≤ T.height := hrel.degree_U
  have hVle : V.natDegree ≤ T.height := hrel.degree_V
  have hx : Function.Injective x := IRSProfile.domain.injective.comp Subtype.val_injective
  have he (i : E) : e i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp i.property).2)
  have herror (i : E) : U.eval (x i) * e i + V.eval (x i) * frobenius K p (e i) = 0 :=
    Strata.certificate_error_identity p node (u 0) (u 1) IRSProfile.domain.injective
      Native.native_domain_fixed k T.height R γ M.support hfit M.decoder M.degree M.hits i.val
  have hrank : (Strata.errorTwoMatrix (frobenius K p) x e L).rank = L + T.height :=
    (error_rank M E hEcard hEagree).symm.trans (rank_at_normal T hγ)
  obtain ⟨hU, hV⟩ := Strata.saturated_coefficients_nonzero (frobenius K p) x e hx U V
    T.height L hUle hVle hpair hH he herror hrank
  let G := GCDMonoid.gcd U V
  let C₀ := (Finset.univ : Finset E).filter (fun i => G.eval (x i) = 0)
  let S := C₀.image (fun i : E => i.val)
  obtain ⟨hC, hsum, _⟩ := Strata.normal_error_three_rank (frobenius K p) x e hx
    (fun i => hfix i.val) U V T.height L hUle hVle hpair hH he herror hrank
  have hmax : max U.natDegree V.natDegree = T.height := by
    obtain ⟨hle, hred⟩ := Strata.gcd_reduction_degrees U V hU hV
    change max (U / G).natDegree (V / G).natDegree + G.natDegree = T.height at hsum
    change G.natDegree ≤ max U.natDegree V.natDegree at hle
    change max (U / G).natDegree (V / G).natDegree =
      max U.natDegree V.natDegree - G.natDegree at hred
    omega
  have hS_card : S.card = G.natDegree :=
    (Finset.card_image_of_injective C₀ Subtype.val_injective).trans hC
  have hS_error (i : I) (hi : i ∈ S) : M.decoder.eval (node i) ≠ u 0 i + γ * u 1 i := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp j.property).2
  have hG : IsCommonGCD (locator node S) U V := by
    apply commonGCD_of_roots U V hV S _ hS_card
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  refine ⟨hU, hV, hmax, ⟨S, hS_error, hG⟩, ?_, valid_of_saturation R γ S hmax hG⟩
  intro i hi
  have hzero := (Finset.mem_filter.mp hi).2
  have hu0 : U.eval (node i) = 0 := by
    change (atSlope (leftU R) γ).eval (node i) = 0
    rw [eval_atSlope, hzero.1, eval_zero]
  have hv0 : V.eval (node i) = 0 := by
    change (atSlope (leftV R) γ).eval (node i) = 0
    rw [eval_atSlope, hzero.2, eval_zero]
  have hdiv : (Polynomial.X : (Polynomial K)) - C (node i) ∣ locator node S :=
    hG.2.2.2 _ (dvd_iff_isRoot.mpr hu0) (dvd_iff_isRoot.mpr hv0)
  have hroot : (locator node S).eval (node i) = 0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (by rw [eval_sub, eval_X, eval_C, sub_self])
  exact hS_error i ((Principal.locator_eval_zero_iff node IRSProfile.domain.injective S i).mp hroot)
end
end Front6969_1
end

end Merged_Front6969Rank1

-- merged module Front6969Rank2
section Merged_Front6969Rank2

set_option Elab.async false
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Front6969_2
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open P0 (Words k amplitudeDegree)
open K1_9 (K I node twist pencil fold pencil_degree
  seedCoeff crossValue CoefficientIdentities sixNorm_mul sixNorm_ne_zero)
open K1_9 (seedCoeff_degree)
open P0_5 (coefficientsAt pow_eq_twist threeUAt_native relationOnAt_native)
abbrev heightBound : ℕ := Front6969.heightCap
structure PolarData (u : Words) where
  a : (Polynomial K)
  b : (Polynomial K)
  A : Fin 2 → (Polynomial K)
  Q : K → K → (Polynomial K)
  a_ne : a ≠ 0
  norms_ne : K1.sixNorm a ≠ K1.sixNorm b
  primitive : IsCoprime (A 0) (A 1)
  a_bound : a.natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound
  b_bound : b.natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound
  Q_degree : ∀ r s, (Q r s).degree < (k + heightBound : ℕ)
  nodes : ∀ r s i,
    (Q r s).eval (node i) =
      a.eval (node i) * twist ((pencil (A 0) (A 1) r).eval (node i)) * fold u s i -
      b.eval (node i) * (pencil (A 0) (A 1) s).eval (node i) * twist (fold u r i)
abbrev PolarData.amp {u : Words} (D : PolarData u) := pencil (D.A 0) (D.A 1)
private theorem polarData_of_set {u : Words} (S : Finset I) (height : ℕ)
    (a b : (Polynomial K)) (A : Fin 2 → (Polynomial K)) (output : P0.Bivar)
    (hh : height + S.card ≤ heightBound)
    (hout : output.degree < (k + height : ℕ))
    (hfirst : a.natDegree + amplitudeDegree (A 0) (A 1) ≤ height)
    (hsecond : b.natDegree + amplitudeDegree (A 0) (A 1) ≤ height)
    (hane : a ≠ 0) (hn : K1.sixNorm a ≠ K1.sixNorm b) (hA : IsCoprime (A 0) (A 1))
    (hc : ∀ i ∉ S, CoefficientIdentities u a b A output i) : Nonempty (PolarData u) := by
  classical
  let g := locator node S
  let v (j : ℕ) := g * seedCoeff output j
  have hg : g.natDegree = S.card := locator_natDegree _ _
  have hd (j : ℕ) : (v j).degree < (k + heightBound : ℕ) := by
    have h := Strata.degree_mul_lt_add g (seedCoeff output j) g.natDegree
      (k + height) le_rfl (seedCoeff_degree _ _ _ hout)
    exact h.trans_le (by exact_mod_cast (show k + height + g.natDegree ≤ k + heightBound by omega))
  have ha : (g * a).natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound := by
    have h := natDegree_mul_le (p := g) (q := a)
    omega
  have hb : (g * b).natDegree + amplitudeDegree (A 0) (A 1) ≤ heightBound := by
    have h := natDegree_mul_le (p := g) (q := b)
    omega
  have hgn : g ≠ 0 := (locator_monic node S).ne_zero
  refine ⟨⟨g * a, g * b, A,
    fun r s => pencil (pencil (v 0) (v 1) s) (pencil (v K1.p) (v (K1.p + 1)) s) (twist r),
    mul_ne_zero hgn hane, ?_, hA, ha, hb, ?_, ?_⟩⟩
  · intro h
    rw [sixNorm_mul, sixNorm_mul] at h
    exact hn (mul_left_cancel₀ (sixNorm_ne_zero hgn) h)
  · intro r s
    exact pencil_degree (pencil_degree (hd 0) (hd 1) s)
      (pencil_degree (hd K1.p) (hd (K1.p + 1)) s) _
  · intro r s i
    by_cases hi : i ∈ S
    · have hz : g.eval (node i) = 0 := locator_eval_zero node _ i hi
      simp only [pencil, v, eval_mul, eval_add, eval_C, hz, zero_mul, mul_zero, add_zero, sub_zero]
    obtain ⟨h0, h1, h2, h3⟩ := hc i hi
    simp only [pencil, fold, v, eval_add, eval_mul, eval_C, h0, h1, h2, h3,
      crossValue, map_add, map_mul]
    ring
end
end Front6969_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Front6969_2
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open Front6969 (Words k agreement amplitudeDegree)
open K1_9 (K I node twist pencil fold map_eval_node pencil_natDegree pencil_degree
  degree_sub_lt eq_on_nodes sixNorm_mul sixNorm_twist sixNorm_ne_zero)
open K1_9 (all_card affine_zero residual fold_residual)
private theorem amp_natDegree_le {u : Words} (D : PolarData u) (z : K) :
    (D.amp z).natDegree ≤ amplitudeDegree (D.A 0) (D.A 1) :=
  pencil_natDegree ..
private theorem PolarData.amp_nonzero_at {u} (D : PolarData u) {r s : K}
    (hrs : r ≠ s) (i : I) : (D.amp r).eval (node i) ≠ 0 ∨ (D.amp s).eval (node i) ≠ 0 := by
  by_contra! hz
  obtain ⟨hr, hs⟩ := hz
  simp only [PolarData.amp, pencil, eval_add, eval_mul, eval_C] at hr hs
  have hb : (r-s) * (D.A 1).eval (node i) = 0 := by linear_combination hr - hs
  have h1 := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hrs)
  have h0 : (D.A 0).eval (node i) = 0 := by simpa [h1] using hr
  obtain ⟨P, Q, hPQ⟩ := D.primitive
  have h := congrArg (Polynomial.eval (node i)) hPQ
  simp only [eval_add, eval_mul, h0, h1, mul_zero, add_zero, eval_one, zero_ne_one] at h
private def PolarData.cross {u} (D : PolarData u) (r s : K) (P Q : (Polynomial K)) : (Polynomial K) :=
  D.a * (D.amp r).map twist * Q - D.b * D.amp s * P.map twist
private theorem PolarData.cross_degree {u} (D : PolarData u) (r s : K)
    {P Q : (Polynomial K)} (hP : P.degree < k) (hQ : Q.degree < k) :
    (D.cross r s P Q).degree < (k + heightBound : ℕ) := by
  have hl : (D.a * (D.amp r).map twist).natDegree ≤ heightBound :=
    natDegree_mul_le.trans <|
      (Nat.add_le_add_left (natDegree_map_le.trans (amp_natDegree_le D r)) _).trans D.a_bound
  have hr : (D.b * D.amp s).natDegree ≤ heightBound :=
    natDegree_mul_le.trans <|
      (Nat.add_le_add_left (amp_natDegree_le D s) _).trans D.b_bound
  exact degree_sub_lt
    (Strata.degree_mul_lt_add _ _ heightBound k hl hQ)
    (Strata.degree_mul_lt_add _ _ heightBound k hr (degree_map_le.trans_lt hP))
private theorem PolarData.decoder_identity {u} (D : PolarData u) (z : K)
    (S : Finset I) (P : (Polynomial K)) (hS : agreement ≤ S.card) (hP : P.degree < k)
    (hits : ∀ i ∈ S, P.eval (node i) = fold u z i) : D.cross z z P P = D.Q z z := by
  have hcard := (show k + heightBound ≤ agreement by decide).trans hS
  have hb : ((k + heightBound : ℕ) : WithBot ℕ) ≤ S.card := by exact_mod_cast hcard
  apply eq_on_nodes S _ _ ((D.cross_degree z z hP hP).trans_le hb) ((D.Q_degree z z).trans_le hb)
  intro i hi
  simp only [PolarData.cross, eval_sub, eval_mul, map_eval_node, hits i hi, D.nodes]
private def PolarData.subtract {u} (D : PolarData u) (P Q : (Polynomial K))
    (hP : P.degree < k) (hQ : Q.degree < k) : PolarData (residual u P Q) where
  a := D.a
  b := D.b
  A := D.A
  Q r s := D.Q r s - D.cross r s (pencil P Q r) (pencil P Q s)
  a_ne := D.a_ne
  norms_ne := D.norms_ne
  primitive := D.primitive
  a_bound := D.a_bound
  b_bound := D.b_bound
  Q_degree r s := degree_sub_lt (D.Q_degree r s)
    (D.cross_degree r s (pencil_degree hP hQ r) (pencil_degree hP hQ s))
  nodes r s i := by
    simp only [eval_sub, D.nodes, PolarData.cross, eval_mul, map_eval_node, fold_residual, map_sub]
    ring
private theorem PolarData.offdiag_zero {u} (D : PolarData u) {r s : K}
    (hr : D.amp r ≠ 0) (hs : D.amp s ≠ 0) (hrr : D.Q r r = 0) (hss : D.Q s s = 0) :
    D.Q r s = 0 := by
  let E := D.amp s * (D.amp r).map twist
  let d := amplitudeDegree (D.A 0) (D.A 1)
  have hd : d ≤ heightBound := (Nat.le_add_left _ _).trans D.a_bound
  have hE : E.natDegree ≤ d + d := natDegree_mul_le.trans
    (Nat.add_le_add (amp_natDegree_le D s) (natDegree_map_le.trans (amp_natDegree_le D r)))
  have hl : (D.b * E).natDegree ≤ heightBound + heightBound := by
    have hb : D.b.natDegree + d ≤ heightBound := D.b_bound
    exact natDegree_mul_le.trans (by omega)
  have ht : (D.a.map twist * E.map twist).natDegree ≤ heightBound + heightBound := by
    have ha : D.a.natDegree + d ≤ heightBound := D.a_bound
    exact natDegree_mul_le.trans
      ((Nat.add_le_add natDegree_map_le natDegree_map_le).trans (by omega))
  have hcut : ((k + heightBound + (heightBound + heightBound) : ℕ) : WithBot ℕ) ≤
      (Finset.univ : Finset I).card := by
    rw [all_card]
    exact_mod_cast (show k + heightBound + (heightBound + heightBound) ≤ 262144 by decide)
  have heq : D.b * E * (D.Q r s).map twist = D.a.map twist * E.map twist * D.Q r s := by
    apply eq_on_nodes Finset.univ _ _
      ((Strata.degree_mul_lt_add _ _ _ _ hl (degree_map_le.trans_lt (D.Q_degree r s))).trans_le hcut)
      ((Strata.degree_mul_lt_add _ _ _ _ ht (D.Q_degree r s)).trans_le hcut)
    intro i _
    have h₁ := (D.nodes r r i).symm
    have h₂ := (D.nodes s s i).symm
    rw [hrr, eval_zero] at h₁
    rw [hss, eval_zero] at h₂
    have hσ := congrArg (fun x => twist x) h₁
    simp only [map_sub, map_mul, map_zero] at hσ
    simp only [E, eval_mul, map_eval_node, D.nodes, map_sub, map_mul]
    linear_combination
      -(twist (D.a.eval (node i))) * twist (twist ((D.amp r).eval (node i))) *
        twist ((D.amp r).eval (node i)) * h₂ +
      D.b.eval (node i) * (D.amp s).eval (node i) * twist ((D.amp s).eval (node i)) * hσ
  by_contra hne
  have hn : E ≠ 0 := mul_ne_zero hs ((Polynomial.map_ne_zero_iff twist.injective).mpr hr)
  have hN := congrArg K1.sixNorm heq
  simp only [sixNorm_mul, sixNorm_twist] at hN
  exact D.norms_ne (mul_right_cancel₀ (sixNorm_ne_zero hn)
    (mul_right_cancel₀ (sixNorm_ne_zero hne) hN.symm))
private theorem PolarData.zero_of_diagonal_zeros {u} (D : PolarData u) {r s : K}
    (hrs : r ≠ s) (hr : D.amp r ≠ 0) (hs : D.amp s ≠ 0)
    (hrr : D.Q r r = 0) (hss : D.Q s s = 0) (y z : K) : D.Q y z = 0 := by
  have hrs' := D.offdiag_zero hr hs hrr hss
  have hsr' := D.offdiag_zero hs hr hss hrr
  apply eq_on_nodes Finset.univ _ _ (by rw [all_card]; exact (D.Q_degree y z).trans_le (by exact_mod_cast (show k + heightBound ≤ 262144 by decide)))
    (by rw [all_card, degree_zero]; exact WithBot.bot_lt_coe 262144)
  intro i _
  let f (r s : K) := (D.Q r s).eval (node i)
  have right (x γ : K) : f x γ = f x 0 + id γ * (f x 1 - f x 0) := by
    simp only [f, D.nodes, pencil, fold, eval_add, eval_mul, eval_C, id_eq]
    ring
  have left (x γ : K) : f γ x = f 0 x + twist γ * (f 1 x - f 0 x) := by
    simp only [f, D.nodes, pencil, fold, eval_add, eval_mul, eval_C, map_add, map_mul,
      map_zero, map_one]
    ring
  have h₁ : f r z = 0 := affine_zero (f r) id Function.injective_id hrs (right r)
    (by simp [f, hrr]) (by simp [f, hrs']) z
  have h₂ : f s z = 0 := affine_zero (f s) id Function.injective_id hrs (right s)
    (by simp [f, hsr']) (by simp [f, hss]) z
  simpa only [eval_zero] using affine_zero (fun γ => f γ z) twist twist.injective hrs (left z) h₁ h₂ y
private theorem PolarData.decoder_zero {u} (D : PolarData u) (hQ : ∀ r s, D.Q r s = 0) (z : K)
    (S : Finset I) (P : (Polynomial K)) (hS : agreement ≤ S.card) (hP : P.degree < k)
    (hits : ∀ i ∈ S, P.eval (node i) = fold u z i) : P = 0 := by
  classical
  by_cases hz : D.amp z = 0
  · let S' := S.filter (fun i => D.a.eval (node i) ≠ 0)
    let roots := S.filter (fun i => D.a.eval (node i) = 0)
    have hroots : roots.card ≤ D.a.natDegree := by
      rw [← Finset.card_image_of_injective roots node.injective]
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Polynomial.mem_roots D.a_ne).mpr (Finset.mem_filter.mp hi).2
    have hsum : roots.card + S'.card = S.card := Finset.card_filter_add_card_filter_not ..
    have ha : D.a.natDegree ≤ heightBound := (Nat.le_add_right _ _).trans D.a_bound
    have hmargin : k + heightBound ≤ agreement := by decide
    have hcard : k ≤ S'.card := by omega
    apply eq_on_nodes S' _ _ (hP.trans_le (by exact_mod_cast hcard))
      (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
    intro i hi
    have hi' : i ∈ S ∧ D.a.eval (node i) ≠ 0 := Finset.mem_filter.mp hi
    obtain ⟨hiS, hia⟩ := hi'
    rw [hits i hiS, eval_zero]
    obtain ⟨r, hr⟩ : ∃ r, (D.amp r).eval (node i) ≠ 0 := by
      rcases D.amp_nonzero_at zero_ne_one i with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    have he := (D.nodes r z i).symm
    simp only [hQ, hz, eval_zero, mul_zero, zero_mul, sub_zero] at he
    have ht : twist ((D.amp r).eval (node i)) ≠ 0 := by
      intro h
      exact hr (twist.injective (h.trans (map_zero twist).symm))
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hia ht)
  · have he := D.decoder_identity z S P hS hP hits
    rw [hQ, PolarData.cross] at he
    by_contra hne
    have hN := congrArg K1.sixNorm (sub_eq_zero.mp he)
    simp only [sixNorm_mul, sixNorm_twist] at hN
    exact D.norms_ne (mul_right_cancel₀ (sixNorm_ne_zero hz)
      (mul_right_cancel₀ (sixNorm_ne_zero hne) hN))
theorem pencil_of_marks {u : Words} (D : PolarData u) (Γ : Finset K)
    (M : ∀ z ∈ Γ, Front6969.BadMark u z) :
    Γ.card ≤ 2 ∨ ∃ P Q : (Polynomial K), P.degree < k ∧ Q.degree < k ∧
      ∀ z (hz : z ∈ Γ), (M z hz).decoder = pencil P Q z := by
  classical
  let G := Γ.filter (fun z => D.amp z ≠ 0)
  by_cases hsmall : G.card ≤ 1
  · let zeros := Γ.filter (fun z => D.amp z = 0)
    have hZ : zeros.card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro r s hr hs
      by_contra hrs
      have hr' := (Finset.mem_filter.mp hr).2
      have hs' := (Finset.mem_filter.mp hs).2
      simpa [hr', hs'] using D.amp_nonzero_at hrs (0 : I)
    have hsum : zeros.card + G.card = Γ.card := Finset.card_filter_add_card_filter_not ..
    exact Or.inl (by omega)
  right
  obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
  obtain ⟨hrΓ, hrA⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsΓ, hsA⟩ := Finset.mem_filter.mp hs
  let Wr := (M r hrΓ).decoder
  let Ws := (M s hsΓ).decoder
  let Q := C ((s-r)⁻¹) * (Ws-Wr)
  let P := Wr - C r * Q
  have hWr : Wr.degree < k := (M r hrΓ).degree
  have hWs : Ws.degree < k := (M s hsΓ).degree
  have scale (c : K) (V : (Polynomial K)) (hV : V.degree < k) : (C c * V).degree < k := by
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe k
    · simpa only [degree_C_mul hc] using hV
  have hQ : Q.degree < k := scale _ _ (degree_sub_lt hWs hWr)
  have hP : P.degree < k := degree_sub_lt hWr (scale _ _ hQ)
  have hpr : pencil P Q r = Wr := by simp [pencil, P]
  have hps : pencil P Q s = Ws := by
    have hc : (C s - C r : (Polynomial K)) * C ((s-r)⁻¹) = 1 := by
      rw [← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hrs.symm), map_one]
    calc
      pencil P Q s = Wr + ((C s - C r) * C ((s-r)⁻¹)) * (Ws-Wr) := by
        simp only [pencil, P, Q]
        ring
      _ = Ws := by rw [hc, one_mul, add_comm, sub_add_cancel]
  let D' := D.subtract P Q hP hQ
  have hd (z : K) (hz : z ∈ Γ) (h : pencil P Q z = (M z hz).decoder) : D'.Q z z = 0 := by
    change D.Q z z - D.cross z z (pencil P Q z) (pencil P Q z) = 0
    rw [h, D.decoder_identity z _ _ (M z hz).agreement (M z hz).degree (M z hz).hits, sub_self]
  have hzero := D'.zero_of_diagonal_zeros hrs hrA hsA (hd r hrΓ hpr) (hd s hsΓ hps)
  refine ⟨P, Q, hP, hQ, fun z hz => sub_eq_zero.mp ?_⟩
  let W := M z hz
  change W.decoder - pencil P Q z = 0
  apply D'.decoder_zero hzero z W.support _ W.agreement (degree_sub_lt W.degree (pencil_degree hP hQ z))
  intro i hi
  rw [fold_residual, eval_sub, W.hits i hi]
  rfl
end
end Front6969_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
namespace Front6969_2
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open Front6969 (Words k agreement t amplitudeDegree)
open K1_9 (K I node pencil CoefficientIdentities)
open P0_5 (coefficientsAt pow_eq_twist threeUAt_native relationOnAt_native)
private theorem coefficients {u : Words} {T : Front6969.TwoActive u} {R : Front6969.Relation T}
    {D : Front6969.Reduction u T R} (B : Front6969.RankThree u T R D) (hp : Front6969.Parallel B)
    (i : I) (hi : i ∉ Front6969.fixedNodes R) :
    CoefficientIdentities u B.a B.b B.α B.output i := by
  have hnodes : P0_5.relationOnAt P0.p u (Front6969.fixedNodes R) (P0_5.threeUAt P0.p B.a B.β)
      (P0.threeV B.b B.α) B.output := by
    rw [threeUAt_native, relationOnAt_native]
    exact B.nodes
  exact coefficientsAt P0.p (by decide) pow_eq_twist u (Front6969.fixedNodes R)
    B.a B.b B.α B.β B.output hp hnodes i hi
private theorem polarData_of_parallel {u : Words} {T : Front6969.TwoActive u} {R : Front6969.Relation T}
    {D : Front6969.Reduction u T R} (B : Front6969.RankThree u T R D)
    (hu : Front6969.FrontRemainder u) (hp : Front6969.Parallel B) (hn : ¬ Front6969.UnitNorm B) :
    Nonempty (PolarData u) := by
  have hh : D.height + (Front6969.fixedNodes R).card ≤ heightBound := by
    rw [D.height_eq]
    exact (Front6969.relation_height_le hu T).trans (by decide)
  have hfirst := (congrArg (fun A : Fin 2 → (Polynomial K) =>
    B.a.natDegree + amplitudeDegree (A 0) (A 1) ≤ D.height) hp).mpr B.first_degree
  exact polarData_of_set (Front6969.fixedNodes R) D.height B.a B.b B.α B.output hh
    B.output_degree hfirst B.second_degree B.a_ne hn B.α_primitive (coefficients B hp)
private theorem pencil_count {u : Words} (Γ : Finset K)
    (M : ∀ z ∈ Γ, Front6969.BadMark u z) {P Q : (Polynomial K)} (hP : P.degree < k)
    (hQ : Q.degree < k) (h : ∀ z (hz : z ∈ Γ), (M z hz).decoder = pencil P Q z) :
    Γ.card ≤ t + 1 := by
  classical
  by_cases hΓ : Γ.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hΓ]
  obtain ⟨r, hr⟩ := hΓ
  let S := (M r hr).support
  let nonjoint (i : I) := P.eval (node i) ≠ u 0 i ∨ Q.eval (node i) ≠ u 1 i
  have hits {z : K} (hz : z ∈ Γ) {i : I} (hi : i ∈ (M z hz).support) :
      P.eval (node i) + z * Q.eval (node i) = u 0 i + z * u 1 i := by
    simpa only [h z hz, pencil, eval_add, eval_mul, eval_C] using (M z hz).hits i hi
  have unique {z t : K} (hz : z ∈ Γ) (ht : t ∈ Γ) {i : I}
      (hi : i ∈ (M z hz).support) (hj : i ∈ (M t ht).support) (hn : nonjoint i) : z = t := by
    by_contra hne
    have h₁ := hits hz hi
    have h₂ := hits ht hj
    have hw : (z-t) * (Q.eval (node i) - u 1 i) = 0 := by linear_combination h₁ - h₂
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hne))
    rw [he, add_right_cancel_iff] at h₁
    exact hn.elim (fun hbad => hbad h₁) (fun hbad => hbad he)
  have witness (z : ↥(Γ.erase r)) :
      ∃ i ∈ (M z.val (Finset.mem_erase.mp z.property).2).support, nonjoint i := by
    let W := M z.val (Finset.mem_erase.mp z.property).2
    by_contra hw
    apply W.nonjoint
    refine ⟨⟨P, hP, ?_⟩, ⟨Q, hQ, ?_⟩⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inl hn⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inr hn⟩
  choose f hf hn using witness
  let g : ↥(Γ.erase r) → ↥((Finset.univ : Finset I) \ S) := fun z =>
    ⟨f z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
      (Finset.mem_erase.mp z.property).1 (unique (Finset.mem_erase.mp z.property).2 hr (hf z) hi (hn z))⟩⟩
  have hg : Function.Injective g := by
    intro z t hzt
    have he : f z = f t := congrArg Subtype.val hzt
    apply Subtype.ext
    have ht := hf t
    rw [← he] at ht
    exact unique (Finset.mem_erase.mp z.property).2 (Finset.mem_erase.mp t.property).2 (hf z) ht (hn z)
  have hcard := Finset.card_le_card_of_injective hg
  have he := Finset.card_erase_add_one hr
  have hS : agreement ≤ S.card := (M r hr).agreement
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, IRSProfile.card_index] at hcard
  change 179730 ≤ S.card at hS
  change Γ.card ≤ 82415
  omega
theorem proof : Front6969.c2 := by
  intro u hu T R D B _ hp hn Γ hΓ _
  classical
  obtain ⟨data⟩ := polarData_of_parallel B hu hp hn
  let M (z : K) (hz : z ∈ Γ) := Classical.choice (Front6969.bad_mark u Γ hΓ z hz)
  rcases pencil_of_marks data Γ M with
    hsmall | ⟨P, Q, hP, hQ, h⟩
  · exact hsmall.trans (by decide)
  · exact pencil_count Γ M hP hQ h
end
end Front6969_2
end

end Merged_Front6969Rank2

end Merged_Front6969Rank2
end Z6969Source2220

-- Source: ProximityPrize.SubmissionLower.ProfileBanks
section Z6969Source2221
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace Research6969.ProfileBanks

open scoped BigOperators

abbrev sourceCutoff := 4 * Profile.agreement - 1
abbrev weightedCutoff := sourceCutoff

namespace RankThree

open P0 (blockLength k)
open P1_3At6970 (Bank jet_quotient cutDegree)
open P0_6 (sum_rows ceil_sq_div_eq)

def quotientSurplus (bank : Bank) (n h : ℕ) : Prop :=
  n * (K1_10.jetDim 4 bank.first bank.second -
      K1_10.jetDim 3 (bank.first - 1) (bank.second - 1)) <
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second -
      K1_10.sourceDim (sourceCutoff - (k - 1) - h) 4
        (bank.first - 1) (bank.second - 1)
private theorem source_st : K1_10.sourceDim sourceCutoff 5 19 18 = 1989792126 := by
  let rows : Fin 6 → ℕ := ![820535000, 550920295, 339612480, 183132262, 77476064, 18116025]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 6, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 1989792126 := by decide
private theorem source_ts : K1_10.sourceDim sourceCutoff 5 18 19 = 1989792126 := by
  let rows : Fin 6 → ℕ := ![824109895, 551238120, 338436782, 181702304, 76506825, 17798200]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 6, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 1989792126 := by decide
private theorem multiple_st : K1_10.sourceDim 563519 4 18 17 = 997402241 := by
  let rows : Fin 5 → ℕ := ![482998050, 291977280, 152112583, 59720608, 10593720]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 5, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 997402241 := by decide
private theorem multiple_ts : K1_10.sourceDim 563519 4 17 18 = 997402241 := by
  let rows : Fin 5 → ℕ := ![484701120, 291793610, 151339520, 59131215, 10436776]
  unfold K1_10.sourceDim
  calc
    _ = ∑ i : Fin 5, rows i := by
      refine sum_rows _ rows ?_
      intro i
      fin_cases i <;> decide
    _ = 997402241 := by decide
private theorem source_corner (bank : Bank) :
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second = 1989792126 := by
  cases bank
  · exact source_st
  · exact source_ts
private theorem multiple_corner (bank : Bank) :
    K1_10.sourceDim 563519 4 (bank.first - 1) (bank.second - 1) = 997402241 := by
  cases bank
  · exact multiple_st
  · exact multiple_ts
theorem minimum_surplus (bank : Bank) :
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second -
      K1_10.sourceDim 563519 4 (bank.first - 1) (bank.second - 1) =
      blockLength * 3785 + 174845 := by
  rw [source_corner, multiple_corner]
  decide
theorem rank_three_bank_surplus (bank : Bank) (n h : ℕ) (hn : n ≤ blockLength) (hh : 24329 ≤ h) :
    quotientSurplus bank n h := by
  let s := bank.first - 1
  let t := bank.second - 1
  have hm : K1_10.sourceDim (sourceCutoff - (k - 1) - h) 4 s t ≤
      K1_10.sourceDim 563519 4 s t := by
    have hcut : sourceCutoff - (k - 1) - 24329 = 563519 := by decide
    rw [← hcut]
    unfold K1_10.sourceDim
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.sub_le_sub_left hh _) _) _))
  unfold quotientSurplus
  rw [jet_quotient]
  have hd := minimum_surplus bank
  have hs : n * 3785 ≤ blockLength * 3785 := Nat.mul_le_mul_right _ hn
  calc
    n * 3785 ≤ blockLength * 3785 := hs
    _ < blockLength * 3785 + 174845 := Nat.lt_add_of_pos_right (by decide)
    _ = _ := hd.symm
    _ ≤ _ := Nat.sub_le_sub_left hm _
def incidenceRatio : ℚ :=
  (((blockLength - (k - 1)) * cutDegree : ℕ) : ℚ) / ((Profile.agreement - (k - 1) : ℕ) : ℚ)

def regularPrice : ℕ := ⌈((210 : ℕ) : ℚ) * incidenceRatio ^ 2⌉₊

theorem regularPrice_exact : regularPrice = 176018012610796175 := by
  unfold regularPrice incidenceRatio
  exact ceil_sq_div_eq 0x147ffafff86 48659 210 176018012610796175
    (by decide) (by decide) (by decide) (by decide)

theorem bank_price_le (bank : Bank) :
    regularPrice + bank.graphFee ≤ 250000000000000000 := by
  rw [regularPrice_exact]
  cases bank <;> decide


end RankThree

namespace RankFour

open P0 (blockLength)
open P2_4At6970 (Bank)
abbrev heightCap := Profile.heightCap

def originalFloor : Bank → ℕ
  | .w12 | .w21 | .w22 | .w22Swapped => 24329
  | _ => 32439

open K1_11 (V J)
open P0_7 (countRow gradeRow count grade contactRow V_affine rational_fee)
open P1_4 (dims_5_16_10 dims_4_15_8 jets_4_16_10 jets_3_15_8 dims_5_8_7 dims_4_7_4 jets_4_8_7 jets_3_7_4 dims_5_10_16 dims_4_8_15 jets_4_10_16 jets_3_8_15 dims_5_11_10 dims_4_9_8 jets_4_11_10 jets_3_9_8 dims_5_8_6 dims_4_6_3 jets_4_8_6 jets_3_6_3 dims_5_7_8 dims_4_4_7 jets_4_7_8 jets_3_4_7 dims_5_6_8 dims_4_3_6 jets_4_6_8 jets_3_3_6 dims_4_3_5 jets_3_3_5)
open P2_4At6970 (dims_5_10_11 jets_4_10_11 dims_4_8_9 jets_3_8_9 dims_4_5_3 jets_3_5_3)
private theorem surplus_of_stats (h H e N lo s t ds dt c g c' g' j : ℕ)
    (hlo : lo ≤ h) (hmax : h ≤ 33755) (hH : H + e = h) (hN : N + e = 262144)
    (hc : count 5 s t = c) (hg : grade 5 s t = g)
    (hc' : count 4 (s-ds) (t-dt) = c') (hg' : grade 4 (s-ds) (t-dt) = g')
    (hj : J 4 s t - J 3 (s-ds) (t-dt) = j) (hgain : c' ≤ j)
    (hmargin : 262144 * j + (587849 - lo) * c' + 131071 * g <
      718920 * c + 131071 * g') :
    N * (J 4 s t - J 3 (s-ds) (t-dt)) + V (718919 - 131071 - H) 131071 4 (s-ds) (t-dt)
      < V 718919 131071 5 s t := by
  have hv := V_affine 718919 131071 5 s t (by decide)
  have hv' := V_affine (718919 - 131071 - H) 131071 4 (s-ds) (t-dt) (by omega)
  rw [hc, hg] at hv
  rw [hc', hg'] at hv'
  have hw : 718919 - 131071 - H + 1 ≤ (587849 - lo) + e := by omega
  have hm : N * j + (718919 - 131071 - H + 1) * c' ≤
      262144 * j + (587849 - lo) * c' := by
    calc
      _ ≤ N * j + ((587849 - lo) + e) * c' :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _
      _ = N * j + e * c' + (587849 - lo) * c' := by ring
      _ ≤ N * j + e * j + (587849 - lo) * c' :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hgain) _) _
      _ = _ := by rw [← Nat.add_mul, hN]
  rw [hj]
  omega
theorem rank_four_bank_surplus (b : Bank) (h H e N : ℕ) (hlo : originalFloor b ≤ h)
    (hmax : h ≤ heightCap) (hH : H + e = h) (hN : N + e = blockLength) :
    N * (J 4 b.s b.t - J 3 (b.s - b.dS) (b.t - b.dT)) +
      V (weightedCutoff - 131071 - H) 131071 4 (b.s - b.dS) (b.t - b.dT) <
      V weightedCutoff 131071 5 b.s b.t := by
  cases b with
  | w12 =>
    exact surplus_of_stats h H e N 24329 16 11 1 2 3304 10374 1895 4764 2180
      hlo hmax hH hN (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide)
  | w13 =>
    exact surplus_of_stats h H e N 32439 8 7 1 3 952 2814 355 809 855
      hlo hmax hH hN dims_5_8_7.1 dims_5_8_7.2 dims_4_7_4.1 dims_4_7_4.2
      (by rw [jets_4_8_7, jets_3_7_4]) (by decide) (by decide)
  | w21 =>
    exact surplus_of_stats h H e N 24329 11 16 2 1 3304 10374 1895 4764 2180
      hlo hmax hH hN (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide)
  | w22 =>
    exact surplus_of_stats h H e N 24329 11 10 2 2 2002 6174 985 2419 1495
      hlo hmax hH hN dims_5_11_10.1 dims_5_11_10.2 dims_4_9_8.1 dims_4_9_8.2
      (by rw [jets_4_11_10, jets_3_9_8]) (by decide) (by decide)
  | w22Swapped =>
    exact surplus_of_stats h H e N 24329 10 11 2 2 2002 6174 985 2419 1495
      hlo hmax hH hN dims_5_10_11.1 dims_5_10_11.2 dims_4_8_9.1 dims_4_8_9.2
      (by rw [jets_4_10_11, jets_3_8_9]) (by decide) (by decide)
  | w23 =>
    exact surplus_of_stats h H e N 32439 8 6 2 3 798 2324 215 459 800
      hlo hmax hH hN dims_5_8_6.1 dims_5_8_6.2 dims_4_6_3.1 dims_4_6_3.2
      (by rw [jets_4_8_6, jets_3_6_3]) (by decide) (by decide)
  | w31 =>
    exact surplus_of_stats h H e N 32439 7 8 3 1 952 2814 355 809 855
      hlo hmax hH hN dims_5_7_8.1 dims_5_7_8.2 dims_4_4_7.1 dims_4_4_7.2
      (by rw [jets_4_7_8, jets_3_4_7]) (by decide) (by decide)
  | w32 =>
    exact surplus_of_stats h H e N 32439 6 8 3 2 798 2324 215 459 800
      hlo hmax hH hN dims_5_6_8.1 dims_5_6_8.2 dims_4_3_6.1 dims_4_3_6.2
      (by rw [jets_4_6_8, jets_3_3_6]) (by decide) (by decide)
  | w33 =>
    exact surplus_of_stats h H e N 32439 6 8 3 3 798 2324 175 364 835
      hlo hmax hH hN dims_5_6_8.1 dims_5_6_8.2 dims_4_3_5.1 dims_4_3_5.2
      (by rw [jets_4_6_8, jets_3_3_5]) (by decide) (by decide)
  | w33Swapped =>
    exact surplus_of_stats h H e N 32439 8 6 3 3 798 2324 175 364 835
      hlo hmax hH hN dims_5_8_6.1 dims_5_8_6.2 dims_4_5_3.1 dims_4_5_3.2
      (by rw [jets_4_8_6, jets_3_5_3]) (by decide) (by decide)
def chartRate (b : Bank) : ℚ := (131073 / 48659 : ℚ) * b.M
def chartFee (b : Bank) : ℚ := b.E * chartRate b ^ 2
abbrev tariff : ℕ := 250000000000000000
private theorem priced (E M zeroFee cap : ℕ)
    (h : zeroFee * 48659^2 + 5 * E * (131073*M)^2 ≤ cap * 48659^2)
    (hc : cap ≤ tariff) :
    (zeroFee : ℚ) + 5 * ((E : ℚ) * ((131073 / 48659 : ℚ) * M)^2) ≤ tariff :=
  (rational_fee E M zeroFee cap 131073 48659 (by decide) h).trans (by exact_mod_cast hc)
local notation "fee!" e "," m "," z "," c => priced e m z c (by decide) (by decide)
theorem bank_fee (b : Bank) : (b.zeroFee : ℚ) + 5 * chartFee b ≤ tariff := by
  cases b with
  | w12 => exact fee! 37, 9437077, 0x7f0000025, 250000000000000000
  | w21 => exact fee! 37, 9437077, 0x7f0000025, 250000000000000000
  | w22Swapped => exact fee! 36, 9174936, 0x7f0000024, 250000000000000000
  | w13 => exact fee! 30, 7602090, 0x86f00001e, 250000000000000000
  | w31 => exact fee! 30, 7602090, 0x3f800001e, 250000000000000000
  | w23 => exact fee! 34, 8650654, 0x7f0000022, 250000000000000000
  | w32 => exact fee! 34, 8650654, 0x673000022, 250000000000000000
  | w33 => exact fee! 39, 9961359, 0x8ee000027, 250000000000000000
  | w22 => exact fee! 36, 9174936, 0x771000024, 250000000000000000
  | w33Swapped => exact fee! 39, 9961359, 0x7f0000027, 250000000000000000

theorem bank_rate_ge (b : Bank) : (262144 : ℚ) ≤ chartRate b := by
  have hm : (262144 : ℕ) ≤ b.M := by cases b <;> decide
  have hr : (1 : ℚ) ≤ 131073 / 48659 := by
    apply (le_div_iff₀ (by positivity : (0 : ℚ) < 48659)).mpr
    rw [one_mul]
    exact_mod_cast (show (48659 : ℕ) ≤ 131073 by decide)
  exact (by exact_mod_cast hm : (262144 : ℚ) ≤ b.M).trans
    (by simpa only [one_mul, chartRate] using
      mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℚ) ≤ b.M))


end RankFour
end Research6969.ProfileBanks
end Z6969Source2221

-- Source: ProximityPrize.SubmissionLower.ProfileFrontRankThree
section Z6969Source2222
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit true
section
namespace Front6969_3
noncomputable section
open Front6969 Polynomial
open P1_3At6970 (Bank cutDegree)
def leftCoeff {u T R D} (B : RankThree u T R D) (l : Fin 2) : (Polynomial K) :=
  B.a * (B.β l).map twist
def rightCoeff {u T R D} (B : RankThree u T R D) (j : Fin 2) : (Polynomial K) :=
  -(B.b * B.α j)
abbrev sourceCutoff : ℕ := 4 * agreement - 1
def quotientSurplus (bank : Bank) (n h : ℕ) : Prop :=
  n * (K1_10.jetDim 4 bank.first bank.second -
      K1_10.jetDim 3 (bank.first - 1) (bank.second - 1)) <
    K1_10.sourceDim sourceCutoff 5 bank.first bank.second -
      K1_10.sourceDim (sourceCutoff - (k - 1) - h) 4
        (bank.first - 1) (bank.second - 1)
def incidenceRatio : ℚ :=
  (((blockLength - (k - 1)) * cutDegree : ℕ) : ℚ) / ((agreement - (k - 1) : ℕ) : ℚ)
def regularPrice : ℕ := ⌈((210 : ℕ) : ℚ) * incidenceRatio ^ 2⌉₊
end
end Front6969_3
end
section
namespace Front6969_3
noncomputable section
open Front6969 Polynomial ProximityPrize.Benchmark FrobeniusLocator
open P1_3At6970 (Adjugate Plane)
open P0_6 (amp_le primitive_lift contraction_degree)
theorem adjugate_of_plane {u : Words} {T : TwoActive u} {R : Relation T} {D : Reduction u T R}
    (B : RankThree u T R D) (hnp : Nonparallel B)
    (W : Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (hroom : k + 3 * D.height + (fixedNodes R).card ≤ blockLength) :
    Nonempty (Adjugate u (fixedNodes R) D.height) := by
  change 131072 + 3 * D.height + (fixedNodes R).card ≤ 262144 at hroom
  let A := B.α
  let V := fun j => (B.β j).map twist
  let s := amplitudeDegree (A 0) (A 1)
  let t := amplitudeDegree (V 0) (V 1)
  have htw (P : (Polynomial K)) : (P.map twist).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective twist.injective _
  have ht : t = amplitudeDegree (B.β 0) (B.β 1) := by simp only [t, V, amplitudeDegree, htw]
  have ha : B.a.natDegree + t ≤ D.height := ht ▸ B.first_degree
  have hb : B.b.natDegree + s ≤ D.height := B.second_degree
  have hv : IsCoprime (V 0) (V 1) := B.β_primitive.map (mapRingHom twist)
  have hout (j l : Fin 2) : (W.output j l).natDegree < 131072 + D.height := by
    by_cases hz : W.output j l = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).mpr (W.output_degree j l)
  let L := fun l => A 0 * W.output 1 l - A 1 * W.output 0 l
  let N := fun j => V 1 * W.output j 0 - V 0 * W.output j 1
  let w := fun i => B.a.eval (node i) * ((A 0).eval (node i) * u 1 i - (A 1).eval (node i) * u 0 i)
  let z := fun i => B.b.eval (node i) * ((V 0).eval (node i) * (u 1 i)^p - (V 1).eval (node i) * (u 0 i)^p)
  have hn (i : I) (hi : i ∉ fixedNodes R) (j l : Fin 2) :
      (W.output j l).eval (node i) =
        B.a.eval (node i) * (V l).eval (node i) * u j i -
        B.b.eval (node i) * (A j).eval (node i) * (u l i)^p := by
    rw [← W.nodes i hi]
    simp only [leftCoeff, rightCoeff, eval_mul, eval_neg, A, V]
    ring
  obtain ⟨P, hP, heP⟩ := primitive_lift (fixedNodes R) V L w (131072 + D.height + s) hv
    (fun l => contraction_degree (amp_le A 0) (amp_le A 1) (hout 1 l) (hout 0 l))
    (by intro i hi j; simp only [L, w, eval_sub, eval_mul, hn i hi]; ring)
    (by change t < _; omega) (by change _ + t + _ ≤ _; omega)
  obtain ⟨Q, hQ, heQ⟩ := primitive_lift (fixedNodes R) A N z (131072 + D.height + t) B.α_primitive
    (fun j => contraction_degree (amp_le V 1) (amp_le V 0) (hout j 0) (hout j 1))
    (by intro i hi j; simp only [N, z, eval_sub, eval_mul, hn i hi]; ring)
    (by change s < _; omega) (by change _ + s + _ ≤ _; omega)
  change P.natDegree + t < 131072 + D.height + s at hP
  change Q.natDegree + s < 131072 + D.height + t at hQ
  let σ := RingEquiv.ofBijective twist ⟨twist.injective, Finite.surjective_of_injective twist.injective⟩
  let τ := σ.symm.toRingHom
  have hundo (x : K) : τ (twist x) = x := σ.symm_apply_apply x
  have hfixed (i : I) : τ (node i) = node i := by
    have hh : twist (node i) = node i := Native.native_domain_fixed i
    simpa only [hh] using hundo (node i)
  have hmap (F : (Polynomial K)) (i : I) : (F.map τ).eval (node i) = τ (F.eval (node i)) :=
    Strata.eval_coefficient_map τ _ _ (hfixed i)
  have hβ (l : Fin 2) (i : I) : (V l).eval (node i) = twist ((B.β l).eval (node i)) :=
    Strata.eval_coefficient_map twist _ _ (Native.native_domain_fixed i)
  let b := B.b.map τ
  let Q' := Q.map τ
  have heQ' (i : I) (hi : i ∉ fixedNodes R) : Q'.eval (node i) = b.eval (node i) *
      ((B.β 0).eval (node i) * u 1 i - (B.β 1).eval (node i) * u 0 i) := by
    rw [show Q'.eval (node i) = τ (Q.eval (node i)) from hmap Q i, heQ i hi]
    change τ (B.b.eval (node i) * ((V 0).eval (node i) * twist (u 1 i) -
      (V 1).eval (node i) * twist (u 0 i))) = _
    simp only [b, hmap, hβ, map_mul, map_sub, hundo]
  let det := A 0 * B.β 1 - A 1 * B.β 0
  let denom := B.a * b * det
  let num := fun j => b * B.β j * P - B.a * A j * Q'
  have hb' : b.natDegree = B.b.natDegree := natDegree_map_eq_of_injective τ.injective _
  have hQ' : Q'.natDegree = Q.natDegree := natDegree_map_eq_of_injective τ.injective _
  have hvdeg (j : Fin 2) : (B.β j).natDegree ≤ t := ht ▸ amp_le B.β j
  have hadeg (j : Fin 2) : (A j).natDegree ≤ s := amp_le A j
  have ddet : det.natDegree ≤ s + t := (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 0) (hvdeg 1)))
    (natDegree_mul_le.trans (Nat.add_le_add (hadeg 1) (hvdeg 0))))
  refine ⟨⟨denom, mul_ne_zero (mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff τ.injective).mpr B.b_ne)) hnp,
    ?_, num, ?_, ?_⟩⟩
  · calc
      denom.natDegree ≤ B.a.natDegree + b.natDegree + det.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
      _ ≤ 2 * D.height := by omega
  · intro j
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show (num j).natDegree < 131072 + 2 * D.height from by
      apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · have := hvdeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega)
      · have := hadeg j
        exact (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt (by omega))
  · intro i hi j
    fin_cases j
    · change denom.eval (node i) * u 0 i = (num 0).eval (node i)
      simp only [denom, num, det, eval_mul, eval_sub, heP i hi, heQ' i hi, w]
      ring
    · change denom.eval (node i) * u 1 i = (num 1).eval (node i)
      simp only [denom, num, det, eval_mul, eval_sub, heP i hi, heQ' i hi, w]
      ring
end
end Front6969_3
end
section
namespace Front6969_3
noncomputable section
open Front6969
open P1_3At6970 (Bank)
open scoped BigOperators
open P1_3At6970 (jet_quotient)
open P0_6 (sum_rows ceil_sq_div_eq)
theorem bank_surplus (bank : Bank) (n h : ℕ) (hn : n ≤ blockLength) (hh : 24329 ≤ h) :
    quotientSurplus bank n h :=
  Research6969.ProfileBanks.RankThree.rank_three_bank_surplus bank n h hn hh

theorem bank_price_le (bank : Bank) :
    regularPrice + bank.graphFee ≤ 250000000000000000 :=
  Research6969.ProfileBanks.RankThree.bank_price_le bank
end
end Front6969_3
end
section
namespace Front6969_3
noncomputable section
open Front6969 FrobeniusLocator ProximityPrize.Benchmark Polynomial
open P1_3At6970 (Adjugate)
open P0_6 (natDegree_lt_of_degree_lt_pos)
theorem mark_disjoint {u : Words} {T : TwoActive u} {R : Relation T} (D : Reduction u T R)
    {γ : K} (hn : Normal u γ) (M : BadMark u γ) :
    Disjoint M.support (fixedNodes R) := by
  apply Finset.disjoint_left.mpr
  intro i hi hfix
  exact D.deleted_error γ hn M i hfix (M.hits i hi)
theorem no_small_normal {u : Words} (T : TwoActive u) {R : Relation T}
    (D : Reduction u T R) (J : Adjugate u (fixedNodes R) D.height)
    (hsmall : 2 * D.height < Front6969.L) {γ : K} (hn : Normal u γ) (M : BadMark u γ) : False := by
  classical
  let F := J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder
  have hfit : Front6969.k + 2 * D.height < Front6969.agreement := by
    have hsum : Front6969.k + Front6969.L = Front6969.agreement := by decide
    omega
  have hdeg : F.natDegree < Front6969.agreement := by
    have hj (j : Fin 2) : (J.numer j).natDegree < Front6969.k + 2 * D.height :=
      natDegree_lt_of_degree_lt_pos (by
        have hk : 0 < Front6969.k := by decide
        omega) (J.numer_degree j)
    have hP : M.decoder.natDegree < Front6969.k := natDegree_lt_of_degree_lt_pos (by decide) M.degree
    have hnum := (natDegree_add_le (J.numer 0) (C γ * J.numer 1)).trans
      (max_le_max_left _ (natDegree_C_mul_le γ (J.numer 1)))
    have hprod := natDegree_mul_le (p := J.denom) (q := M.decoder)
    have hsub := natDegree_sub_le (J.numer 0 + C γ * J.numer 1) (J.denom * M.decoder)
    change (J.numer 0 + C γ * J.numer 1 - J.denom * M.decoder).natDegree < Front6969.agreement
    have := J.denom_degree
    apply hsub.trans_lt
    apply max_lt
    · exact hnum.trans_lt (max_lt (by have := hj 0; omega) (by have := hj 1; omega))
    · exact hprod.trans_lt (by omega)
  have hF : F = 0 := by
    by_contra hf
    have hroot := Strata.root_nodes_card_le node IRSProfile.domain.injective F hf M.support
      (by
        intro i hi
        have hd : i ∉ fixedNodes R := fun h => (Finset.disjoint_left.mp (mark_disjoint D hn M)) hi h
        simp only [F, eval_sub, eval_add, eval_mul, eval_C, ← J.nodes i hd, M.hits i hi]
        ring)
    have := M.agreement
    omega
  let zeros := Finset.univ.filter (fun i : I => J.denom.eval (node i) = 0)
  let E := fixedNodes R ∪ zeros
  have hZ : zeros.card ≤ J.denom.natDegree := Strata.root_nodes_card_le node
    IRSProfile.domain.injective _ J.nonzero zeros (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hE : E.card ≤ (fixedNodes R).card + 2 * D.height := (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (hZ.trans J.denom_degree) _)
  have hoff (i : I) (hi : i ∉ E) : u 0 i + γ * u 1 i = M.decoder.eval (node i) := by
    have hd : i ∉ fixedNodes R := fun h => hi (Finset.mem_union_left _ h)
    have hz : J.denom.eval (node i) ≠ 0 :=
      fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hf : F.eval (node i) = 0 := by rw [hF, eval_zero]
    simp only [F, eval_sub, eval_add, eval_mul, eval_C, ← J.nodes i hd] at hf
    apply mul_left_cancel₀ hz
    linear_combination hf
  have hbal := relation_height_balance T
  have hheight := D.height_eq
  have hs := actual_stackRank u
  have hcard : Front6969.k + Front6969.L + Front6969.t ≤ Fintype.card I := by
    rw [IRSProfile.card_index]
    decide
  have hfix (b : Fin 2) (i : I) : iterateFrobenius K p b.val (node i) = node i := by
    fin_cases b
    · exact iterateFrobenius_zero_apply K p _
    · exact (iterateFrobenius_one_apply K p _).trans (Native.native_domain_fixed i)
  change ((stacked p node (u 0) (u 1) Front6969.L Front6969.t).map (evalRingHom γ)).rank = stackRank u at hn
  rw [Strata.stacked_eq_frobeniusStacked, Strata.frobeniusStacked_eval,
    Strata.conjugateHankel_error_rank _ node _ IRSProfile.domain.injective hfix M.decoder
      Front6969.k Front6969.L Front6969.t M.degree hcard E (by omega) hoff] at hn
  have hr := Matrix.rank_le_card_width (Strata.conjugateErrors
    (fun b : Fin 2 => iterateFrobenius K p b.val) (fun i : E => node i.val)
    (fun i : E => u 0 i.val + γ * u 1 i.val - M.decoder.eval (node i.val)) Front6969.L)
  rw [Fintype.card_coe, hn] at hr
  have hsize : 2 * D.height + (fixedNodes R).card < stackRank u := by
    omega
  omega
end
end Front6969_3
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Front6969_3
noncomputable section
open Front6969 Polynomial FrobeniusLocator
open P1_3At6970 (Plane)
open P0_6 (column column_ne column_bound column_dvd firstColumn_normal threeU_fun tight_pair outputs slice_bound nodes_of_columns relationOn_fun)
private theorem left_eq {u T R D} (B : RankThree u T R D) :
    threeU B.a B.β = column p (leftCoeff B) := by
  rw [threeU_fun]
  exact (firstColumn_normal p B.a B.β).trans (congrArg (column p)
    (show (fun j => B.a * (B.β j).map twist) = leftCoeff B by rfl))
private theorem right_eq {u T R D} (B : RankThree u T R D) :
    threeV B.b B.α = column 1 (rightCoeff B) := by
  simp only [threeV, rightCoeff, column, liftX, seed, Polynomial.map_mul, Polynomial.map_neg, pow_one]
  ring
theorem plane_of_rankThree {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} (B : RankThree u T R D) :
    Nonempty (Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)) := by
  let U := leftCoeff B
  let V := rightCoeff B
  have amp_ne (v : Fin 2 → (Polynomial K)) (hv : IsCoprime (v 0) (v 1)) : ∃ j, v j ≠ 0 := by
    by_contra! hz
    obtain ⟨a,b,hab⟩ := hv
    simp [hz] at hab
  obtain ⟨l,hl⟩ := amp_ne B.β B.β_primitive
  obtain ⟨j,hj⟩ := amp_ne B.α B.α_primitive
  have hU : ∃ l, U l ≠ 0 :=
    ⟨l, mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff twist.injective).mpr hl)⟩
  have hV : ∃ j, V j ≠ 0 := ⟨j, neg_ne_zero.mpr (mul_ne_zero B.b_ne hj)⟩
  have hu : amplitudeDegree (U 0) (U 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      apply natDegree_mul_le.trans
      apply le_trans _ B.first_degree
      apply Nat.add_le_add_left
      rw [natDegree_map_eq_of_injective twist.injective]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv : amplitudeDegree (V 0) (V 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      simp only [V, rightCoeff, natDegree_neg]
      apply natDegree_mul_le.trans
      apply le_trans _ B.second_degree
      apply Nat.add_le_add_left
    · exact le_max_left _ _
    · exact le_max_right _ _
  let φ := algebraMap (Polynomial K) Frac
  have hinj : Function.Injective φ := IsFractionRing.injective (Polynomial K) Frac
  have hd (P : Bivar) : (extendSeed P).natDegree = P.natDegree := natDegree_map_eq_of_injective hinj _
  have hn {P : Bivar} (hp : P ≠ 0) : extendSeed P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hdir := B.same_direction
  rw [sameDirection, left_eq, right_eq] at hdir
  have he := congrArg (Polynomial.map φ) hdir
  simp only [Polynomial.map_mul] at he
  have hdom := max_le_max (column_bound p U) (column_bound 1 V)
  obtain ⟨htight,hcp⟩ := tight_pair (extendSeed D.U) (extendSeed D.V)
    (extendSeed (column p U)) (extendSeed (column 1 V))
    (hn D.U_ne) (hn D.V_ne) (hn (column_ne (by decide : p ≠ 0) hU)) D.coprime he
    (by simp only [hd, D.max_degree]; exact hdom.trans (max_le hu hv))
  simp only [hd, D.max_degree] at htight
  refine ⟨⟨outputs p B.output, hU, hV, ?_, ?_, ?_, ?_⟩⟩
  · exact le_antisymm (max_le hu hv) (htight ▸ hdom)
  · intro f hfU hfV
    have hunit := hcp.isUnit_of_dvd'
      ((mapRingHom φ).map_dvd (column_dvd p U f hfU))
      ((mapRingHom φ).map_dvd (column_dvd 1 V f hfV))
    apply isUnit_iff_degree_eq_zero.mpr
    change IsUnit ((f.map Polynomial.C).map φ) at hunit
    simpa only [degree_map_eq_of_injective hinj,
      degree_map_eq_of_injective Polynomial.C_injective] using isUnit_iff_degree_eq_zero.mp hunit
  · intro j l
    apply degree_le_natDegree.trans_lt
    have ht : B.output.natDegree < P0.k + D.height := by
      by_cases hz : B.output = 0
      · simp [hz]
      · exact (natDegree_lt_iff_degree_lt hz).mpr B.output_degree
    exact_mod_cast (slice_bound B.output _).trans_lt ht
  · apply nodes_of_columns p (by decide) u (fixedNodes R) U V B.output
    have h := B.nodes
    rwa [relationOn_fun, left_eq, right_eq] at h
end
end Front6969_3
end
section
namespace Front6969_3
noncomputable section
open Front6969 Polynomial
open P1_3At6970 (Bank Plane ScalarSource)
def c1 : Prop :=
  ∀ bank u deleted h U V, Plane u deleted h U V → 24329 ≤ h →
    h + deleted.card ≤ heightCap → quotientSurplus bank (blockLength - deleted.card) h →
    ∃ A : ScalarSource bank, ∀ γ (M : BadMark u γ), Disjoint M.support deleted →
      A.atDecoder γ M.decoder = 0
def c2 : Prop :=
  ∀ bank u (A : ScalarSource bank) (Γ : Finset K),
    (∀ γ ∈ Γ, A.atLabel γ ≠ 0 ∧ ∃ M : BadMark u γ, A.atDecoder γ M.decoder = 0) →
    Γ.card ≤ regularPrice
private theorem zero_specializations {bank : Bank} (A : ScalarSource bank) (Γ : Finset K)
    (hΓ : ∀ γ ∈ Γ, A.atLabel γ = 0) : Γ.card ≤ bank.graphFee := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr A.nonzero
  have hlt : bank.first + 5 < p := by cases bank <;> decide
  apply K1_10.frobenius_coefficient_exception_count p (bank.first + 5) bank.second
    (by decide) (A.poly.coeff e) (MvPolynomial.mem_support_iff.mp he)
    (A.s_degree e he) hlt (A.t_degree e he) Γ
  intro γ hγ
  have hh := congrArg (fun P : MvPolynomial (Fin 2) K => P.coeff e) (hΓ γ hγ)
  simpa only [ScalarSource.atLabel, MvPolynomial.coeff_map,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hh
private theorem count_with_bank (h1 : c1) (h2 : c2) (bank : Bank) : Front6969.c3 := by
  classical
  intro u hu T R D B _hsat hnp Γ hΓ hn
  obtain ⟨W⟩ := plane_of_rankThree B
  have hh : D.height + (fixedNodes R).card ≤ heightCap :=
    D.height_eq ▸ relation_height_le hu T
  by_cases hsmall : 2 * D.height < L
  · have hshort := (shortened_guards D hu).1
    have hcap : heightCap ≤ blockLength := by decide
    have hroom : k + 3 * D.height + (fixedNodes R).card ≤ blockLength := by omega
    obtain ⟨J⟩ := adjugate_of_plane B hnp W hroom
    have hempty : Γ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro γ hγ
      obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγ
      exact no_small_normal T D J hsmall (hn γ hγ) M)
    simp [hempty]
  have hmin : 24329 ≤ D.height := by
    change ¬ 2 * D.height < 48658 at hsmall
    omega
  obtain ⟨A, hA⟩ := h1 bank u _ D.height _ _ W hmin hh
    (bank_surplus bank _ _ (Nat.sub_le _ _) hmin)
  let good := Γ.filter (fun γ => A.atLabel γ ≠ 0)
  let exc := Γ.filter (fun γ => ¬ A.atLabel γ ≠ 0)
  have hexc : exc.card ≤ bank.graphFee := zero_specializations A exc (by
    intro γ hγ
    exact not_ne_iff.mp (Finset.mem_filter.mp hγ).2)
  have hgood : good.card ≤ regularPrice := h2 bank u A good (by
    intro γ hγ
    obtain ⟨hγΓ, hnonzero⟩ := Finset.mem_filter.mp hγ
    obtain ⟨M⟩ := bad_mark u Γ hΓ γ hγΓ
    exact ⟨hnonzero, M, hA γ M (mark_disjoint D (hn γ hγΓ) M)⟩)
  have hsum : good.card + exc.card = Γ.card :=
    Finset.card_filter_add_card_filter_not (s := Γ) (p := fun γ => A.atLabel γ ≠ 0)
  exact hsum ▸ (Nat.add_le_add hgood hexc).trans (bank_price_le bank)
theorem of_children (h1 : c1) (h2 : c2) : Front6969.c3 :=
  count_with_bank h1 h2 .ts
end
end Front6969_3
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
namespace Front6969_3_1
noncomputable section
open MvPolynomial K1_11
open K1_10_1 (Contacts relationBounds)
open Front6969_3 (sourceCutoff)
open P1_3_1At6970 (Multipliers)
open P1_3_1At6970 (localMultiply LocalSpace local_finrank)
open P0_6_1 (exists_kernel_outside)
abbrev Source (F : Type*) [Field F] (bank : P1_3At6970.Bank) :=
  filtered (F := F) (sourceWeights 131071) (sourceBounds sourceCutoff 5 bank.first bank.second)
variable {F : Type*} [Field F] {N : ℕ} {L : MvPolynomial (Fin 5) F}
variable (bank : P1_3At6970.Bank) (C : Contacts N L) {h : ℕ}
    (hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j)
private def nodeMap (i : Fin N) : Source F bank →ₗ[F] LocalSpace bank C hdeg i :=
  (LinearMap.range (localMultiply bank C hdeg i)).mkQ.comp
    (sourceToJet sourceCutoff 131071 5 bank.first bank.second 3 (C.x i) (C.first i) (C.firstSlope i)
      (C.second i) (C.secondSlope i))
include hdeg in
theorem quotientSource (hL : L ≠ 0) (hh : h ≤ 33755) (hs : Front6969_3.quotientSurplus bank N h) :
    ∃ G : Source F bank, ¬ L ∣ G.val ∧ ∀ i, ∃ R : Multipliers F bank,
      C.shifted i G.val - C.shifted i L * R.val ∈ restrictWeightedOrder contactWeight 4 := by
  have hfit : ∀ j, relationBounds h j ≤ sourceBounds sourceCutoff 5 bank.first bank.second j := by
    have hcapacity : 131071 + 33755 ≤ sourceCutoff := by decide
    intro j
    cases bank <;> fin_cases j <;> simp [relationBounds, sourceBounds, P1_3At6970.Bank.first, P1_3At6970.Bank.second] <;> omega
  have hshift : (fun j => sourceBounds sourceCutoff 5 bank.first bank.second j - relationBounds h j) =
      sourceBounds (sourceCutoff - 131071 - h) 4 (bank.first - 1) (bank.second - 1) := by
    funext j
    fin_cases j <;> simp [sourceBounds, relationBounds, Nat.sub_sub]
    omega
  let mult := filteredMul (sourceWeights 131071) (sourceBounds sourceCutoff 5 bank.first bank.second)
    (relationBounds h) L hL hdeg hfit
  have hmult : Module.finrank F (LinearMap.range mult) =
      V (sourceCutoff - 131071 - h) 131071 4 (bank.first - 1) (bank.second - 1) := by
    rw [LinearMap.finrank_range_of_inj (filteredMul_injective _ _ _ L hL hdeg hfit),
      hshift, source_filtered_finrank]
  let (i : Fin N) : Module.Free F (LocalSpace bank C hdeg i) := Module.Free.of_divisionRing F _
  let : Module F (∀ i : Fin N, LocalSpace bank C hdeg i) := Pi.module _ _ _
  have hlocal : Module.finrank F (∀ i : Fin N, LocalSpace bank C hdeg i) =
      N * (J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1)) := by
    rw [Module.finrank_pi_fintype]
    simp only [local_finrank bank C hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim : Module.finrank F (∀ i : Fin N, LocalSpace bank C hdeg i) +
      Module.finrank F (LinearMap.range mult) < Module.finrank F (Source F bank) := by
    rw [hlocal, hmult, source_filtered_finrank]
    change N * (J 4 bank.first bank.second - J 3 (bank.first - 1) (bank.second - 1)) <
      V sourceCutoff 131071 5 bank.first bank.second -
        V (sourceCutoff - 131071 - h) 131071 4 (bank.first - 1) (bank.second - 1) at hs
    omega
  have hk := P0_6_1.exists_kernel_outside (G := ∀ i : Fin N, LocalSpace bank C hdeg i)
    (LinearMap.pi (nodeMap bank C hdeg)) (LinearMap.range mult) hdim
  obtain ⟨G, hG, hnot⟩ := hk
  refine ⟨G, (mem_filteredMul_range_iff _ _ _ L hL hdeg hfit G).not.mp hnot, ?_⟩
  intro i
  have hi : nodeMap bank C hdeg i G = 0 := congrFun hG i
  obtain ⟨R, hR⟩ := (Submodule.Quotient.mk_eq_zero _).mp hi
  refine ⟨R, (weightedTruncation_eq_zero_iff _ _ _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hR).symm
end
end Front6969_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace Front6969_3_1
noncomputable section
open MvPolynomial K1_11
open Front6969 (K I Words node p blockLength agreement twist heightCap BadMark)
open P1_3At6970 (Plane)
open Front6969_3 (sourceCutoff)
open P1_3_1At6970 (toScalarSource toScalarSource_atDecoder)
open K1_10_1 (Contacts denominator numerator planeRelation planeRelation_view relationBounds)
open P0_6_1 (coeff_bounds denominator_ne relation_eval)
open K1_11 (scalar_total_weight_le)
private theorem mark_degree {u : Words} {γ : K} (M : BadMark u γ) :
    M.decoder.natDegree ≤ 131071 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072 : ℕ) from M.degree)
private theorem correctOn_mark {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {γ : K} (M : BadMark u γ) :
    correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support) := by
  intro i hi
  have h := M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h, ?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [FrobeniusLocator.Strata.eval_coefficient_map twist M.decoder _
    (FrobeniusLocator.Native.native_domain_fixed (P.index i)), h]
  simp only [map_add, map_mul, P0.twist, frobenius_def]
private theorem relation_at_decoder {u : Words} {deleted : Finset I} {h : ℕ}
    {U V : Fin 2 → Polynomial K} (W : Plane u deleted h U V) (P : Puncture deleted)
    (hdeg : (planeRelation U V W.output).weightedTotalDegree (sourceWeights 131071 0) ≤ 131071 + h)
    (hh : h ≤ 33755) (Q Q' : Polynomial K) (hq : Q.natDegree ≤ 131071)
    (hq' : Q'.natDegree ≤ 131071) (s t : K) (S : Finset (Fin P.N)) (hS : agreement ≤ S.card)
    (hc : correctOn u P Q Q' s t S) :
    aeval (decoderImages Q Q' s t) (planeRelation U V W.output) = 0 := by
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 1
  · intro j hj
    rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, relation_eval]
    have hi : P.index j ∉ deleted := (P.retained _).mp ⟨j, rfl⟩
    have hcj := hc j hj
    change Q.eval (node (P.index j)) = u 0 (P.index j) + s * u 1 (P.index j) ∧
      Q'.eval (node (P.index j)) = u 0 (P.index j) ^ p + t * u 1 (P.index j) ^ p at hcj
    simp only [Puncture.nodes, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hcj.1, hcj.2]
    linear_combination W.nodes _ hi 0 0 + s * W.nodes _ hi 1 0 +
      t * W.nodes _ hi 0 1 + (s * t) * W.nodes _ hi 1 1
  · have hd := decoder_eval_degree 131071 (131071 + h) _ hdeg Q Q' hq hq' s t
    have hcapacity : 131071 + 33755 < agreement := by decide
    omega
theorem proof : Front6969_3.c1 := by
  intro bank u deleted h U V W _ hh hs
  have hheight : h ≤ 33755 := by
    have hh' : h + deleted.card ≤ heightCap := hh
    change h + deleted.card ≤ 33755 at hh'
    omega
  let P := nativePuncture deleted
  let L := planeRelation U V W.output
  let a := numerator U W.output
  let b := denominator V
  have hb : b ≠ 0 := denominator_ne W.V_ne
  have hview : polynomialView L = Polynomial.C b * Polynomial.X - Polynomial.C a :=
    planeRelation_view U V W.output
  have hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = relationBounds h j :=
    K1_10_1_1.proof u deleted h U V W
  have hl : L ≠ 0 := by
    intro hz
    have hpos := hdeg 1
    simp [hz, relationBounds, weightedTotalDegree] at hpos
  let C : Contacts P.N L :=
    ⟨P.nodes, fun i => u 0 (P.index i), fun i => u 1 (P.index i),
      fun i => u 0 (P.index i) ^ p, fun i => u 1 (P.index i) ^ p,
      fun i => K1_10_1_2.proof u deleted h U V W (P.index i) ((P.retained _).mp ⟨i, rfl⟩)⟩
  have hN : P.N = blockLength - deleted.card := by
    have hsize : P.N + deleted.card = blockLength := P.size
    omega
  obtain ⟨G, hnot, hcontacts⟩ := quotientSource bank C hdeg hl hheight (hN ▸ hs)
  let Q := scalarEliminant 5 G.val a b
  have hne : Q ≠ 0 := scalarEliminant_ne_zero sourceCutoff 131071 5 bank.first bank.second
    G.val L G.property hnot a b hb hview (K1_10_1_3.proof u deleted h U V W)
  have hLsource : L ∈ filtered (sourceWeights 131071) (sourceBounds (131071 + h) 1 1 1) := by
    apply (mem_filtered _ _ _).mpr
    intro j
    rw [hdeg j]
    rfl
  obtain ⟨haY, hbY, haS, hbS, haT, hbT⟩ := coeff_bounds L a b _ hLsource hview hb
  obtain ⟨hY, hS, hT⟩ := polynomialView_source_coefficients
    sourceCutoff 131071 5 bank.first bank.second G.val G.property
  have hy : Q.weightedTotalDegree scalarWeightY ≤ 5 :=
    clearedEval_weight_bound scalarWeightY 5 5 1 1 0 (polynomialView G.val) a b
      (by simpa using hY) haY hbY (by decide)
  have hs' : Q.weightedTotalDegree scalarWeightYS ≤ bank.first + 5 :=
    clearedEval_weight_bound scalarWeightYS 5 bank.first 0 1 1 (polynomialView G.val) a b
      (by simpa using hS) haS hbS (by decide)
  have ht' : Q.weightedTotalDegree scalarWeightT ≤ bank.second :=
    clearedEval_weight_bound scalarWeightT 5 bank.second 1 1 0 (polynomialView G.val) a b
      (by simpa using hT) haT hbT (by decide)
  have htotal : Q.weightedTotalDegree scalarWeightTotal ≤ 42 :=
    (scalar_total_weight_le Q _ _ hs' ht').trans (by cases bank <;> decide)
  refine ⟨toScalarSource Q hne hy hs' ht' htotal, ?_⟩
  intro γ M hdis
  rw [toScalarSource_atDecoder]
  let S := indexedSupport P M.support
  have hS' : agreement ≤ S.card := by
    rw [indexedSupport_card P M.support
      (fun i hi hid => Finset.disjoint_left.mp hdis hi hid)]
    exact M.agreement
  have hd := mark_degree M
  have hd' : (M.decoder.map twist).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hd
  have hcorrect := correctOn_mark P M
  have hrel := relation_at_decoder W P (le_of_eq (hdeg 0)) hheight
    _ _ hd hd' γ (γ ^ p) S hS' hcorrect
  apply scalarEliminant_annihilates sourceCutoff 131071 5 bank.first bank.second
    G.val L G.property a b hview M.decoder (M.decoder.map twist) γ (γ ^ p) hrel
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 4
  · intro i hi
    obtain ⟨R, hR⟩ := hcontacts i
    exact decoder_contact_multiplicity 4 _ _ _ _ _ γ (γ ^ p) _ _ G.val L R.val
      (hcorrect i hi).1 (hcorrect i hi).2 hrel hR
  · have hdG := decoder_eval_degree 131071 sourceCutoff G.val
      ((mem_filtered _ _ _).mp G.property 0) _ _ hd hd' γ (γ ^ p)
    have hcut : sourceCutoff < 4 * agreement := by decide
    omega
end
end Front6969_3_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace Front6969_3_2
noncomputable section
open Front6969 Polynomial MvPolynomial ProximityPrize.Benchmark
open P1_3At6970 (cutDegree)
open P1_3_2At6970 (nodeCut_degree)
open Front6969_3 (incidenceRatio)
open K1_10_2 (GenericRow point surface_count_with_terminal RegularRoot
  derivativeOrder toGeneric atTrajectory)
open scoped Polynomial
open P1_3_2At6970 (assign_charts)
open K1_10_2_2 (nodeCut eval_nodeCut)
open K1_10_2 (derivativeOrder_degree eval_toGeneric)
private abbrev Marks (u : Words) (Γ : Finset K) := ∀ γ ∈ Γ, BadMark u γ
private structure TaylorCuts {u : Words} {Γ : Finset K} (F : Marks u Γ) where
  equation : I → GenericRow
  degree : ∀ i, (equation i).totalDegree ≤ cutDegree
  agrees : ∀ γ (hγ : γ ∈ Γ) i,
    MvPolynomial.eval (point γ (F γ hγ).decoder) (equation i) = 0 ↔
      (F γ hγ).decoder.eval (node i) = u 0 i + γ * u 1 i
private theorem pencil_count {u : Words} (Γ : Finset K) (F : Marks u Γ)
    (P Q : (Polynomial K)) (hP : P.degree < 131072) (hQ : Q.degree < 131072)
    (hpencil : ∀ γ (hγ : γ ∈ Γ), (F γ hγ).decoder = P + Polynomial.C γ * Q) :
    Γ.card ≤ 82415 := by
  classical
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  let S := (F r hr).support
  let mismatch (i : I) := P.eval (node i) ≠ u 0 i ∨ Q.eval (node i) ≠ u 1 i
  have hits {γ : K} (hγ : γ ∈ Γ) {i : I} (hi : i ∈ (F γ hγ).support) :
      P.eval (node i) + γ * Q.eval (node i) = u 0 i + γ * u 1 i := by
    simpa only [hpencil γ hγ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      using (F γ hγ).hits i hi
  have unique {γ δ : K} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) {i : I}
      (hi : i ∈ (F γ hγ).support) (hj : i ∈ (F δ hδ).support) (hm : mismatch i) :
      γ = δ := by
    by_contra hne
    have hγi := hits hγ hi
    have hδi := hits hδ hj
    have h := show (γ - δ) * (Q.eval (node i) - u 1 i) = 0 by
      linear_combination hγi - hδi
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
    rw [he, add_right_cancel_iff] at hγi
    exact hm.elim (fun hbad => hbad hγi) (fun hbad => hbad he)
  have witness (γ : ↥(Γ.erase r)) :
      ∃ i ∈ (F γ.val (Finset.mem_erase.mp γ.property).2).support, mismatch i := by
    let M := F γ.val (Finset.mem_erase.mp γ.property).2
    by_contra hw
    apply M.nonjoint
    refine ⟨⟨P, hP, ?_⟩, ⟨Q, hQ, ?_⟩⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inl hn⟩
    · intro i hi
      by_contra hn
      exact hw ⟨i, hi, Or.inr hn⟩
  choose index hindex hmismatch using witness
  let f : ↥(Γ.erase r) → ↥((Finset.univ : Finset I) \ S) := fun γ =>
    ⟨index γ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
      (Finset.mem_erase.mp γ.property).1
        (unique (Finset.mem_erase.mp γ.property).2 hr (hindex γ) hi (hmismatch γ))⟩⟩
  have hf : Function.Injective f := by
    intro γ δ h
    have he : index γ = index δ := congrArg Subtype.val h
    have hδ := hindex δ
    rw [← he] at hδ
    exact Subtype.ext (unique (Finset.mem_erase.mp γ.property).2
      (Finset.mem_erase.mp δ.property).2 (hindex γ) hδ (hmismatch γ))
  have hcard := Finset.card_le_card_of_injective hf
  have he := Finset.card_erase_add_one hr
  have hS : 179730 ≤ S.card := (F r hr).agreement
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    IRSProfile.card_index] at hcard
  omega
private theorem persistent_count {u : Words} {Γ : Finset K} {F : Marks u Γ}
    (C : TaylorCuts F) (J : Ideal GenericRow) (W : Finset K) (hW : W ⊆ Γ)
    (hzero : ∀ γ (hγ : γ ∈ W), point γ (F γ (hW hγ)).decoder ∈ zeroLocus Frac J)
    (hpersistent : 131072 ≤ {i | C.equation i ∈ J}.ncard) :
    W.card ≤ 82415 := by
  classical
  let keep := Finset.univ.filter fun i => C.equation i ∈ J
  have hk : 131072 ≤ keep.card := by
    rw [← Set.ncard_coe_finset]
    exact hpersistent.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  let P := Lagrange.interpolate S node (u 0)
  let Q := Lagrange.interpolate S node (u 1)
  have hinj : Set.InjOn node (S : Set I) := node.injective.injOn
  have hP : P.degree < (131072 : ℕ) := by
    simpa only [P, hcard] using Lagrange.degree_interpolate_lt (u 0) hinj
  have hQ : Q.degree < (131072 : ℕ) := by
    simpa only [Q, hcard] using Lagrange.degree_interpolate_lt (u 1) hinj
  apply pencil_count W (fun γ hγ => F γ (hW hγ)) P Q hP hQ
  intro γ hγ
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact (F γ (hW hγ)).degree
  · rw [hcard]
    have hm : (Polynomial.C γ * Q).degree ≤ Q.degree := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := γ)) Q.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hP (hm.trans_lt hQ))
  · intro i hi
    have hcut := (Finset.mem_filter.mp (hS hi)).2
    have hz := hzero γ hγ _ hcut
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact (C.agrees γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi, Lagrange.eval_interpolate_at_node _ hinj hi])
private theorem terminal_price_le : (82415 : ℚ) ≤ incidenceRatio := by
  change ((82415 : ℕ) : ℚ) ≤ ((0x147ffafff86 : ℕ) : ℚ) / ((48659 : ℕ) : ℚ)
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (show (82415 : ℕ) * 48659 ≤ 0x147ffafff86 by decide)
private theorem node_incidence (m : ℕ) (hm : m < 131072) :
    (((Fintype.card I - m) * cutDegree : ℕ) : ℚ) ≤
      incidenceRatio * ((179730 - m : ℕ) : ℚ) := by
  rw [IRSProfile.card_index, Nat.cast_mul]
  have hn : (262144 - m) * 48659 ≤ 131073 * (179730 - m) := by omega
  have hq : ((262144 - m : ℕ) : ℚ) * 48659 ≤ 131073 * ((179730 - m : ℕ) : ℚ) := by
    exact_mod_cast hn
  change ((262144 - m : ℕ) : ℚ) * (cutDegree : ℚ) ≤
    (((131073 : ℕ) * cutDegree : ℕ) : ℚ) / 48659 * ((179730 - m : ℕ) : ℚ)
  rw [Nat.cast_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (((262144 - m : ℕ) : ℚ) * 48659) * (cutDegree : ℚ) := by ring
    _ ≤ (131073 * ((179730 - m : ℕ) : ℚ)) * (cutDegree : ℚ) :=
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring
private theorem count_chart {u : Words} {Γ : Finset K} (F : Marks u Γ) (C : TaylorCuts F)
    (g s : GenericRow) (hg : g ≠ 0) (hdeg : g.totalDegree ≤ 42)
    (hroot : ∀ γ (hγ : γ ∈ Γ), MvPolynomial.eval (point γ (F γ hγ).decoder) g = 0 ∧
      MvPolynomial.eval (point γ (F γ hγ).decoder) s ≠ 0) :
    (Γ.card : ℚ) ≤ 42 * incidenceRatio ^ 2 := by
  classical
  let x : Γ → (Fin 3 → Frac) := fun γ => point γ (F γ γ.property).decoder
  have hinj : Function.Injective x := by
    intro γ δ h
    apply Subtype.ext
    apply Polynomial.C_injective
    apply IsFractionRing.injective (Polynomial K) Frac
    exact congrFun h 1
  let S := Γ.attach.image x
  have hcard : S.card = Γ.card := by
    simp only [S, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  rw [← hcard]
  refine surface_count_with_terminal g s hg C.equation (L := 131072) (A := 179730)
    (by decide) hdeg C.degree ((by norm_num : (1 : ℚ) ≤ 82415).trans terminal_price_le)
    node_incidence S
    (fun y hy => ?_) (fun y hy => ?_) (fun J hJ => ?_)
  · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hy
    exact hroot γ γ.property
  · obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hy
    let M := F γ γ.property
    have hsub : (M.support : Set I) ⊆ {i | aeval (x γ) (C.equation i) = 0} :=
      fun i hi => (C.agrees γ γ.property i).mpr (M.hits i hi)
    exact M.agreement.trans (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub)
  · let W := Γ.attach.filter fun γ => x γ ∈ zeroLocus Frac J
    let V := W.image (fun γ : Γ => (γ : K))
    have hV : V ⊆ Γ := fun γ hγ => by
      obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hγ
      exact δ.property
    have hV0 : ∀ γ (hγ : γ ∈ V), point γ (F γ (hV hγ)).decoder ∈ zeroLocus Frac J := by
      intro γ hγ
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hγ
      exact (Finset.mem_filter.mp hδ).2
    have hcount := persistent_count C J V hV hV0 hJ
    have hW : W.card = V.card := (Finset.card_image_of_injective W Subtype.val_injective).symm
    have he : (S : Set (Fin 3 → Frac)) ∩ zeroLocus Frac J = (W.image x : Finset _) := by
      ext y
      simp only [S, W, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨γ, hγ, rfl⟩, h⟩
        exact ⟨γ, ⟨hγ, h⟩, rfl⟩
      · rintro ⟨γ, ⟨hγ, h⟩, rfl⟩
        exact ⟨⟨γ, hγ, rfl⟩, h⟩
    rw [he, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, hW]
    exact (by exact_mod_cast hcount : (V.card : ℚ) ≤ 82415).trans terminal_price_le
theorem proof : Front6969_3.c2 := by
  classical
  intro bank u A Γ hΓ
  let F : Marks u Γ := fun γ hγ => Classical.choose (hΓ γ hγ).2
  have hF (γ : K) (hγ : γ ∈ Γ) :
      A.atLabel γ ≠ 0 ∧ A.atDecoder γ (F γ hγ).decoder = 0 :=
    ⟨(hΓ γ hγ).1, Classical.choose_spec (hΓ γ hγ).2⟩
  obtain ⟨g, hg, hassign⟩ := assign_charts A Γ (fun γ hγ => (F γ hγ).decoder) hF
  let charts (j : Fin 5) := Γ.filter fun γ =>
    ∃ hγ : γ ∈ Γ, RegularRoot (derivativeOrder g j) γ (F γ hγ).decoder
  have hsub (j : Fin 5) : charts j ⊆ Γ := Finset.filter_subset _ _
  have hcover : Γ ⊆ Finset.univ.biUnion charts := by
    intro γ hγ
    obtain ⟨j, hj⟩ := hassign γ hγ
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hγ, hj⟩⟩
  have hchart (j : Fin 5) : ((charts j).card : ℚ) ≤ 42 * incidenceRatio ^ 2 := by
    rcases (charts j).eq_empty_or_nonempty with hempty | ⟨γ₀, hγ₀⟩
    · simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    let G := derivativeOrder g j
    let M : Marks u (charts j) := fun γ hγ => F γ (hsub j hγ)
    have hregular (γ : K) (hγ : γ ∈ charts j) : RegularRoot G γ (M γ hγ).decoder := by
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hγ).2
      exact hr
    have hG : G.totalDegree ≤ 42 := (derivativeOrder_degree g j).trans hg
    let C : TaylorCuts M :=
      ⟨nodeCut u G, nodeCut_degree u G hG, fun γ hγ i =>
        eval_nodeCut u G γ (M γ hγ).decoder (hregular γ hγ) (M γ hγ).degree i⟩
    have hinj := IsFractionRing.injective (Polynomial K) Frac
    have hGne : G ≠ 0 := by
      intro h
      exact (hregular γ₀ hγ₀).2 (by simp [h, atTrajectory])
    have hgne : toGeneric G ≠ 0 := by
      intro h
      exact hGne (MvPolynomial.map_injective (algebraMap (Polynomial K) Frac) hinj
        (by simpa [toGeneric] using h))
    have hgd : (toGeneric G).totalDegree ≤ 42 := by
      simpa only [toGeneric, totalDegree, support_map_of_injective G hinj] using hG
    apply count_chart M C (toGeneric G) (toGeneric (MvPolynomial.pderiv 0 G)) hgne hgd
    intro γ hγ
    obtain ⟨hr, hs⟩ := hregular γ hγ
    rw [K1_10_2.eval_toGeneric, K1_10_2.eval_toGeneric, hr, map_zero]
    exact ⟨rfl, by simpa only [map_zero] using hinj.ne hs⟩
  have hnat : Γ.card ≤ ∑ j : Fin 5, (charts j).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hrat : (Γ.card : ℚ) ≤ 5 * 42 * incidenceRatio ^ 2 := by
    calc
      (Γ.card : ℚ) ≤ ∑ j : Fin 5, ((charts j).card : ℚ) := by exact_mod_cast hnat
      _ ≤ ∑ _j : Fin 5, (42 * incidenceRatio ^ 2 : ℚ) :=
        Finset.sum_le_sum fun j _ => hchart j
      _ = _ := by simp; ring
  have hrounded : (Γ.card : ℚ) ≤ (Front6969_3.regularPrice : ℚ) := by
    unfold Front6969_3.regularPrice
    apply hrat.trans
    rw [show (5 : ℚ) * 42 = ((210 : ℕ) : ℚ) by norm_num]
    exact Nat.le_ceil _
  exact_mod_cast hrounded
end
end Front6969_3_2
end
end Z6969Source2222

-- Source: ProximityPrize.SubmissionLower.ProfileFrontRankFour
section Z6969Source2223
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Front6969Charts
section Merged_R6960Front6969Charts

set_option Elab.async false
set_option autoImplicit false

namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
open P2_4At6970 (Bank Puncture nodeCut)
open K1_11 (scalarWeightY scalarWeightYS scalarWeightT scalarWeightTotal scalarImages)

structure Marks (u : Words) (deleted : Finset I) (Γ : Finset K) where
  mark : ∀ γ ∈ Γ, BadMark u γ
  survives : ∀ γ (hγ : γ ∈ Γ) i, i ∈ (mark γ hγ).support → i ∉ deleted
structure Annihilator {u : Words} {deleted : Finset I} {Γ : Finset K}
    (F : Marks u deleted Γ) (b : Bank) where
  Q : MvPolynomial (Fin 4) K
  nonzero : Q ≠ 0
  degreeY : Q.weightedTotalDegree scalarWeightY ≤ 5
  degreeS : Q.weightedTotalDegree scalarWeightYS ≤ b.a
  degreeT : Q.weightedTotalDegree scalarWeightT ≤ b.b
  degreeTotal : Q.weightedTotalDegree scalarWeightTotal ≤ b.E
  vanishes : ∀ γ (hγ : γ ∈ Γ),
    aeval (scalarImages (F.mark γ hγ).decoder γ (γ ^ p)) Q = 0
structure TaylorChart (u : Words) {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank) (Λ : Finset K) where
  subset : Λ ⊆ Γ
  equation : MvPolynomial (Fin 3) Frac
  equation_ne : equation ≠ 0
  equation_degree : equation.totalDegree ≤ b.E
  numerator : Polynomial (MvPolynomial (Fin 3) Frac)
  numerator_degree : numerator.natDegree ≤ 131071
  denominator : MvPolynomial (Fin 3) Frac
  cut_degree : ∀ i, (nodeCut u P numerator denominator i).totalDegree ≤ b.M
  point : K → Fin 3 → Frac
  slope : ∀ γ ∈ Λ, point γ 1 = algebraMap K Frac γ
  on_equation : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) equation = 0
  regular : ∀ γ ∈ Λ, MvPolynomial.eval (point γ) denominator ≠ 0
  reconstruction : ∀ γ (hγ : γ ∈ Λ),
    numerator.map (MvPolynomial.eval (point γ)) =
      Polynomial.C (MvPolynomial.eval (point γ) denominator) *
        (F.mark γ (subset hγ)).decoder.map (algebraMap K Frac)
end
end Front6969_4
section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
open P2_4At6970 (Bank Puncture nodeCut)
open K1_11 (scalarWeightTotal)
open K1_11_3 (SimpleRoot derivativeChart exists_simple_derivative_at_root)
open K1_11_3 (exceptions specializeY yView_degree specializeY_eval specializeY_iterate specializeY_derivative)
open K1_11_3 (centerPoint atCenter atCenter_degree numerator numerator_degree denominator eval_atCenter pderiv_atCenter numerator_eval_degree denominator_degree reconstruct natDegree_le_of_degree_lt_succ derivativeChart_degree)
theorem assign {u : Words} {deleted : Finset I} {Γ : Finset K}
    {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, ∃ hsub : charts j ⊆ Γ, ∀ γ (hγ : γ ∈ charts j),
        SimpleRoot (derivativeChart A.Q j) (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
  classical
  obtain ⟨exceptional, hfee, hex⟩ := exceptions A.Q A.nonzero p b.a b.b (by decide)
    (by cases b <;> decide) A.degreeS A.degreeT Γ
  have hassign (γ : K) (hγ : γ ∈ Γ) (hn : γ ∉ exceptional) :
      ∃ j : Fin 5, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p) := by
    let f := specializeY A.Q γ (γ ^ p)
    have hdeg : f.natDegree ≤ 5 :=
      (Polynomial.natDegree_map_le).trans ((yView_degree A.Q).le.trans A.degreeY)
    have hroot : f.IsRoot (F.mark γ hγ).decoder :=
      (specializeY_eval A.Q _ γ (γ ^ p)).trans (A.vanishes γ hγ)
    obtain ⟨j, hj, hz, hnz⟩ := exists_simple_derivative_at_root p 5 f
      (hex γ hγ hn) hdeg (by decide) _ hroot
    refine ⟨⟨j,hj⟩, ?_, ?_⟩
    · rw [← specializeY_eval, specializeY_iterate]
      exact hz
    · rw [← specializeY_eval, specializeY_derivative, specializeY_iterate]
      exact hnz
  let charts (j : Fin 5) := Γ.filter fun γ =>
    ∃ hγ : γ ∈ Γ, SimpleRoot (derivativeChart A.Q j) (F.mark γ hγ).decoder γ (γ ^ p)
  refine ⟨exceptional, charts, hfee, ?_, ?_⟩
  · intro γ hγ
    by_cases he : γ ∈ exceptional
    · exact Or.inl he
    · obtain ⟨j,hj⟩ := hassign γ hγ he
      exact Or.inr ⟨j, Finset.mem_filter.mpr ⟨hγ, hγ, hj⟩⟩
  · intro j
    refine ⟨fun _ hγ => (Finset.mem_filter.mp hγ).1, ?_⟩
    intro γ hγ
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp hγ).2
    exact h
private theorem build_chart
    {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} (F : Marks u deleted Γ) (b : Bank)
    (Λ : Finset K) (hsub : Λ ⊆ Γ) (hne : Λ.Nonempty)
    (G : MvPolynomial (Fin 4) K) (hG : G.weightedTotalDegree scalarWeightTotal ≤ b.E)
    (hroot : ∀ γ (hγ : γ ∈ Λ),
      SimpleRoot G (F.mark γ (hsub hγ)).decoder γ (γ ^ p)) :
    Nonempty (TaylorChart u P F b Λ) := by
  classical
  let point (γ : K) : Fin 3 → Frac := if h : γ ∈ Λ then
    centerPoint (F.mark γ (hsub h)).decoder γ (γ ^ p) else fun _ => 0
  have hpnt (γ : K) (hγ : γ ∈ Λ) :
      point γ = centerPoint (F.mark γ (hsub hγ)).decoder γ (γ ^ p) := by
    simp [point, hγ]
  refine ⟨{
    subset := hsub
    equation := atCenter G
    equation_ne := ?_
    equation_degree := (atCenter_degree G).trans hG
    numerator := K1_11_3.numerator G 131071
    numerator_degree := numerator_degree _ _
    denominator := K1_11_3.denominator G 131071
    cut_degree := ?_
    point := point
    slope := fun γ hγ => by rw [hpnt γ hγ]; rfl
    on_equation := fun γ hγ => by rw [hpnt γ hγ, eval_atCenter, (hroot γ hγ).1, map_zero]
    regular := ?_
    reconstruction := ?_ }⟩
  · obtain ⟨γ, hγ⟩ := hne
    have hn := (hroot γ hγ).2
    intro hz
    apply hn
    apply (IsFractionRing.injective (Polynomial K) Frac)
    rw [map_zero, ← eval_atCenter, ← pderiv_atCenter, hz, map_zero, map_zero]
  · intro i
    unfold nodeCut
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact numerator_eval_degree K1_11_3_1.proof G 131071 b.E (by cases b <;> decide) hG _
    · apply (totalDegree_mul _ _).trans
      have ha : (C (σ := Fin 3) (algebraMap K Frac (u 0 (P.index i))) +
          MvPolynomial.X 1 * C (algebraMap K Frac (u 1 (P.index i)))).totalDegree ≤ 1 := by
        exact (totalDegree_add _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans (by simp)))
      exact Nat.add_le_add (denominator_degree G 131071 b.E hG) ha
  · intro γ hγ
    rw [hpnt γ hγ, K1_11_3.denominator, map_pow, eval_atCenter]
    exact pow_ne_zero _ (fun h => (hroot γ hγ).2
      ((IsFractionRing.injective (Polynomial K) Frac) (h.trans (map_zero _).symm)))
  · intro γ hγ
    rw [hpnt γ hγ]
    apply reconstruct K1_11_3_2.proof
    · exact natDegree_le_of_degree_lt_succ (F.mark γ (hsub hγ)).degree
    · exact (hroot γ hγ).1
    · intro n hn
      have pp := CharP.char_is_prime_of_two_le K p (by decide)
      intro hz
      have hn' := pp.dvd_factorial.mp ((CharP.cast_eq_zero_iff K p _).mp hz)
      exact (not_lt_of_ge (hn'.trans hn)) (by decide)
theorem chart_cover {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {Γ : Finset K} {F : Marks u deleted Γ} {b : Bank} (A : Annihilator F b) :
    ∃ (exceptional : Finset K) (charts : Fin 5 → Finset K),
      exceptional.card ≤ b.zeroFee ∧
      (∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j) ∧
      ∀ j, charts j = ∅ ∨ Nonempty (TaylorChart u P F b (charts j)) := by
  obtain ⟨exceptional, charts, hfee, hcover, hcharts⟩ := assign A
  refine ⟨exceptional, charts, hfee, hcover, fun j => ?_⟩
  rcases (charts j).eq_empty_or_nonempty with he | hn
  · exact Or.inl he
  · obtain ⟨hsub, hroot⟩ := hcharts j
    exact Or.inr (build_chart P F b (charts j) hsub hn (derivativeChart A.Q j)
      ((derivativeChart_degree A.Q j).trans A.degreeTotal) hroot)
end
end Front6969_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
open P2_4At6970 (Bank Puncture nodeCut)
open K1_11 (scalarWeightTotal)
open scoped BigOperators
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card nodes_injective)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
open K1_11 (seed_eq_of_mismatch)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted}
  {Γ Λ : Finset K} {F : Marks u deleted Γ} {b : Bank}
theorem mark_degree {u : Words} {γ : K} (M : BadMark u γ) :
    M.decoder.natDegree ≤ 131071 := by
  apply Polynomial.natDegree_le_of_degree_le
  exact Order.le_of_lt_succ (show M.decoder.degree < (131072 : ℕ) from M.degree)

theorem correctOn_mark {u : Words} {deleted : Finset I} (P : Puncture deleted)
    {γ : K} (M : BadMark u γ) :
    K1_11.correctOn u P M.decoder (M.decoder.map twist) γ (γ ^ p) (indexedSupport P M.support) := by
  intro i hi
  have h := M.hits (P.index i) ((mem_indexedSupport P M.support i).mp hi)
  refine ⟨h, ?_⟩
  change (M.decoder.map twist).eval (node (P.index i)) =
    u 0 (P.index i) ^ p + γ ^ p * u 1 (P.index i) ^ p
  rw [FrobeniusLocator.Strata.eval_coefficient_map twist M.decoder _
    (FrobeniusLocator.Native.native_domain_fixed (P.index i)), h]
  simp only [map_add, map_mul, P0.twist, frobenius_def]

private theorem pencil_bad_count (hsub : Λ ⊆ Γ) (P₀ P₁ : Polynomial K)
    (h₀ : P₀.degree < (131072 : ℕ)) (h₁ : P₁.degree < (131072 : ℕ))
    (pencil : ∀ γ (hγ : γ ∈ Λ),
      (F.mark γ (hsub hγ)).decoder = P₀ + Polynomial.C γ * P₁) :
    Λ.card ≤ P.N := by
  classical
  have mismatch (γ : Λ) :
      ∃ i : Fin P.N,
        (P₀.eval (P.nodes i) ≠ u 0 (P.index i) ∨ P₁.eval (P.nodes i) ≠ u 1 (P.index i)) ∧
        P₀.eval (P.nodes i) + (γ : K) * P₁.eval (P.nodes i) =
          u 0 (P.index i) + (γ : K) * u 1 (P.index i) := by
    let M := F.mark γ (hsub γ.property)
    obtain ⟨idx, hi, hm⟩ :
        ∃ idx ∈ M.support, P₀.eval (node idx) ≠ u 0 idx ∨ P₁.eval (node idx) ≠ u 1 idx := by
      by_contra hn
      push Not at hn
      exact M.nonjoint ⟨⟨P₀, h₀, fun j hj => (hn j hj).1⟩, ⟨P₁, h₁, fun j hj => (hn j hj).2⟩⟩
    obtain ⟨i, rfl⟩ := (P.retained idx).mpr (F.survives γ (hsub γ.property) idx hi)
    refine ⟨i, hm, ?_⟩
    have hh := M.hits (P.index i) hi
    change (F.mark (γ : K) (hsub γ.property)).decoder.eval (P.nodes i) = _ at hh
    simpa only [pencil _ γ.property, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] using hh
  let f : Λ → Fin P.N := fun γ => Classical.choose (mismatch γ)
  have hf : Function.Injective f := by
    intro γ δ he
    apply Subtype.ext
    obtain ⟨hm, hγ⟩ := Classical.choose_spec (mismatch γ)
    have hδ := (Classical.choose_spec (mismatch δ)).2
    change f γ = f δ at he
    change
      (P₀.eval (P.nodes (f γ)) ≠ u 0 (P.index (f γ)) ∨
        P₁.eval (P.nodes (f γ)) ≠ u 1 (P.index (f γ))) at hm
    change P₀.eval (P.nodes (f γ)) + (γ : K) * P₁.eval (P.nodes (f γ)) =
      u 0 (P.index (f γ)) + (γ : K) * u 1 (P.index (f γ)) at hγ
    change P₀.eval (P.nodes (f δ)) + (δ : K) * P₁.eval (P.nodes (f δ)) =
      u 0 (P.index (f δ)) + (δ : K) * u 1 (P.index (f δ)) at hδ
    rw [← he] at hδ
    exact seed_eq_of_mismatch (F := K) hγ hδ hm
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
variable (chart : TaylorChart u P F b Λ)
theorem chart_cut_iff (γ : K) (hγ : γ ∈ Λ) (i : Fin P.N) :
    MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 ↔
      (F.mark γ (chart.subset hγ)).decoder.eval (P.nodes i) =
        u 0 (P.index i) + γ * u 1 (P.index i) := by
  let val := MvPolynomial.eval (chart.point γ)
  let x := algebraMap K Frac (P.nodes i)
  change val (nodeCut u P chart.numerator chart.denominator i) = 0 ↔ _
  have heval := Polynomial.eval_map_apply val (C x) (p := chart.numerator)
  unfold nodeCut
  change val (chart.numerator.eval (C x) - _) = 0 ↔ _
  rw [map_sub, ← heval]
  change (chart.numerator.map val).eval (val (C x)) - _ = 0 ↔ _
  rw [show val (C x) = x by simp [val], show chart.numerator.map val = _ from chart.reconstruction γ hγ]
  rw [Polynomial.eval_mul, Polynomial.eval_C, show x = algebraMap K Frac (P.nodes i) from rfl,
    Polynomial.eval_map_apply, map_mul, map_add, map_mul]
  simp only [val, eval_C, eval_X, chart.slope γ hγ]
  rw [← map_mul, ← map_add, sub_eq_zero]
  constructor
  · intro h
    exact (algebraMap K Frac).injective (mul_left_cancel₀ (chart.regular γ hγ) h)
  · intro h
    rw [h]
theorem chart_persistent (J : Ideal (MvPolynomial (Fin 3) Frac)) (W : Finset K) (hW : W ⊆ Λ)
    (hzero : ∀ γ ∈ W, chart.point γ ∈ zeroLocus Frac J)
    (hpersist : 131072 ≤ {i | nodeCut u P chart.numerator chart.denominator i ∈ J}.ncard) :
    W.card ≤ P.N := by
  classical
  let keep := Finset.univ.filter fun i => nodeCut u P chart.numerator chart.denominator i ∈ J
  have hk : 131072 ≤ keep.card := by
    rw [← Set.ncard_coe_finset]
    exact hpersist.trans_eq (congrArg Set.ncard (by ext i; simp [keep]))
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hk
  let P₀ := Lagrange.interpolate S P.nodes (fun i => u 0 (P.index i))
  let P₁ := Lagrange.interpolate S P.nodes (fun i => u 1 (P.index i))
  have hinj : Set.InjOn P.nodes (S : Set (Fin P.N)) := nodes_injective.injOn
  have hd₀ : P₀.degree < (131072 : ℕ) := by
    simpa only [P₀, hcard] using Lagrange.degree_interpolate_lt (fun i => u 0 (P.index i)) hinj
  have hd₁ : P₁.degree < (131072 : ℕ) := by
    simpa only [P₁, hcard] using Lagrange.degree_interpolate_lt (fun i => u 1 (P.index i)) hinj
  apply pencil_bad_count (P := P) (F := F) (fun _ hg => chart.subset (hW hg)) P₀ P₁ hd₀ hd₁
  intro γ hγ
  let M := F.mark γ (chart.subset (hW hγ))
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj
  · rw [hcard]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (mark_degree M)))
  · rw [hcard]
    have hm : (Polynomial.C γ * P₁).degree ≤ P₁.degree := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := γ)) P₁.degree
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hd₀ (hm.trans_lt hd₁))
  · intro i hi
    have hcut : nodeCut u P chart.numerator chart.denominator i ∈ J := (Finset.mem_filter.mp (hS hi)).2
    have hz : MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0 :=
      hzero γ hγ _ hcut
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact (chart_cut_iff chart γ (hW hγ) i).mp hz |>.trans (by
      rw [Lagrange.eval_interpolate_at_node _ hinj hi, Lagrange.eval_interpolate_at_node _ hinj hi])
end
end Front6969_4
end

end Merged_R6960Front6969Charts

-- merged module Front6969Rank4
section Merged_Front6969Rank4
set_option Elab.async false
set_option autoImplicit true
section
set_option autoImplicit false
namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
def WedgeBounds (h : ℕ) (U V : MvPolynomial (Fin 5) K) : Prop :=
  (L - h) * U.degreeOf 3 ≤ h ∧ (L - h) * U.degreeOf 4 ≤ L ∧
    (L - h) * V.degreeOf 3 ≤ L ∧ (L - h) * V.degreeOf 4 ≤ h
structure IndependentLift {u : Words} {T : TwoActive u} (R : Relation T) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  heights : U.degreeOf 0 ≤ T.height ∧ V.degreeOf 0 ≤ T.height
  bounds : WedgeBounds T.height U V
  primitive : ∀ q : MvPolynomial (Fin 2) K,
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ U →
    rename (![3, 4] : Fin 2 → Fin 5) q ∣ V → IsUnit q
  content : Polynomial K
  content_ne : content ≠ 0
  graphU : K1_11_2.graph p U = Polynomial.C content * leftU R
  graphV : K1_11_2.graph p V = Polynomial.C content * leftV R
structure ReducedPair {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (A : IndependentLift R) where
  U : MvPolynomial (Fin 5) K
  V : MvPolynomial (Fin 5) K
  U_omits : K1_11_2.OmitsMessages U
  V_omits : K1_11_2.OmitsMessages V
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  U_dvd : U ∣ A.U
  V_dvd : V ∣ A.V
  relPrime : IsRelPrime U V
  height : max (U.degreeOf 0) (V.degreeOf 0) = D.height
  graphU : K1_11_2.graph p U = Polynomial.C A.content * D.U
  graphV : K1_11_2.graph p V = Polynomial.C A.content * D.V
abbrev weightedCutoff : ℕ := 4 * agreement - 1
def originalFloor : P2_4At6970.Bank → ℕ
  | .w22 | .w22Swapped | .w12 | .w21 => 24329
  | _ => 32439
end
end Front6969_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
open P2_4At6970 (Bank Puncture ContactInput)
open K1_11 (sourceWeights sourceBounds filtered mem_filtered)
open K1_11_2 (OmitsMessages sWeight tWeight graph PlaneOutput equation equation_degrees
  nodeWordMap decoder_bounds decoderNumerator decoderDenominator decoderDenominator_ne equation_linear
  equation_primitive linear_relation_contact_order_one)
open K1_11_2_2 (interpolant parameterNode nodeValue parameterNode_interpolant
  parameterNode_nodeValue degreeOf_interpolant_le degreeOf_nodeValue_le seedEval
  seedEval_nodeValue eval_graph nodeWord_combination nodeWord_omits)
open K1_11_2_1 (degreeOf_le_of_dvd)
open K1_11_2 (no_pair_one_one_of_graph native_column_rank)
open K1_8 (transfer_at)
private theorem reduced_bounds {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A) :
    WedgeBounds T.height B.U B.V := by
  have loc_ne : liftX (FrobeniusLocator.locator node (fixedNodes R)) ≠ 0 :=
    fun hz => (FrobeniusLocator.locator_monic node (fixedNodes R)).ne_zero
      ((Polynomial.map_injective _ Polynomial.C_injective) (hz.trans (Polynomial.map_zero _).symm))
  have hU : A.U ≠ 0 := by
    intro h
    have hg := A.graphU
    rw [h, map_zero, D.U_factor] at hg
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr A.content_ne) (mul_ne_zero loc_ne D.U_ne) hg.symm
  have hV : A.V ≠ 0 := by
    intro h
    have hg := A.graphV
    rw [h, map_zero, D.V_factor] at hg
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr A.content_ne) (mul_ne_zero loc_ne D.V_ne) hg.symm
  exact ⟨(Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hU B.U_dvd 3)).trans A.bounds.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hU B.U_dvd 4)).trans A.bounds.2.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hV B.V_dvd 3)).trans A.bounds.2.2.1,
    (Nat.mul_le_mul_left _ (degreeOf_le_of_dvd hV B.V_dvd 4)).trans A.bounds.2.2.2⟩
private theorem degree_lt_of_product (s d m b : ℕ) (hd : s * d ≤ b) (hm : b < s * m) :
    d < m := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.mul_le_mul_left s h).trans hd)) hm
private theorem reduced_boxes {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A)
    (hH : T.height ≤ heightCap) :
    B.U.degreeOf 3 ≤ 2 ∧ B.U.degreeOf 4 ≤ 3 ∧
      B.V.degreeOf 3 ≤ 3 ∧ B.V.degreeOf 4 ≤ 2 := by
  obtain ⟨hUS, hUT, hVS, hVT⟩ := reduced_bounds B
  have hh : T.height ≤ 33755 := hH
  exact ⟨Nat.le_of_lt_succ (degree_lt_of_product _ _ 3 _ hUS (by change _ < (48658 - _) * 3; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 4 _ hUT (by change 48658 < (48658 - _) * 4; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 4 _ hVS (by change 48658 < (48658 - _) * 4; omega)),
    Nat.le_of_lt_succ (degree_lt_of_product _ _ 3 _ hVT (by change _ < (48658 - _) * 3; omega))⟩
private theorem no_pair_one_one {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A)
    (hr : columnRank D.U D.V = 4) (hs : sWeight B.U B.V = 1) (ht : tWeight B.U B.V = 1) :
    False := by
  let f : Polynomial K →ₐ[K] Frac := IsScalarTower.toAlgHom K (Polynomial K) Frac
  have hf : Function.Injective f := IsFractionRing.injective (Polynomial K) Frac
  have hold : K1.columnRank D.U D.V = 4 := (P0_4.columnRank_eq D.U D.V).symm.trans hr
  have hr' : K1_8.columnRankAt K1.p D.U D.V = 4 := hold
  rw [native_column_rank] at hr'
  exact no_pair_one_one_of_graph p f hf A.content B.U B.V D.U D.V A.content_ne D.U_ne
    B.U_omits B.V_omits B.graphU B.graphV hr' hs ht
private theorem actual_bank {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A)
    (hr : columnRank D.U D.V = 4) (hH : T.height ≤ heightCap) :
    ∃ bank : Bank, sWeight B.U B.V = bank.dS ∧ tWeight B.U B.V = bank.dT ∧
      originalFloor bank ≤ T.height := by
  obtain ⟨pUS, pUT, pVS, pVT⟩ := reduced_bounds B
  obtain ⟨bUS, bUT, bVS, bVT⟩ := reduced_boxes B hH
  have hlo : 24329 ≤ T.height := by
    by_contra! h
    have hs₁ : B.U.degreeOf 3 < 1 :=
      degree_lt_of_product _ _ 1 _ pUS (by change _ < (48658 - _) * 1; omega)
    have hs₂ : B.V.degreeOf 3 < 2 :=
      degree_lt_of_product _ _ 2 _ pVS (by change 48658 < (48658 - _) * 2; omega)
    have ht₁ : B.U.degreeOf 4 < 2 :=
      degree_lt_of_product _ _ 2 _ pUT (by change 48658 < (48658 - _) * 2; omega)
    have ht₂ : B.V.degreeOf 4 < 1 :=
      degree_lt_of_product _ _ 1 _ pVT (by change _ < (48658 - _) * 1; omega)
    exact no_pair_one_one B hr (by unfold sWeight; omega) (by unfold tWeight; omega)
  have hhi (hw : sWeight B.U B.V = 3 ∨ tWeight B.U B.V = 3) : 32439 ≤ T.height := by
    by_contra! h
    have hs₁ : B.U.degreeOf 3 < 2 :=
      degree_lt_of_product _ _ 2 _ pUS (by change _ < (48658 - _) * 2; omega)
    have hs₂ : B.V.degreeOf 3 < 3 :=
      degree_lt_of_product _ _ 3 _ pVS (by change 48658 < (48658 - _) * 3; omega)
    have ht₁ : B.U.degreeOf 4 < 3 :=
      degree_lt_of_product _ _ 3 _ pUT (by change 48658 < (48658 - _) * 3; omega)
    have ht₂ : B.V.degreeOf 4 < 2 :=
      degree_lt_of_product _ _ 2 _ pVT (by change _ < (48658 - _) * 2; omega)
    unfold sWeight tWeight at hw
    omega
  have hs : sWeight B.U B.V = 1 ∨ sWeight B.U B.V = 2 ∨ sWeight B.U B.V = 3 := by
    unfold sWeight
    omega
  have ht : tWeight B.U B.V = 1 ∨ tWeight B.U B.V = 2 ∨ tWeight B.U B.V = 3 := by
    unfold tWeight
    omega
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht
  · exact (no_pair_one_one B hr hs ht).elim
  · exact ⟨.w12, hs, ht, hlo⟩
  · exact ⟨.w13, hs, ht, hhi (Or.inr ht)⟩
  · exact ⟨.w21, hs, ht, hlo⟩
  · exact ⟨.w22Swapped, hs, ht, hlo⟩
  · exact ⟨.w23, hs, ht, hhi (Or.inr ht)⟩
  · exact ⟨.w31, hs, ht, hhi (Or.inl hs)⟩
  · exact ⟨.w32, hs, ht, hhi (Or.inl hs)⟩
  · exact ⟨.w33, hs, ht, hhi (Or.inl hs)⟩
private theorem reduced_scaled_relation {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (e : Polynomial K) :
    K1_8.relationOnAt p u (fixedNodes R) (Polynomial.C e * D.U)
      (Polynomial.C e * D.V) (Polynomial.C e * D.output) := by
  let G := liftX (FrobeniusLocator.locator node (fixedNodes R))
  have hG : ∀ i ∉ fixedNodes R, G.eval (Polynomial.C (node i)) ≠ 0 := by
    intro i hi
    rw [show G = K1.liftX _ from rfl, K1_8.eval_liftX, Polynomial.C_ne_zero]
    exact fun hz => hi ((FrobeniusLocator.Principal.locator_eval_zero_iff node
      ProximityPrize.Benchmark.IRSProfile.domain.injective _ i).mp hz)
  exact @transfer_at u p 131072 T.height R (fixedNodes R) G D.U D.V D.output
    hG D.U_factor D.V_factor D.output_factor e
private theorem nodeValue_of_relation (q : ℕ) {u : Words} {deleted : Finset I}
    {P : Puncture deleted} {U V : MvPolynomial (Fin 5) K} {G : Bivar}
    (hrel : K1_8.relationOnAt q u deleted (graph q U) (graph q V) G) (i : Fin P.N) :
    seedEval q (nodeValue (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
      (u 0 (P.index i) ^ q) (u 1 (P.index i) ^ q) U V) = G.eval (Polynomial.C (P.nodes i)) := by
  have hkeep : P.index i ∉ deleted := (P.retained _).mp ⟨i, rfl⟩
  rw [seedEval_nodeValue]
  exact hrel (P.index i) hkeep
private theorem plane_output {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A)
    (hH : T.height ≤ heightCap) (P : Puncture (fixedNodes R)) :
    Nonempty (PlaneOutput u P D.height B.U B.V) := by
  let x : Fin P.N → K := P.nodes
  let a (i : Fin P.N) : K := u 0 (P.index i)
  let b (i : Fin P.N) : K := u 1 (P.index i)
  let v (i : Fin P.N) := nodeValue (x i) (a i) (b i) (a i ^ p) (b i ^ p) B.U B.V
  let W := interpolant x v
  have hx : Function.Injective x :=
    ProximityPrize.Benchmark.IRSProfile.domain.injective.comp P.index.injective
  have hnodes (i : Fin P.N) : parameterNode (x i) W = v i :=
    parameterNode_interpolant x hx v (fun _ => parameterNode_nodeValue ..) i
  have hdeg (j : Fin 5) : W.degreeOf j ≤
      (P.N - 1) * (MvPolynomial.X 0 : MvPolynomial (Fin 5) K).degreeOf j +
      (if j = 3 then sWeight B.U B.V else if j = 4 then tWeight B.U B.V else 0) :=
    degreeOf_interpolant_le x hx v j _ (fun i => degreeOf_nodeValue_le j
      (x i) (a i) (b i) (a i ^ p) (b i ^ p) B.U B.V)
  have hm : OmitsMessages W := ⟨Nat.eq_zero_of_le_zero (by simpa [degreeOf_X] using hdeg 1),
    Nat.eq_zero_of_le_zero (by simpa [degreeOf_X] using hdeg 2)⟩
  have hs : W.degreeOf 3 ≤ sWeight B.U B.V := by simpa [degreeOf_X] using hdeg 3
  have ht : W.degreeOf 4 ≤ tWeight B.U B.V := by simpa [degreeOf_X] using hdeg 4
  have hbound : 131072 + D.height ≤ P.N := by
    have hh : T.height ≤ 33755 := hH
    have hD := D.height_eq
    have hP := P.size
    omega
  have hsmall : W.degreeOf 3 < p := by
    obtain ⟨huS, _, hvS, _⟩ := reduced_boxes B hH
    unfold sWeight at hs
    change W.degreeOf 3 < 2130706433
    omega
  have hdegree := K1_11_2_1.graph_natDegree p (by decide) W hm hsmall
  have hWdeg : (graph p W).natDegree < P.N := by
    rw [hdegree]
    have hh : W.degreeOf 0 ≤ P.N - 1 := by simpa [degreeOf_X] using hdeg 0
    omega
  let G := Polynomial.C A.content * D.output
  have hDdeg : D.output.natDegree ≤ 131071 + D.height := by
    by_cases hz : D.output = 0
    · simp [hz]
    have hd := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr D.output_degree
    change D.output.natDegree < 131072 + D.height at hd
    omega
  have hGdeg : G.natDegree ≤ 131071 + D.height :=
    (Polynomial.natDegree_C_mul_le A.content D.output).trans hDdeg
  have hrel : K1_8.relationOnAt p u (fixedNodes R) (graph p B.U) (graph p B.V) G := by
    rw [B.graphU, B.graphV]
    exact reduced_scaled_relation D A.content
  have heval (i : Fin P.N) : (graph p W).eval (Polynomial.C (x i)) = G.eval (Polynomial.C (x i)) := by
    rw [eval_graph, hnodes]
    exact nodeValue_of_relation p (P := P) hrel i
  have hgraph : graph p W = G := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Polynomial.C_injective.comp hx) heval
    rw [Fintype.card_fin]
    exact max_lt hWdeg (by omega)
  have hheight : W.degreeOf 0 ≤ 131071 + D.height := by
    rw [← hdegree, hgraph]
    exact hGdeg
  refine ⟨⟨W, hm, hheight, hs, ht, ?_⟩⟩
  intro i
  change nodeWordMap (x i) (a i) (b i) (a i ^ p) (b i ^ p) (B.U * MvPolynomial.X 1 + B.V * MvPolynomial.X 2 - W) = 0
  rw [map_sub, nodeWord_combination _ _ _ _ _ _ _ B.U_omits B.V_omits,
    nodeWord_omits _ _ _ _ _ W hm, hnodes]
  exact sub_self _
theorem contact_input {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} {A : IndependentLift R} (B : ReducedPair D A)
    (hr : columnRank D.U D.V = 4) (hH : T.height ≤ heightCap) (P : Puncture (fixedNodes R)) :
    ∃ b : Bank, originalFloor b ≤ T.height ∧ Nonempty (ContactInput u P b D.height) := by
  obtain ⟨W⟩ := plane_output B hH P
  obtain ⟨bank, hs, ht, hfloor⟩ := actual_bank B hr hH
  let L := equation B.U B.V W.W
  have hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) =
      sourceBounds (131071 + D.height) 1 bank.dS bank.dT j := by
    simpa only [L, equation, hs, ht] using equation_degrees 131071 D.height B.U B.V W.W
      B.U_ne B.V_ne B.U_omits B.V_omits W.omits B.height W.height W.degreeS W.degreeT
  have hL : L ≠ 0 := by
    intro hz
    have he := hdeg 1
    simp [hz, sourceBounds, weightedTotalDegree] at he
  have hf : L ∈ filtered (sourceWeights 131071)
      (sourceBounds (131071 + D.height) 1 bank.dS bank.dT) :=
    (mem_filtered _ _ _).mpr fun j => (hdeg j).le
  obtain ⟨hy, hdy, hns, hds, hnt, hdt⟩ := decoder_bounds 131071 D.height bank.dS bank.dT
    B.U B.V W.W B.U_omits B.V_omits W.omits B.V_ne hf
  refine ⟨bank, hfloor, ⟨{
    L := L
    L_ne := hL
    degrees := hdeg
    order_one := ?_
    numerator := decoderNumerator B.U W.W
    denominator := decoderDenominator B.V
    denominator_ne := decoderDenominator_ne B.V B.V_omits B.V_ne
    linear := equation_linear B.U B.V W.W B.U_omits B.V_omits W.omits
    primitive := equation_primitive B.U B.V W.W B.U_omits B.V_omits W.omits B.V_ne B.relPrime
    numerator_Y := hy
    denominator_Y := hdy
    numerator_S := hns
    denominator_S := hds
    numerator_T := hnt
    denominator_T := hdt
  }⟩⟩
  intro i
  exact linear_relation_contact_order_one _ _ _ _ _ B.U B.V W.W B.relPrime
    B.U_omits B.V_omits W.omits (W.node i)
end
end Front6969_4
end
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Front6969_4
open Front6969 Finset
open P2_4At6970 (Bank)
open K1_11 (V J)
open P0_7 (countRow gradeRow count grade contactRow V_affine rational_fee)
open P1_4 (dims_5_16_10 dims_4_15_8 jets_4_16_10 jets_3_15_8 dims_5_8_7 dims_4_7_4 jets_4_8_7 jets_3_7_4 dims_5_10_16 dims_4_8_15 jets_4_10_16 jets_3_8_15 dims_5_11_10 dims_4_9_8 jets_4_11_10 jets_3_9_8 dims_5_8_6 dims_4_6_3 jets_4_8_6 jets_3_6_3 dims_5_7_8 dims_4_4_7 jets_4_7_8 jets_3_4_7 dims_5_6_8 dims_4_3_6 jets_4_6_8 jets_3_3_6 dims_4_3_5 jets_3_3_5)
open P2_4At6970 (dims_5_10_11 jets_4_10_11 dims_4_8_9 jets_3_8_9 dims_4_5_3 jets_3_5_3)
theorem bank_surplus (b : Bank) (h H e N : ℕ) (hlo : originalFloor b ≤ h)
    (hmax : h ≤ heightCap) (hH : H + e = h) (hN : N + e = blockLength) :
    N * (J 4 b.s b.t - J 3 (b.s - b.dS) (b.t - b.dT)) +
      V (weightedCutoff - 131071 - H) 131071 4 (b.s - b.dS) (b.t - b.dT) <
      V weightedCutoff 131071 5 b.s b.t := by
  apply Research6969.ProfileBanks.RankFour.rank_four_bank_surplus b h H e N _ hmax hH hN
  cases b <;> exact hlo

def chartRate (b : Bank) : ℚ := (131073 / 48659 : ℚ) * b.M
def chartFee (b : Bank) : ℚ := b.E * chartRate b ^ 2
abbrev tariff := Research6969.ProfileBanks.RankFour.tariff
theorem bank_fee (b : Bank) : (b.zeroFee : ℚ) + 5 * chartFee b ≤ tariff :=
  Research6969.ProfileBanks.RankFour.bank_fee b
theorem bank_rate_ge (b : Bank) : (262144 : ℚ) ≤ chartRate b :=
  Research6969.ProfileBanks.RankFour.bank_rate_ge b
end Front6969_4
end
section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace Front6969_4
noncomputable section
open MvPolynomial
open Front6969 (heightCap)
open P2_4At6970 (Bank ContactData Multipliers)
open K1_11 (V J filtered filteredMul filteredMul_injective mem_filteredMul_range_iff
  sourceWeights sourceBounds source_filtered_finrank sourceToJet contactWeight)
open K1_11 (exists_kernel_outside)
open P2_4At6970 (LocalSpace localMultiply local_finrank)
abbrev Source (F : Type*) [Field F] (b : Bank) :=
  filtered (F := F) (sourceWeights 131071) (sourceBounds weightedCutoff 5 b.s b.t)
variable {F : Type*} [Field F]
  {N : ℕ} {L : MvPolynomial (Fin 5) F} {b : Bank} {H : ℕ} (D : ContactData N L b)
private def nodeMap (i : Fin N) : Source F b →ₗ[F] LocalSpace D i :=
  (LinearMap.range (localMultiply D i)).mkQ.comp
    (sourceToJet weightedCutoff 131071 5 b.s b.t 3 (D.x i) (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i))
private theorem localContact (Q : Source F b) (i : Fin N) (hi : nodeMap D i Q = 0) :
    ∃ R : Multipliers F b, D.shifted i Q.val - D.shifted i L * R.val ∈
      restrictWeightedOrder contactWeight 4 := by
  have hmem : sourceToJet weightedCutoff 131071 5 b.s b.t 3 (D.x i)
      (D.first i) (D.firstSlope i) (D.second i) (D.secondSlope i) Q ∈
      LinearMap.range (localMultiply D i) :=
    (Submodule.Quotient.mk_eq_zero _).mp hi
  obtain ⟨R, hR⟩ := hmem
  refine ⟨R, (weightedTruncation_eq_zero_iff _ _ _).mp ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val hR).symm
theorem exists_quotient_source (h e : ℕ) (hmin : originalFloor b ≤ h) (hmax : h ≤ heightCap)
    (hH : H + e = h) (hN : N + e = 262144)
    (hdeg : ∀ j, L.weightedTotalDegree (sourceWeights 131071 j) = b.relationBounds H j) :
    ∃ Q : Source F b, ¬ L ∣ Q.val ∧ ∀ i, ∃ R : Multipliers F b,
      D.shifted i Q.val - D.shifted i L * R.val ∈ restrictWeightedOrder contactWeight 4 := by
  have hupper : H ≤ 33755 := by
    have hh : h ≤ 33755 := hmax
    omega
  have hD : weightedCutoff = 718919 := rfl
  have hfit : ∀ i, b.relationBounds H i ≤ sourceBounds weightedCutoff 5 b.s b.t i := by
    intro i
    cases b <;> fin_cases i <;>
      simp [Bank.relationBounds, Bank.s, Bank.t, Bank.dS, Bank.dT, sourceBounds, hD] <;> omega
  have hshift : (fun i => sourceBounds weightedCutoff 5 b.s b.t i - b.relationBounds H i) =
      sourceBounds (weightedCutoff - 131071 - H) 4 (b.s-b.dS) (b.t-b.dT) := by
    funext i
    fin_cases i <;> simp [sourceBounds, Bank.relationBounds, hD]
    omega
  let mult := filteredMul (sourceWeights 131071) (sourceBounds weightedCutoff 5 b.s b.t)
    (b.relationBounds H) L D.nonzero hdeg hfit
  have hdimMult : Module.finrank F (LinearMap.range mult) =
      V (weightedCutoff - 131071 - H) 131071 4 (b.s-b.dS) (b.t-b.dT) := by
    rw [LinearMap.finrank_range_of_inj
      (filteredMul_injective _ _ _ L D.nonzero hdeg hfit), hshift, source_filtered_finrank]
  have hdimLocal : Module.finrank F (∀ i : Fin N, LocalSpace D i) =
      N * (J 4 b.s b.t - J 3 (b.s-b.dS) (b.t-b.dT)) := by
    let (i : Fin N) : Module.Free F (LocalSpace D i) := Module.Free.of_divisionRing F _
    rw [Module.finrank_pi_fintype]
    simp only [local_finrank D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdim : Module.finrank F (∀ i : Fin N, LocalSpace D i) +
      Module.finrank F (LinearMap.range mult) < Module.finrank F (Source F b) := by
    rw [hdimLocal, hdimMult, source_filtered_finrank]
    exact bank_surplus b h H e N hmin hmax hH hN
  let : Module F (∀ i : Fin N, LocalSpace D i) := Pi.module _ _ _
  have hk := exists_kernel_outside (G := ∀ i : Fin N, LocalSpace D i)
    (LinearMap.pi (nodeMap D)) (LinearMap.range mult) hdim
  obtain ⟨Q, hQ, hnot⟩ := hk
  exact ⟨Q, (mem_filteredMul_range_iff _ _ _ L D.nonzero hdeg hfit Q).not.mp hnot,
    fun i => localContact D Q i (congrFun hQ i)⟩
end
end Front6969_4
end
section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Front6969_4
noncomputable section
open Front6969 FrobeniusLocator MvPolynomial
open P2_4At6970 (Bank Puncture ContactInput)
open K1_11 (contactWeight contactDecoderImages decoder_contact_composition contactDecoderImages_vanish
  decoder_eval_degree eq_zero_of_many_contacts decoder_contact_multiplicity decoderImages
  sourceWeights mem_filtered correctOn nodes_injective indexedSupport indexedSupport_card
  scalarWeightY scalarWeightYS scalarWeightT scalarEliminant
  scalarEliminant_ne_zero polynomialView_source_coefficients clearedEval_weight_bound
  polynomialView scalarEliminant_annihilates)
open K1_11 (scalar_total_weight_le)
open P2_4At6970 (asContactData bank_cancel contact_order_one_mem)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted} {b : Bank} {H : ℕ}
    (D : ContactInput u P b H)
private theorem relation_on_support (hH : H ≤ 33755) (Q Q' : Polynomial K)
    (hQ : Q.natDegree ≤ 131071) (hQ' : Q'.natDegree ≤ 131071)
    (s t : K) (S : Finset (Fin P.N)) (hS : agreement ≤ S.card) (hc : correctOn u P Q Q' s t S) :
    aeval (decoderImages Q Q' s t) D.L = 0 := by
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 1
  · intro i hi
    have ho := contact_order_one_mem contactWeight (D.shifted i D.L) (D.order_one i)
    have hd := pow_dvd_eval₂Hom_of_mem_restrictWeightedOrder Polynomial.C ho
      (contactDecoderImages_vanish _ _ _ _ _ s t Q Q' (hc i hi).1 (hc i hi).2)
    change (Polynomial.X-Polynomial.C (P.nodes i))^1 ∣
      aeval (contactDecoderImages (P.nodes i) (u 0 (P.index i)) (u 1 (P.index i))
        (u 0 (P.index i)^p) (u 1 (P.index i)^p) s t Q Q') (D.shifted i D.L) at hd
    rwa [ContactInput.shifted, decoder_contact_composition] at hd
  · have hdeg : D.L.weightedTotalDegree (sourceWeights 131071 0) ≤ 131071+H :=
      le_of_eq (D.degrees 0)
    have hd := decoder_eval_degree 131071 (131071+H) D.L hdeg Q Q' hQ hQ' s t
    change 179730 ≤ S.card at hS
    omega
theorem exists_two_decoder_source (h : ℕ) (hmin : originalFloor b ≤ h) (hmax : h ≤ heightCap)
    (hH : H + deleted.card = h) :
    ∃ G : Source K b, ¬ D.L ∣ G.val ∧
      ∀ (Q Q' : Polynomial K), Q.natDegree ≤ 131071 → Q'.natDegree ≤ 131071 →
        ∀ (s t : K) (S : Finset (Fin P.N)), agreement ≤ S.card → correctOn u P Q Q' s t S →
          aeval (decoderImages Q Q' s t) G.val = 0 := by
  obtain ⟨G, hnot, hnode⟩ := exists_quotient_source (asContactData D) h deleted.card hmin hmax hH P.size D.degrees
  refine ⟨G, hnot, ?_⟩
  intro Q Q' hQ hQ' s t S hS hc
  have hmax' : h ≤ 33755 := hmax
  have hrel := relation_on_support D (by omega) Q Q' hQ hQ' s t S hS hc
  apply eq_zero_of_many_contacts S P.nodes nodes_injective 4
  · intro i hi
    obtain ⟨R, hR⟩ := hnode i
    exact decoder_contact_multiplicity 4 _ _ _ _ _ s t Q Q' G.val D.L R.val
      (hc i hi).1 (hc i hi).2 hrel hR
  · have hd := decoder_eval_degree 131071 weightedCutoff G.val
      ((mem_filtered _ _ _).mp G.property 0) Q Q' hQ hQ' s t
    change _ ≤ 718919 at hd
    change 179730 ≤ S.card at hS
    omega
def SupportAt {u : Words} {deleted : Finset I} {Γ : Finset K} (F : Marks u deleted Γ) : Prop :=
  ∀ γ (hγ : γ ∈ Γ), agreement ≤ (F.mark γ hγ).support.card
def selectMarks {u : Words} {T : TwoActive u} {R : Relation T} (D : Reduction u T R)
    {Γ : Finset K} (hΓ : BadFamily u Γ) (hn : ∀ γ ∈ Γ, Normal u γ) :
    { F : Marks u (fixedNodes R) Γ // SupportAt F } := by
  let M := fun γ hγ => Classical.choice (Front6969.bad_mark u Γ hΓ γ hγ)
  refine ⟨{
    mark := M
    survives := fun γ hγ i hi hid => D.deleted_error γ (hn γ hγ) (M γ hγ) i hid
      ((M γ hγ).hits i hi)
  }, fun γ hγ => (M γ hγ).agreement⟩
theorem exists_annihilator {u : Words} {deleted : Finset I} {P : Puncture deleted}
    {b : Bank} {H : ℕ} (C : ContactInput u P b H) (h : ℕ)
    (hmin : originalFloor b ≤ h) (hmax : h ≤ heightCap) (hH : H + deleted.card = h)
    {Γ : Finset K} (F : Marks u deleted Γ) (hF : SupportAt F) : Nonempty (Annihilator F b) := by
  obtain ⟨G, hG, hgAnn⟩ := exists_two_decoder_source C h hmin hmax hH
  let Q := scalarEliminant 5 G.val C.numerator C.denominator
  have hne : Q ≠ 0 := scalarEliminant_ne_zero weightedCutoff 131071 5 b.s b.t
    G.val C.L G.property hG C.numerator C.denominator C.denominator_ne C.linear C.primitive
  obtain ⟨hY, hS, hT⟩ := polynomialView_source_coefficients weightedCutoff 131071 5 b.s b.t G.val G.property
  have hy : Q.weightedTotalDegree scalarWeightY ≤ 5 := by
    simpa [Q, scalarEliminant] using
      clearedEval_weight_bound scalarWeightY 5 5 1 1 0 (polynomialView G.val)
        C.numerator C.denominator (by simpa using hY) C.numerator_Y C.denominator_Y (by omega)
  have hs : Q.weightedTotalDegree scalarWeightYS ≤ b.a := by
    simpa [Q, scalarEliminant, Bank.a] using
      clearedEval_weight_bound scalarWeightYS 5 b.s 0 b.dS b.dS (polynomialView G.val)
        C.numerator C.denominator (by simpa using hS) C.numerator_S C.denominator_S (by omega)
  have ht : Q.weightedTotalDegree scalarWeightT ≤ b.b := by
    simpa [Q, scalarEliminant, Bank.b] using
      clearedEval_weight_bound scalarWeightT 5 b.t 1 b.dT (b.dT-1) (polynomialView G.val)
        C.numerator C.denominator (by simpa using hT) C.numerator_T C.denominator_T (bank_cancel b).ge
  refine ⟨⟨Q, hne, hy, hs, ht, scalar_total_weight_le Q b.a b.b hs ht, ?_⟩⟩
  intro γ hγ
  let M := F.mark γ hγ
  let S := indexedSupport P M.support
  have hS : agreement ≤ S.card := by
    rw [indexedSupport_card P M.support (F.survives γ hγ)]
    exact hF γ hγ
  have hd := mark_degree M
  have hd' : (M.decoder.map twist).natDegree ≤ 131071 :=
    Polynomial.natDegree_map_le.trans hd
  have hcorrect := correctOn_mark P M
  have hmax' : h ≤ 33755 := hmax
  have hrel := relation_on_support C (by omega) _ _ hd hd' γ (γ ^ p) S hS hcorrect
  exact scalarEliminant_annihilates weightedCutoff 131071 5 b.s b.t G.val C.L G.property
    C.numerator C.denominator C.linear _ _ γ (γ^p) hrel
    (hgAnn _ _ hd hd' γ (γ^p) S hS hcorrect)
end
end Front6969_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Front6969_4
noncomputable section
open Front6969 MvPolynomial
open P2_4At6970 (Bank Puncture nodeCut)
open scoped BigOperators
open K1_11 (indexedSupport mem_indexedSupport indexedSupport_card)
open K1_11 (ncard_inter_filter surface_count_with_terminal)
variable {u : Words} {deleted : Finset I} {P : Puncture deleted}
  {Γ Λ : Finset K} {F : Marks u deleted Γ} {b : Bank}
private theorem chart_agreements (chart : TaylorChart u P F b Λ) (hF : SupportAt F) (γ : K) (hγ : γ ∈ Λ) :
    179730 ≤ {i | MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0}.ncard := by
  let M := F.mark γ (chart.subset hγ)
  have hsub : (indexedSupport P M.support : Set (Fin P.N)) ⊆
      {i | MvPolynomial.eval (chart.point γ) (nodeCut u P chart.numerator chart.denominator i) = 0} := by
    intro i hi
    exact (chart_cut_iff chart γ hγ i).mpr (M.hits _ ((mem_indexedSupport P M.support i).mp hi))
  have h := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, indexedSupport_card P M.support (F.survives γ (chart.subset hγ))] at h
  exact (hF γ (chart.subset hγ)).trans h
theorem chart_count {u : Words} {deleted : Finset I} {P : Puncture deleted}
    {Γ Λ : Finset K} {F : Marks u deleted Γ} {b : Bank}
    (chart : TaylorChart u P F b Λ) (hF : SupportAt F) : (Λ.card : ℚ) ≤ chartFee b := by
  classical
  let S := Λ.image chart.point
  let R : ℚ := chartRate b
  have hRbig : (262144 : ℚ) ≤ R := bank_rate_ge b
  have hone : (1 : ℚ) ≤ 262144 := by
    exact_mod_cast (show (1 : ℕ) ≤ 262144 by decide)
  have hR : 1 ≤ R := hone.trans hRbig
  have hN : P.N ≤ 262144 := by have := P.size; omega
  have hinj : Set.InjOn chart.point (Λ : Set K) := by
    intro γ hγ δ hδ he
    apply (algebraMap K Frac).injective
    exact (chart.slope γ hγ).symm.trans ((congrFun he 1).trans (chart.slope δ hδ))
  have hcard : S.card = Λ.card := Finset.card_image_of_injOn hinj
  let cuts := nodeCut u P chart.numerator chart.denominator
  have hratio (m : ℕ) (hm : m < 131072) :
      (((Fintype.card (Fin P.N) - m) * b.M : ℕ) : ℚ) ≤ R * ((179730 - m : ℕ) : ℚ) := by
    have hnat : (P.N - m) * 48659 ≤ 131073 * (179730 - m) := by omega
    have hrat : ((P.N - m : ℕ) : ℚ) * 48659 ≤ 131073 * ((179730 - m : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hh : ((P.N - m : ℕ) : ℚ) ≤ (131073/48659 : ℚ) * ((179730 - m : ℕ) : ℚ) := by
      linarith
    rw [Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (b.M : ℚ))).trans_eq (by dsimp [R, chartRate]; ring)
  rw [← hcard]
  refine surface_count_with_terminal chart.equation chart.denominator chart.equation_ne cuts
    (L := 131072) (A := 179730) (by decide) chart.equation_degree chart.cut_degree hR hratio S
    (fun x hx => ?_) (fun x hx => ?_) (fun J hJ => ?_)
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨chart.on_equation γ hγ, chart.regular γ hγ⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
    exact chart_agreements chart hF γ hγ
  · let W := Λ.filter fun γ => chart.point γ ∈ zeroLocus Frac J
    have hW : W ⊆ Λ := Finset.filter_subset _ _
    have hWimage : W.image chart.point = S.filter (· ∈ zeroLocus Frac J) := by
      ext x
      simp only [W, S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨γ, ⟨hγ, hJγ⟩, rfl⟩
        exact ⟨⟨γ, hγ, rfl⟩, hJγ⟩
      · rintro ⟨⟨γ, hγ, rfl⟩, hJγ⟩
        exact ⟨γ, ⟨hγ, hJγ⟩, rfl⟩
    have hbound := chart_persistent chart J W hW (fun γ hγ => (Finset.mem_filter.mp hγ).2) hJ
    rw [ncard_inter_filter, ← hWimage, Finset.card_image_of_injOn (hinj.mono hW)]
    exact (by exact_mod_cast hbound.trans hN : (W.card : ℚ) ≤ 262144).trans hRbig
end
end Front6969_4
end
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Front6969_4
open Front6969
open P2_4At6970 (Bank)
def c1 : Prop :=
  ∀ u, FrontRemainder u → ∀ (T : TwoActive u) (R : Relation T),
    Nonempty (IndependentLift R)
def c2 : Prop :=
  ∀ (u : Words) (T : TwoActive u) (R : Relation T) (D : Reduction u T R),
    T.height ≤ heightCap → ∀ (A : IndependentLift R),
      Nonempty (ReducedPair D A)
private theorem card_from_cover (b : Bank) (Γ exceptional : Finset K)
    (charts : Fin 5 → Finset K) (hfee : exceptional.card ≤ b.zeroFee)
    (hcover : ∀ γ ∈ Γ, γ ∈ exceptional ∨ ∃ j, γ ∈ charts j)
    (hcharts : ∀ j, ((charts j).card : ℚ) ≤ chartFee b) :
    Γ.card ≤ tariff := by
  classical
  have hsub : Γ ⊆ exceptional ∪ Finset.univ.biUnion charts := by
    intro γ hγ
    exact Finset.mem_union.mpr ((hcover γ hγ).imp id (fun ⟨j, hj⟩ =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩))
  have hcount := (Finset.card_le_card hsub).trans
    (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hbound : (Γ.card : ℚ) ≤ b.zeroFee + 5 * chartFee b := by
    calc
      (Γ.card : ℚ) ≤ (exceptional.card : ℚ) + ∑ j : Fin 5, ((charts j).card : ℚ) := by
        exact_mod_cast hcount
      _ ≤ (b.zeroFee : ℚ) + ∑ _j : Fin 5, chartFee b := by
        exact add_le_add (by exact_mod_cast hfee) (Finset.sum_le_sum fun j _ => hcharts j)
      _ = _ := by simp
  have hcap := hbound.trans (bank_fee b)
  exact_mod_cast hcap
theorem of_children (h1 : c1) (h2 : c2) : Front6969.c4 := by
  intro u hu T R D _ hr Γ hΓ hn
  classical
  have hmax := relation_height_le hu T
  obtain ⟨A⟩ := h1 u hu T R
  obtain ⟨B⟩ := h2 u T R D hmax A
  let P := K1_11.nativePuncture (fixedNodes R)
  let F := selectMarks D hΓ hn
  obtain ⟨b, hfloor, ⟨C⟩⟩ := contact_input B hr hmax P
  obtain ⟨Q⟩ := exists_annihilator C T.height hfloor hmax D.height_eq F.val F.property
  obtain ⟨exceptional, charts, hfee, hcover, hcharts⟩ := chart_cover P Q
  refine card_from_cover b Γ exceptional charts hfee hcover fun j => ?_
  rcases hcharts j with he | chart
  · simp only [he, Finset.card_empty, Nat.cast_zero]
    unfold chartFee
    positivity
  · exact chart_count (Classical.choice chart) F.property
end Front6969_4
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
namespace Front6969_4_1
noncomputable section
open Polynomial Matrix FrobeniusLocator ProximityPrize.Benchmark Front6969
open K1_11_1 (Seeds PlaneField planeSlice planeStack graph rank_graph mulVec_map)
open K1_11_1 (syndrome_degree graph_slice_map graph_stack_map certificate_kernel)
private theorem first_slice_nullity (u : Words) (T : TwoActive u) :
    GenericLayer.genericNullity
      (Strata.parameterRelation p node (u 0) (u 1) k T.height) = 1 :=
  Strata.generic_relation_line_of_level p node (u 0) (u 1)
    k T.a T.b T.c T.top T.degreeSum T.ab (T.active.trans_lt T.inactive)
    ((show 1 ≤ t by decide).trans_lt T.inactive) T.level
theorem plane_first_slice_nullity (u : Words) (T : TwoActive u)
    (hh : T.height ≤ heightCap) :
    Module.finrank (PlaneField K) (LinearMap.ker
      ((planeSlice p node (u 0) (u 1) k T.height).map
        (algebraMap (Seeds K) (PlaneField K))).mulVecLin) = 1 := by
  let A := planeSlice p node (u 0) (u 1) k T.height
  have hdeg (j : Fin (k - T.height)) (b : Fin 2 × Fin (T.height + 1)) :
      (A j b).degreeOf 0 ≤ if b.1 = 0 then 1 else 0 :=
    syndrome_degree p node (u 0) (u 1) b.1 0 _
  have hsize : T.height + 1 < p :=
    (Nat.add_le_add_right hh 1).trans_lt (by decide)
  have he := rank_graph p (by decide) hsize A hdeg
  change (A.map (algebraMap (Seeds K) (PlaneField K))).rank =
    ((planeSlice p node (u 0) (u 1) k T.height).map _).rank at he
  rw [graph_slice_map] at he
  have hn := GenericLayer.rank_add_nullity
    (Strata.parameterRelation p node (u 0) (u 1) k T.height)
  rw [first_slice_nullity u T] at hn
  apply GenericRank.nullity_one_of_rank
  change (A.map (algebraMap (Seeds K) (PlaneField K))).rank + 1 = _
  rw [he]
  exact hn
theorem plane_stack_degree (u : Words) (b : Fin 2 × Fin L) (j : Fin (t + 1))
    (i : Fin 2) :
    (planeStack p node (u 0) (u 1) L t b j).degreeOf i ≤
      if b.1 = i then 1 else 0 :=
  syndrome_degree p node (u 0) (u 1) b.1 i _
theorem plane_stack_rank (u : Words) :
    ((planeStack p node (u 0) (u 1) L t).map
      (algebraMap (Seeds K) (PlaneField K))).rank = stackRank u := by
  let A := planeStack p node (u 0) (u 1) L t
  have hdeg (j : Fin (t + 1)) (b : Fin 2 × Fin L) :
      (A.transpose j b).degreeOf 0 ≤ if b.1 = 0 then 1 else 0 :=
    plane_stack_degree u b j 0
  have he := rank_graph p (by decide) (by decide) A.transpose hdeg
  rw [Matrix.transpose_map, Matrix.transpose_map, Matrix.rank_transpose, Matrix.rank_transpose] at he
  change ((planeStack p node (u 0) (u 1) L t).map _).rank =
    ((planeStack p node (u 0) (u 1) L t).map _).rank at he
  rw [graph_stack_map] at he
  exact he
theorem graph_content (u : Words) (T : TwoActive u) (R : Relation T)
    (Q : Fin 2 × Fin (T.height + 1) → Seeds K)
    (hQ : (planeSlice p node (u 0) (u 1) k T.height).mulVec Q = 0)
    (hgraph : (fun j => graph p (Q j)) ≠ 0) :
    ∃ c : (Polynomial K), c ≠ 0 ∧ ∀ j, graph p (Q j) = c * R.coefficients j := by
  classical
  let f := algebraMap (Polynomial K) Frac
  let M := (Strata.parameterRelation p node (u 0) (u 1) k T.height).map f
  let E := fun j => f (R.coefficients j)
  let V := fun j => f (graph p (Q j))
  obtain ⟨a, ha⟩ := (PrimitiveVector.primitive_iff_bezout R.coefficients).mp R.primitive
  have hinj := IsFractionRing.injective (Polynomial K) Frac
  have hE : E ≠ 0 := by
    intro he
    have hzero (j : Fin 2 × Fin (T.height + 1)) : R.coefficients j = 0 :=
      hinj ((congrFun he j).trans (map_zero f).symm)
    simp only [hzero, mul_zero, Finset.sum_const_zero, zero_ne_one] at ha
  have hME : M.mulVec E = 0 :=
    certificate_kernel p node (u 0) (u 1) IRSProfile.domain.injective
      Native.native_domain_fixed k k T.height
      (by rw [IRSProfile.card_index]; decide) R
  have hMV : M.mulVec V = 0 := by
    change ((Strata.parameterRelation p node (u 0) (u 1) k T.height).map f).mulVec V = 0
    rw [← graph_slice_map]
    change ((planeSlice p node (u 0) (u 1) k T.height).map
      (f.comp (graph p).toRingHom)).mulVec
      (fun j => (f.comp (graph p).toRingHom) (Q j)) = 0
    rw [mulVec_map, hQ]
    funext j
    rw [Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨b, hb⟩ := GenericRank.kernel_line_of_finrank M
    (first_slice_nullity u T) E hE hME V hMV
  let c := ∑ j, a j * graph p (Q j)
  have hc : f c = b := by
    have hbe := congrArg f ha
    simp only [map_sum, map_mul, map_one] at hbe
    simp only [c, map_sum, map_mul]
    have he (j : Fin 2 × Fin (T.height + 1)) : f (graph p (Q j)) = b * f (R.coefficients j) :=
      congrFun hb j
    simp_rw [he, mul_left_comm (f (a _)) b, ← Finset.mul_sum, hbe, mul_one]
  have he (j : Fin 2 × Fin (T.height + 1)) : graph p (Q j) = c * R.coefficients j := by
    apply hinj
    rw [map_mul, hc]
    exact congrFun hb j
  refine ⟨c, ?_, he⟩
  intro hzero
  apply hgraph
  funext j
  rw [he, hzero, zero_mul, Pi.zero_apply]
end
end Front6969_4_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace Front6969_4_1
noncomputable section
open Polynomial Matrix FrobeniusLocator Front6969
open K1_11_1 (Seeds PlaneField planePair planeStack plane_generator shifts_annihilate
  blockDegree degreeOf_coordinate graph graph_ne_zero seedPositions intoFive intoFive_omitted
  intoFive_height intoFive_seed_degree intoFive_primitive graph_intoFive)
private theorem graph_pair {F : Type} [Field F] {h : ℕ} (q : ℕ)
    (Q : Fin 2 × Fin (h + 1) → Seeds F) (a : Fin 2 × Fin (h + 1) → (Polynomial F))
    (c : (Polynomial F)) (hQ : ∀ j, graph q (Q j) = c * a j) (b : Fin 2) :
    (planePair Q b).map (graph q).toRingHom =
      Polynomial.C c * Principal.assemble (fun j => a (b, j)) := by
  rw [planePair, Principal.map_assemble]
  change Principal.assemble (fun j => graph q (Q (b, j))) = _
  simp only [hQ, Principal.assemble, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.C_mul_monomial]
theorem proof : Front6969_4.c1 := by
  intro u front T R
  classical
  let h := T.height
  let s := L - h
  have hbal : L + h + nullity u = t + 1 := relation_height_balance T
  have hhi : h ≤ heightCap := relation_height_le front T
  have hL : h < L := hhi.trans_lt (by decide)
  have hsum : h + s = L := by omega
  have hs : 0 < s := by omega
  have hsL : s ≤ L := Nat.sub_le _ _
  have hSlice := plane_first_slice_nullity u T hhi
  obtain ⟨Q, hQne, hQ, hPrim⟩ := plane_generator _ (by rw [hSlice]; decide)
  let M := planeStack p node (u 0) (u 1) L t
  let W := K1_6.shifts (planePair Q) L s
  have hRank : (M.map (algebraMap (Seeds K) (PlaneField K))).rank + s = 2 * L := by
    rw [plane_stack_rank u, actual_stackRank u]
    omega
  have hker : W.transpose * M = 0 :=
    shifts_annihilate p node (u 0) (u 1) h L s t hsum Q hQ
  obtain ⟨hMP, hattain⟩ := K1_11_1_1.proof K h L s Q hsum hs hQne hPrim
  have hprod (b i : Fin 2) : s * blockDegree Q b i ≤ if b = i then h else L := by
    by_cases hd : blockDegree Q b i = 0
    · simp only [hd, Nat.mul_zero, Nat.zero_le]
    obtain ⟨rows, hdet⟩ := hattain b i (Nat.pos_of_ne_zero hd)
    have hb := K1_11_1_2.proof K L (t + 1) s M W hs hsL hRank hker
      (plane_stack_degree u) hMP b i rows
    rw [hdet] at hb
    simpa only [show L - s = h by omega] using hb
  have hgraph : (fun j => graph p (Q j)) ≠ 0 := by
    intro hz
    apply hQne
    funext j
    change Q j = 0
    by_contra hne
    obtain ⟨b, i⟩ := j
    have hbound : s * blockDegree Q b 0 ≤ L := by
      apply (hprod b 0).trans
      split_ifs
      · exact hL.le
      · exact le_rfl
    have hone : 1 ≤ s := hs
    have hdeg : (Q (b, i)).degreeOf 0 ≤ L :=
      (degreeOf_coordinate Q b 0 i).trans
        ((by simpa only [one_mul] using Nat.mul_le_mul_right (blockDegree Q b 0) hone :
          blockDegree Q b 0 ≤ s * blockDegree Q b 0).trans hbound)
    exact graph_ne_zero p (by decide) _ hne (hdeg.trans_lt (by decide)) (congrFun hz (b, i))
  obtain ⟨c, hc, hgraphQ⟩ := graph_content u T R Q hQ hgraph
  have hdegree (b i : Fin 2) :
      s * (intoFive (planePair Q b)).degreeOf (seedPositions i) ≤
        if b = i then h else L :=
    (Nat.mul_le_mul_left s (intoFive_seed_degree Q b i)).trans (hprod b i)
  refine ⟨{
    U := intoFive (planePair Q 0)
    V := intoFive (planePair Q 1)
    U_omits := ⟨intoFive_omitted Q 0 1 (Or.inl rfl), intoFive_omitted Q 0 2 (Or.inr rfl)⟩
    V_omits := ⟨intoFive_omitted Q 1 1 (Or.inl rfl), intoFive_omitted Q 1 2 (Or.inr rfl)⟩
    heights := ⟨intoFive_height Q 0, intoFive_height Q 1⟩
    bounds := ?_
    primitive := intoFive_primitive Q hPrim
    content := c
    content_ne := hc
    graphU := (graph_intoFive p (planePair Q 0)).trans (graph_pair p Q R.coefficients c hgraphQ 0)
    graphV := (graph_intoFive p (planePair Q 1)).trans (graph_pair p Q R.coefficients c hgraphQ 1)
  }⟩
  have hseedS : seedPositions 0 = 3 := rfl
  have hseedT : seedPositions 1 = 4 := rfl
  exact ⟨by simpa only [hseedS, ite_true] using hdegree 0 0,
    by simpa only [hseedT, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)] using hdegree 0 1,
    by simpa only [hseedS, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using hdegree 1 0,
    by simpa only [hseedT, ite_true] using hdegree 1 1⟩
end
end Front6969_4_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
namespace Front6969_4_2
noncomputable section
open Front6969 MvPolynomial
open FrobeniusLocator (locator locator_monic)
open K1_11_2 (graph OmitsMessages)
open K1_11_2_1 (graph_natDegree)
open K1_11_2_1 (divide_plane planeLocator degreeOf_le_of_dvd omits_of_dvd native_p_pos seedRelPrime parameter_only)
open Front6969_4 (degree_lt_of_product)
private theorem seed_degree_lt {h d : ℕ} (hmax : h ≤ heightCap)
    (hd : (L - h) * d ≤ L) : d < p := by
  have hh : h ≤ 33755 := hmax
  have hd' : d < 4 := degree_lt_of_product _ _ 4 _ hd (by
    change 48658 < (48658 - h) * 4
    omega)
  exact hd'.trans_le (by change 4 ≤ 2130706433; decide)
private theorem reduced_relPrime {u : Words} {T : TwoActive u} {R : Relation T}
    (D : Reduction u T R) (A : Front6969_4.IndependentLift R)
    {U V : MvPolynomial (Fin 5) K} (hU : U ≠ 0) (hUo : OmitsMessages U)
    (hS : U.degreeOf 3 < p) (hAdU : U ∣ A.U) (hAdV : V ∣ A.V)
    (hgU : graph p U = Polynomial.C A.content * D.U)
    (hgV : graph p V = Polynomial.C A.content * D.V) :
    IsRelPrime U V := by
  intro d hdU hdV
  let f := (Polynomial.mapRingHom K1_8.seedInclusion).comp (graph (F := K) p).toRingHom
  have hfdU : f d ∣ extendSeed (Polynomial.C A.content * D.U) := by
    rw [← hgU]
    exact _root_.map_dvd f hdU
  have hfdV : f d ∣ extendSeed (Polynomial.C A.content * D.V) := by
    rw [← hgV]
    exact _root_.map_dvd f hdV
  have hu := seedRelPrime D.coprime A.content_ne hfdU hfdV
  have hx := Polynomial.natDegree_eq_zero_of_isUnit hu
  change ((graph p d).map K1_8.seedInclusion).natDegree = 0 at hx
  have hdo := omits_of_dvd hU hUo hdU
  rw [Polynomial.natDegree_map_eq_of_injective K1_8.seedInclusion_injective,
    graph_natDegree p native_p_pos d hdo
      ((degreeOf_le_of_dvd hU hdU 3).trans_lt hS)] at hx
  obtain ⟨q, rfl⟩ := parameter_only hdo hx
  exact (A.primitive q (hdU.trans hAdU) (hdV.trans hAdV)).map
    (rename (![3, 4] : Fin 2 → Fin 5))
theorem proof : Front6969_4.c2 := by
  intro u T R D hmax A
  have hhcap : T.height ≤ 33755 := hmax
  have hh : T.height ≤ L := hhcap.trans (by decide : 33755 ≤ 48658)
  have hASU := seed_degree_lt hmax (A.bounds.1.trans hh)
  have hASV := seed_degree_lt hmax A.bounds.2.2.1
  obtain ⟨U, hfU, hU, hgU⟩ := divide_plane (fixedNodes R) A.U D.U A.content D.U_ne
    A.content_ne A.U_omits hASU (A.graphU.trans (by simp only [D.U_factor, P0.liftX, K1.liftX]))
  obtain ⟨V, hfV, hV, hgV⟩ := divide_plane (fixedNodes R) A.V D.V A.content D.V_ne
    A.content_ne A.V_omits hASV (A.graphV.trans (by simp only [D.V_factor, P0.liftX, K1.liftX]))
  have hAdU : U ∣ A.U := hfU.symm ▸ dvd_mul_left U (planeLocator (fixedNodes R))
  have hAdV : V ∣ A.V := hfV.symm ▸ dvd_mul_left V (planeLocator (fixedNodes R))
  have hl : planeLocator (fixedNodes R) ≠ 0 := by
    simpa only [planeLocator, EmbeddingLike.map_ne_zero_iff] using
      ((locator_monic node (fixedNodes R)).map
        (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K)).ne_zero
  have hAu : A.U ≠ 0 := hfU.symm ▸ mul_ne_zero hl hU
  have hAv : A.V ≠ 0 := hfV.symm ▸ mul_ne_zero hl hV
  have hUo := omits_of_dvd hAu A.U_omits hAdU
  have hVo := omits_of_dvd hAv A.V_omits hAdV
  have hUS := (degreeOf_le_of_dvd hAu hAdU 3).trans_lt hASU
  have hVS := (degreeOf_le_of_dvd hAv hAdV 3).trans_lt hASV
  refine ⟨⟨U, V, hUo, hVo, hU, hV, hAdU, hAdV,
    reduced_relPrime D A hU hUo hUS hAdU hAdV hgU hgV, ?_, hgU, hgV⟩⟩
  rw [← graph_natDegree p native_p_pos U hUo hUS,
    ← graph_natDegree p native_p_pos V hVo hVS, hgU, hgV,
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr A.content_ne) D.U_ne,
    Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr A.content_ne) D.V_ne,
    Polynomial.natDegree_C, zero_add, zero_add, D.max_degree]
end
end Front6969_4_2
end

end Merged_Front6969Rank4
end Z6969Source2223

end ZMerged_Z6969Pack0795

end Merged_Z6969Pack0795

-- merge9 module CP_FrontJoinArithmetic
section Merged_CP_FrontJoinArithmetic

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Checkpoint.FrontJoinArithmetic

open K1_11 (V J)
open P0_7 (count grade V_affine rational_fee)

abbrev agreement : ℕ := 179720
abbrev link : ℕ := agreement - 131072
abbrev errors : ℕ := 262144 - agreement
abbrev heightCap : ℕ := errors + 1 - link - 2
abbrev rankFee : ℕ := link + 2130706433 * heightCap
abbrev anchorFee : ℕ := 2130706433 * heightCap + 2 * heightCap + 262146
abbrev markCap : ℕ := 274779277239088019
abbrev scalarCap : ℕ := 274923206459015513
abbrev cut : ℕ := 4 * agreement - 1
abbrev w : ℕ := 131071

structure Rectangle where
  s : ℕ
  t : ℕ
  ds : ℕ
  dt : ℕ

/-- The two rank-three and ten rank-four rectangles of the promoted front. -/
def rectangle : Fin 12 → Rectangle := ![
  ⟨19,18,1,1⟩, ⟨18,19,1,1⟩,
  ⟨16,11,1,2⟩, ⟨8,7,1,3⟩, ⟨11,16,2,1⟩, ⟨11,10,2,2⟩,
  ⟨10,11,2,2⟩, ⟨8,6,2,3⟩, ⟨7,8,3,1⟩, ⟨6,8,3,2⟩,
  ⟨6,8,3,3⟩, ⟨8,6,3,3⟩]

def Rectangle.floor (b : Rectangle) : ℕ := if max b.ds b.dt ≤ 2 then 24324 else 32432
def Rectangle.jet (b : Rectangle) : ℕ := J 4 b.s b.t - J 3 (b.s - b.ds) (b.t - b.dt)
def Rectangle.degree (b : Rectangle) : ℕ := b.s + 5*b.ds + b.t + 5*(b.dt-1)
def Rectangle.cutDegree (b : Rectangle) : ℕ := (2*w-1)*(b.degree-1)+1
def Rectangle.zeroFee (b : Rectangle) : ℕ := b.s + 5*b.ds + 2130706433*(b.t+5*(b.dt-1))

private def Corner (i : Fin 12) : Prop :=
  let b := rectangle i
  let c := count 5 b.s b.t
  let c' := count 4 (b.s-b.ds) (b.t-b.dt)
  let g := grade 5 b.s b.t
  let g' := grade 4 (b.s-b.ds) (b.t-b.dt)
  (i.val < 2 ∨ c' ≤ b.jet) ∧
  262144*b.jet + (cut+1-w-b.floor)*c' + w*g < (cut+1)*c + w*g'

private instance (i : Fin 12) : Decidable (Corner i) := by
  unfold Corner
  infer_instance

private theorem corners : ∀ i, Corner i := by decide +kernel

private def cornerMargin (i : Fin 12) : ℕ :=
  let b := rectangle i
  V cut w 5 b.s b.t - V (cut-w-b.floor) w 4 (b.s-b.ds) (b.t-b.dt) - 262144*b.jet

theorem corner_margins :
    (List.ofFn cornerMargin) =
      [63020,63020,593215,284450,593215,88150,88150,97570,284450,97570,685865,685865] := by
  decide +kernel

/-- Strict dimension surplus for every promoted rectangle at the 69.71 agreement. -/
theorem quotient_surplus (i : Fin 12) (h H e n : ℕ)
    (lower : (rectangle i).floor ≤ h) (upper : h ≤ heightCap)
    (split : H+e=h) (sites : n+e=262144) (rankThree : i.val < 2 → e=0) :
    n*(rectangle i).jet + V (cut-w-H) w 4 ((rectangle i).s-(rectangle i).ds)
        ((rectangle i).t-(rectangle i).dt) <
      V cut w 5 (rectangle i).s (rectangle i).t := by
  let b := rectangle i
  let c := count 5 b.s b.t
  let c' := count 4 (b.s-b.ds) (b.t-b.dt)
  let g := grade 5 b.s b.t
  let g' := grade 4 (b.s-b.ds) (b.t-b.dt)
  obtain ⟨cover, margin⟩ := corners i
  change i.val < 2 ∨ c' ≤ b.jet at cover
  change 262144*b.jet + (cut+1-w-b.floor)*c' + w*g < (cut+1)*c + w*g' at margin
  change b.floor ≤ h at lower
  have off : cut-w-H+1 ≤ cut+1-w-b.floor+e := by
    dsimp only [cut,w,agreement,heightCap,errors,link] at *
    omega
  have erased : e*c' ≤ e*b.jet := by
    rcases cover with three | four
    · simp [rankThree three]
    · exact Nat.mul_le_mul_left _ four
  have lhs : (cut-w-H+1)*c' ≤ (cut+1-w-b.floor)*c' + e*c' := by
    calc
      _ ≤ (cut+1-w-b.floor+e)*c' := Nat.mul_le_mul_right _ off
      _ = _ := Nat.add_mul ..
  have jet_sum : n*b.jet+e*b.jet=262144*b.jet := by rw [← Nat.add_mul,sites]
  have source := V_affine cut w 5 b.s b.t (by decide)
  have mult := V_affine (cut-w-H) w 4 (b.s-b.ds) (b.t-b.dt)
    (by dsimp only [cut,w,agreement,heightCap,errors,link] at *; omega)
  change _+w*g = _*c at source
  change _+w*g' = _*c' at mult
  change n*b.jet + V (cut-w-H) w 4 (b.s-b.ds) (b.t-b.dt) < V cut w 5 b.s b.t
  omega

abbrev Rectangle.rankThree (i : Fin 2) : Rectangle :=
  rectangle ⟨i.val, i.isLt.trans (by decide)⟩

/-- The rank-three bank works after deletion, with its floor on the reduced height. -/
theorem rank_three_surplus (i : Fin 2) (n h : ℕ) (hn : n ≤ 262144)
    (lower : 24324 ≤ h) (upper : h ≤ heightCap) :
    n*(Rectangle.rankThree i).jet +
        V (cut-w-h) w 4 ((Rectangle.rankThree i).s-1) ((Rectangle.rankThree i).t-1) <
      V cut w 5 (Rectangle.rankThree i).s (Rectangle.rankThree i).t := by
  let j : Fin 12 := ⟨i.val, i.isLt.trans (by decide)⟩
  have floor : (rectangle j).floor = 24324 := by fin_cases i <;> decide +kernel
  have ds : (rectangle j).ds = 1 := by fin_cases i <;> decide +kernel
  have dt : (rectangle j).dt = 1 := by fin_cases i <;> decide +kernel
  have bound := quotient_surplus j h h 0 262144 (floor.symm ▸ lower) upper
    (Nat.add_zero h) (Nat.add_zero 262144) (fun _ => rfl)
  rw [ds, dt] at bound
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _).trans_lt bound

private theorem rankFourPrices (i : Fin 12) (hi : 2 ≤ i.val) :
    (rectangle i).zeroFee * (link+1)^2 + 5*(rectangle i).degree*(131073*(rectangle i).cutDegree)^2
      ≤ 140459318908132772 * (link+1)^2 := by
  fin_cases i <;> first | contradiction | decide +kernel

theorem rank_four_fee (i : Fin 12) (hi : 2 ≤ i.val) :
    ((rectangle i).zeroFee : ℚ) + 5*((rectangle i).degree *
      (((131073 : ℚ)/((link+1 : ℕ) : ℚ))*(rectangle i).cutDegree)^2) ≤ 140459318908132772 := by
  exact rational_fee (rectangle i).degree (rectangle i).cutDegree (rectangle i).zeroFee
    140459318908132772 131073 (link+1) (by decide) (rankFourPrices i hi)

abbrev rankThreeCut : ℕ := (2*w-1)*(42-1)+1
abbrev rankThreePrice : ℕ := 176090382486115432

theorem rank_three_regular_fee :
    210 * (((131073 * rankThreeCut : ℕ) : ℚ) / (link+1))^2 ≤ rankThreePrice := by
  decide +kernel

theorem rank_three_fee (i : Fin 2) :
    rankThreePrice + (Rectangle.rankThree i).s + 5 + 2130706433 * (Rectangle.rankThree i).t
      ≤ 250000000000000000 := by
  fin_cases i <;> decide +kernel

theorem fees_fit :
    markCap + rankFee + anchorFee = scalarCap ∧
    250000000000000000 + rankFee ≤ scalarCap ∧
    57521652379574 + rankFee + anchorFee ≤ scalarCap := by decide +kernel

/-- The growth-certificate ceiling used by the moving-GCD branch. -/
theorem moving_ceiling (s H : ℕ) (hs : link-heightCap ≤ s)
    (hH : s*H ≤ link*(2130706433+1)) : H ≤ 6969313964 := by
  have hw := (Nat.mul_le_mul_right H hs).trans hH
  change 14873*H ≤ 103654606601232 at hw
  omega

#print axioms quotient_surplus
#print axioms rank_four_fee
#print axioms fees_fit
#print axioms moving_ceiling

end Checkpoint.FrontJoinArithmetic

end Merged_CP_FrontJoinArithmetic
