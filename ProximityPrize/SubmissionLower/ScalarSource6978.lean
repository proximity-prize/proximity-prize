import ProximityPrize.SubmissionLower.DdA3
import ProximityPrize.SubmissionLower.Z6969Pack0795

set_option Elab.async true
-- merged module: ScalarCore6978
section
set_option Elab.async true
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Core rank-witness & Hall-cut infrastructure for the locked 69.78 order-two scalar source
(`m = 66, B = 90, J = 28, C = 12`, taper `cut(q) = 28 - (q - 81)/2`). -/

namespace Koala6978.ScalarCore
open CJ1 (Block total total_eq_sum entryZ fastChoose right_witness)
open CJ0 (Jet blockRows blockCols blockMatrix ShapeOK mem_fullBox fullBox)
open Finset
open scoped BigOperators

def fullSource : CJ0.Source := ⟨66, 90, 28, 12, CJ0.fullBox 90 28 12⟩
def cut (q : ℕ) := 28 - (q - 81) / 2
def source : CJ0.Source := {fullSource with
  E := fullSource.E.filter fun j => j.b + j.c ≤ cut j.q}

theorem rank_le_full (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 28)).rank ≤
      (blockMatrix fullSource q ((u : ℤ) - 28)).rank := by
  let incl (x : ↥(blockCols source q ((u : ℤ) - 28))) :
      ↥(blockCols fullSource q ((u : ℤ) - 28)) :=
    ⟨x.val, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).1, (Finset.mem_filter.mp x.property).2⟩⟩
  have he : blockMatrix source q ((u : ℤ) - 28) =
      (blockMatrix fullSource q ((u : ℤ) - 28)).submatrix id incl := rfl
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 94
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 28)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (29 - (u + b)) / 2
def colHiFull (q b : ℕ) := min 13 (min (q - b + 1) ((28 - b) / 2 + 1))
def colLenFull (q u b : ℕ) := colHiFull q b - colLo u b
def colHiCut (q b : ℕ) := min (cut q + 1 - b) (min 13 (min (q - b + 1) ((28 - b) / 2 + 1)))
def colLenCut (q u b : ℕ) := colHiCut q b - colLo u b

abbrev Row (q u : ℕ) := (h : Fin (q + 1)) × Fin (rowLen q u h)
abbrev ColFull (q u : ℕ) := (b : Fin (min q 28 + 1)) × Fin (colLenFull q u b)
abbrev ColCut (q u : ℕ) := (b : Fin (min q 28 + 1)) × Fin (colLenCut q u b)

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
def colsFull (q u : ℕ) := total (colLenFull q u) (min q 28 + 1)
def colsCut (q u : ℕ) := total (colLenCut q u) (min q 28 + 1)
def nominalCut (q u : ℕ) := min (rows q u) (colsCut q u)

def outer (onRows : Bool) (q : ℕ) := if onRows then q + 1 else min q 28 + 1
def fiber (onRows : Bool) (q u : ℕ) := if onRows then rowLen q u else colLenFull q u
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
    (hr : (⟨c, d, h⟩ : Jet) ∈ blockRows 66 q ((u : ℤ) - 28)) :
    h < q + 1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q - (h + d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega

private theorem col_bounds_full (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols fullSource q ((u : ℤ) - 28)) :
    b < min q 28 + 1 ∧ colLo u b ≤ c ∧ c < colHiFull q b ∧ q - (b + c) = a := by
  change (⟨c, b, a⟩ : Jet) ∈ (CJ0.fullBox 90 28 12).filter _ at hs
  rw [Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hs
  unfold colLo colHiFull
  omega

private theorem col_bounds_cut (q u c b a : ℕ)
    (hs : (⟨c, b, a⟩ : Jet) ∈ blockCols source q ((u : ℤ) - 28)) :
    b < min q 28 + 1 ∧ colLo u b ≤ c ∧ c < colHiCut q b ∧ q - (b + c) = a := by
  obtain ⟨hE, hq, hpos⟩ := Finset.mem_filter.mp hs
  obtain ⟨hbase, hcut⟩ := Finset.mem_filter.mp hE
  change (⟨c, b, a⟩ : Jet) ∈ CJ0.fullBox 90 28 12 at hbase
  rw [CJ0.mem_fullBox (by decide) (by decide)] at hbase
  rw [hq] at hcut
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at *
  unfold colLo colHiCut
  omega

private def rowIndex (q u : ℕ) :
    ↥(blockRows 66 q ((u : ℤ) - 28)) → Row q u
  | ⟨⟨c, d, h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h, H.1⟩, ⟨d - rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexFull (q u : ℕ) :
    ↥(blockCols fullSource q ((u : ℤ) - 28)) → ColFull q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_full q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiFull q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private def colIndexCut (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ) - 28)) → ColCut q u
  | ⟨⟨c, b, a⟩, hs⟩ =>
    let H := col_bounds_cut q u c b a hs
    ⟨⟨b, H.1⟩, ⟨c - colLo u b, by
      change c - colLo u b < colHiCut q b - colLo u b
      obtain ⟨_, hlo, hhi, _⟩ := H
      omega⟩⟩

private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 66 q ((u : ℤ) - 28))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c, d, h⟩, hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q - (h + (rowLo q u h + (d - rowLo q u h))), rowLo q u h + (d - rowLo q u h), h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]

private theorem colJet_index_full (q u : ℕ) (s : ↥(blockCols fullSource q ((u : ℤ) - 28))) :
    colJetFull q u (colIndexFull q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_full q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

private theorem colJet_index_cut (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ) - 28))) :
    colJetCut q u (colIndexCut q u s) = s.val := by
  rcases s with ⟨⟨c, b, a⟩, hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds_cut q u c b a hs
  change (⟨colLo u b + (c - colLo u b), b, q - (b + (colLo u b + (c - colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]

theorem block_rank_le_full (q u : ℕ) :
    (blockMatrix fullSource q ((u : ℤ) - 28)).rank ≤ (packetFull q u).rank := by
  have he : blockMatrix fullSource q ((u : ℤ) - 28) =
      (packetFull q u).submatrix (rowIndex q u) (colIndexFull q u) := by
    ext r s
    change CJ0.blockEntry r.val s.val =
      CJ0.blockEntry (rowJet q u (rowIndex q u r)) (colJetFull q u (colIndexFull q u s))
    exact congrArg₂ CJ0.blockEntry (rowJet_index q u r).symm (colJet_index_full q u s).symm
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem block_rank_le_cut (q u : ℕ) :
    (blockMatrix source q ((u : ℤ) - 28)).rank ≤ (packetCut q u).rank := by
  have he : blockMatrix source q ((u : ℤ) - 28) =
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
def cutCols (q u t : ℕ) := total (cutColLen q u t) (min q 28 + 1)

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
      (i : Fin (min q 28 + 1)) × Fin (cutColLen q u t i) :=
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
    (oriented side q u).rank = (packetFull q u).rank := by
  cases side
  · have he : oriented false q u = packetFull q u := by
      ext r c; exact entryZ_cast _ _
    rw [he]; rfl
  · have he : oriented true q u = (packetFull q u).transpose := by
      ext r c; exact entryZ_cast _ _
    rw [he]; exact Matrix.rank_transpose _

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
    (packetFull q u).rank ≤ z.cap := by
  obtain ⟨hsize, hfree, hid⟩ := hg
  let f (j : Fin z.free.length) : Axis z.bank.onRows q u :=
    ⟨⟨z.free[j].1, (hfree j).1⟩, ⟨z.free[j].2, (hfree j).2⟩⟩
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
    · exact card_col_full q u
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
  congr 1; funext b; congr 1; funext t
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
    (CJ0.blockMatrix source q ((u : ℤ) - 28)).rank ≤ z.cap := by
  apply (rank_le_full q u).trans
  apply (block_rank_le_full _ _).trans
  apply rank_of_dots guard
  intro j hj
  have h := List.all_eq_true.mp cert j (List.mem_range.mpr hj)
  simp only [vectorOK, Bool.and_eq_true] at h
  exact vector bands _ h.1.1 h.1.2 rfl h.2
def bands (xs : List (ℕ × ℕ × ℕ)) : List Band :=
  xs.map fun (a, lo, n) => (a, List.range' lo n)
end Fast

theorem full_shape : ShapeOK fullSource := by
  have hmem := mem_fullBox (B := 90) (J := 28) (C := 12) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun j hj => (hmem j).mp hj, ?_⟩
  intro j hj _
  obtain ⟨hq, hv, hc⟩ := (hmem j).mp hj
  apply (hmem _).mpr
  refine ⟨?_, hv, hc⟩
  change j.a - 1 + j.b + j.c ≤ 90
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

private def runLength (c b : ℕ) := min 90 (138 - 2*(b + c)) - (b + c) + 1
private def bRange (c : ℕ) := range (28 - 2*c + 1)
private theorem explicit_box : source.E = (range 13).sigma fun c =>
      (bRange c).sigma fun b => range (runLength c b) := by
  ext x
  obtain ⟨c, b, a⟩ := x
  change (⟨c, b, a⟩ : CJ0.Jet) ∈ ((CJ0.fullBox 90 28 12).filter
       fun j => j.b + j.c ≤ cut j.q) ↔ _
  rw [mem_filter, mem_fullBox (by decide) (by decide)]
  simp only [mem_sigma, mem_range, bRange, runLength, cut, Jet.q, Jet.v, Jet.a, Jet.b, Jet.c]
  omega

private def countRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b
private def totalRow (c : ℕ) := ∑ b ∈ bRange c,
  (runLength c b * (runLength c b - 1) / 2 + runLength c b * (b + c))
private def indexRow (c : ℕ) := ∑ b ∈ bRange c, runLength c b * (b + 2*c)
private theorem box_count : source.E.card = ∑ c ∈ range 13, countRow c := by
  simp only [explicit_box, card_sigma, card_range, countRow, bRange, runLength]
private theorem box_total : (∑ j ∈ source.E, j.q) = ∑ c ∈ range 13, totalRow c := by
  simp only [explicit_box, sum_sigma, totalRow, bRange, runLength, Jet.q, Jet.a, Jet.b, Jet.c]
  apply sum_congr rfl; intro c _; apply sum_congr rfl; intro b _
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]
private theorem box_index : (∑ j ∈ source.E, j.v) = ∑ c ∈ range 13, indexRow c := by
  simp only [explicit_box, sum_sigma, indexRow, bRange, runLength, Jet.v, Jet.b, Jet.c,
    sum_const, card_range, smul_eq_mul]
private theorem row0 : countRow 0 = 2213 ∧ totalRow 0 = 113351 ∧ indexRow 0 = 28692 := by decide +kernel
private theorem row1 : countRow 1 = 2067 ∧ totalRow 1 = 106231 ∧ indexRow 1 = 29219 := by decide +kernel
private theorem row2 : countRow 2 = 1919 ∧ totalRow 2 = 98917 ∧ indexRow 2 = 29334 := by decide +kernel
private theorem row3 : countRow 3 = 1769 ∧ totalRow 3 = 91407 ∧ indexRow 3 = 29039 := by decide +kernel
private theorem row4 : countRow 4 = 1617 ∧ totalRow 4 = 83699 ∧ indexRow 4 = 28336 := by decide +kernel
private theorem row5 : countRow 5 = 1463 ∧ totalRow 5 = 75791 ∧ indexRow 5 = 27227 := by decide +kernel
private theorem row6 : countRow 6 = 1309 ∧ totalRow 6 = 67864 ∧ indexRow 6 = 25772 := by decide +kernel
private theorem row7 : countRow 7 = 1155 ∧ totalRow 7 = 59920 ∧ indexRow 7 = 23975 := by decide +kernel
private theorem row8 : countRow 8 = 1001 ∧ totalRow 8 = 51961 ∧ indexRow 8 = 21840 := by decide +kernel
private theorem row9 : countRow 9 = 847 ∧ totalRow 9 = 43989 ∧ indexRow 9 = 19371 := by decide +kernel
private theorem row10 : countRow 10 = 693 ∧ totalRow 10 = 36006 ∧ indexRow 10 = 16572 := by decide +kernel
private theorem row11 : countRow 11 = 539 ∧ totalRow 11 = 28014 ∧ indexRow 11 = 13447 := by decide +kernel
private theorem row12 : countRow 12 = 385 ∧ totalRow 12 = 20015 ∧ indexRow 12 = 10000 := by decide +kernel
private theorem sum_rows (f : ℕ → ℕ) : (∑ i ∈ range 13, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
theorem moments : source.E.card = 16977 ∧ (∑ j ∈ source.E, j.q) = 877165 ∧ (∑ j ∈ source.E, j.v) = 302824 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_count, sum_rows, row0.1, row1.1, row2.1, row3.1, row4.1, row5.1, row6.1, row7.1, row8.1, row9.1, row10.1, row11.1, row12.1]
  · rw [box_total, sum_rows, row0.2.1, row1.2.1, row2.2.1, row3.2.1, row4.2.1, row5.2.1, row6.2.1, row7.2.1, row8.2.1, row9.2.1, row10.2.1, row11.2.1, row12.2.1]
  · rw [box_index, sum_rows, row0.2.2, row1.2.2, row2.2.2, row3.2.2, row4.2.2, row5.2.2, row6.2.2, row7.2.2, row8.2.2, row9.2.2, row10.2.2, row11.2.2, row12.2.2]
end Koala6978.ScalarCore

end

-- merged module: ScalarBlocks6978B
section
set_option Elab.async true
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Koala6978.ScalarCore
private def b16_50 : CJ1.Block where
  bank := .rightHigh
  cap := 142
  free := [(16,0)]
  vectors := [
    [[1,12,66,220,495,792,924,792,495,220,66,12,1],[2130706417,2130706253,2130705509,2130703573,2130700493,2130697721,2130697193,2130699305,2130702473,2130704893,2130706037,2130706373,2130706429],[120,1260,6006,17160,32670,43560,41580,28512,13860,4620,990,120,6],[2130705873,2130700973,2130682409,2130643513,2130597533,2130575753,2130595553,2130639905,2130678713,2130698733,2130705113,2130706313,2130706429],[1820,16380,66066,157300,245025,261360,194040,99792,34650,7700,990,60,1],[2130702065,2130670397,2130574301,2130423293,2130314393,2130340529,2130473585,2130606641,2130678713,2130701813,2130706037,2130706421],[8008,60060,198198,377520,457380,365904,194040,66528,13860,1540,66],[2130694993,2130629213,2130479921,2130328913,2130314393,2130445073,2130595553,2130677921,2130702473,2130706213],[12870,77220,198198,283140,245025,130680,41580,7128,495],[2130694993,2130646373,2130574301,2130549133,2130597533,2130662873,2130697193,2130705641],[8008,36036,66066,62920,32670,8712,924],[2130702065,2130690053,2130682409,2130689273,2130700493,2130705641],[1820,5460,6006,2860,495],[2130705873,2130705173,2130705509,2130706213],[120,180,66],[2130706417,2130706421],[1]]]
private def bands16_50 := Fast.bands [(0,0,17),(1,0,16),(2,0,15),(3,0,14),(4,0,13),(5,0,12),(6,0,11),(7,0,10),(8,0,9),(9,0,8),(10,0,7),(11,0,6),(12,1,4),(13,2,2)]
private theorem vec_16_50_0 : Fast.vectorOK 16 50 b16_50 0 bands16_50 = true := by decide +kernel
theorem cut_16_50 : (CJ0.blockMatrix source 16 ((50 : ℤ) - 28)).rank ≤ 142 :=
  Fast.cell (z := b16_50) bands16_50 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 16 50 b16_50 j bands16_50) = true
    simp [vec_16_50_0])
private def b27_40 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands27_40 := Fast.bands [(0,0,2),(1,1,3),(2,2,4),(3,3,5),(4,4,6),(5,5,7),(6,6,8),(7,7,9),(8,8,10),(9,9,11),(10,10,12),(11,11,13),(12,12,13),(13,13,13),(14,14,13),(15,15,13),(16,16,12),(17,17,11),(18,18,10),(19,19,9),(20,20,8),(21,21,7),(22,22,6),(23,23,5),(24,24,4),(25,25,3),(26,26,2),(27,27,1)]
private theorem vec_27_40_0 : Fast.vectorOK 27 40 b27_40 0 bands27_40 = true := by decide +kernel
theorem cut_27_40 : (CJ0.blockMatrix source 27 ((40 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b27_40) bands27_40 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 27 40 b27_40 j bands27_40) = true
    simp [vec_27_40_0])
private def b29_37 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands29_37 := Fast.bands [(1,1,1),(2,2,2),(3,3,3),(4,4,4),(5,5,5),(6,6,6),(7,7,7),(8,8,8),(9,9,9),(10,10,10),(11,11,11),(12,12,12),(13,13,13),(14,14,13),(15,15,13),(16,16,13),(17,17,13),(18,18,12),(19,19,11),(20,20,10),(21,21,9),(22,22,8),(23,23,7),(24,24,6),(25,25,5),(26,26,4),(27,27,3),(28,28,2),(29,29,1)]
private theorem vec_29_37_0 : Fast.vectorOK 29 37 b29_37 0 bands29_37 = true := by decide +kernel
private theorem vec_29_37_1 : Fast.vectorOK 29 37 b29_37 1 bands29_37 = true := by decide +kernel
theorem cut_29_37 : (CJ0.blockMatrix source 29 ((37 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b29_37) bands29_37 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 29 37 b29_37 j bands29_37) = true
    simp [vec_29_37_0, vec_29_37_1])
private def b31_36 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands31_36 := Fast.bands [(3,3,1),(4,4,2),(5,5,3),(6,6,4),(7,7,5),(8,8,6),(9,9,7),(10,10,8),(11,11,9),(12,12,10),(13,13,11),(14,14,12),(15,15,13),(16,16,13),(17,17,13),(18,18,13),(19,19,13),(20,20,12),(21,21,11),(22,22,10),(23,23,9),(24,24,8),(25,25,7),(26,26,6),(27,27,5),(28,28,4),(29,29,3),(30,30,2),(31,31,1)]
private theorem vec_31_36_0 : Fast.vectorOK 31 36 b31_36 0 bands31_36 = true := by decide +kernel
theorem cut_31_36 : (CJ0.blockMatrix source 31 ((36 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b31_36) bands31_36 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 31 36 b31_36 j bands31_36) = true
    simp [vec_31_36_0])
private def b33_33 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands33_33 := Fast.bands [(5,5,1),(6,6,2),(7,7,3),(8,8,4),(9,9,5),(10,10,6),(11,11,7),(12,12,8),(13,13,9),(14,14,10),(15,15,11),(16,16,12),(17,17,13),(18,18,13),(19,19,13),(20,20,13),(21,21,13),(22,22,12),(23,23,11),(24,24,10),(25,25,9),(26,26,8),(27,27,7),(28,28,6),(29,29,5),(30,30,4),(31,31,3),(32,32,2),(33,33,1)]
private theorem vec_33_33_0 : Fast.vectorOK 33 33 b33_33 0 bands33_33 = true := by decide +kernel
private theorem vec_33_33_1 : Fast.vectorOK 33 33 b33_33 1 bands33_33 = true := by decide +kernel
theorem cut_33_33 : (CJ0.blockMatrix source 33 ((33 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b33_33) bands33_33 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 33 33 b33_33 j bands33_33) = true
    simp [vec_33_33_0, vec_33_33_1])
private def b35_32 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands35_32 := Fast.bands [(7,7,1),(8,8,2),(9,9,3),(10,10,4),(11,11,5),(12,12,6),(13,13,7),(14,14,8),(15,15,9),(16,16,10),(17,17,11),(18,18,12),(19,19,13),(20,20,13),(21,21,13),(22,22,13),(23,23,13),(24,24,12),(25,25,11),(26,26,10),(27,27,9),(28,28,8),(29,29,7),(30,30,6),(31,31,5),(32,32,4),(33,33,3),(34,34,2),(35,35,1)]
private theorem vec_35_32_0 : Fast.vectorOK 35 32 b35_32 0 bands35_32 = true := by decide +kernel
theorem cut_35_32 : (CJ0.blockMatrix source 35 ((32 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b35_32) bands35_32 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 35 32 b35_32 j bands35_32) = true
    simp [vec_35_32_0])
private def b37_29 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands37_29 := Fast.bands [(9,9,1),(10,10,2),(11,11,3),(12,12,4),(13,13,5),(14,14,6),(15,15,7),(16,16,8),(17,17,9),(18,18,10),(19,19,11),(20,20,12),(21,21,13),(22,22,13),(23,23,13),(24,24,13),(25,25,13),(26,26,12),(27,27,11),(28,28,10),(29,29,9),(30,30,8),(31,31,7),(32,32,6),(33,33,5),(34,34,4),(35,35,3),(36,36,2),(37,37,1)]
private theorem vec_37_29_0 : Fast.vectorOK 37 29 b37_29 0 bands37_29 = true := by decide +kernel
private theorem vec_37_29_1 : Fast.vectorOK 37 29 b37_29 1 bands37_29 = true := by decide +kernel
theorem cut_37_29 : (CJ0.blockMatrix source 37 ((29 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b37_29) bands37_29 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 37 29 b37_29 j bands37_29) = true
    simp [vec_37_29_0, vec_37_29_1])
private def b39_28 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands39_28 := Fast.bands [(11,11,1),(12,12,2),(13,13,3),(14,14,4),(15,15,5),(16,16,6),(17,17,7),(18,18,8),(19,19,9),(20,20,10),(21,21,11),(22,22,12),(23,23,13),(24,24,13),(25,25,13),(26,26,13),(27,27,13),(28,28,12),(29,29,11),(30,30,10),(31,31,9),(32,32,8),(33,33,7),(34,34,6),(35,35,5),(36,36,4),(37,37,3),(38,38,2),(39,39,1)]
private theorem vec_39_28_0 : Fast.vectorOK 39 28 b39_28 0 bands39_28 = true := by decide +kernel
theorem cut_39_28 : (CJ0.blockMatrix source 39 ((28 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b39_28) bands39_28 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 39 28 b39_28 j bands39_28) = true
    simp [vec_39_28_0])
private def b41_25 : CJ1.Block where
  bank := .leftLow
  cap := 207
  free := [(12,3),(13,0),(13,1)]
  vectors := [
    [[402830994,795463735,198865934,1742444375,767054344,1107967542,2017069872,681831317,596618835,1344784954,1903648429,369895459,1573324882,742150241,1378279019,1287019019,865175312,1295866977,163366461,1301987369,1301987369,163366461,1295866977,865175312,1287019019,1198352698,2120371291,1573324882],[402830994,392632741,1936939626,1936211182,961549595,146417947,1870651925,941885825,1785439443,1690051944,213596485,156298974,441635852,883271704,495007315,792011704,73163608,1222703369,1071369525,230617844,1071369525,1222703369,73163608,792011704,495007315,703345383],[402830994,2120508180,1947137879,2119779736,972476292,1304648088,566003837,375881988,1409557455,280494489,2063808429,1781344349,1373755251,1640222886,985490862,1937227275,266642766,956060603,115308922,115308922,956060603,266642766,1937227275,985490862],[402830994,1717677186,229460693,1890319043,1212863682,91784406,474219431,2032368990,1507894898,903306024,990774337,1373327327,427924,1639794962,1476402333,460824942,1936524257,1150242779,1095772576,1150242779,1936524257,460824942],[402830994,1314846192,1045320934,844998109,367865573,1854625266,750300598,1282068392,225826506,910582444,662949208,710378119,1420756238,219038724,1257363609,1334167766,602356491,547886288,547886288,602356491],[402830994,912015198,133305736,711692373,1786879633,67745633,682554965,599513427,262246999,1231092760,1562562881,1278521671,142234567,76804157,1180559452,153608314,448748177,99138111],[402830994,509184204,1754827965,1087570841,699308792,1499143274,1314118124,324160217,520844097,710248663,852314218,426207453,1846733547,360777043,819782409,1464532338],[402830994,106353210,1648474755,1569802519,1260212706,238930568,386077031,520840501,3596,710245067,142069151,284138302,1562595245,928888231],[402830994,1834228649,1944952539,1755556413,1635362726,447994744,520839602,899,2697,710242370,1562533214,852311521],[402830994,1431397655,513554884,1242001529,509912660,520839399,203,696,2001,710240369],[402830994,1028566661,1615694656,145689330,946980645,1704565187,426141449,1704565680],[402830994,625735667,1912172440,946980638,7,1704565180],[402830994,1547949118,946980637,1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands41_25 := Fast.bands [(13,13,1),(14,14,2),(15,15,3),(16,16,4),(17,17,5),(18,18,6),(19,19,7),(20,20,8),(21,21,9),(22,22,10),(23,23,11),(24,24,12),(25,25,13),(26,26,13),(27,27,13),(28,28,13),(29,29,13),(30,30,12),(31,31,11),(32,32,10),(33,33,9),(34,34,8),(35,35,7),(36,36,6),(37,37,5),(38,38,4),(39,40,2)]
private theorem vec_41_25_0 : Fast.vectorOK 41 25 b41_25 0 bands41_25 = true := by decide +kernel
private theorem vec_41_25_1 : Fast.vectorOK 41 25 b41_25 1 bands41_25 = true := by decide +kernel
private theorem vec_41_25_2 : Fast.vectorOK 41 25 b41_25 2 bands41_25 = true := by decide +kernel
theorem cut_41_25 : (CJ0.blockMatrix source 41 ((25 : ℤ) - 28)).rank ≤ 207 :=
  Fast.cell (z := b41_25) bands41_25 (by decide +kernel) (by
    change [0,1,2].all (fun j => Fast.vectorOK 41 25 b41_25 j bands41_25) = true
    simp [vec_41_25_0, vec_41_25_1, vec_41_25_2])
private def b46_20 : CJ1.Block where
  bank := .rightHigh
  cap := 196
  free := [(24,0),(25,0),(26,0),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,1,4,6,4,1],[0,0,0,8,24,20,2130706429,2130706421,2130706429],[0,0,0,28,40,2130706373,2130706293,2130706359,0,6],[0,0,56,2130706377,2130706049,2130706153,140,192,40,2130706429],[0,0,70,2130706097,2130705873,616,1260,420,2130706303,2130706373,1],[0,56,2130705817,336,2744,1232,2130704921,2130705285,2130706317,36],[0,28,2130705817,2100,2576,2130702121,2130700889,2130705845,980,234,2130706425],[8,2130706073,2960,2130703833,2130695969,2130705817,7392,3240,2130706373,2130706297],[1,2130706317,2106,2130698533,2130702508,17160,12012,2130703793,2130703238,2130705993,28],[2130706417,780,2130699069,11700,20580,2130695785,2130687953,2130702473,1040,280],[120,2130703213,16926,2130701025,2130669891,2130697721,12012,5368,336,2130706377],[2130705873,9100,2130680225,2130691561,34100,22968,2130705817,2130703969,2130706097],[1820,2130687869,26026,37180,2130694058,2130686721,2130702121,168,70],[2130702065,28028,2130694421,2130663533,2130697633,7392,2744,224],[8008,2130674973,2130698711,28600,14080,384,2130705873,2130706377],[2130694993,25740,19448,2130697281,2130698465,2130705009,2130706377],[12870,2130692133,2130688415,2130704925,1925,456,28],[2130694993,4004,9828,2860,100,2130706409],[8008,1092,2130703339,2130705233,2130706283,2130706425],[2130702065,2130704613,336,200,20],[1820,980,126,4,1],[2130705873,2130706133,2130706381,2130706429],[120,52,6],[2130706417,2130706429],[1]],
    [[0,0,0,0,16,65,99,67,17],[0,0,0,128,393,340,2130706378,2130706235,2130706365],[0,0,0,448,676,2130705509,2130704133,2130705168,2130706418,102],[0,0,896,2130705621,2130700217,2130701593,2100,3201,700,2130706365],[0,0,1120,2130701183,2130697011,9262,20790,7490,2130704398,2130705398,17],[0,896,2130696703,4368,44282,22484,2130682871,2130686973,2130704244,618],[0,448,2130696661,32340,44240,2130640675,2130613571,2130693497,15960,4125,2130706296],[128,2130700709,46376,2130670233,2130536273,2130685027,118272,56628,2130706333,2130704068],[16,2130704586,33219,2130585208,2130631258,267234,208824,2130672509,2130652973,2130698358,484],[2130706178,12348,2130591510,171250,343230,2130562993,2130402437,2130631193,15785,4960],[1904,2130655813,260127,2130651170,2130123543,2130527837,183876,93016,6996,2130705453],[2130697593,141820,2130313586,2130429949,513920,396000,6776,2130666217,2130700301],[28560,2130420329,370279,619047,2130560408,2130386883,2130625891,1302,1246],[2130638365,425516,2130571298,2130027183,2130521083,107184,47138,4340],[123760,2130239109,2130534404,425425,245080,16440,2130697851,2130705411],[2130531401,368940,335621,2130594321,2130578153,2130679761,2130705075],[194480,2130516243,2130416858,2130662142,26615,7710,532],[2130536263,38324,148239,52078,3850,2130706193],[116688,29484,2130664846,2130686908,2130703583,2130706269],[2130644553,2130674037,1827,2700,320],[24752,15680,2877,229,25],[2130699293,2130702053,2130705532,2130706355],[1360,652,81,2130706432],[2130706297,2130706405,3],[0,2130706430],[1]],
    [[0,0,0,0,136,560,865,594,153],[0,0,0,1088,3408,3050,2130706047,2130704705,2130705821],[0,0,0,3808,6016,2130698894,2130686453,2130695013,2130706163,918],[0,0,7616,2130700161,2130653177,2130662473,16500,28186,6480,2130705821],[0,0,9520,2130662753,2130623091,73612,180990,70140,2130689763,2130696983,153],[0,7616,2130624673,29820,377636,212696,2130513401,2130532553,2130684723,5616],[0,3808,2130624001,265650,396368,2130176365,2129888693,2130565607,136500,38476,2130705191],[1088,2130658049,386936,2130436953,2129248913,2130433237,994224,519768,7980,2130684663],[136,2130690801,278829,2129713363,2129985658,2196744,1892814,2130497081,2130236993,2130628133,4429],[2130704273,103978,2129750735,1344200,2991180,2129709613,2128087817,2129966705,122360,46510],[16065,2130282765,2134728,2130443755,2125819353,2128896713,1461768,843304,75621,2130697353],[2130632177,1178140,2127551267,2128128169,4073300,3541824,210056,2130365785,2130647201],[238680,2128352109,2839200,5350202,2129881268,2128014513,2129928271,2130701693,11746],[2130140945,3457636,2129915279,2125083673,2128816633,786324,420308,44408],[1021020,2126977149,2128976705,3310450,2187130,232800,2130640941,2130696549],[2129274353,2858284,2939794,2130028041,2129647073,2130450033,2130689829],[1575288,2129325053,2128304891,2130191607,178175,66408,5362],[2129345073,184184,1159002,472888,53020,2130706373],[918918,303524,2130420329,2130547263,2130679133,2130704649],[2130229073,2130426517,2130696983,16600,2420],[185640,125636,28728,3454,325],[2130655025,2130674173,2130699083,2130705705],[9180,4052,432,2130706407],[2130705617,2130706405,54],[0,2130706405,1],[0,2130706431],[1]],
    [[0,0,0,0,816,3400,5320,3705,969],[0,0,0,6528,20808,19200,2130704628,2130695831,2130702557],[0,0,0,22848,37536,2130663089,2130584408,2130634062,2130703868,5814],[0,0,45696,2130672161,2130385217,2130427238,90180,174211,42180,2130702557],[0,0,57120,2130449393,2130190001,411642,1105650,458640,2130611718,2130645728,969],[0,45696,2130220913,141120,2265438,1392468,2129600621,2129618213,2130555858,35910],[0,22848,2130215201,1545600,2476110,2127697427,2125669115,2129676257,813750,252415,2130698510],[6528,2130417569,2283456,2129283083,2121940721,2128575227,5843376,3328398,110700,2130565434],[816,2130613001,1654344,2124940478,2125993238,12711204,11918214,2129952053,2127835253,2130173153,28519],[2130693513,618688,2125082240,7507110,18215880,2125949153,2114980877,2125698617,632100,306860],[95760,2128198956,12418209,2130118820,2101934723,2118401723,8030484,5306532,566496,2130647228],[2130265538,6927676,2112693788,2114261069,22725450,21906720,2183412,2128729073,2130303926],[1410864,2116975029,15549261,32240637,2127917108,2115003977,2125547741,2130554771,77946],[2127380825,19951036,2127588500,2098055243,2117957873,3858624,2570358,318996],[5969040,2109513729,2119250846,18144555,13360380,1934370,2130390971,2130639107],[2122392413,15842476,17796207,2127991721,2124720863,2129036273,2130568211],[9069840,2123471205,2116784954,2127057632,744075,379620,38094],[2122946681,524524,6386445,2871258,427800,17568],[5173168,1994174,2129309492,2129838578,2130534563,2130692759],[2128061063,2129047477,2130557186,56460,9870],[1007760,705404,175959,27879,2925],[2130435113,2130535861,2130668834,2130702455],[46512,19352,783,2130706082],[2130702557,2130706405,405],[0,2130706405,27],[0,2130706405],[0,2130706432],[1]],
    [[0,0,0,0,3876,16320,25840,18240,4845],[0,0,0,31008,100368,95200,2130700353,2130655133,2130687053],[0,0,0,108528,184416,2130509369,2130118433,2130345243,2130689333,29070],[0,0,217056,2130557921,2129175617,2129313713,384300,847780,216600,2130687053],[0,0,271320,2129506913,2128187441,1818432,5321295,2349900,2130289383,2130398633,4845],[0,217056,2128421633,514080,10734528,7105560,2125730441,2125356893,2129886393,181260],[0,108528,2128387361,7140000,12139680,2117194781,2106318377,2124962597,3786300,1306630,2130666533],[31008,2129340449,10686336,2124730433,2089113113,2118515177,26994528,16669368,874500,2129985573],[3876,2130264161,7779744,2104111553,2106834308,58181112,58674924,2129499425,2117012303,2127844133,144970],[2130645233,2916928,2104448705,33415980,87259740,2113304873,2056616417,2104521329,2349480,1598100],[452200,2118940161,57389850,1011972,1996929383,2066708873,34378344,25927440,3309516,2130401653],[2128631633,32323228,2048827349,2049225449,100435500,105708240,14410704,2121976481,2128547801],[6613425,2067090909,68079102,152761752,2126090558,2059059473,2104485161,2129243489,408471],[2115186929,91579516,2121920201,1980873893,2065333433,14314608,11981088,1804824],[27713400,2034687549,2072768267,78961740,63387060,11260080,2129772941,2130344105],[2092334033,70261516,84384300,2122929521,2104333433,2122537913,2129819561],[41570100,2100191949,2066976767,2111668817,2170125,1549080,213948],[2095434833,524524,28003248,13435188,2347500,206280],[23279256,9930284,2125228415,2127013853,2129942183,2130623657],[2118949233,2123000917,2129731949,122280,4380],[4408950,3147284,815850,135384,20475],[2129543633,2129977717,2130552905,2130696605],[193800,77492,1134,2130703157],[2130690929,2130706405,756],[0,2130706405,378],[0,2130706405],[0,2130706405],[],[1]]]
private def bands46_20 := Fast.bands [(0,19,28),(1,20,26),(2,21,24),(3,22,22),(4,23,20),(5,24,18),(6,25,16),(7,26,14),(8,27,12),(9,28,10),(10,29,8),(11,30,6),(12,31,4),(13,32,2)]
private theorem vec_46_20_0 : Fast.vectorOK 46 20 b46_20 0 bands46_20 = true := by decide +kernel
private theorem vec_46_20_1 : Fast.vectorOK 46 20 b46_20 1 bands46_20 = true := by decide +kernel
private theorem vec_46_20_2 : Fast.vectorOK 46 20 b46_20 2 bands46_20 = true := by decide +kernel
private theorem vec_46_20_3 : Fast.vectorOK 46 20 b46_20 3 bands46_20 = true := by decide +kernel
private theorem vec_46_20_4 : Fast.vectorOK 46 20 b46_20 4 bands46_20 = true := by decide +kernel
theorem cut_46_20 : (CJ0.blockMatrix source 46 ((20 : ℤ) - 28)).rank ≤ 196 :=
  Fast.cell (z := b46_20) bands46_20 (by decide +kernel) (by
    change [0,1,2,3,4].all (fun j => Fast.vectorOK 46 20 b46_20 j bands46_20) = true
    simp [vec_46_20_0, vec_46_20_1, vec_46_20_2, vec_46_20_3, vec_46_20_4])
private def b48_20 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(12,0),(12,1)]
  vectors := [
    [[2130706338,2130702413,2130623099,2129578285,2119488464,2043332153,1575608253,1303761754,1429153322,1970786246,1407907754,90302010,36463911,30124638,1893980693,1761267398,65429265,1623213716,449434459,2011768927,1076073279,383757655,586307532,172868595,707017424,1568901901],[2130706346,2130702836,2130633584,2129742974,2121347363,2059496567,1688784407,1961510404,411884398,864623462,1661295911,712900612,429534650,1333329093,1562610506,1216697610,1365690279,597590737,1981375531,1038191655,238031727,51020355,735437280,445229574],[2130706354,2130703243,2130643334,2129891353,2122972603,2073225581,1782236363,359129561,817140797,719524752,1387740691,1163084902,665202551,1002112844,1228470266,338295458,1063578898,1968601495,1838422622,512625139,743407018,325613767],[2130706362,2130703634,2130652373,2130024453,2124385703,2084810375,1858839461,780145013,652233264,124096095,1652809521,959035437,1786866294,1729946538,1913209210,621881746,411792164,1890597542,1439685455,1024641848],[2130706370,2130704009,2130660725,2130143273,2125606871,2094515993,1921130885,1112768057,31655191,1787761960,689597863,893647328,219001959,438448708,700528989,761673335,910599696,53305190],[2130706378,2130704368,2130668414,2130248780,2126655044,2102582918,1971339848,1373096690,1180492870,1911362210,429399268,1568000632,1134444614,9477802,1342052399,1739646735],[2130706386,2130704711,2130675464,2130341909,2127547928,2109228599,2011415954,1574750945,2045312518,861278652,224055271,1791763278,1378306706,1562432300],[2130706394,2130705038,2130681899,2130423563,2128302038,2114648930,2043055793,1729183025,558212213,1056212679,1201337440,1135455340],[2130706402,2130705349,2130687743,2130494613,2128932738,2119019681,2067727825,1845957793,1031247413,589824946],[2130706410,2130705644,2130693020,2130555898,2129454281,2122497881,2086695609,1933005545],[2130706418,2130705923,2130697754,2130608225,2129879849,2125223153],[2130706426,2130706186,2130701969,2130652369],[1]],
    [[3,127,532679242,1065388885,533031412,2764384,1082920630,93624115,1492322727,1691765985,33542157,103675758,1856466703,1488249654,1735398567,1137086584,1767499671,1955134557,1729638207,1815079345,199746326,1557875551,2079915820,1298127530,1343217114,630396571],[532676611,532676722,532678913,532707102,1065649544,1067608606,1079353794,1138232172,857259617,1788386632,540677823,623564024,599079890,901606243,402973652,1634483224,54361490,25777835,1703897079,1344795515,380141369,847770851,626629094,1905111685],[1065353219,101,532678607,25830,245180,1822860,1076406837,56204850,1309844314,923633035,1467476369,496928596,258193997,499806022,1746661615,1075404349,1974132310,1704300856,608390465,1361224057,2049995296,1828853539],[1598029827,532676697,1715,21645,1065553904,1066810887,8636355,42907605,1780387146,1205592602,49968635,1999716034,1123177459,629735709,1707312745,2095993938,145411207,682859279,1410355798,1221569087],[2,77,532678061,1065371124,1598192042,1151514,1604699010,1097746402,667259807,485354012,1536384707,44317316,101160784,628674997,1568924515,633978557,1802502784,2105375290],[532676610,532676674,1598031036,1598044412,1598159001,1598926677,537758771,556832567,98201367,346399735,1071801533,802391644,752606786,653037070,629205353,398364430],[1065353218,55,532677598,11655,101010,686868,536490707,17767992,70781370,244517460,740201539,1979148500,441043970,1452082708],[1598029826,532676653,1065354004,1065362299,1598107026,533192027,2811732,12869340,50346945,170634695,506020130,1322927046],[1,35,532677212,1065360059,532733877,376992,2028950,9159260,35303730,117679100],[532676609,532676634,532677046,532681517,40766,266662,1426062,6388294],[1065353217,17,532676897,3256,27280,180048],[1598029825,532676617,156,1860],[0,1]]]
private def bands48_20 := Fast.bands [(20,20,1),(21,21,2),(22,22,3),(23,23,4),(24,24,5),(25,25,6),(26,26,7),(27,27,8),(28,28,9),(29,29,10),(30,30,11),(31,31,12),(32,32,13),(33,33,13),(34,34,13),(35,35,13),(36,36,13),(37,37,12),(38,38,11),(39,39,10),(40,40,9),(41,42,7),(42,44,5),(43,46,3),(44,48,1)]
private theorem vec_48_20_0 : Fast.vectorOK 48 20 b48_20 0 bands48_20 = true := by decide +kernel
private theorem vec_48_20_1 : Fast.vectorOK 48 20 b48_20 1 bands48_20 = true := by decide +kernel
theorem cut_48_20 : (CJ0.blockMatrix source 48 ((20 : ℤ) - 28)).rank ≤ 180 :=
  Fast.cell (z := b48_20) bands48_20 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 48 20 b48_20 j bands48_20) = true
    simp [vec_48_20_0, vec_48_20_1])
private def b50_16 : CJ1.Block where
  bank := .rightHigh
  cap := 178
  free := [(28,0)]
  vectors := [
    [[0,0,0,0,0,0,1],[0,0,0,0,0,12,2130706429],[0,0,0,0,0,66,2130706373,6],[0,0,0,0,220,2130706037,120,2130706429],[0,0,0,0,495,2130704893,990,2130706313,1],[0,0,0,792,2130702473,4620,2130705113,60],[0,0,0,924,2130699305,13860,2130698733,990,2130706421],[0,0,792,2130697193,28512,2130678713,7700,2130706037],[0,0,495,2130697721,41580,2130639905,34650,2130701813,66],[0,220,2130700493,43560,2130595553,99792,2130678713,1540],[0,66,2130703573,32670,2130575753,194040,2130606641,13860,2130706213],[12,2130705509,17160,2130597533,261360,2130473585,66528,2130702473],[1,2130706253,6006,2130643513,245025,2130340529,194040,2130677921,495],[2130706417,1260,2130682409,157300,2130314393,365904,2130595553,7128],[120,2130700973,66066,2130423293,457380,2130445073,41580,2130705641],[2130705873,16380,2130574301,377520,2130314393,130680,2130697193],[1820,2130670397,198198,2130328913,245025,2130662873,924],[2130702065,60060,2130479921,283140,2130597533,8712],[8008,2130629213,198198,2130549133,32670,2130705641],[2130694993,77220,2130574301,62920,2130700493],[12870,2130646373,66066,2130689273,495],[2130694993,36036,2130682409,2860],[8008,2130690053,6006,2130706213],[2130702065,5460,2130705509],[1820,2130705173,66],[2130705873,180],[120,2130706421],[2130706417],[1]]]
private def bands50_16 := Fast.bands [(0,23,28),(1,24,26),(2,25,24),(3,26,22),(4,27,20),(5,28,18),(6,29,16),(7,30,14),(8,31,12),(9,32,10),(10,33,8),(11,34,6),(12,35,4),(13,36,2)]
private theorem vec_50_16_0 : Fast.vectorOK 50 16 b50_16 0 bands50_16 = true := by decide +kernel
theorem cut_50_16 : (CJ0.blockMatrix source 50 ((16 : ℤ) - 28)).rank ≤ 178 :=
  Fast.cell (z := b50_16) bands50_16 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 50 16 b50_16 j bands50_16) = true
    simp [vec_50_16_0])
private def b50_17 : CJ1.Block where
  bank := .rightHigh
  cap := 179
  free := [(24,1),(25,1),(26,0),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,2130706432,2130706431,2130706432],[0,0,0,0,2130706424,2130706421,1,4],[0,0,0,2130706397,2130706424,57,25,2130706427],[0,0,0,2130706349,120,231,2130706399,2130706363,4],[0,0,2130706307,504,210,2130705824,2130706238,80,2130706432],[0,0,2130706307,1008,2130705551,2130704753,441,456,2130706390],[0,2130706349,1218,2130703199,2130705551,3360,609,2130706000,9],[0,2130706397,936,2130701315,4620,6048,2130703745,2130704942,198],[2130706424,450,2130701744,11946,0,2130695849,2130706013,1269,2130706397],[2130706432,124,2130703858,13836,2130690593,2130695345,8820,2640,2130705917],[15,2130705642,8905,2130680099,8712,19404,2130704165,2130704213,84],[0,2130706328,3094,2130685763,32868,7524,2130689801,2130704165,840],[0,455,2130698152,33748,2130681386,2130687029,6930,2352,2130706307],[0,2130705068,16016,2130667108,7128,18018,0,2130705551],[0,3003,2130683410,32175,7128,2130697523,2130705047,126],[0,2130701428,24882,2130689273,2130696401,1914,588],[0,6435,2130686270,4290,5841,258,2130706349],[0,2130699998,12012,1287,2130704669,2130706205],[0,5005,2130701428,2130704808,186,36],[0,2130703430,1274,650,36],[0,1365,2130706342,2130706313,2130706424],[0,2130705978,2130706377,5],[0,105,19,1],[0,2130706418,2130706431],[0,1]],
    [[0,0,0,0,2130706418,2130706402,2130706417],[0,0,0,0,2130706298,2130706243,10,64],[0,0,0,2130705893,2130706253,870,415,2130706337],[0,0,0,2130705173,1680,3660,2130706043,2130705293,64],[0,0,2130704543,7350,3900,2130697193,2130703033,1295,2130706417],[0,0,2130704543,14868,2130694841,2130679553,5670,7590,2130705739],[0,2130705173,18060,2130660233,2130687911,51240,11760,2130699323,145],[0,2130705893,13920,2130631853,60060,99288,2130669473,2130680813,3230],[2130706298,6705,2130637493,168960,20790,2130542381,2130692153,21240,2130705848],[2130706418,1850,2130668383,200160,2130496883,2130512393,127008,48000,2130697898],[224,2130694707,130195,2130334853,81180,310464,2130686525,2130668213,1380],[0,2130704873,45514,2130408473,443520,170280,2130456953,2130658805,14160],[0,6720,2130585767,476905,2130403493,2130373793,90090,42462,2130704333],[0,2130686413,230594,2130167323,31680,284130,13860,2130691145],[0,43680,2130380107,418275,160380,2130577733,2130678713,2142],[0,2130634361,345202,2130509093,2130532193,20460,10668],[0,91520,2130435305,23595,91740,8160,2130704963],[0,2130616343,153582,38610,2130681953,2130701903],[0,68640,2130648375,2130676338,1260,660],[0,2130666393,11102,10400,960],[0,17472,1274,2130704828,2130706253],[0,2130700973,2130705047,2130706423],[0,1120,334,25],[0,2130706313,2130706407],[0,0,2130706432],[0,1]],
    [[0,0,0,0,2130706421,2130706407,2130706419],[0,0,0,0,2130706325,2130706268,0,55],[0,0,0,2130706001,2130706225,699,378,2130706352],[0,0,0,2130705425,1155,3132,2130706310,2130705441,53],[0,0,2130704921,5508,4095,2130699185,2130703178,1098,2130706420],[0,0,2130704921,11382,2130699665,2130683438,2972,6717,2130705857],[0,2130705425,13944,2130673631,2130685013,40005,12408,2130700358,118],[0,2130706001,10782,2130651497,33726,86688,2130683312,2130683141,2691],[2130706325,5190,2130655025,115632,42966,2130576905,2130685328,18368,2130705956],[2130706421,1423,2130678033,142317,2130584993,2130526253,86688,45855,2130699281],[168,2130697784,93250,2130459230,2130704057,252252,3528,2130672728,1128],[2130706432,2130705341,32085,2130503153,263241,194832,2130526253,2130655313,11970],[15,4368,2130625482,306086,2130576644,2130418145,47124,38772,2130704711],[2130706328,2130694421,146367,2130388753,2130640499,216216,26334,2130693329],[455,24024,2130512096,212850,171666,2130623273,2130679175,1764],[2130705068,2130670397,190333,2130640433,2130562289,4488,9366],[3003,41184,2130571298,2130679043,65142,10224,2130705215],[2130701428,2130670397,65637,43824,2130692690,2130702257],[6435,24024,2130688558,2130682423,2130705650,552],[2130699998,2130694421,2130705848,6800,1017],[5005,4368,2691,2130705683,2130706280],[2130703430,2130705341,2130705358,2130706353],[1365,168,189,22],[2130705978,2130706421,2130706424],[105,0,2130706432],[2130706418],[1]],
    [[0,0,0,0,2130706313,2130706178,2130706297],[0,0,0,0,2130705353,2130704843,34,544],[0,0,0,2130702113,2130704678,7010,3655,2130705617],[0,0,0,2130696353,12600,30480,2130704483,2130696573,544],[0,0,2130691313,57330,36120,2130632933,2130675083,11135,2130706297],[0,0,2130691313,117180,2130624701,2130482273,35280,67070,2130700483],[0,2130696353,143010,2130352541,2130525371,406560,118230,2130644423,1241],[0,2130702113,110520,2130124793,420420,837648,2130452753,2130472913,27990],[2130705353,53325,2130164513,1283700,291060,2129395781,2130513233,188820,2130701383],[2130706313,14730,2130406003,1551600,2129208233,2129015513,920808,461280,2130631433],[1785,2130613587,1018615,2127886913,357390,2522520,2130704165,2130356993,12045],[0,2130694057,357994,2128403093,3237960,1655280,2128827017,2130191345,126840],[0,53040,2129764947,3625765,2128710593,2127906713,526680,406602,2130687833],[0,2130549353,1781234,2126709583,2130563873,2217600,263340,2130565565],[0,340340,2128217947,2966535,1504800,2129820383,2130415373,19362],[0,2130149513,2587442,2129453753,2129276873,51480,102900],[0,700128,2128723595,2130704288,681120,113460,2130692741],[0,2130025753,1080222,373230,2130560753,2130658793],[0,510510,2130328055,2130464958,2130694913,6450],[0,2130414713,54782,72020,12600],[0,123760,17654,2130699248,2130704513],[0,2130669305,2130695527,2130705043],[0,7140,2014,325],[0,2130705753,2130706407],[0,0,2130706407],[],[0,1]],
    [[0,0,0,0,2130706241,2130706007,2130706198],[0,0,0,0,2130704705,2130703694,2130706373,924],[0,0,0,2130699521,2130702665,11283,6498,2130705071],[0,0,0,2130690305,17325,51872,2130705950,2130689561,892],[0,0,2130682241,86148,72450,2130590465,2130648908,18618,2130706214],[0,0,2130682241,179802,2130613193,2130324653,35232,115887,2130696677],[0,2130690305,221256,2130202391,2130317381,640080,229328,2130602402,1998],[0,2130699521,171522,2129846465,458766,1453536,2130385007,2130296801,45927],[2130704705,82710,2129895290,1762992,860706,2128617353,2130271733,318528,2130698306],[2130706241,22713,2130256213,2217672,2128995713,2127615653,1287216,830700,2130583201],[2688,2130568808,1467690,2126936315,2130276377,4133052,239400,2130111713,19368],[2130706418,2130688961,508509,2127539753,3830706,3535488,2127920573,2129726945,208845],[224,69888,2129430236,4692886,2129168864,2125849889,546084,702324,2130676571],[2130704873,2130514241,2290821,2125969613,2129128769,3459456,594594,2130473801],[6720,384384,2127696140,2980890,3073356,2129506553,2130189455,30996],[2130686413,2130129857,2902185,2130027953,2128302119,2130662081,170646],[43680,658944,2128700000,2130032243,1015047,215856,2130684635],[2130634361,2130129857,922779,795564,2130530105,2130626945],[91520,384384,2130497510,2130306543,2130673115,10152],[2130616343,2130514241,2130664040,103080,21222],[68640,69888,52065,2130698723,2130703490],[2130666393,2130688961,2130688232,2130704053],[17472,2688,2793,462],[2130700973,2130706241,2130706388],[1120,0,2130706406],[2130706313],[],[1]],
    [[0,0,0,0,2130704801,2130702737,2130704342],[0,0,0,0,2130691745,2130682409,2130705353,8228],[0,0,0,2130647681,2130671105,96054,59208,2130694295],[0,0,0,2130569345,138600,452352,10596,2130554321,7956],[0,0,2130500801,717408,664335,2129733025,2130167723,167328,2130704478],[0,0,2130500801,1510992,2130022001,2127385073,170112,1060032,2130618857],[0,2130569345,1866816,2126573381,2127094769,5343660,2241888,2129762027,17928],[0,2130647681,1450512,2123536097,3339336,12682944,2128532177,2126885761,415476],[2130691745,700560,2123895620,14366880,8407476,2113223681,2126041283,2929248,2130633047],[2130704801,192648,2126910473,18422532,2117733473,2103429953,9594144,7982640,2129580641],[22848,2129542247,12298760,2099950895,2124633377,34888392,4005792,2125138493,176288],[2130706313,2130557921,4286868,2104398833,30029076,32142528,2108918513,2120769857,1932840],[1785,594048,2119995395,38481696,2120944934,2089059905,2112264,6755616,2130431816],[2130694057,2129072801,19113120,2092724313,2114552009,27941760,6907824,2128514033],[53040,3267264,2105796119,22718520,27201636,2122532993,2125497845,289008],[2130549353,2125805537,23727132,2127015713,2110710809,2128935521,1652616],[340340,5601024,2114621507,2123961233,7688637,2401056,2130499205],[2130149513,2125805537,7114536,6903864,2129861045,2129900897],[700128,3267264,2129310467,2127503993,2130169295,99360],[2130025753,2129072801,2130230477,707440,235332],[510510,594048,444054,960,2130676220],[2130414713,2130557921,2130568241,2130672233],[123760,22848,16002,5192],[2130669305,2130704801,1284],[7140,0,2130706055],[2130705753],[],[],[1]]]
private def bands50_17 := Fast.bands [(0,24,27),(1,25,25),(2,26,23),(3,27,21),(4,28,19),(5,29,17),(6,30,15),(7,31,13),(8,32,11),(9,33,9),(10,34,7),(11,35,5),(12,36,3),(13,37,1)]
private theorem vec_50_17_0 : Fast.vectorOK 50 17 b50_17 0 bands50_17 = true := by decide +kernel
private theorem vec_50_17_1 : Fast.vectorOK 50 17 b50_17 1 bands50_17 = true := by decide +kernel
private theorem vec_50_17_2 : Fast.vectorOK 50 17 b50_17 2 bands50_17 = true := by decide +kernel
private theorem vec_50_17_3 : Fast.vectorOK 50 17 b50_17 3 bands50_17 = true := by decide +kernel
private theorem vec_50_17_4 : Fast.vectorOK 50 17 b50_17 4 bands50_17 = true := by decide +kernel
private theorem vec_50_17_5 : Fast.vectorOK 50 17 b50_17 5 bands50_17 = true := by decide +kernel
theorem cut_50_17 : (CJ0.blockMatrix source 50 ((17 : ℤ) - 28)).rank ≤ 179 :=
  Fast.cell (z := b50_17) bands50_17 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 50 17 b50_17 j bands50_17) = true
    simp [vec_50_17_0, vec_50_17_1, vec_50_17_2, vec_50_17_3, vec_50_17_4, vec_50_17_5])
private def b50_19 : CJ1.Block where
  bank := .leftLow
  cap := 168
  free := [(12,0)]
  vectors := [
    [[1,45,990,14190,148995,1221759,8145060,45379620,215553195,886163135,1059480853,1627770178,1060838116,562190323,676233186,1823689871,1022373771,1493378029,665816375,834017668,1510364255,174657307,190535244,190535244,174657307],[1,44,946,13244,135751,1086008,7059052,38320568,177232627,708930508,350550345,1277219833,1914324716,778572040,2028367579,1926028725,1227051479,266326550,399489825,434527843,1075836412,1229527328,1091714349],[1,43,903,12341,123410,962598,6096454,32224114,145008513,563921995,1917334783,1490591483,423733233,354838807,1673528772,252499953,974551526,1422481457,1107714801,1457519475,1749023370],[1,42,861,11480,111930,850668,5245786,26978328,118030185,445891810,1471442973,19148510,404584723,2080960517,1723274688,659931698,314619828,1107861629,2130559605],[1,41,820,10660,101270,749398,4496388,22481940,95548245,350343565,1121099408,1028755535,1506535621,574424896,1148849792,1641788339,803537922],[1,40,780,9880,91390,658008,3838380,18643560,76904685,273438880,847660528,181095007,1325440614,1379690715,1899865510],[1,39,741,9139,82251,575757,3262623,15380937,61523748,211915132,635745396,1676056044,1780091003],[1,38,703,8436,73815,501942,2760681,12620256,48903492,163011640,472733756],[1,37,666,7770,66045,435897,2324784,10295472,38608020],[1,36,630,7140,58905,376992,1947792],[1,35,595,6545,52360],[1,34,561],[1]]]
private def bands50_19 := Fast.bands [(22,22,1),(23,23,2),(24,24,3),(25,25,4),(26,26,5),(27,27,6),(28,28,7),(29,29,8),(30,30,9),(31,31,10),(32,32,11),(33,33,12),(34,34,13),(35,35,13),(36,36,13),(37,37,13),(38,38,13),(39,39,12),(40,40,11),(41,41,10),(42,43,8),(43,45,6),(44,47,4),(45,49,2)]
private theorem vec_50_19_0 : Fast.vectorOK 50 19 b50_19 0 bands50_19 = true := by decide +kernel
theorem cut_50_19 : (CJ0.blockMatrix source 50 ((19 : ℤ) - 28)).rank ≤ 168 :=
  Fast.cell (z := b50_19) bands50_19 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 50 19 b50_19 j bands50_19) = true
    simp [vec_50_19_0])
private def b51_17 : CJ1.Block where
  bank := .leftLow
  cap := 173
  free := [(10,3),(10,4),(10,5),(11,0),(11,1),(11,2),(11,3),(12,0),(12,1)]
  vectors := [
    [[1211259323,424503741,229604547,1624687330,732734217,1368361603,1620789782,1803066141,1769916860,699288722,1146909867,897152741,7102384,1871536896,1401564661,373285971,1578007520,882173932,612747480,996732142,210275567,922290446,1867670502,666814831,176424732,740856346],[1920065298,1445283620,857848143,431130383,282134314,1460744183,415480427,1784099142,588052560,2073719273,418074389,1200095949,1901031414,433321284,1846760363,349074888,986311736,435467957,1517264622,637763098,1349821870,1019503270,1521697891,68778836],[476046683,1849447113,1684630686,611681987,1219337364,1461812966,212815592,1846251664,616720442,87050106,1223607647,338205063,519402052,235611080,1980415631,2095543968,216312121,1110304811,272847019,1637620227,488158795,1861755577],[1170838377,11097593,894240069,1308262117,113161099,1525253896,1348876810,1574029447,1734081674,785234039,1113158264,859961746,1866079992,395466149,418119073,737912644,733673337,1887830243,523295309,558351846],[483503136,1996674452,2018453055,177817834,1526529559,580110218,1652420230,381038140,546431656,1193732977,774880701,1711929701,1953224990,1096322623,1855311161,1454458213,30489527,1804374538],[1995476604,968033692,30967127,1604228121,1828780244,25458055,1671481042,1570169683,1055148629,1938628979,912699483,1409578022,8270667,1339166279,1267957453,971588840],[1475622282,1330363609,1533406936,876962406,2085865312,1950348199,1127469485,261503384,1568953567,1724093583,1248679245,2093489727,545026610,1894596967],[1795176559,265971817,196767326,444461611,1349449848,1069931651,1862054459,1318235212,1476449161,1750292969,1982196182,450641298],[143510114,1228668767,1209375988,1422769617,1213551521,586386163,1506071715,534391500,1650428917,1325069261],[812366514,1869674070,980292691,898906788,2081914825,271237776,1716430338,999735669],[280917183,1139880717,934283111,1]],
    [[301011610,1231385222,1813195128,2091193854,453802928,593652915,776050428,1064287442,612724244,2073215042,1715930618,401696206,1993635799,933585776,1556640711,1405975606,259300591,1699261824,421844468,566676991,887796708,495802745,641398861,1346407551,1398074498,211388247],[1804953350,541188561,117249415,2027050175,832964068,1366588824,618860299,1656195193,1390074959,1632377159,1372452866,1771153286,627357508,891013033,148631812,1084253954,1189098026,2111490506,1551475337,1287521341,90313503,1302445245,461244915,974004323],[1652592144,543432681,783475695,462363759,1871096016,1352206468,1082787179,1353920439,150734475,538491435,219910790,2051419085,1963311298,1017312532,114058691,1275034460,242788191,129662826,854513794,218942928,1869728996,62732795],[353696562,1528477948,75537687,1418480085,366563203,1421468609,737823304,516683544,1888183119,405059307,1868569289,1528123810,410986552,1418983630,581405776,73524987,224320482,621251517,1567369401,1780888236],[1874768359,1283005242,1435673966,1939025905,590211875,1275881603,918143512,1875114596,433048737,1099983361,158493469,386582945,958961457,1989797630,1065352149,412868618,1794305715,1863375771],[854803877,1244120795,1836359824,1386723201,1907777915,927234169,948618289,1923042261,1921634091,1181296853,292486479,267045657,1387174781,1282613355,1254997129,1728499249],[1781651942,1999928864,153076844,670492618,366444378,42380409,577879604,709446426,625015061,882265301,1208872963,544676129,348432754,2093138132],[1946362400,920810837,1989712991,390277311,732805920,1825044038,1130726406,1914579027,1744982886,439339478,2130061740,1575082788],[2096718282,444236504,1780235323,494898845,448983962,583948153,2003384641,506539214,2031152368,1479344178],[45116505,1444630297,1826415446,1917550354,1926215503,1742129180,2005529440,775244670],[1322100037,864650396,89001857,0,1]],
    [[2029149480,2105686464,1339917837,2031911756,1026659046,1300452452,1378585069,1385240291,1796065373,879948041,1770558704,1311244993,385409559,1757152407,1343234514,235404987,70999876,868552610,1600164955,520034975,1955711405,711769649,1573422208,1409216980,566507771,702741007],[749568662,2026085920,593759258,411393564,1836577134,465613609,1524817323,686922909,1696926313,1351420020,668197460,1040618866,228460538,187249733,722317566,2080207881,1456429353,1908876313,1370612741,103013739,624704710,1593772403,1016537576,2086227079],[179009589,1516616623,1800175584,1644725404,879239586,1410894761,793391366,89047405,388897369,24534961,148622369,2093310338,1919792600,1649178403,1206875107,867379558,116870703,592507204,606946376,730021031,1864747472,1593864155],[1265495165,3651288,1524342119,366110498,560080401,1235179025,1089600500,1814521220,1346938705,494748096,1567272686,2004680,882528650,1254026826,1229252280,1889854929,239385425,1188201219,720783288,805632607],[972869956,693973061,1184759705,1422113072,1850594212,1093502965,844890073,603341826,1042052738,1151546856,1176344626,194355825,2102088954,1725048928,1818983153,1733497123,556627234,1795132099],[803625922,665777147,1364210497,897533599,1294482582,1975258676,2036724897,1381996930,1503268303,328636848,1940414482,287252769,159843592,1474189678,355052565,486597008],[406783118,136030335,279231658,183660002,2093806722,84947195,751411796,1835297516,537319163,252518586,31812754,252537122,1261575112,1684310429],[1839302560,1074298358,669519840,771557677,592397407,1985015300,657446256,2020376142,1503444503,1447256352,1400867686,1957512537],[1043260493,1555160387,1669495688,2027786351,1324208548,1742259592,1990929552,1571600408,1108413415,1830463530],[630086989,764155690,1230505563,772161027,1096918992,893042155,1373223448,3626234],[1357740215,1873023858,570834752,0,0,1]],
    [[1223889595,433854098,269516863,860321819,556776883,380468386,1405961616,1653448559,45177170,413671936,427536733,1275360950,2092387714,466832987,485309331,587972032,860523815,1032338959,366810416,758395158,905408933,864283698,2114749969,1887712646,940282314,229041509],[1153697693,1548651304,958583457,1396855180,494638437,564614107,1694559395,451294180,2030764636,40307409,1691426279,102389524,52003240,460260236,1850540364,398462795,1401150019,1563633846,885726581,1822040171,326023257,1433746289,1714429462,635224111],[1871153722,800006518,1759628246,183055435,658516901,1142816075,1514165997,1366735794,1875476835,1768246027,187031630,482259238,1564220264,454505305,1914632338,1982966339,1214296254,118148351,116611323,1356731740,242657705,1982017125],[723455783,2034318180,1426195171,1049509802,1993936589,1997982834,605904661,1068587470,1484664844,838672468,1561472639,1507923670,145792407,1378752691,1823087314,397781912,826587793,1829979901,582678338,966712052],[1636435503,668713075,128966275,2034381738,1490830877,1084906694,1181174656,1839034967,250397016,1061458184,78883994,795917032,153598882,356992155,1982673466,1947760249,1253693663,1665463982],[199613004,1934833095,880104247,1363858938,1648435492,222121902,42485927,1383201336,381336051,871906204,1140763356,560196304,1527814617,1995723487,1178505068,302506485],[711848367,769906207,971069773,1794437802,436421031,1235744660,874505739,1866379359,1439382550,183435805,1359717416,1508217026,678207087,1040945042],[1266396601,60533215,1123097323,396927126,921293285,783525149,1312578111,688248319,2122362923,1899136379,272050841,1611590775],[143026942,1187290893,389732879,1999008165,1162709214,19273804,702182917,650524912,1020338444,1838062190],[69435719,961454417,249204367,752105164,1961545299,1889779940,702773054,1290910555],[1829127055,1345958395,840973329],[1]],
    [[1192826102,117547697,2047750539,2064146616,1254553470,5029799,761244825,1705863013,1797471554,1374369334,1654670889,1364332694,652682862,1370514003,2045587716,382527616,1283522207,1475205623,1402094482,915170006,2104892892,966116397,1706195636,734201197,195576706,58294462],[1435347899,1281050413,1831917674,94327507,699189551,1009589191,2125196521,1829806701,331440002,825852354,1229121389,87652750,1397325890,770355806,267204871,2129519497,535133980,983699910,827587065,1538472848,1766155643,1589258498,1093360393,2017682830],[588854082,457660766,294462173,423118239,82058880,503016076,1815447701,2106223018,1402844755,234173700,1246812286,1953765754,1521474589,24587639,397389653,1789978173,562070865,312105607,643219474,2093549790,575671193,1830295538],[446324513,647660374,1110385921,1334952702,2009275185,1029307489,500285672,1087797862,101771410,1442685622,616961548,259061485,673064069,636332279,1394581327,768506759,1194181313,291737948,1558410144,2003576856],[350117836,1397338963,420327193,422231871,1880106710,1756458580,1157411,2076675447,2032306181,1206388046,703009379,1763071043,71165071,573306709,1459924798,1978030941,2118335761,307261777],[1453384343,398568292,1616799033,1373097026,1503203738,1582266704,2023790585,1654943568,374140869,1983383857,545305954,688509825,976197565,1006066680,401837398,1163128877],[327946675,1480495377,1893935095,1259714663,1787685926,144085910,1014806571,358685351,297081684,1519223415,1548267381,407931834,2079584837,1412999303],[1748538420,1294171385,1697697338,1484687066,1387253717,1117426334,1436588960,837495894,1962401831,661888795,1339055692,465037881],[1647152649,1565657724,854536214,314945190,1520040278,1012772458,479297152,2067312280,1392235332,216548418],[2027986947,42067803,554861246,1637912093,1185004762,2035745925,1523175526,1381370952],[313911248,613966689,537789831],[0,1]],
    [[2105744905,718205877,66943008,723641500,1356921012,130640226,981679905,1596678425,66124540,114532331,706573362,863968140,1655424567,1041785213,1842462272,1925205988,1816644045,73044827,80403175,1169255883,1828664067,1508101902,1518668813,1496124978,868873822,1959769339],[192391476,924521532,466287713,640153096,790290386,1946845549,2127355259,2049565652,1915986183,1338221126,1221922371,40137120,242665264,336674170,1195533614,44162195,944331516,1518966011,537893219,385040481,400663985,1229587781,2120535143,1247689003],[1237751846,198531755,141768424,1199166816,749342112,1908522052,1342147832,311087150,835861008,1800571312,276160877,2130088560,799651020,1339904455,586216857,1913109472,1302114625,576929627,1162085299,584706765,1827383524,1522230475],[1688179463,1101289025,2116565739,306962499,2024417507,1463985955,1675730291,1800503030,939250852,1713297007,954518629,1933446389,2079822452,604677579,1136473107,929939253,1017440560,668141201,1406937223,29869281],[538529799,939974786,589808250,234421477,464540994,240800708,1657333634,1441039138,1667901454,1290298700,397610925,592401254,2119243379,604770023,877517084,906812829,452525906,966916489],[1462866783,332453657,86536100,1512974872,1401608094,708895176,1666185148,1359428642,922784876,215289276,1388143574,415787546,1161773059,807080208,1186880216,1349192436],[30224203,1118295477,391176178,1981877054,797400077,678842621,621471265,1620493377,895360779,344599370,1998266350,764837475,841946952,1498819299],[750257170,8384484,532189777,1278903606,1323728262,1770113707,1708463410,1254869209,353314005,161135964,403886672,925555761],[27590654,1410886391,510828385,413040977,1028719851,2108337285,685019466,119736532,1038307038,1847919819],[1076764515,427325400,773997609,972680035,324086573,1579799853,1707824952,1180001539],[1137994905,2070670577,1561935665],[0,0,1]],
    [[752963935,543987463,436660518,656698986,498915279,941104142,1161422784,1085237871,985768216,786715623,1945226213,17628130,1441257547,1083737052,1619092696,1786292772,315845803,365608260,1144822861,1636674785,665783982,231960092,629475299,42489140,952565671,1649685744],[1494499950,756175104,818888280,1307561928,681909925,515266735,1786067214,826161761,1612472850,1770897838,1369183324,406310691,1808581613,1900302424,295560133,1751663922,781017105,1366837155,1376760350,156358539,793947943,93987664,636728265,1472717885],[391039083,1698573306,1741148791,193461098,82088419,1727777179,213386451,1498584764,49598695,376072966,1121618576,1737273749,1855753758,1081027844,1962854045,339569737,1618379370,1150974940,151578113,1749063109,970175801,934709928],[1436276076,78796080,1367651120,793044317,338443923,1012115561,2070384459,1394859486,1650727061,153788882,1018493151,1960819652,2029490972,1937649751,1972377023,546647308,1523180560,854958349,1387243911,1022616006],[1871342999,236169775,461735556,1762116768,459028853,820868799,1090108193,7708113,1967001542,1463937301,1468455443,300765395,285929720,1292084699,554963881,1302672408,2064625857,509501544],[707634982,1029004912,1324285654,1735623825,1079527668,1304475132,1663683540,965678562,59761827,1046237392,1206030378,741813620,397832441,12196644,823814957,1420429038],[857516648,1898225915,1325489686,1521041367,1339803171,994706174,1420366561,2083946638,987810420,781954264,581611579,909922412,25420195,1608685425],[611496381,408175110,206309394,1383746601,1308408235,1157926079,460259388,1442496594,1133569230,744628436,1963756789,338793903],[30345625,440948889,1973298148,1778474583,1915431623,1975459479,2058857962,1325380963,1907190309,597588153],[945098884,1214375977,733236344,966020595,1083606956,570905506,1864903076,1215642505],[564934423,1214940730,1604538434],[0,0,0,1]],
    [[733207418,1123592629,1261638247,203203119,1277926460,2031682657,708810556,573132928,641910685,1633093945,1437294670,1992074778,1228136200,1572913566,2125698719,1893966056,610370052,1123897444,1979342614,564458928,140205938,533918583,434864413,2045336878,1249333196,1521605563],[97624773,510417105,1993018455,158766493,752215126,1600489335,734626205,1375467995,1976482628,2023486474,1484069776,1180396166,1369305827,1925515751,1284298275,152278110,63008132,288069689,781219531,238482204,424824185,108763569,1472749233,1002678640],[580334702,1263790238,269700167,1077190585,1758504484,124481673,1574026569,972879285,901434636,956547904,1718326473,1642355745,234486874,416027514,438137681,845309835,1295851821,311537713,1773466346,1417341414,483974742,1508778822],[981193178,1054335428,528622572,91294129,1961925818,642868022,1917521689,1771472184,869779649,1602536518,168488299,665267836,397780732,1574314136,1189012472,285986928,1076527402,1503503856,1258985342,67238506],[1604520242,1741833738,1011905441,1861720834,1020090666,1245111253,1798337907,1774002802,632358594,1897273402,312039554,845788130,1908592651,1024867864,228373541,1297551929,557815166,1009285828],[2128393570,1852903554,867647154,2076216210,1713149057,603972916,1217070383,379891084,532996424,827109346,1607763850,2078679925,887883823,1608195100,1917382237,224941927],[1604648473,1842918843,2118500118,306366343,1826516945,1073953162,710154286,1734324966,1914341087,330658889,681484467,1745261999,151912581,1179907275],[589584330,835101679,105904277,219088404,1222163661,854048121,994904804,988880324,1346642007,1423123717,2086077381,1240187034],[1143964588,1882440501,762694508,2015704203,435971788,275281217,1297941602,1824441066,1702309293,2072843080],[440897463,183956907,792888913,494253831,7147902,2069261637,2021688427,1411714960],[1419368105,1130862510,1071970296],[],[1]],
    [[794421038,96894651,98288665,84781123,1454978564,270537499,813946538,742935979,1413469145,2052238198,611822955,940627182,1223483295,512387148,2024167760,441034548,400128498,1029322114,2037564385,1975967194,951261654,1172992124,541366159,1140768519,336916139,109069833],[663968421,1073293621,705824603,1901793863,22944060,142761449,1948641729,1783974241,585166429,1971620017,1895083738,1400324027,1584760653,801641266,1783677455,2048416090,1274268713,1437763508,1638714393,1389190778,176251428,1128928369,878367620,1769015508],[1584224642,629240537,1192935926,325790789,1933519991,433438684,553810156,1617247909,2032939747,1845166704,1080679410,1406293767,1640870841,1125484412,1424510315,529100275,1698016656,935069679,1620238304,646749687,1770533577,726746067],[2079384598,951186813,1415562853,680107558,1344264406,99749013,2069985509,1644018675,845145166,181027213,1540450237,49333860,714936588,867418080,1115375078,969504860,1867219415,1853173210,1815111598,738781821],[799314023,1743044972,1782853697,484483801,124860706,565445976,963302002,394090703,684462984,205017879,242485885,876168937,992874384,1940459156,345006804,1692377608,460372267,775282993],[780962354,1728540894,1226374473,1249939619,348316560,253999643,531197437,1050710144,1303239640,565781620,215990033,534219999,2084845233,1017248199,924260466,750389528],[925536999,153566064,1315793927,1200083938,736808718,1897828691,1034822160,852349950,829845278,2103160889,1138360972,1618776518,482405329,1648191465],[259916203,419236253,1606098955,742384789,682649512,1515819296,1067829306,1736115939,1864360872,1882048639,1014076839,2123725237],[67355481,930711601,1131285443,1375977187,824038663,2048881279,362360678,942070737,840262238,121829757],[1756781185,860961731,1783111662,29648613,82929035,1626162642,1301196137,1719256734],[470671205,1653117997,790675620],[],[0,1]]]
private def bands51_17 := Fast.bands [(23,23,1),(24,24,2),(25,25,3),(26,26,4),(27,27,5),(28,28,6),(29,29,7),(30,30,8),(31,31,9),(32,32,10),(33,33,11),(34,34,12),(35,35,13),(36,36,13),(37,37,13),(38,38,13),(39,39,13),(40,40,12),(41,42,10),(42,44,8),(43,46,6),(44,48,4),(45,50,2)]
private theorem vec_51_17_0 : Fast.vectorOK 51 17 b51_17 0 bands51_17 = true := by decide +kernel
private theorem vec_51_17_1 : Fast.vectorOK 51 17 b51_17 1 bands51_17 = true := by decide +kernel
private theorem vec_51_17_2 : Fast.vectorOK 51 17 b51_17 2 bands51_17 = true := by decide +kernel
private theorem vec_51_17_3 : Fast.vectorOK 51 17 b51_17 3 bands51_17 = true := by decide +kernel
private theorem vec_51_17_4 : Fast.vectorOK 51 17 b51_17 4 bands51_17 = true := by decide +kernel
private theorem vec_51_17_5 : Fast.vectorOK 51 17 b51_17 5 bands51_17 = true := by decide +kernel
private theorem vec_51_17_6 : Fast.vectorOK 51 17 b51_17 6 bands51_17 = true := by decide +kernel
private theorem vec_51_17_7 : Fast.vectorOK 51 17 b51_17 7 bands51_17 = true := by decide +kernel
private theorem vec_51_17_8 : Fast.vectorOK 51 17 b51_17 8 bands51_17 = true := by decide +kernel
theorem cut_51_17 : (CJ0.blockMatrix source 51 ((17 : ℤ) - 28)).rank ≤ 173 :=
  Fast.cell (z := b51_17) bands51_17 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7,8].all (fun j => Fast.vectorOK 51 17 b51_17 j bands51_17) = true
    simp [vec_51_17_0, vec_51_17_1, vec_51_17_2, vec_51_17_3, vec_51_17_4, vec_51_17_5, vec_51_17_6, vec_51_17_7, vec_51_17_8])
private def b54_14 : CJ1.Block where
  bank := .rightHigh
  cap := 162
  free := [(24,2),(26,1),(28,0)]
  vectors := [
    [[0,0,0,0,0,1],[0,0,0,0,10,2130706429],[0,0,0,0,45,2130706383,6],[0,0,0,120,2130706163,100,2130706429],[0,0,0,210,2130705593,675,2130706333,1],[0,0,252,2130704753,2520,2130705533,50],[0,0,210,2130704165,5880,2130702233,675,2130706423],[0,120,2130704333,9072,2130694673,4200,2130706163],[0,45,2130705113,9450,2130685265,14700,2130703913,45],[10,2130705893,6600,2130681233,31752,2130694673,840],[1,2130706303,2970,2130686633,44100,2130674681,5880,2130706313],[2130706419,780,2130696533,39600,2130653513,21168,2130704753],[0,91,2130703573,22275,2130650993,44100,2130697361,210],[0,2130706069,7150,2130670793,55440,2130681233,2268],[0,0,1001,2130693563,41580,2130666833,9450,2130706181],[0,0,2130704431,17160,2130670793,19800,2130704333],[0,0,3003,2130689273,22275,2130699833,210],[0,0,2130703001,12870,2130696533,1320],[0,0,3003,2130699283,2970,2130706313],[0,0,2130704431,2860,2130705893],[0,0,1001,2130705653,45],[0,0,2130706069,130],[0,0,91,2130706423],[0,0,2130706419],[0,0,1]],
    [[0,0,0,0,0,11],[0,0,0,0,110,2130706390],[0,0,0,0,495,2130705894,63],[0,0,0,1320,2130703518,1056,2130706392],[0,0,0,2310,2130697358,7150,2130705399,10],[0,0,2772,2130688283,26730,2130697083,506],[0,0,2310,2130681947,62370,2130662708,6875,2130706334],[0,1320,2130683795,96096,2130584003,42900,2130703738],[0,495,2130692243,99792,2130486521,150150,2130681188,440],[110,2130700658,69300,2130445865,323400,2130588623,8250],[11,2130705058,30855,2130503483,446292,2130389501,57750,2130705278],[2130706290,7920,2130606608,396000,2130182525,206976,2130690263],[1,858,2130678603,217800,2130165893,426888,2130619577,1980],[2130706419,2130703287,66550,2130368843,526680,2130468041,21252],[0,91,7865,2130592088,381150,2130340133,87318,2130704123],[0,2130706069,2130692276,145200,2130390623,178200,2130687491],[0,1001,18876,2130568493,190575,2130648683,1848],[0,2130704431,2130687557,98010,2130624758,11220],[0,3003,14157,2130655008,23595,2130705443],[0,2130703001,2130698568,19360,2130702308],[0,3003,3146,2130701483,330],[0,2130704431,2130705575,770],[0,1001,143,2130706378],[0,2130706069,2130706422],[0,91],[0,2130706419],[0,1]],
    [[0,0,0,0,0,66],[0,0,0,0,660,2130706181],[0,0,0,0,2970,2130703265,361],[0,0,0,7920,2130689273,6084,2130706203],[0,0,0,13860,2130652973,41316,2130700589,55],[0,0,16632,2130599513,154660,2130653369,2808],[0,0,13860,2130562289,360855,2130457833,38346,2130705893],[0,7920,2130573377,555192,2130010463,239800,2130691649],[0,2970,2130623273,574728,2129459033,839025,2130567613,2376],[660,2130672773,396792,2129235425,1801800,2130058973,44660],[66,2130698513,174735,2129570705,2470776,2128971161,312345,2130700273],[2130705641,43780,2130156983,2166912,2127860513,1114344,2130620303],[12,4356,2130558813,1165725,2127812465,2276736,2130246281,10395],[2130706277,2130691913,338800,2128948193,2760912,2129457185,110880],[1,936,32670,2130147413,1933470,2128824641,449988,2130694553],[2130706419,2130703001,2130654161,682440,2129144213,898128,2130610337],[91,8580,60984,2130082073,920700,2130420521,9240],[2130706069,2130690989,2130654161,428340,2130320333,54648],[1001,20592,32670,2130488633,109395,2130701681],[2130704431,2130685841,2130691913,79860,2130687623],[3003,15444,4356,2130686413,1485],[2130703001,2130697853,2130705641,3080],[3003,3432,66,2130706213],[2130704431,2130705497],[1001,156],[2130706069,2130706421],[91],[2130706419],[1]]]
private def bands54_14 := Fast.bands [(0,29,26),(1,30,24),(2,31,22),(3,32,20),(4,33,18),(5,34,16),(6,35,14),(7,36,12),(8,37,10),(9,38,8),(10,39,6),(11,40,4),(12,41,2)]
private theorem vec_54_14_0 : Fast.vectorOK 54 14 b54_14 0 bands54_14 = true := by decide +kernel
private theorem vec_54_14_1 : Fast.vectorOK 54 14 b54_14 1 bands54_14 = true := by decide +kernel
private theorem vec_54_14_2 : Fast.vectorOK 54 14 b54_14 2 bands54_14 = true := by decide +kernel
theorem cut_54_14 : (CJ0.blockMatrix source 54 ((14 : ℤ) - 28)).rank ≤ 162 :=
  Fast.cell (z := b54_14) bands54_14 (by decide +kernel) (by
    change [0,1,2].all (fun j => Fast.vectorOK 54 14 b54_14 j bands54_14) = true
    simp [vec_54_14_0, vec_54_14_1, vec_54_14_2])
private def b55_14 : CJ1.Block where
  bank := .rightHigh
  cap := 157
  free := [(21,3),(22,3),(23,2),(24,2),(25,1),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,2130706432,2130706432],[0,0,0,2130706425,2130706430,4],[0,0,0,2130706405,20,30,2130706427],[0,0,2130706377,140,48,2130706363,4],[0,0,2130706363,378,2130706237,2130706173,75,2130706432],[0,2130706377,574,2130705425,2130706237,440,2130706394],[0,2130706405,532,2130704417,1176,980,2130706061,8],[2130706425,300,2130704193,3864,0,2130705061,160],[2130706432,95,2130704981,5460,2130702317,2130704669,980,2130706405],[13,2130705917,4180,2130698033,1764,2352,2130706069],[0,2130706355,1694,2130698513,8232,1176,2130704921,56],[0,286,2130702693,10296,2130701729,2130704249,504],[0,0,2130705718,5841,2130697193,840,1386,2130706363],[0,0,1287,2130699833,5544,840,2130705999],[0,0,0,2130704717,5412,2130704453,2130705733,56],[0,0,0,1716,2130703265,220,224],[0,0,0,2130705146,1265,132,2130706405],[0,0,0,715,2130706125,2130706373],[0,0,0,2130706147,30,8],[0,0,0,78,4],[0,0,0,2130706420,2130706432],[0,0,0,1]],
    [[0,0,0,0,2130706420,2130706419],[0,0,0,2130706329,2130706385,56],[0,0,0,2130706069,224,435,2130706349],[0,0,2130705705,1736,840,2130705433,56],[0,0,2130705523,4788,2130704473,2130702513,1065,2130706419],[0,2130705705,7336,2130694337,2130702121,6440,2130705881],[0,2130706069,6832,2130681359,11760,15680,2130701057,113],[2130706329,3864,2130678153,45696,7056,2130685657,2296],[2130706420,1226,2130687953,67200,2130663509,2130674681,14504,2130706033],[168,2130699833,52360,2130607313,7056,37632,2130701113],[0,2130705432,21428,2130609413,89376,31164,2130683249,812],[0,3640,2130659793,121968,2130666449,2130667457,7560],[0,0,2130697424,71478,2130602945,2130699713,22554,2130705397],[0,0,16016,2130627761,55440,21000,2130699657],[0,0,0,2130685412,62040,2130692573,2130693553,854],[0,0,0,20592,2130672377,2130703353,3752],[0,0,0,2130691418,11990,3696,2130705985],[0,0,0,8008,2130704409,2130705257],[0,0,0,2130703430,2130706229,140],[0,0,0,728,160],[0,0,0,2130706342,2130706411],[],[0,0,0,1]],
    [[0,0,0,0,2130706423,2130706422],[0,0,0,2130706353,2130706393,43],[0,0,0,2130706153,155,340,2130706370],[0,0,2130705873,1280,705,2130705673,41],[0,0,2130705733,3570,2130705193,2130703383,790,2130706423],[0,2130705873,5488,2130697823,2130702673,4850,2130706033],[0,2130706153,5110,2130688289,7350,12200,2130702488,80],[2130706353,2880,2130685923,31584,7350,2130690913,1645],[2130706423,905,2130693113,47040,2130679385,2130681443,10520,2130706153],[120,2130701768,36400,2130640073,0,27930,2130702673],[2130706432,2130705773,14465,2130641633,55860,25872,2130689843,560],[13,2200,2130676458,77760,2130685853,2130677537,5250],[0,2130706355,2130701483,43560,2130644273,2130697193,15876,2130705733],[0,286,7920,2130661223,30240,15960,2130701841],[0,0,2130705718,2130697193,33330,2130701033,2130697543,560],[0,0,1287,7920,2130689603,2130703233,2450],[0,0,2130704717,2130701483,5225,2520,2130706153],[0,0,1716,2200,2130705828,2130705713],[0,0,2130705146,2130705773,2130706238,80],[0,0,715,120,85],[0,0,2130706147,2130706423,2130706423],[0,0,78],[0,0,2130706420],[0,0,1]],
    [[0,0,0,0,2130706293,2130706270],[0,0,0,2130705313,2130705793,638],[0,0,0,2130702513,1855,5160,2130705497],[0,0,2130698593,17200,11760,2130694993,610],[0,0,2130696633,48930,2130694113,2130659008,11860,2130706284],[0,2130698593,75824,2130594293,2130638673,74200,2130700433],[0,2130702513,70910,2130461489,73500,196000,2130646478,1200],[2130705313,40080,2130425593,405888,161700,2130463953,24920],[2130706293,12625,2130522593,630210,2130412433,2130283073,162400,2130702198],[1680,2130641663,496400,2129852993,2130579425,449820,2130648753],[2130706420,2130697193,199540,2129838833,649740,489216,2130444773,8560],[168,30800,2130296683,1009440,2130577073,2130217217,81900],[0,2130705432,2130637133,587565,2129947073,2130444773,258552,2130695583],[0,3640,110880,2130109133,312480,299040,2130633073],[0,0,2130697424,2130577073,425040,3600,2130553623,8848],[0,0,16016,110880,2130506453,2130622033,40600],[0,0,2130685412,2130637133,50875,48480,2130701883],[0,0,20592,30800,1430,2130693713],[0,0,2130691418,2130697193,2130700733,1360],[0,0,8008,1680,1730],[0,0,2130703430,2130706293,2130706248],[0,0,728],[0,0,2130706342],[],[0,0,1]],
    [[0,0,0,0,2130706378,2130706367],[0,0,0,2130705993,2130706158,252],[0,0,0,2130704893,605,2079,2130706072],[0,0,2130703353,6380,5060,2130701956,230],[0,0,2130702583,18480,2130703408,2130687403,4532,2130706378],[0,2130703353,28798,2130666833,2130676678,28820,2130704189],[0,2130704893,26950,2130617267,18150,78650,2130683718,440],[2130705993,15180,2130603561,138138,75900,2130612823,9240],[2130706378,4730,2130639443,220836,2130625583,2130535163,60995,2130704893],[605,2130683333,173470,2130425537,2130625583,172920,2130685258],[2130706422,2130703408,67595,2130417353,187572,203742,2130609083,3080],[132,9075,2130574983,316800,0,2130518399,29700],[2130706432,2130705707,2130688283,177705,2130489293,2130584465,95172,2130702583],[13,2420,25410,2130537473,69300,116424,2130680253],[0,2130706355,2130700988,2130681023,110550,21780,2130650839,3080],[0,286,8712,18150,2130660893,2130671013,14168],[0,2130705718,2130696269,2130697358,7700,17490,2130704893],[0,1287,8712,3025,2860,2130702143],[0,2130704717,2130700988,2130705828,2130704288,440],[0,1716,2420,55,550],[0,2130705146,2130705707,0,2130706378],[0,715,132],[0,2130706147,2130706422],[0,78],[0,2130706420],[0,1]],
    [[0,0,0,0,2130705608,2130705399],[0,0,0,2130699833,2130701923,3958],[0,0,0,2130683333,7590,33132,2130700749],[0,0,2130660233,92400,84920,2130635351,3630],[0,0,2130648683,272580,2130684488,2130398213,71929,2130705563],[0,2130660233,427812,2130150053,2130188993,462880,2130670793],[0,2130683333,401940,2129407289,138600,1299375,2130342663,6996],[2130699833,227040,2129187377,1915452,1409100,2129181833,147840],[2130705608,70950,2129709503,3200736,2129865593,2127795833,987525,2130681793],[9130,2130360263,2559480,2126799761,2128927733,2869020,2130364553],[2130706279,2130660453,1010460,2126505863,2263800,3628548,2129107913,49665],[1848,139150,2128751183,4466880,672672,2127501077,485100],[2130706420,2130696269,2130425108,2618550,2127865133,2128307729,1593438,2130643733],[168,33880,399300,2128261133,609840,2075304,2130272153],[0,2130705432,2130630203,2130299873,1540440,641520,2129748245,50820],[0,3640,121968,297660,2130134213,2130014753,240240],[0,2130697424,2130564137,2130552158,41250,316470,2130680561],[0,16016,121968,54450,77550,2130631193],[0,2130685412,2130630203,2130694333,2130663533,7590],[0,20592,33880,1430,10230],[0,2130691418,2130696269,2130706378,2130705443],[0,8008,1848],[0,2130703430,2130706279],[0,728],[0,2130706342],[],[0,1]],
    [[0,0,0,0,2130706213,2130706147],[0,0,0,2130704673,2130705113,1066],[0,0,0,2130700273,1430,9108,2130704938],[0,0,2130694113,22880,24750,2130687457,935],[0,0,2130691033,69300,2420,2130622107,18768,2130706213],[0,2130694113,109648,2130577733,2130554193,122738,2130697313],[0,2130700273,103180,2130390425,2130697358,355080,2130612185,1760],[2130704673,58080,2130332829,422400,428175,2130304273,37576],[2130706213,17930,2130462233,745668,2130620633,2129907503,254100,2130700273],[2200,2130623603,598048,2129873909,2130112433,754050,2130620193],[2130706367,2130696533,228635,2129778209,355740,1011912,2130298058,12320],[726,26400,2130289038,912384,355740,2129864801,121275],[2130706421,2130702803,2130660233,524700,2130214865,2130005117,403920,2130691033],[144,10890,55440,2130252353,0,547932,2130599073],[2130706432,2130705641,2130684653,2130660233,255090,226512,2130465577,12320],[13,2640,30492,26400,2130636143,2130518817,58520],[2130706355,2130700493,2130675941,2130696533,2130690703,78936,2130700273],[286,9504,21780,2200,24310,2130688481],[2130705718,2130695345,2130695543,2130706213,2130695708,1760],[1287,9504,3630,0,2365],[2130704717,2130700493,2130705707,0,2130706213],[1716,2640,66],[2130705146,2130705641],[715,144],[2130706147,2130706421],[78],[2130706420],[1]],
    [[0,0,0,0,2130702913,2130701703],[0,0,0,2130678273,2130683993,17696],[0,0,0,2130607873,17930,152592,2130681532],[0,0,2130509313,355520,427020,2130388729,15620],[0,0,2130460033,1094940,116600,2129277225,314592,2130702748],[0,2130509313,1743280,2128766033,2128027713,2072708,2130553313],[0,2130607873,1646260,2125761185,2130123158,6097520,2129115767,29600],[2130678273,929280,2124786057,6278448,7761600,2123847713,634480],[2130702913,287870,2126807153,11631312,2130521633,2116752878,4323000,2130602329],[35640,2129373233,9495904,2118274937,2119341233,13019160,2129240353],[2130705443,2130543633,3683405,2116155809,4010160,18110400,2123689808,209440],[10956,442200,2123994453,13863168,7826280,2115933521,2079000],[2130706265,2130651257,2129914433,8378865,2124016673,2117635529,7029792,2130442708],[2016,166980,979440,2123583713,2129420225,9851688,2128846113],[2130706420,2130695345,2130368843,2129856353,3811170,4599936,2126439709,212960],[168,36960,479160,514800,2129878793,2127197697,1028720],[2130705432,2130623273,2130218561,2130495233,2130240913,1435632,2130598633],[3640,133056,357192,55000,491920,2130384353],[2130697424,2130551201,2130521303,2130698513,2130502658,31328],[16016,133056,65340,440,43780],[2130685412,2130623273,2130691913,0,2130702418],[20592,36960,1716],[2130691418,2130695345,2130706367],[8008,2016],[2130703430,2130706265],[728],[2130706342],[],[1]]]
private def bands55_14 := Fast.bands [(0,31,25),(1,32,23),(2,33,21),(3,34,19),(4,35,17),(5,36,15),(6,37,13),(7,38,11),(8,39,9),(9,40,7),(10,41,5),(11,42,3),(12,43,1)]
private theorem vec_55_14_0 : Fast.vectorOK 55 14 b55_14 0 bands55_14 = true := by decide +kernel
private theorem vec_55_14_1 : Fast.vectorOK 55 14 b55_14 1 bands55_14 = true := by decide +kernel
private theorem vec_55_14_2 : Fast.vectorOK 55 14 b55_14 2 bands55_14 = true := by decide +kernel
private theorem vec_55_14_3 : Fast.vectorOK 55 14 b55_14 3 bands55_14 = true := by decide +kernel
private theorem vec_55_14_4 : Fast.vectorOK 55 14 b55_14 4 bands55_14 = true := by decide +kernel
private theorem vec_55_14_5 : Fast.vectorOK 55 14 b55_14 5 bands55_14 = true := by decide +kernel
private theorem vec_55_14_6 : Fast.vectorOK 55 14 b55_14 6 bands55_14 = true := by decide +kernel
private theorem vec_55_14_7 : Fast.vectorOK 55 14 b55_14 7 bands55_14 = true := by decide +kernel
theorem cut_55_14 : (CJ0.blockMatrix source 55 ((14 : ℤ) - 28)).rank ≤ 157 :=
  Fast.cell (z := b55_14) bands55_14 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7].all (fun j => Fast.vectorOK 55 14 b55_14 j bands55_14) = true
    simp [vec_55_14_0, vec_55_14_1, vec_55_14_2, vec_55_14_3, vec_55_14_4, vec_55_14_5, vec_55_14_6, vec_55_14_7])
private def b57_14 : CJ1.Block where
  bank := .leftLow
  cap := 142
  free := [(10,2),(11,0)]
  vectors := [
    [[944957174,331847916,888300225,750704927,1916221579,1149347048,795370621,1105747930,83952433,1112225986,524503171,1589258640,816903934,1579113511,1915176420,2108748982,258070462,1970593917,854188782,477296319,895810755,1330918836,1007557703],[1246453146,772962828,1420470966,165924122,2096309428,819519105,1626985588,862741042,987336146,2055704215,672208936,974506827,197115439,1708693012,1023220758,95857640,1317076892,1448686406,893333334,363175547,1023281493],[1547949118,611085796,728446653,354106147,1171586574,1985030723,1086697178,1845986684,968237830,1191392392,1580300517,1613592326,980268295,789080908,990221009,1621297754,465688518,1008257889,1347646402],[1849445090,1976923253,1847421635,588827821,60705170,522064462,1280929687,1918702846,1653483936,1299298377,619096192,745081665,750639848,1714350466,486748729,308625529,1752895865],[20234629,609062333,1420470962,1068388508,831644296,710244307,267158210,1178011222,1422248647,691663718,1581618971,1521274594,1648419438,1453492683,987279010],[321730601,768915902,352082550,785103684,1817070520,273174453,441162354,1946843290,1342893301,426602894,1731370097,1571362377,714653365],[623226573,325777527,1677450748,1786717803,1252524191,1309185887,1552032305,1315456002,974280226,1714018651,462715916],[924722545,1410353641,2039650606,653578565,914605732,236749241,1762463383,26457317,1421201138],[1226218517,1891937811,212463607,1282875514,1236336201,1499389009,341985157],[1527714489,1770530037,1361790533,2104401440,683930718],[1829210461,1046130319,1]],
    [[157830099,1104810396,1736122883,394445615,1103314646,538829613,1793084756,552604365,1105880333,35976418,1732614194,1581134245,1976245799,1003030416,122427713,884742188,749279687,561047190,697140535,1345081245,255973557,921533657,1966582721],[1499386002,78914748,2130699289,552295677,1261398580,2119641317,866259244,451120652,1644512932,896405550,1656515675,1983604156,304178973,1561570203,717654410,794414552,449711694,2045496752,1509208961,1432113762,1777621868],[710235472,631320160,710229399,789058926,235726617,701325155,409633006,561564260,1552625309,1379045668,1193218044,1933623661,1800267959,1455721223,1855017541,1235052297,1675263536,1974496766,788013823],[2051791375,631320199,1499380922,946905363,1656393724,1886888715,186898790,1361294018,1805085813,2126177193,1691984416,890639662,1559634094,940500311,332481969,1649554442,1739329119],[1262640845,78914865,2130702268,1893900676,1183074370,2125190307,435193453,1669950576,1005039748,672743839,1961871315,765844459,1737425753,1434558055,345818022],[473490315,1104810591,236741847,1262593374,1735627773,2126498152,1075951086,701300149,1066343451,526109363,1458683715,1121315093,1876298862],[1815046218,1578300944,1972873801,1972840519,1025519518,1575181988,1793821529,983139714,900852928,1858022652,1652229475],[1025895688,1499385924,710233674,1578275561,394307505,708014289,1721013432,702581184,1706172466],[236745158,868065531,473489175,789134070,867889299,235255365,1725833884],[1578301061,1815046198,1025895147,1341547303,1341455913],[789150531,78915059],[1]]]
private def bands57_14 := Fast.bands [(29,29,1),(30,30,2),(31,31,3),(32,32,4),(33,33,5),(34,34,6),(35,35,7),(36,36,8),(37,37,9),(38,38,10),(39,39,11),(40,40,12),(41,41,13),(42,42,13),(43,43,13),(44,45,12),(45,47,11),(46,49,9),(47,51,7),(48,53,5),(49,55,3),(50,57,1)]
private theorem vec_57_14_0 : Fast.vectorOK 57 14 b57_14 0 bands57_14 = true := by decide +kernel
private theorem vec_57_14_1 : Fast.vectorOK 57 14 b57_14 1 bands57_14 = true := by decide +kernel
theorem cut_57_14 : (CJ0.blockMatrix source 57 ((14 : ℤ) - 28)).rank ≤ 142 :=
  Fast.cell (z := b57_14) bands57_14 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 57 14 b57_14 j bands57_14) = true
    simp [vec_57_14_0, vec_57_14_1])
private def b58_13 : CJ1.Block where
  bank := .leftLow
  cap := 140
  free := [(10,0),(10,1),(10,2),(11,0)]
  vectors := [
    [[913161443,1826394539,1523718775,28058765,326236400,862647427,1265902030,1100008609,136460417,1496878345,271848658,1935199135,613940070,1822132097,832801880,1723602446,796956305,1844001618,641359334,1892185489,176323562,1012042903,818983592],[1521934430,60111,914571330,630584006,1467074072,123373147,1828365613,1658320252,146276333,185639893,1790410296,630650330,1803700904,1081311477,478886809,1246015319,1225575324,1187513702,1830763129,1163359925,808471057],[1217547545,608820562,1523025151,929765913,187104885,143842586,331197105,1340144398,1002695114,298401716,2047634203,338857668,614110579,736040944,772753265,701626624,222750178,528524719,1937853487],[788,36209,822756,621099673,745737823,594838199,1708645229,76438654,815123859,657486626,790826229,1578831770,1954925398,1468595129,1402476599,1322397073,1588770469],[592,913186668,304986029,8862045,97304130,237167435,1800322418,569517554,193128933,1417312951,244935786,1875918568,352339919,319446581,291470714],[1217546957,1826338689,913577622,614884348,1588442710,574001109,1957241002,24713181,1205603294,1613057813,1170777432,1414203214,84297146],[1521933450,1217559022,1217820254,1525912583,43142416,371631585,514879575,1673125291,1228350189,884494138,338497936],[913160071,1826327283,1522096711,2380421,25927785,225008082,1616676412,426928249,1153385615],[1521933253,3789,913243413,610007923,1231288796,122397054,904503132],[1217546563,608774589,1521963280,913629497,5602610],[1]],
    [[608773188,1217542727,304295679,2129276788,2114078633,1978083333,979311713,1181906072,120849647,1700486186,2034873270,1704844955,392605526,1867340414,522696292,682567085,1404655272,1401028806,1715383458,1118491173,972869963,1376349738,94388096],[304386569,2130703374,608701417,1825209090,1509220499,2015813429,1276850477,1635795673,1053422865,1967285726,1307037742,408479639,1551417186,1655226348,1844500571,1191173860,525225240,705774266,971195667,1006235788,2121867695],[1521933115,1826317395,304331087,607928126,2121178499,1741441224,2117322195,1316935315,970329511,963014823,307908959,1747374709,263169810,1591710677,159924418,571820236,1305893281,566772594,130289194],[2130706393,2130704594,2130664620,1825692915,1819348779,243077324,1991085331,1539780799,512791760,1412797751,900277181,1215605039,1080661634,316020496,1829530151,31195196,316342381],[2130706403,608771909,913129473,2130256118,2125756763,261308834,1821699317,253328282,194139957,676222034,953726171,314809086,12989637,970896090,1819120917],[1521933145,1217545577,608752093,1826009584,301005359,2101482128,1922289862,1479655011,726314766,1253069952,1974631318,77879158,1406302516],[304386619,1521932536,1521919319,304184865,2128514207,2111784154,1995759361,1009997406,603663672,259619802,1639723403],[608773258,1217546157,304378382,2130585896,2129389144,2119241603,2048137271,1017281609,380398784],[304386629,2130706244,608769070,1826257345,1521234175,2124454343,2084365281],[1521933165,1826319735,304385130,608749458,2130419393],[0,1]],
    [[1902416460,1141449970,684872200,532712380,416185,3821335,28837837,183920259,2076914641,1675474958,544440619,1545877351,2095916870,1816419229,548690469,1322997988,2115679598,1979823614,897289754,2050808417,48010519,1300199088,1630274944],[1750223143,1065353293,837065039,913187697,1826638077,2877622,21394071,438863651,881362177,1027445525,1936321237,1846531058,370006512,1412930139,73420120,1297285506,597529853,321191277,310720511,1399008434,725827680],[1826319801,913159960,1217547923,304407790,532915239,1447963337,1385336595,553327674,1202738688,677837945,1259386141,1238454407,238694799,1329046969,238189291,2029399840,79079970,1970771824,1383058701],[1,46,1065354263,913175599,1446011189,1219083725,1228685075,68309241,1959655944,1677106640,650771229,951344116,887820747,1564722813,1447011846,923038992,884565017],[532676609,1902416492,989257320,532687892,1598153946,1751304166,540436055,1645198449,1541246782,149420752,909249988,1425730054,1238745073,682154735,314703653],[1293643192,1674126507,837063772,913167680,1750308028,1066087549,1603270783,336085877,89511943,1518824245,1624085781,1356231563,1390495873],[152193317,760966599,1826320147,1217551601,532731745,533153059,3400827,933744436,412007709,796955233,775745090],[1369739850,608773276,152193524,3036,532709849,289706,2088294,1839088500,1589325458],[684869925,532676613,1902416564,1445838091,760984345,1065512317,1066533012],[228289975,1978513118,1750223180,304387249,1065360659],[0,0,1]],
    [[1521933235,913163217,1826399004,1244670,14481600,133047600,1005200280,29409861,1302020752,424289960,396414781,1511551691,113550284,1465712978,194663763,930669020,1240434553,1528629095,95593505,1536259330,282757119,777501169,1715106899],[1826319855,2628,1521994873,305340935,619708018,99002304,737536032,1908447201,1537595592,1751634030,1361740223,1575871677,1875158391,901850405,392128872,1304787832,393089641,1921346263,1911573090,90830791,1089673274],[608773310,304388663,1826366706,1522647835,8075070,376539677,2052767791,261553078,419549547,912426082,634024698,583178988,188074249,1678792343,1717877820,254018433,1478796897,1460634166,108302284],[33,1518,34575,304906499,310190174,1877604996,69059908,172160287,1610310140,1832896832,1974028644,742831419,657298859,1266745898,1326957641,1376502247,14517754],[24,1521934255,1217571026,364410,4031280,1861662630,255547710,1565596890,370969586,975372903,83922272,1162523527,805540104,1416369002,188525292],[608773283,913160637,1521949615,304629859,1828998669,23413500,168913030,424153322,281246072,277127282,723007177,329585138,65601045],[1826319810,608773726,608783506,1826471430,1675710,14713998,106710864,960367703,741471117,634373151,514472484],[1521933172,913160151,1826325471,85320,959400,8577036,63317202,1004559574,1218609768],[1826319802,108,1521935725,304426989,609248398,4438824,34148244],[608773267,304386659,1826320524,1521946315,175110],[],[1]]]
private def bands58_13 := Fast.bands [(30,30,1),(31,31,2),(32,32,3),(33,33,4),(34,34,5),(35,35,6),(36,36,7),(37,37,8),(38,38,9),(39,39,10),(40,40,11),(41,41,12),(42,42,13),(43,43,13),(44,45,12),(45,47,11),(46,49,10),(47,51,8),(48,53,6),(49,55,4),(50,57,2)]
private theorem vec_58_13_0 : Fast.vectorOK 58 13 b58_13 0 bands58_13 = true := by decide +kernel
private theorem vec_58_13_1 : Fast.vectorOK 58 13 b58_13 1 bands58_13 = true := by decide +kernel
private theorem vec_58_13_2 : Fast.vectorOK 58 13 b58_13 2 bands58_13 = true := by decide +kernel
private theorem vec_58_13_3 : Fast.vectorOK 58 13 b58_13 3 bands58_13 = true := by decide +kernel
theorem cut_58_13 : (CJ0.blockMatrix source 58 ((13 : ℤ) - 28)).rank ≤ 140 :=
  Fast.cell (z := b58_13) bands58_13 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 58 13 b58_13 j bands58_13) = true
    simp [vec_58_13_0, vec_58_13_1, vec_58_13_2, vec_58_13_3])
private def b60_12 : CJ1.Block where
  bank := .leftLow
  cap := 130
  free := [(10,0),(10,1)]
  vectors := [
    [[1065353165,2130703818,1597964481,1064282004,519718252,2007355793,1168570608,69512449,505391011,748274889,1304841279,2101532709,1233523647,1014720717,1931670298,1902125974,1403682378,813574060,1183872910,542812715,973759955,300815976],[532676562,532674302,532620002,531764902,2119868858,2029316858,1353386358,1371225624,887425083,230138133,671149497,1512520076,2118654812,1807072546,1882433097,2107791272,1599730760,1690816175,838114023,512206565],[2130706392,2130704425,532628184,2129939877,2121747763,2048286669,1509221156,312982534,1876724179,1681833517,1649462067,1546461652,1286440758,586684398,856825001,1647281931,1859972823,400292233],[1598029789,532674888,2130665651,2130071463,2123404278,2064578420,1639774607,1190466988,1601986193,361831452,1535086141,1447323628,1248123044,126314483,1634540124,1635734294],[1065353186,2130704990,1597996161,1064837039,526827047,2078481161,1215695529,837628437,817229780,1904420209,1779715787,1085212536,154311727,768354666],[532676583,532675432,1598002771,1597620396,528093197,492231206,1305316731,1944022709,775780958,1585883901,1885637091,1056081368],[2130706413,2130705513,532655672,2130392438,1061866024,2100162458,1378622271,803643443,1636468397,873035705],[1598029810,532675934,1065337921,1065124048,530131277,1575732723,1970656004,1164876854],[1065353207,2130705994,1598019709,1065198954,530933442,2115206137],[532676604,532676394,532671227,532587997],[1]],
    [[1598029826,1065353280,1331693108,1598055856,1864683107,2998800,1088745939,153723605,868313250,19049859,2121188288,931567577,64970764,1144156424,472747601,1539417885,1322947698,1486183725,233078267,1765602583,1234721248,658279601],[1864368130,1864368185,1864369507,1864390332,1065617204,1067823184,1084289634,1187654854,146225173,624998690,744831435,1909638091,1091380966,440045726,1056201869,382768282,986788302,592613195,1231835276,971120879],[1,49,1864369311,18718,218785,2012822,1080528835,96388446,526141077,374727267,1473582784,1055478640,221820853,419576614,1458773508,132105220,1823887955,23444572],[266338305,1864368171,999,15557,1065532122,1066973095,12021801,75163011,936486050,1359309320,1427390410,1065101050,36331943,1835690705,1123491455,847021992],[532676609,1065353252,1331692349,532689310,1864512037,1284228,1341086897,1655936022,1105610970,349705511,164088251,1120915834,1705831647,922595987],[799014913,1864368158,266338974,1331701655,799128288,1865367637,273563320,1375682117,1561680380,1313693631,1803248771,846128813],[1065353217,23,1864368652,1065361054,532763522,1066113091,271785313,32871135,170173575,766411360],[1331691521,1864368146,532676996,1598035619,799079063,266898277,1069357871,1089429626],[1598029825,1065353228,1331691784,1598033813,1864412865,394912],[1864368129,1864368135,799015062,799017316],[0,1]]]
private def bands60_12 := Fast.bands [(32,32,1),(33,33,2),(34,34,3),(35,35,4),(36,36,5),(37,37,6),(38,38,7),(39,39,8),(40,40,9),(41,41,10),(42,42,11),(43,43,12),(44,44,13),(45,46,12),(46,48,11),(47,50,10),(48,52,9),(49,54,7),(50,56,5),(51,58,3),(52,60,1)]
private theorem vec_60_12_0 : Fast.vectorOK 60 12 b60_12 0 bands60_12 = true := by decide +kernel
private theorem vec_60_12_1 : Fast.vectorOK 60 12 b60_12 1 bands60_12 = true := by decide +kernel
theorem cut_60_12 : (CJ0.blockMatrix source 60 ((12 : ℤ) - 28)).rank ≤ 130 :=
  Fast.cell (z := b60_12) bands60_12 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 60 12 b60_12 j bands60_12) = true
    simp [vec_60_12_0, vec_60_12_1])
private def b61_11 : CJ1.Block where
  bank := .leftLow
  cap := 128
  free := [(9,2),(9,3),(10,0),(10,1)]
  vectors := [
    [[67377699,517368064,1504365540,2027672343,2091282855,674857000,2022119331,280472793,831455158,273338980,711065882,987299802,794379645,1287311430,233571994,85015949,477533163,1260828881,2066575999,1366811505,1891268042,640031712],[2049732337,212708066,1022448865,81374234,1663863853,213600327,374975219,1217202331,722559483,1036603224,2053967626,1774868385,1555972760,822969590,1244653267,1010248389,417409124,396254261,113303873,1006097174],[1127916784,73964393,2039076668,157615504,1792283397,626698085,588970019,308939642,888179971,1079476712,2102101871,830267927,1408009313,1775109558,611593916,347188421,909001740,141306385],[1563343906,290821886,50457652,535394493,854844193,1797225466,538031548,376177502,1018817788,1897868762,2022234844,1455627605,374460514,771467079,1585347208,173277905],[1225307270,1052965386,826963003,61132495,155894196,1474831407,344522323,527209721,2099492558,1974755968,269647046,2077542690,1748667568,1237620891],[113806876,419373301,1236768493,1621898472,464385442,1371657920,1064821284,2127159626,512309286,1318335024,1678653117,1060304420],[359549157,710436905,2030093078,703688737,1865421541,1065313006,532352111,1595825521,1052508082,1000229229],[1962534113,2115841039,1447079599,1648890266,532674532,213048937,603516597,1277130537],[661348878,563857678,1609914081,1953147515,1598028997,1882114061],[717406318,505584529,1]],
    [[1850523544,2035261887,363984188,824621722,1124349690,1037360738,563744155,90209842,1811031326,1997612677,190671064,656244524,445203219,1875621510,1366739908,1539347694,1106566258,114200793,531296060,1742906320,70297147,544079609],[275639966,997759702,1133033070,2082363888,655726406,1223094487,820195846,1145730842,42369273,836779458,1224543979,638692635,977487305,1175145546,211064241,1956501011,1303798916,1066922812,78808556,7422097],[1755851618,1811463039,1070474535,1856437044,833914087,2062076406,1116424750,1828158754,312520042,1090116224,1654799397,597032377,712168949,807939877,1627276598,1131285497,227807695,147835688],[2029745634,1703205507,2120509142,1496208025,1469922796,1141021326,1197601279,1945186714,802426143,549671820,447875811,2000294965,516284984,169450621,755171804,935716090],[1097322014,30527148,1120138067,420074775,1289932004,885483000,1317779205,856493505,1752527872,1913866217,967296724,216455138,86894400,83007526],[1089287191,412380870,452695268,1786523408,948262888,1489868099,266378626,1446102890,1922957518,1225096017,1022444800,1043097355],[2005641165,75600282,1655728186,1119533805,729824687,799018068,1464885730,437723659,1713141549,1184350028],[1715677503,508431859,1159584879,502462407,1464860848,905552002,1944284165,334925602],[219396205,1068415643,940946187,1464860678,133169230,2050805805],[1778210137,1113091676,0,1]],
    [[399507621,399515783,399715278,402923994,441127669,800211954,511905710,1586040336,1084726446,1230648548,1676777981,2029225284,1590858536,1054988099,955771803,1949637008,1113894433,821036214,434292839,868992050,2129342549,267434829],[1065353348,6534,1065513724,2599170,2028749745,296437995,1253416576,443757034,2129648108,72816344,1127222003,2002943857,1210192509,1806707631,1420350346,713759034,764588502,566840501,121858529,1155796886],[1811100570,2024176096,346360410,934109988,22827777,1066472167,697716072,1587239310,768073242,1974608855,1570158500,1991673231,1995516660,819032028,768942426,245691095,1452370051,129337069],[506042854,1970907118,1997624805,1380267,1614208811,1641795554,1045532483,1096463880,1348236612,1537605180,792902741,1357351721,218026439,498346896,975695572,845685383],[1411593066,1731201548,1731259616,134115970,543684161,1486539184,1173943761,1682437525,898824408,1049373778,745643427,606566223,1711637273,1060887869],[266338340,1065354901,39386,1065964522,672927502,597933341,1829303780,1626497616,912270327,1721269093,542577900,1540191970],[1331691542,1864369125,1997560494,666206293,270533161,1903311697,1232049539,499818704,227829538,1402819147],[346239806,1757833302,612589691,532858947,934347596,1991500271,509448132,1740941835],[1571395998,506042947,1997541296,932249626,666671836,461256315],[745747252,8],[1]],
    [[815255049,18405297,815250173,1282890914,623727992,1585393893,588297002,251624147,1624475293,516595595,1213676384,812899565,1361935989,2100955775,185866772,275358903,1350902145,1902436516,1718311427,1954160395,208583943,631510655],[1740943058,1818895581,389759579,1801511554,1113337624,720578537,1773055853,1874346164,1099576101,1596592652,23387442,1061558243,1467679467,1850806445,2032774832,306744459,1185703085,85437505,1681332150,480157109],[217401345,1712360295,380882556,117965891,882921838,933824098,2068185131,2116561838,1439219104,1006343334,946077475,87725623,631890923,1587702601,1189860306,1508952757,1037398262,681952671],[506042776,654369306,646355487,207840687,1684256890,344604620,1269234110,82500744,870950884,2041117616,728979599,1596904568,669243839,1958529161,438487965,1825633723],[476160918,1731198914,1263481454,1570939958,376505406,2058106877,1212471378,812824436,1998037000,472822902,856511585,869933335,1040650590,1154820301],[127755771,1637006120,398423805,285811431,1601104741,1934240188,1319687904,455384033,1566467105,730060530,952814925,2054437172],[1591533768,1327360791,698325453,717805166,110328807,1863410836,924881447,618407733,1597270291,11758710],[606082043,1757832794,768483144,1658654982,932129226,1970389335,1762691514,612394107],[1432813462,1753285563,1564466756,1642417780,665824220,1873030377],[1941021592,138582532],[0,1]]]
private def bands61_11 := Fast.bands [(33,33,1),(34,34,2),(35,35,3),(36,36,4),(37,37,5),(38,38,6),(39,39,7),(40,40,8),(41,41,9),(42,42,10),(43,43,11),(44,44,12),(45,46,12),(46,48,11),(47,50,10),(48,52,9),(49,54,8),(50,56,6),(51,58,4),(52,60,2)]
private theorem vec_61_11_0 : Fast.vectorOK 61 11 b61_11 0 bands61_11 = true := by decide +kernel
private theorem vec_61_11_1 : Fast.vectorOK 61 11 b61_11 1 bands61_11 = true := by decide +kernel
private theorem vec_61_11_2 : Fast.vectorOK 61 11 b61_11 2 bands61_11 = true := by decide +kernel
private theorem vec_61_11_3 : Fast.vectorOK 61 11 b61_11 3 bands61_11 = true := by decide +kernel
theorem cut_61_11 : (CJ0.blockMatrix source 61 ((11 : ℤ) - 28)).rank ≤ 128 :=
  Fast.cell (z := b61_11) bands61_11 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 61 11 b61_11 j bands61_11) = true
    simp [vec_61_11_0, vec_61_11_1, vec_61_11_2, vec_61_11_3])
end Koala6978.ScalarCore

end

-- merged module: ScalarBlocks6978C
section
set_option Elab.async true
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Koala6978.ScalarCore
private def b16_51 : CJ1.Block where
  bank := .leftLow
  cap := 140
  free := [(13,0)]
  vectors := [
    [[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands16_51 := Fast.bands [(0,0,13),(1,1,13),(2,2,13),(3,3,13),(4,4,13),(5,5,12),(6,6,11),(7,7,10),(8,8,9),(9,9,8),(10,10,7),(11,11,6),(12,12,5),(13,13,4),(14,14,3),(15,15,2),(16,16,1)]
private theorem vec_16_51_0 : Fast.vectorOK 16 51 b16_51 0 bands16_51 = true := by decide +kernel
theorem cut_16_51 : (CJ0.blockMatrix source 16 ((51 : ℤ) - 28)).rank ≤ 140 :=
  Fast.cell (z := b16_51) bands16_51 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 16 51 b16_51 j bands16_51) = true
    simp [vec_16_51_0])
private def b18_48 : CJ1.Block where
  bank := .leftLow
  cap := 163
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,14],[0,0,0,0,13],[0,0,0,0,12],[0,0,0,0,11],[0,0,0,0,10],[0,0,0,0,9],[0,0,0,0,8],[0,0,0,0,7],[0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands18_48 := Fast.bands [(0,0,11),(1,1,12),(2,2,13),(3,3,13),(4,4,13),(5,5,13),(6,6,13),(7,7,12),(8,8,11),(9,9,10),(10,10,9),(11,11,8),(12,12,7),(13,13,6),(14,14,5),(15,15,4),(16,16,3),(17,17,2),(18,18,1)]
private theorem vec_18_48_0 : Fast.vectorOK 18 48 b18_48 0 bands18_48 = true := by decide +kernel
private theorem vec_18_48_1 : Fast.vectorOK 18 48 b18_48 1 bands18_48 = true := by decide +kernel
theorem cut_18_48 : (CJ0.blockMatrix source 18 ((48 : ℤ) - 28)).rank ≤ 163 :=
  Fast.cell (z := b18_48) bands18_48 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 18 48 b18_48 j bands18_48) = true
    simp [vec_18_48_0, vec_18_48_1])
private def b20_46 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,14],[0,0,0,0,0,0,13],[0,0,0,0,0,0,12],[0,0,0,0,0,0,11],[0,0,0,0,0,0,10],[0,0,0,0,0,0,9],[0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands20_46 := Fast.bands [(0,0,9),(1,1,10),(2,2,11),(3,3,12),(4,4,13),(5,5,13),(6,6,13),(7,7,13),(8,8,13),(9,9,12),(10,10,11),(11,11,10),(12,12,9),(13,13,8),(14,14,7),(15,15,6),(16,16,5),(17,17,4),(18,18,3),(19,19,2),(20,20,1)]
private theorem vec_20_46_0 : Fast.vectorOK 20 46 b20_46 0 bands20_46 = true := by decide +kernel
private theorem vec_20_46_1 : Fast.vectorOK 20 46 b20_46 1 bands20_46 = true := by decide +kernel
theorem cut_20_46 : (CJ0.blockMatrix source 20 ((46 : ℤ) - 28)).rank ≤ 180 :=
  Fast.cell (z := b20_46) bands20_46 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 20 46 b20_46 j bands20_46) = true
    simp [vec_20_46_0, vec_20_46_1])
private def b22_44 : CJ1.Block where
  bank := .leftLow
  cap := 193
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands22_44 := Fast.bands [(0,0,7),(1,1,8),(2,2,9),(3,3,10),(4,4,11),(5,5,12),(6,6,13),(7,7,13),(8,8,13),(9,9,13),(10,10,13),(11,11,12),(12,12,11),(13,13,10),(14,14,9),(15,15,8),(16,16,7),(17,17,6),(18,18,5),(19,19,4),(20,20,3),(21,21,2),(22,22,1)]
private theorem vec_22_44_0 : Fast.vectorOK 22 44 b22_44 0 bands22_44 = true := by decide +kernel
private theorem vec_22_44_1 : Fast.vectorOK 22 44 b22_44 1 bands22_44 = true := by decide +kernel
theorem cut_22_44 : (CJ0.blockMatrix source 22 ((44 : ℤ) - 28)).rank ≤ 193 :=
  Fast.cell (z := b22_44) bands22_44 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 22 44 b22_44 j bands22_44) = true
    simp [vec_22_44_0, vec_22_44_1])
private def b24_42 : CJ1.Block where
  bank := .leftLow
  cap := 202
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands24_42 := Fast.bands [(0,0,5),(1,1,6),(2,2,7),(3,3,8),(4,4,9),(5,5,10),(6,6,11),(7,7,12),(8,8,13),(9,9,13),(10,10,13),(11,11,13),(12,12,13),(13,13,12),(14,14,11),(15,15,10),(16,16,9),(17,17,8),(18,18,7),(19,19,6),(20,20,5),(21,21,4),(22,22,3),(23,23,2),(24,24,1)]
private theorem vec_24_42_0 : Fast.vectorOK 24 42 b24_42 0 bands24_42 = true := by decide +kernel
private theorem vec_24_42_1 : Fast.vectorOK 24 42 b24_42 1 bands24_42 = true := by decide +kernel
theorem cut_24_42 : (CJ0.blockMatrix source 24 ((42 : ℤ) - 28)).rank ≤ 202 :=
  Fast.cell (z := b24_42) bands24_42 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 24 42 b24_42 j bands24_42) = true
    simp [vec_24_42_0, vec_24_42_1])
private def b26_40 : CJ1.Block where
  bank := .leftLow
  cap := 207
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands26_40 := Fast.bands [(0,0,3),(1,1,4),(2,2,5),(3,3,6),(4,4,7),(5,5,8),(6,6,9),(7,7,10),(8,8,11),(9,9,12),(10,10,13),(11,11,13),(12,12,13),(13,13,13),(14,14,13),(15,15,12),(16,16,11),(17,17,10),(18,18,9),(19,19,8),(20,20,7),(21,21,6),(22,22,5),(23,23,4),(24,24,3),(25,25,2),(26,26,1)]
private theorem vec_26_40_0 : Fast.vectorOK 26 40 b26_40 0 bands26_40 = true := by decide +kernel
private theorem vec_26_40_1 : Fast.vectorOK 26 40 b26_40 1 bands26_40 = true := by decide +kernel
theorem cut_26_40 : (CJ0.blockMatrix source 26 ((40 : ℤ) - 28)).rank ≤ 207 :=
  Fast.cell (z := b26_40) bands26_40 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 26 40 b26_40 j bands26_40) = true
    simp [vec_26_40_0, vec_26_40_1])
private def b28_39 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands28_39 := Fast.bands [(0,0,1),(1,1,2),(2,2,3),(3,3,4),(4,4,5),(5,5,6),(6,6,7),(7,7,8),(8,8,9),(9,9,10),(10,10,11),(11,11,12),(12,12,13),(13,13,13),(14,14,13),(15,15,13),(16,16,13),(17,17,12),(18,18,11),(19,19,10),(20,20,9),(21,21,8),(22,22,7),(23,23,6),(24,24,5),(25,25,4),(26,26,3),(27,27,2),(28,28,1)]
private theorem vec_28_39_0 : Fast.vectorOK 28 39 b28_39 0 bands28_39 = true := by decide +kernel
theorem cut_28_39 : (CJ0.blockMatrix source 28 ((39 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b28_39) bands28_39 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 28 39 b28_39 j bands28_39) = true
    simp [vec_28_39_0])
private def b29_38 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands29_38 := Fast.bands [(1,1,1),(2,2,2),(3,3,3),(4,4,4),(5,5,5),(6,6,6),(7,7,7),(8,8,8),(9,9,9),(10,10,10),(11,11,11),(12,12,12),(13,13,13),(14,14,13),(15,15,13),(16,16,13),(17,17,13),(18,18,12),(19,19,11),(20,20,10),(21,21,9),(22,22,8),(23,23,7),(24,24,6),(25,25,5),(26,26,4),(27,27,3),(28,28,2),(29,29,1)]
private theorem vec_29_38_0 : Fast.vectorOK 29 38 b29_38 0 bands29_38 = true := by decide +kernel
theorem cut_29_38 : (CJ0.blockMatrix source 29 ((38 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b29_38) bands29_38 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 29 38 b29_38 j bands29_38) = true
    simp [vec_29_38_0])
private def b31_35 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands31_35 := Fast.bands [(3,3,1),(4,4,2),(5,5,3),(6,6,4),(7,7,5),(8,8,6),(9,9,7),(10,10,8),(11,11,9),(12,12,10),(13,13,11),(14,14,12),(15,15,13),(16,16,13),(17,17,13),(18,18,13),(19,19,13),(20,20,12),(21,21,11),(22,22,10),(23,23,9),(24,24,8),(25,25,7),(26,26,6),(27,27,5),(28,28,4),(29,29,3),(30,30,2),(31,31,1)]
private theorem vec_31_35_0 : Fast.vectorOK 31 35 b31_35 0 bands31_35 = true := by decide +kernel
private theorem vec_31_35_1 : Fast.vectorOK 31 35 b31_35 1 bands31_35 = true := by decide +kernel
theorem cut_31_35 : (CJ0.blockMatrix source 31 ((35 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b31_35) bands31_35 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 31 35 b31_35 j bands31_35) = true
    simp [vec_31_35_0, vec_31_35_1])
private def b33_34 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands33_34 := Fast.bands [(5,5,1),(6,6,2),(7,7,3),(8,8,4),(9,9,5),(10,10,6),(11,11,7),(12,12,8),(13,13,9),(14,14,10),(15,15,11),(16,16,12),(17,17,13),(18,18,13),(19,19,13),(20,20,13),(21,21,13),(22,22,12),(23,23,11),(24,24,10),(25,25,9),(26,26,8),(27,27,7),(28,28,6),(29,29,5),(30,30,4),(31,31,3),(32,32,2),(33,33,1)]
private theorem vec_33_34_0 : Fast.vectorOK 33 34 b33_34 0 bands33_34 = true := by decide +kernel
theorem cut_33_34 : (CJ0.blockMatrix source 33 ((34 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b33_34) bands33_34 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 33 34 b33_34 j bands33_34) = true
    simp [vec_33_34_0])
private def b35_31 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands35_31 := Fast.bands [(7,7,1),(8,8,2),(9,9,3),(10,10,4),(11,11,5),(12,12,6),(13,13,7),(14,14,8),(15,15,9),(16,16,10),(17,17,11),(18,18,12),(19,19,13),(20,20,13),(21,21,13),(22,22,13),(23,23,13),(24,24,12),(25,25,11),(26,26,10),(27,27,9),(28,28,8),(29,29,7),(30,30,6),(31,31,5),(32,32,4),(33,33,3),(34,34,2),(35,35,1)]
private theorem vec_35_31_0 : Fast.vectorOK 35 31 b35_31 0 bands35_31 = true := by decide +kernel
private theorem vec_35_31_1 : Fast.vectorOK 35 31 b35_31 1 bands35_31 = true := by decide +kernel
theorem cut_35_31 : (CJ0.blockMatrix source 35 ((31 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b35_31) bands35_31 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 35 31 b35_31 j bands35_31) = true
    simp [vec_35_31_0, vec_35_31_1])
private def b37_30 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands37_30 := Fast.bands [(9,9,1),(10,10,2),(11,11,3),(12,12,4),(13,13,5),(14,14,6),(15,15,7),(16,16,8),(17,17,9),(18,18,10),(19,19,11),(20,20,12),(21,21,13),(22,22,13),(23,23,13),(24,24,13),(25,25,13),(26,26,12),(27,27,11),(28,28,10),(29,29,9),(30,30,8),(31,31,7),(32,32,6),(33,33,5),(34,34,4),(35,35,3),(36,36,2),(37,37,1)]
private theorem vec_37_30_0 : Fast.vectorOK 37 30 b37_30 0 bands37_30 = true := by decide +kernel
theorem cut_37_30 : (CJ0.blockMatrix source 37 ((30 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b37_30) bands37_30 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 37 30 b37_30 j bands37_30) = true
    simp [vec_37_30_0])
private def b39_27 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands39_27 := Fast.bands [(11,11,1),(12,12,2),(13,13,3),(14,14,4),(15,15,5),(16,16,6),(17,17,7),(18,18,8),(19,19,9),(20,20,10),(21,21,11),(22,22,12),(23,23,13),(24,24,13),(25,25,13),(26,26,13),(27,27,13),(28,28,12),(29,29,11),(30,30,10),(31,31,9),(32,32,8),(33,33,7),(34,34,6),(35,35,5),(36,36,4),(37,37,3),(38,38,2)]
private theorem vec_39_27_0 : Fast.vectorOK 39 27 b39_27 0 bands39_27 = true := by decide +kernel
private theorem vec_39_27_1 : Fast.vectorOK 39 27 b39_27 1 bands39_27 = true := by decide +kernel
theorem cut_39_27 : (CJ0.blockMatrix source 39 ((27 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b39_27) bands39_27 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 39 27 b39_27 j bands39_27) = true
    simp [vec_39_27_0, vec_39_27_1])
private def b41_26 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands41_26 := Fast.bands [(13,13,1),(14,14,2),(15,15,3),(16,16,4),(17,17,5),(18,18,6),(19,19,7),(20,20,8),(21,21,9),(22,22,10),(23,23,11),(24,24,12),(25,25,13),(26,26,13),(27,27,13),(28,28,13),(29,29,13),(30,30,12),(31,31,11),(32,32,10),(33,33,9),(34,34,8),(35,35,7),(36,36,6),(37,37,5),(38,38,4),(39,39,3),(40,41,1)]
private theorem vec_41_26_0 : Fast.vectorOK 41 26 b41_26 0 bands41_26 = true := by decide +kernel
theorem cut_41_26 : (CJ0.blockMatrix source 41 ((26 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b41_26) bands41_26 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 41 26 b41_26 j bands41_26) = true
    simp [vec_41_26_0])
private def b43_24 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands43_24 := Fast.bands [(15,15,1),(16,16,2),(17,17,3),(18,18,4),(19,19,5),(20,20,6),(21,21,7),(22,22,8),(23,23,9),(24,24,10),(25,25,11),(26,26,12),(27,27,13),(28,28,13),(29,29,13),(30,30,13),(31,31,13),(32,32,12),(33,33,11),(34,34,10),(35,35,9),(36,36,8),(37,37,7),(38,38,6),(39,39,5),(40,41,3),(41,43,1)]
private theorem vec_43_24_0 : Fast.vectorOK 43 24 b43_24 0 bands43_24 = true := by decide +kernel
theorem cut_43_24 : (CJ0.blockMatrix source 43 ((24 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b43_24) bands43_24 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 43 24 b43_24 j bands43_24) = true
    simp [vec_43_24_0])
private def b45_21 : CJ1.Block where
  bank := .rightHigh
  cap := 199
  free := [(23,0),(24,0),(25,0),(26,0),(27,0),(28,0)]
  vectors := [
    [[0,0,0,1,5,10,10,5,1],[0,0,0,7,26,30,0,2130706408,2130706415,2130706429],[0,0,21,35,2130706364,2130706223,2130706258,2130706394,15,6],[0,0,35,2130706377,2130706048,2130706069,175,420,199,20,2130706429],[0,35,2130706188,2130706013,735,1771,945,2130706293,2130706198,2130706388,1],[0,21,2130706083,420,2520,1225,2130704123,2130703913,2130705733,45,30],[7,2130706174,1435,1400,2130701463,2130699426,2130705278,2100,1050,115,2130706426],[1,2130706333,1431,2130703713,2130698283,1464,11165,6600,450,2130705933,2130706342],[2130706417,660,2130701834,325,17265,11616,2130700658,2130699008,2130704408,2130706363,21],[120,2130703773,9191,10790,2130689053,2130682233,2130700658,2750,1330,140],[2130705873,7280,2130695786,2130678548,1210,21780,11165,1309,2130706223,2130706398],[1820,2130692237,3003,37180,19800,2130699833,2130699426,2130704837,2130706328],[2130702065,20020,13013,2130678548,2130679758,2130701197,1225,469,35],[8008,2130686413,2130679406,7150,16940,6216,735,14],[2130694993,12870,28743,7865,2130702053,2130704003,2130706048,2130706412],[12870,2130703573,2130687414,2130696553,2130705303,200,35],[2130694993,2130702429,7371,5135,1175,120,7],[8008,5460,2130705614,2130705163,2130706133,2130706409],[2130702065,2130702793,2130705684,25,10,2130706432],[1820,1540,441,60,5],[2130705873,2130706013,2130706328,2130706423],[120,68,10],[2130706417,2130706428],[1]],
    [[0,0,0,16,81,164,166,84,17],[0,0,0,112,424,504,20,2130706029,2130706133,2130706365],[0,0,336,588,2130705369,2130703013,2130703493,2130705735,240,102],[0,0,560,2130705593,2130700217,2130700225,2520,6860,3376,360,2130706365],[0,560,2130702583,2130699377,11200,28952,16380,2130704613,2130702543,2130705653,17],[0,336,2130700889,6104,40656,22344,2130670705,2130664601,2130694085,604,516],[112,2130702317,22344,24500,2130629489,2130590009,2130682409,33012,17780,2074,2130706313],[16,2130704841,22536,2130665873,2130573433,12960,178024,112992,10440,2130698373,2130704841],[2130706178,10444,2130634955,2130703733,272315,203016,2130626045,2130584993,2130670838,2130704873,364],[1904,2130664653,139692,184340,2130448933,2130308585,2130595553,40040,22320,2520],[2130697593,113260,2130553007,2130254865,2130689251,339768,190652,26312,2130703409,2130705817],[28560,2130488397,21840,580008,350900,2130623801,2130593705,2130678433,2130704417],[2130638365,301756,234234,2130297453,2130267258,2130602945,15288,7672,630],[123760,2130414141,2130261989,71500,262240,106848,14504,448],[2130531401,174460,452166,154440,2130650433,2130667937,2130699713,2130706041],[194480,2130686413,2130421577,2130539201,2130680385,1776,504],[2130536263,2130628069,99918,80652,20725,2376,140],[116688,91364,2130703157,2130688973,2130701733,2130706025],[2130644553,2130649285,2130691355,2130705633,10,2130706409],[24752,22820,7392,1160,100],[2130699293,2130700693,2130704879,2130706277,1],[1360,788,108,2130706429],[2130706297,2130706405,6],[0,2130706429],[1]],
    [[0,0,0,136,696,1425,1459,747,153],[0,0,0,952,3664,4473,340,2130702978,2130703787,2130705821],[0,0,2856,5208,2130697725,2130676949,2130680333,2130699864,2025,918],[0,0,4760,2130699713,2130653261,2130650713,18960,59220,30265,3420,2130705821],[0,4760,2130674233,2130644063,90538,250118,149310,2130694883,2130672438,2130699278,153],[0,2856,2130659729,47390,347088,210882,2130414757,2130340151,2130591773,3931,4698],[952,2130671657,185388,222740,2130074753,2129687723,2130456491,272664,158760,19765,2130705344],[136,2130692961,188892,2130382889,2129561833,28944,1497034,1015872,117828,2130638333,2130691692],[2130704273,87913,2130114188,2130629408,2272865,1847010,2130129857,2129662709,2130377573,2130688838,3340],[16065,2130357021,1135053,1638690,2128685983,2127271793,2129617037,298760,196665,24000],[2130632177,939460,2129518568,2126858810,2130288103,2783484,1702316,271040,2130684869,2130700693],[238680,2128917597,15561,4779996,3206720,2130204833,2129760257,2130449161,2130686021],[2130140945,2436616,2140047,2127533120,2126932608,2129674787,86058,65086,6006],[1021020,2128409229,2126895626,293150,2118490,952560,147098,6244],[2129274353,1282996,3737019,1495065,2130355833,2130392393,2130645491,2130702555],[1575288,2130686413,2128455470,2129250641,2130424473,528,3402],[2129345073,2129971699,712881,654069,186415,24030,1484],[918918,780884,36855,2130585791,2130669483,2130702929],[2130229073,2130240877,2130562982,2130690308,2130704943,2130706133],[185640,177044,61803,10860,1000],[2130655025,2130664993,2130695030,2130705302,25],[9180,4868,459,2130706355],[2130705617,2130706405,81,2130706432],[0,2130706405,3],[0,2130706430],[1]],
    [[0,0,0,816,4216,8720,9025,4674,969],[0,0,0,5712,22304,27888,3050,2130685647,2130690017,2130702557],[0,0,17136,32368,2130656145,2130527534,2130543653,2130663189,11970,5814],[0,0,28560,2130668353,2130386001,2130356153,98840,359220,190570,22800,2130702557],[0,28560,2130516033,2130320033,516418,1518748,952110,2130662333,2130498003,2130660263,969],[0,17136,2130428449,260960,2086140,1377236,2129034169,2128457081,2129961353,15010,30096],[5712,2130498897,1088528,1408050,2127047281,2124458653,2128946213,1572774,993300,132316,2130699479],[816,2130625921,1119312,2128873849,2123786553,2130443537,8837444,6379824,886968,2130306413,2130610407],[2130693513,522928,2127232478,2129978563,13367465,11675400,2127886847,2124438281,2128584593,2130571013,21565],[95760,2128639851,6544158,10148840,2119515533,2109962413,2123375417,1504272,1207640,160750],[2130265538,5516812,2124153209,2107689595,2126806713,15962760,10572408,1911448,2130610694,2130668793],[1410864,2120300637,2130001715,27760616,20230100,2128862657,2125198777,2129063449,2130561521],[2127380825,13981996,13457808,2113302475,2108114468,2123741937,221438,377964,40306],[5969040,2117827749,2107861247,211640,11933240,5858580,1020068,55832],[2122392413,6772636,21724560,9728290,2129319483,2128956353,2130326781,2130679413],[9069840,524524,2118126723,2121965961,2128724993,2130613233,11956],[2122946681,2126057789,3613194,3675334,1136975,164328,11074],[5173168,4639544,490698,2130143001,2130514653,2130686789],[2128061063,2128039717,2129809145,2130567663,2130687293,2130703833],[1007760,976724,350406,65560,6500],[2130435113,2130489349,2130649481,2130701727,325],[46512,23228,810,2130705705],[2130702557,2130706405,432,2130706407],[0,2130706405,54],[0,2130706405,1],[0,2130706431],[1]],
    [[0,0,0,3876,20196,42160,44080,23085,4845],[0,0,0,27132,107304,137088,19200,2130607728,2130626063,2130687053],[0,0,81396,158508,2130476525,2129849129,2129906108,2130482898,55575,29070],[0,0,135660,2130535073,2129179901,2128974353,399105,1718100,945535,119700,2130687053],[0,135660,2129813933,2128821473,2332428,7276038,4768470,2130622433,2129700858,2130471308,4845],[0,81396,2129395529,1142400,9908640,7013538,2123145341,2119833101,2126905013,23845,152190],[27132,2129725397,5070828,6972000,2113918823,2100538295,2121192335,7109424,4883550,698155,2130671378],[3876,2130325361,5257692,2122447169,2097693683,2127615185,41144334,31424976,5072598,2128879133,2130212718],[2130645233,2464728,2114535053,2126200178,62205945,57734820,2120240747,2101172753,2119986353,2129901833,109915],[452200,2121014961,30000123,49329150,2081557433,2032149953,2092596977,5651184,5787180,849500],[2128631633,25709803,2101856870,2022036560,2106624683,72114570,51306024,10380216,2130458969,2130511568],[6613425,2082610413,2124333416,127664316,99470250,2127031553,2105730713,2122542977,2129896946],[2115186929,63866116,65987649,2054864810,2024524808,2094709241,2130295841,1666182,213606],[27713400,2073059949,2022831848,2125768643,52910880,27951840,5419218,373260],[2092334033,28691416,99952281,48629295,2127089933,2123222123,2128898711,2130557711],[41570100,4757116,2074784996,2089696841,2120340983,2129811473,2130703871],[2095434833,2107951701,14648517,16254459,5298375,844740,65226],[23279256,21687484,3212001,2128655171,2129971433,2130630977],[2118949233,2118591967,2126406368,2129935478,2130573323,2130688883],[4408950,4310084,1560069,289020,29250],[2129543633,2129783917,2130475412,2130695552,2925],[193800,92996,1161,2130702455],[2130690929,2130706405,783,2130706082],[0,2130706405,405],[0,2130706405,27],[0,2130706405],[0,2130706432],[1]],
    [[0,0,0,15504,81396,171360,180880,95760,20349],[0,0,0,108528,434112,565488,95200,2130312753,2130376061,2130625037],[0,0,325584,651168,2129821073,2127253529,2127405233,2129740587,215460,122094],[0,0,542640,2130055265,2124588881,2123532161,1320480,6895980,3933076,526680,2130625037],[0,542640,2127179273,2122995233,8876448,29276016,19972575,179340,2126645943,2129700953,20349],[0,325584,2125497089,4226880,39584160,29726928,2101997753,2086660361,2114504093,2130584073,646380],[108528,2126799425,19929168,28845600,2065791233,2008558253,2088411257,26814564,20065500,3089590,2130558005],[15504,2129187041,20820240,2099221889,1998372833,2111810969,160910904,129320928,23646168,2123828933,2128574709],[2130462245,9790368,2067183281,2109150353,243804435,238275576,2099845757,2014382225,2085616703,2126758853,470554],[1799280,2092382721,116239536,200704140,1948506653,1738108073,1967080817,16450896,22969800,3768660],[2122476393,101102848,2023025195,1699389365,2015689223,273679560,207480504,46222176,53676,2129859013],[26142480,1942934877,2095385861,494957736,407414700,3381840,2036480609,2097232097,2126919881],[2069598386,246774556,269832654,1851139145,1712521358,1977880529,2123477561,5808432,951111],[108636528,1911895869,1702893593,2091727493,197264760,110687472,23376528,2021880],[1981054073,103517596,387693306,200900700,2126185973,2104291793,2123803901,2130018521],[161164080,25920076,1920220157,1969750001,2086813913,2125638713,2130362201],[1994910773,2038113933,50550318,60575424,20387325,3409560,322476],[88884432,85176364,15305472,2124451541,2128402733,2130540617],[2086264217,2084202157,2113615919,2127401453,2130097223,2130608153],[16460080,16170644,5862780,1052520,81900],[2126433143,2127342037,2129894363,2130686777,20475],[697680,325556,1512,2130696605],[2130652169,2130706405,1134,2130703157],[0,2130706405,756],[0,2130706405,378],[0,2130706405],[0,2130706405],[],[1]]]
private def bands45_21 := Fast.bands [(0,18,28),(1,19,26),(2,20,24),(3,21,22),(4,22,20),(5,23,18),(6,24,16),(7,25,14),(8,26,12),(9,27,10),(10,28,8),(11,29,6),(12,30,4),(13,31,2)]
private theorem vec_45_21_0 : Fast.vectorOK 45 21 b45_21 0 bands45_21 = true := by decide +kernel
private theorem vec_45_21_1 : Fast.vectorOK 45 21 b45_21 1 bands45_21 = true := by decide +kernel
private theorem vec_45_21_2 : Fast.vectorOK 45 21 b45_21 2 bands45_21 = true := by decide +kernel
private theorem vec_45_21_3 : Fast.vectorOK 45 21 b45_21 3 bands45_21 = true := by decide +kernel
private theorem vec_45_21_4 : Fast.vectorOK 45 21 b45_21 4 bands45_21 = true := by decide +kernel
private theorem vec_45_21_5 : Fast.vectorOK 45 21 b45_21 5 bands45_21 = true := by decide +kernel
theorem cut_45_21 : (CJ0.blockMatrix source 45 ((21 : ℤ) - 28)).rank ≤ 199 :=
  Fast.cell (z := b45_21) bands45_21 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 45 21 b45_21 j bands45_21) = true
    simp [vec_45_21_0, vec_45_21_1, vec_45_21_2, vec_45_21_3, vec_45_21_4, vec_45_21_5])
private def b49_17 : CJ1.Block where
  bank := .rightHigh
  cap := 183
  free := [(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,0,1,1],[0,0,0,0,0,11,6,2130706429],[0,0,0,0,55,2130706422,2130706388,6],[0,0,0,0,165,2130706213,2130706268,100,2130706429],[0,0,0,330,2130705443,0,605,2130706328,1],[0,0,0,462,2130703925,1980,1540,2130705498,54],[0,0,462,2130702275,7722,0,2130702583,759,2130706422],[0,0,330,2130701681,16170,2130695345,2130699503,4620,2130706114],[0,165,2130702638,21780,2130671783,2772,13860,2130703353,55],[0,55,2130704343,19800,2130648353,41580,16632,2130692573,1100],[11,2130705674,12155,2130644723,98010,2130687029,2130675941,7920,2130706268],[1,2130706269,4851,2130663533,127050,2130601889,2130687029,26928,2130703958],[2130706417,1140,2130687414,102245,2130526748,60984,41580,2130692771,330],[120,2130701533,51051,2130533403,174240,0,2130671783,3828],[2130705873,14560,2130607334,212355,2130597533,2130673763,16170,2130705971],[1820,2130674765,143143,2130517673,32670,29040,2130702275],[2130702065,52052,2130550706,117975,9075,2130693365,462],[8008,2130640653,127413,2130659243,2130691913,3168],[2130694993,64350,2130629356,7865,6930,2130706103],[12870,2130657813,33033,2860,2130704783],[2130694993,28028,2130697424,2130704288,165],[8008,2130694421,1001,550],[2130702065,3640,231,2130706378],[1820,2130705733,2130706334],[2130705873,60,11],[120,4],[2130706417,2130706432],[1]],
    [[0,0,0,0,0,16,17],[0,0,0,0,0,176,108,2130706365],[0,0,0,0,880,2130706323,2130705653,102],[0,0,0,0,2640,2130703133,2130703397,1720,2130706365],[0,0,0,5280,2130691088,2130704893,10670,2130704633,17],[0,0,0,7392,2130667097,27720,29260,2130690153,924],[0,0,7392,2130640829,116424,13860,2130637133,13134,2130706245],[0,0,5280,2130631193,249480,2130557537,2130567833,81620,2130700933],[0,2640,2130646208,339768,2130193613,2130684257,256410,2130652533,946],[0,880,2130673213,310860,2129820713,554400,365904,2130456953,19140],[176,2130694355,191620,2129751743,1437480,2130590009,2130118769,140580,2130703573],[16,2130703821,76692,2130037193,1923900,2129295089,2130163121,497376,2130662873],[2130706178,18060,2130408135,1573000,2128076498,609840,859320,2130459329,5775],[1904,2130629293,792792,2128095253,2395800,365904,2130041153,68376],[2130697593,227500,2129186915,3114540,2129421413,2129922353,300300,2130698249],[28560,2130216125,2158156,2128063793,130680,595320,2130630665],[2130638365,796796,2128412999,1510080,390225,2130453785,8316],[123760,2129714013,1812096,2130234533,2130365213,59400],[2130531401,952380,2129671399,2130674973,143550,2130700361],[194480,2130005733,396396,108680,2130674093],[2130536263,388388,2130628355,2130654953,3135],[116688,2130550277,2130698425,11660],[2130644553,41860,9702,2130705333],[24752,2130700693,2130703925],[2130699293,2130706133,242],[1360,244],[2130706297,2130706405],[],[1]]]
private def bands49_17 := Fast.bands [(0,22,28),(1,23,26),(2,24,24),(3,25,22),(4,26,20),(5,27,18),(6,28,16),(7,29,14),(8,30,12),(9,31,10),(10,32,8),(11,33,6),(12,34,4),(13,35,2)]
private theorem vec_49_17_0 : Fast.vectorOK 49 17 b49_17 0 bands49_17 = true := by decide +kernel
private theorem vec_49_17_1 : Fast.vectorOK 49 17 b49_17 1 bands49_17 = true := by decide +kernel
theorem cut_49_17 : (CJ0.blockMatrix source 49 ((17 : ℤ) - 28)).rank ≤ 183 :=
  Fast.cell (z := b49_17) bands49_17 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 49 17 b49_17 j bands49_17) = true
    simp [vec_49_17_0, vec_49_17_1])
private def b49_19 : CJ1.Block where
  bank := .leftLow
  cap := 178
  free := [(11,2),(11,3),(12,0),(12,1)]
  vectors := [
    [[1953073177,1228258053,106370993,508938418,2130616090,182582645,1141045007,240902032,725736565,1307024995,708426191,1823036938,886543404,1904960824,1503651119,1402985856,573420810,633684435,1633666284,612007321,1255071387,263309210,1274108038,509042112,1424658771,1796356295],[1647942686,1453200674,387103089,633164744,2074402318,395209594,2056616725,1666199902,2105749857,1951721036,863819336,342074283,246211467,686357353,1663472817,800669533,1530684177,1680067688,2790582,339064245,1311600510,20802925,2075195524,653580539],[755313263,683010259,1243432370,2030726582,1939930385,453074547,2035826740,1884376836,1360906773,1344542160,1538804156,2111617707,1933060708,1159116662,513834529,2032221503,904623495,1489070322,80520721,1010416330,1301118576,145058012],[1405891341,680183604,552239755,1554658945,218657225,1731131475,1027259662,1936642537,283510771,1429796789,1951625605,986763366,1308491121,1026900488,756608099,8563593,313527907,1008749820,238136414,1383134080],[1468970487,1076511072,1188238303,1088261185,289185790,1195636613,1041017548,73320909,1252707134,616655164,1816562447,1928589255,483822058,509380011,1962417937,1432152104,203793656,1084664433],[944550701,1503783026,370441048,635847715,928465516,257842273,730311939,1283426374,2114608436,1258493433,1422370452,1674358642,840599144,1794657470,239593201,1869633505],[1963338416,1593789829,315693164,2067030896,1448279572,1059022057,1905279564,1519533172,1207285746,1787970748,177860947,2110012799,124019403,225860629],[263920766,978321844,1846552666,76765326,149954562,393598609,2130407658,1216062812,1211194080,382103892,530572198,1450295946],[107710617,1419875867,129877544,844575758,1012237711,2130677210,1420297034,1216670800,1213753056,2014939240],[1494707969,419535828,1722477227,210362791,913157906,811682664,507218025,912675157],[163499956,1870504956,1133341820,202924355,2130705685,2029237872],[375499444,1143160748,1]],
    [[1059662704,476998851,946298829,1380786969,532684832,704571880,1873369286,574158151,985974072,778994113,897796679,253913784,737590430,312030915,43859142,1002359260,1746341046,564997984,895880863,450750385,1935394094,914991216,1898412221,1462690474,870003629,1905444031],[1354704623,1837979774,2113997575,2094778743,1424252285,1775376097,1374557949,1479551708,320415126,527357191,178144095,1113788231,351144658,214333929,1573374209,1927837058,1442853525,917336498,1837318710,1458145924,2097763309,1493898229,2100311035,1260615851],[1450913338,1246501202,1904201755,342100717,1123490372,331758354,911366343,731062507,1337843036,1533509531,1313664921,1216617761,1802727704,1191725483,1212297518,630501613,1270752345,397045674,346341458,1375293496,2085165668,728376774],[1348288849,1429769180,431251619,144829489,83966360,881273446,1739551376,1244874727,1146937860,2010755922,957504939,328061332,732102170,1865463500,624698517,1428722933,1232820013,1974375790,1599398948,920223545],[1046831156,853576887,877901059,687324920,284974364,1458350839,355370780,1249759413,1837966716,1073975863,28897518,1137834722,148244298,447733739,306600135,1226824847,574563288,1417274849],[546540259,114423935,972491877,435268607,1581266794,691520750,727813970,456481546,1865860510,233887738,1959016794,2116281004,2043715578,1651844568,1635437222,81485048],[1978122591,1939516369,1511779517,1254702356,1462407041,986865397,902940074,1369964268,990213065,688433457,1990232869,214140260,1493956808,1614730469],[1080165286,533234502,2099520199,1877534490,352449835,1349660538,28305,1522073074,723514465,154411762,235564278,1667617108],[2114081210,753490812,1146470919,2020578322,1796417110,1065356047,16711,1522016668,456939081,762311945],[818457497,1066078478,131802315,112471329,1141450077,1369741347,989265689,608820223],[1454707013,2067497112,1472392234,1674126491,1065353299,760967252],[1892123325,92833460,0,1]],
    [[913160308,913176891,304734271,1526594649,46090539,358460212,153478679,698338754,326956642,137562292,936242192,818157287,1303258859,6232273,758697110,1888770898,97837029,562192386,218688534,2113122686,721065764,764215518,1201209987,1432599877,475905166,1563731712],[1978513456,913173719,456856401,3626265,35093089,267279000,1668810741,1479271214,1585686448,368209098,2056012005,1544432903,340170781,1423952533,627821069,354535301,1742475660,1368940418,1313651421,37236362,164413899,1170682711,1291357840,2067524592],[608773544,1826330829,215721,2768484,1852551834,1108921815,1502888149,102508928,1956161946,435622365,1130811337,715965221,2067580006,1368399997,1804785411,547597307,463668631,1228410941,1834123006,376165324,330731651,1972593190],[1065353438,304395236,608937792,1828386394,19184685,1357955518,843840426,1542554361,2129973362,27230480,1785479901,1211174570,523219269,2122363737,1021536083,1302074571,1196673714,1473731909,1382875000,1981725294],[1217546705,1521939687,121980,1500720,1535597277,706988794,2102343223,464058848,918833483,169617778,1275628071,916213889,1568242805,1919064205,1359991270,425215772,1639656466,2114849009],[1065353345,4764,456667188,1218599125,161609851,1588552861,1453460887,1913582169,1750312119,1717136462,1631375777,1494948564,1927891399,1577752858,660292071,127526710],[608773358,913163214,304446124,1827025284,1528151989,43453725,250531329,6879244,1212771493,1462183166,1343055861,170256990,323101081,1099939561],[1978513177,913162052,304424600,1522377319,1069229284,26898777,154432080,1057426871,1349391084,468321577,1160107558,388924444],[913159936,913161159,1521955099,254770,2219265,15443208,89227424,743275847,42318306,1789148017],[1674126501,1826320416,1065363909,124865,1827422886,921004069,350958075,2062340514],[6,304386838,608776855,1826363058,403744,1220638916],[152193317,1521933172],[1]],
    [[343662316,1649578678,1821400184,2027471503,2129358856,1226700900,208118475,2115633919,955550755,1707692790,1879525015,18138842,192001329,153176302,444476859,1774881961,576606660,1602494522,1745438898,22523345,351600507,1464456457,868461556,354134591,1962002827,1074846809],[1649579164,68732061,309287996,206091104,1992212505,1985403143,1119513110,1185826033,2412801,337353190,1578774861,1277205149,1855519051,970837784,1092529622,1399619729,1843118318,247374427,697540386,1986807755,1137149313,645642143,315482635,525354702],[1615212933,1134085358,1855770228,1649497740,1167680156,1643819937,1339398858,1398863865,875302660,468386170,1797527924,1069829456,734885975,1964499815,1288912920,197216396,852534660,1481368156,953847683,1163344975,1742635112,840783238],[240563623,343662074,1237179522,68671423,1717744980,1714165625,43829575,1110917598,857595554,1331178985,1413414852,2020049035,1701302248,1131766491,1593514964,770619881,885394774,1051125407,245750701,850681315],[1787044100,1718311446,103095077,1752633319,1924103526,203284709,1735482549,360978982,318437765,743004117,1774420213,1207888993,1823767234,1666551586,589909412,1485624020,730455335,1046535876],[1993241498,756056979,584223350,618560744,1649298110,1372663450,710140746,11891582,1889344037,1233616569,1311690948,2004784681,691097835,1501173810,1771808393,1982870006],[859155817,1477747910,1030985190,137443686,377841617,101795331,1573351240,2094174113,1976897063,1563583679,281036325,1017007347,924280441,1351079258],[515493490,1512114177,274928704,1168438399,721573314,961441537,2126056865,2108122817,2035833479,1781558733,994913313,974735682],[962254517,618592151,1890142123,446753162,343594210,2130235193,2127999421,2117464589,2074617653,1922680153],[68732465,687324636,1409015204,1855772636,2130672025,2130464081,2129279997,2123533113],[2096340200,1477748003,1237184261,2130705025,2130693541,2130609237],[652958423,618592190],[0,1]]]
private def bands49_19 := Fast.bands [(21,21,1),(22,22,2),(23,23,3),(24,24,4),(25,25,5),(26,26,6),(27,27,7),(28,28,8),(29,29,9),(30,30,10),(31,31,11),(32,32,12),(33,33,13),(34,34,13),(35,35,13),(36,36,13),(37,37,13),(38,38,12),(39,39,11),(40,40,10),(41,42,8),(42,44,6),(43,46,4),(44,48,2)]
private theorem vec_49_19_0 : Fast.vectorOK 49 19 b49_19 0 bands49_19 = true := by decide +kernel
private theorem vec_49_19_1 : Fast.vectorOK 49 19 b49_19 1 bands49_19 = true := by decide +kernel
private theorem vec_49_19_2 : Fast.vectorOK 49 19 b49_19 2 bands49_19 = true := by decide +kernel
private theorem vec_49_19_3 : Fast.vectorOK 49 19 b49_19 3 bands49_19 = true := by decide +kernel
theorem cut_49_19 : (CJ0.blockMatrix source 49 ((19 : ℤ) - 28)).rank ≤ 178 :=
  Fast.cell (z := b49_19) bands49_19 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 49 19 b49_19 j bands49_19) = true
    simp [vec_49_19_0, vec_49_19_1, vec_49_19_2, vec_49_19_3])
private def b50_18 : CJ1.Block where
  bank := .leftLow
  cap := 176
  free := [(11,0),(11,1),(11,2),(11,3),(12,0),(12,1)]
  vectors := [
    [[426058704,1701144318,782444429,1193509205,498840137,1289941458,1382119678,1826891004,237409640,43276393,2033692446,1744383655,1040194444,1669424749,2110653560,1130640270,143592585,1347955484,344903460,889737405,85836600,637608845,1195521880,2110050597,147934962,812848069],[1065289400,1062766407,2078990186,1450561275,1475264240,1082666897,1895050216,751851627,1555914035,372393568,1519264224,1170612280,417448751,1138380371,291726944,1802152561,1533795569,2004293093,530568586,1273578767,1648826916,513469081,433080265,516348446],[1065305096,2128797671,1667187238,370308566,508468421,1436980913,971111392,1119426805,1888424370,1874819693,180861206,1043473876,1385198486,1082434981,176430905,547523769,1148741808,753199827,1746216123,42916886,1061561320,1257407383],[1278388638,2129339051,2104467395,520303548,1144993442,1986233813,904130873,521246216,2019449428,1803409936,1246601776,838471918,1945638847,1336509210,967267927,1651602809,1246189897,1758348581,341423413,1724722000],[426116439,1277479403,834509324,1909814657,942699945,2105470156,866702572,1338022559,136514303,607539844,1312816686,1017789628,373526437,1196766919,532369119,2122502529,153533983,1039381998],[1491477778,638589065,840773442,1989952476,1061756680,1590947271,2018377842,517932640,496150299,248954000,373184227,1480834251,188559737,472031001,1871282070,392671897],[1065342635,2130319857,2123678912,2045909759,2005805363,1761029267,1470617600,894988686,1398613104,604803713,1199800548,1423533085,1099342699,1478220711],[2130700289,2130485782,1700606371,804957401,428256743,1225928722,1110461433,1099257602,818292474,252567829,47652030,1316048507],[1278420720,2130595191,2128726390,828673550,1918672457,1028534718,1459786373,1640961111,2086946788,1299313972],[1491493207,213025051,851470037,2120928665,762994262,1045671544,605006655,1245730966],[1491494163,1704553110,852063770,2127984417,1252355347,647431034],[1]],
    [[1278431661,323016,858874904,1793008904,1303868845,1334212487,364554097,584489652,1354356149,123800819,411419743,1491637183,1009727200,300930835,183707887,1438870883,2036531898,1414954454,1878343177,316162557,1277401883,1905506053,608456228,102934709,56076628,1019076774],[6017,243804,4872754,64071427,1049839867,1386038844,502021786,418304038,452457917,749667659,401386387,838245835,109920937,91941163,1169482636,1423734777,11987355,610041131,774543617,222646928,1029559333,1517683739,143315815,278493913],[4527,179506,429655603,1749875956,1285230388,1139957539,1172106759,1965120885,1229819952,191242619,1525767241,1366405654,742045725,1653943995,2106425634,1400312801,400967285,544651156,147103917,1956258782,852406807,1545834461],[852285878,1704693409,854743502,883418922,292335996,468242774,1384227552,1437331749,383252067,562081749,1880250665,387555148,1065999657,373807938,488509367,2001318401,2073544704,580154741,1600745316,28190527],[2324,88320,853944642,20660696,1895468680,972486531,2069424909,1271993409,1548204630,591610356,1819161719,565424227,67408513,1192564995,757275060,366652551,677660231,933376926],[1278425418,58030,853355090,1717687675,545741168,439886663,1778582002,428556182,786868732,376209773,1679959205,908150844,1242761269,648865619,843720187,215990193],[981,35850,652092,7874896,497176558,1362656888,909587341,513317929,1931842117,402356166,2082652265,2054875224,244184868,1574324641],[566,20343,426506675,1708939240,891536462,281501661,1678494048,874831446,765774717,224048266,1258006680,1822893349],[852282860,1704575324,852464084,854451638,19527564,1845673252,2129458167,1838767698,184312802,1855697916],[117,4128,852356384,891331,1712734204,1765068772,376226048,1586512187],[1278423890,1074,852302196,1704810596,428505301,444821469],[0,1]],
    [[1065352738,426121480,1384555054,1273002974,585419863,1709437970,483686794,573642620,1560505194,561610295,368498651,855412668,1180930550,200634643,1650272214,2023959851,1823355161,1454565051,1028785100,2062351727,838442413,829932677,1793467832,901661142,1297943915,362709739],[1065352848,2130691506,2130408159,2126784940,1240251779,558790174,273965673,713167445,1979003956,696021010,867823454,556003056,853534433,1395234705,1185544666,734690889,589536525,1467933674,1740902007,374743717,1319106116,1738095468,616551496,1128005248],[1598029548,2130695462,212855889,423372550,1891178871,1930808965,886730804,1539601825,701092128,297130940,1028887734,2077002687,1820226155,481479683,1099348675,45822713,969192652,166727106,71119278,232764166,1715822315,1728688765],[426141085,1278416037,1704415063,850383562,2112873549,1145840193,891691308,887741416,595148494,1625512440,2038442864,2107118393,333549305,1238438733,801879057,863517388,594017265,211570816,341386450,763751969],[1704565005,852277200,1384858058,2129449121,414519596,1193237413,443139310,2037103412,2051275330,1567084209,995848874,874038784,99918913,671278099,1708737167,44613148,349695540,1979819654],[1065353122,426137767,852217506,1277627385,631948323,2078070714,1388992102,95696359,1836298296,1316530388,232869261,1848895964,1213690917,941159067,1419818323,1242959095],[532676549,2130704267,1065313795,2130229984,741445256,821339081,880799011,1192971218,123940813,1398634709,1565810408,636693501,1929205027,538191180],[2130706399,2130705210,1278401869,425877683,849913382,2113688579,2029063178,2038487310,683753395,1240144100,713375215,741336006],[1491494486,1278423252,106524461,852152507,1064179558,843781475,374749423,1012377015,504370498,1617315903],[639211923,852282329,852278192,2130653338,425652914,1700935252,1681918100,1583041476],[1598029823,426141224,1917634639,1278409376,1704424782,2129590945],[0,0,1]],
    [[1917635804,852283165,319618038,852444503,1919242575,1291007526,294097947,867351077,1434409806,445928176,1709243149,751372049,640726782,1620214649,467398364,446714457,918577090,162710442,1910678542,580208165,2007866349,231896287,603765902,562539622,1502494707,683592556],[11,1065353662,8901,117018,1139082,861041354,55419700,296761608,1372522437,240699009,1292657719,712136316,574999354,286027136,972997839,1288992408,1384820568,1281799429,1264816030,651368616,520274818,862542828,104386721,1145090215],[1598029833,327,1065359617,1278506380,1918424396,5959432,37095201,195592878,2063353664,1861295357,945753469,1949533947,676256845,732536182,770959721,133252078,2097577292,1131840821,647529340,424642501,648132271,1244595336],[6,852282806,426145753,852339093,530866,3948048,450355981,1404366591,992883577,109152799,1471734309,1731450831,1213797070,231747480,329465689,1514999718,851985401,937965780,1004743502,795578731],[1278423864,1704565306,319608969,37360,1278769314,854815904,334949889,505052896,1416852865,1802315668,527185520,872320587,1963563234,643349726,706041759,655319450,1779040850,961647956],[852282576,1917635894,852284502,852306194,852498113,1493057483,435519166,1752414982,1916284282,397935138,1147402372,749809065,26304866,1733399323,182421346,446195604],[532676610,64,1065354382,14097,1598157225,853199855,1070829901,27857781,123047496,478518040,1228941633,867838082,1535183535,2055865276],[1,36,648,1278431637,852352568,503496,3011652,15380937,494458969,1971950612,930766320,769884703],[1065353217,852282591,2024171430,852286397,1065387793,250971,1706085419,860167690,1740198146,141980124],[1278423860,639211937,852282701,1554,1278438201,1704672073,1279092871,1708163924],[319605965,852282575,1917635823,852282995,852286685,1704597988],[0,0,0,1]],
    [[1704550655,2130107417,413934349,688719094,1787556407,520424083,1862189420,11592287,322439702,38622976,757856652,607830802,1839924310,1994636609,934893781,1801540660,1521043560,677644218,429724893,557423711,1241136980,1300417433,32151688,749232333,1615593074,661193488],[2130695324,2130257072,2121738335,2012923139,132865233,146502867,1862565171,323510908,690854950,1447102326,1860525254,276375889,1525154980,839903100,1671330043,2043688421,588419583,1362190575,427204466,353122798,328591375,1112563776,742763329,1410144686],[2130698135,2130377951,1272001638,769562666,1766960022,426617823,1234972092,2059195280,1384386098,187672287,1048953017,854926144,1915649420,1184517125,157054925,1917500618,414853919,690184719,1988957799,1836007709,567178722,2098235661],[426135281,852049862,421681609,369758321,1601495141,1605944197,1872491581,1529626270,1218032264,209537520,278590728,1549073111,1453129965,1499433337,750756563,1660181943,1324958305,1470089734,1953622787,263687801],[2130702254,2130547841,423159421,2093652521,509844836,472454923,1839744592,1891492052,817870297,1528932437,1686299037,1986594910,80690814,1255334227,1297992907,2069013883,1628715920,1567839829],[1704562381,2130603554,424240597,829020782,1066224408,1444195540,1843754216,571708618,1667173658,466539567,1019144566,1429624204,809524985,308576427,1604232303,328982927],[2130704721,2130643895,2129568404,2116946321,1154060481,1661032032,1039244310,439430669,863720601,1514609538,376542450,30595526,837772749,916157212],[2130705467,2130671687,1277798649,844777808,358557241,1644040253,1346133730,424342260,1350392811,211250364,25411907,88984575],[426140812,852265682,425838805,422508289,2097809030,613043450,251876740,1818705790,680546854,1449829537],[2130706248,2130699860,426022807,2129262991,838928978,752418290,1503583233,1725316476],[1704565102,2130704831,426111580,851905370,1274737047,1248875607],[],[1]],
    [[1065353662,1704583556,746122318,857307305,1541304856,389790786,1443121637,443983185,1735344641,1431012601,662516117,673857265,1591488980,1201677520,1664709906,1552588375,2023484785,1628980632,713024550,1044311073,1610145073,1096312652,448433173,1151542344,1609417440,1770128462],[341,1065367006,275145,3613183,887422982,1548456018,1707908300,621378766,1812975592,533689054,2021350041,848894631,1139052025,601704288,1523758589,378359671,1869666814,802808076,2055050611,1283508017,1463510515,2037227101,398648189,1891489949],[1598030079,10062,1917832482,1707098452,237262271,182731998,1137261567,31304302,2096643054,364302992,256186867,1740712355,536998074,1849381380,1378982868,666259559,399375632,1141114518,2074868824,174977542,544823661,1741277551],[1704565330,852289686,426277585,1280147145,16177714,972576326,1164075325,857025047,1953140544,242659052,643044713,13392009,1282613371,500744656,438248550,429280126,1142001778,1149569446,1660315734,701255734],[426141414,1278428694,745838149,1129772,1715009947,928896638,1636224221,1964286626,1073977056,477201535,1311446958,1358876870,1841768433,98476914,1601836021,243351668,987412140,323122849],[84,639215055,1278481611,852989699,432596092,1112199379,707580166,1864586002,1690092217,166059860,1110069040,104521734,444886425,1933582890,1203929183,1014313564],[532676660,1891,1065387649,416694,323376141,1305615441,1228058182,829781832,1545337510,1132225553,1202704432,1445671056,1458235478,455384556],[29,1044,852301382,1704791269,1280463825,14717934,88341792,26793059,1168061986,1977136314,81895411,1771687348],[639211944,852283076,2024180137,1278532560,1066340395,1285624407,1748417170,1081034138,1466130043,2039237983],[426141292,213070836,1278427350,42735,1704962484,429127153,444976525,528326165],[1598029826,1704565192,213071498,852293538,426249487,874632],[],[0,1]]]
private def bands50_18 := Fast.bands [(22,22,1),(23,23,2),(24,24,3),(25,25,4),(26,26,5),(27,27,6),(28,28,7),(29,29,8),(30,30,9),(31,31,10),(32,32,11),(33,33,12),(34,34,13),(35,35,13),(36,36,13),(37,37,13),(38,38,13),(39,39,12),(40,40,11),(41,42,9),(42,44,7),(43,46,5),(44,48,3),(45,50,1)]
private theorem vec_50_18_0 : Fast.vectorOK 50 18 b50_18 0 bands50_18 = true := by decide +kernel
private theorem vec_50_18_1 : Fast.vectorOK 50 18 b50_18 1 bands50_18 = true := by decide +kernel
private theorem vec_50_18_2 : Fast.vectorOK 50 18 b50_18 2 bands50_18 = true := by decide +kernel
private theorem vec_50_18_3 : Fast.vectorOK 50 18 b50_18 3 bands50_18 = true := by decide +kernel
private theorem vec_50_18_4 : Fast.vectorOK 50 18 b50_18 4 bands50_18 = true := by decide +kernel
private theorem vec_50_18_5 : Fast.vectorOK 50 18 b50_18 5 bands50_18 = true := by decide +kernel
theorem cut_50_18 : (CJ0.blockMatrix source 50 ((18 : ℤ) - 28)).rank ≤ 176 :=
  Fast.cell (z := b50_18) bands50_18 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 50 18 b50_18 j bands50_18) = true
    simp [vec_50_18_0, vec_50_18_1, vec_50_18_2, vec_50_18_3, vec_50_18_4, vec_50_18_5])
private def b52_17 : CJ1.Block where
  bank := .leftLow
  cap := 165
  free := [(11,0),(11,1),(11,2),(12,0)]
  vectors := [
    [[2630,115698,2504590,35576010,373035300,949119547,1676426055,1882614745,1349073988,1083498343,136569670,1017194268,1549826548,19332789,1458475602,1741474151,453307790,978834937,1088398311,1965751775,974698997,1221913952,609902479,1328109338,572240976],[1420473148,94460,2003350,738127723,286812064,192609023,1946749671,1356057640,371706298,1084902710,1730991005,817896218,1047264678,1448654533,1468398053,855104,476382269,815100772,1085629875,44696705,1054738888,246281660,2018980216],[1795,75723,1573608,21481768,216731438,1723667470,600521919,235569847,394677325,1156401170,1426350755,248728344,19121246,1004920533,547369358,590378651,1918476944,1044471053,30869046,1605264157,1308802416],[1437,59368,1209292,16195928,160453090,1254123416,1661482985,1070589716,1767989634,1603253017,1428887848,1671732741,1531547308,283466299,1842365024,1756199969,1012951638,1239270312,1118911272],[1420472074,45276,904568,1432368062,115884860,891544836,1379366642,339374622,622326575,143130830,2034313209,644165292,323319324,2102523808,712368482,731390965,1357750269],[840,33328,653840,8458320,81165500,616047640,1719334931,1182409623,1252517521,2114977691,527269398,596788275,121432606,927224482,1887909250],[601,23405,451750,5762822,54648009,410660965,414139507,573872142,864673060,1330840592,1503956670,1958265977,961246321],[1420471357,15388,293178,3703708,34883563,261009840,1613576216,2067467757,2077312535,1809849695,1861669536],[242,9158,173242,2183518,20606040,155020824,965894916,848379338,2032272526],[122,4596,87298,1113840,10717140,82649784,529500972],[1420470997,1583,30940,710650391,4272100],[1]],
    [[2130706279,2130699658,2130559759,2128622798,2108855153,1950267812,908748773,1543731071,1915598431,1770310545,445232405,1542539931,590714003,461292377,890196183,68142598,1928931532,795201391,561638704,1175311878,840602946,1380434393,1684997143,1544521521,340297622],[1420470827,2130700904,2130589158,708602425,2113910676,1994621022,515781041,1317746919,1064238723,255989875,1598676573,2014054691,250407406,1034818778,1108492734,1500436112,868290854,1324701776,2032707472,396043927,348376616,641123471,1812641342],[2130706328,2130702003,2130614357,2129449199,2118018681,2029769394,1471450213,626642818,1915990240,777589186,1001034540,135453015,1677558744,1341809660,1522467608,173803661,1505435820,2058633512,76515512,200354042,351372880],[2130706349,2130702962,2130635713,2129758990,2121316654,2057284371,1659003565,1701611076,814104344,50699512,1871113440,1392962514,1325724012,1075581296,1383613792,1481105261,1671663728,1234935614,1647575607],[1420470890,2130703788,2130653569,1419775363,2123927493,2078524667,1800363693,362876551,366377900,459388812,1782479132,678157713,656947356,1548894729,1932184583,1283179436,557343318],[2130706384,2130704488,2130668254,2130212213,2125960523,2094657771,1905247303,937628261,945869334,1684620318,2001521734,969269762,703849401,2001268841,2121022047],[2130706398,2130705069,2130680083,2130369967,2127512476,2106680002,1981667621,1347676913,710746864,827715732,1740220720,1305883537,1286112279],[1420470932,2130705538,2130689357,2130490384,2128668436,2115435164,2036174023,1634536766,2013035383,1033220670,792770927],[2130706419,2130705902,2130696363,2130579190,2129502749,2121631850,2074066241,1830663998,758917817],[2130706426,2130706168,2130701374,2130641579,2130079898,2125859444,2099584958],[1420470953,2130706343,2130704649,710211281,2130455343],[0,1]],
    [[426141291,1704565340,4192,59562,624756,1709725198,461093527,199670328,981712446,2087581355,1540689850,681167852,1825343531,1950834724,812343311,824841844,1538247210,2067547844,542850416,2037062709,1297259034,27541358,121755351,1488238053,183796919],[1420470959,158,3352,284140878,1278904144,1708457558,1446354146,145214784,1553700233,1825164466,1258066333,642377055,404617182,2070572516,106146013,1924525798,696947708,2122068490,45467914,1468763624,1901072585,1972909904,866360356],[3,1704565273,2632,35948,1704928032,2887794,871149494,104052260,494248235,774252202,1148323377,6145638,414703032,198989553,1561556334,1209656747,925176840,37117840,1162092379,857972167,550271796],[426141289,1278423959,852284595,1704592242,268632,1280525159,1718069874,499452665,1195207098,1402873056,2093358106,1049896618,1100502379,1868572896,2101312862,1710062961,1481385630,1879757581,1515501905],[568188384,1704565222,1704566658,1420490854,194012,1706059252,861745242,902941878,233812176,233756203,814094364,935825193,1016691729,393446715,1952325194,377838110,1524864263],[426141288,1704565202,1092,14144,135902,1279456715,858745674,34216416,156249483,624248534,1353001994,1404516503,435424319,899024665,1903885963],[1,39,754,1704574782,1278515398,1705254227,4277052,22481940,1380404133,830830829,566865214,169539894,1733870551],[1420470956,1704565172,489,6194,1704623636,438672,1281141236,14269494,64678812,824519804,896564020],[426141287,1278423875,852282862,1704568802,34632,852543956,427773919,1713216664,1317978399],[1278423860,1704565154,1704565292,1872,18123,426281659,1279325499],[1846612242,1704565149,52,710236187,7378],[0,0,1]],
    [[143,6281,135795,1927005,20192865,166665807,1128517929,54404796,1873883303,2069486116,634190614,488170333,221029423,861752691,909768243,1916453252,1878727895,630696468,1461179646,1331943720,1225073394,1812695268,439755068,1265309766,2104341114],[710235596,5090,107825,1421971018,15419327,124910786,1540805346,399888614,1223160673,51864092,232373332,1944082279,1925450032,805265608,1658326925,1671736383,789569849,2067419842,1525218501,1518009799,1313610253,1064676628,927552447],[96,4044,83958,1145606,11558701,91977473,601154792,1187414711,865290687,1719327228,814355729,1153807086,1123363309,606631146,1324278824,2077651127,1258728007,966357262,855909512,1215802503,970293856],[76,3136,63840,855036,8476545,66338328,426781628,189591807,220982213,1975052340,1966566193,1810622303,826052890,1206627848,854452268,915489853,1801162944,1870416378,1548625092],[710235536,2359,47131,710855876,6052830,46674810,296174242,1589473158,965095566,680781384,255766845,506329637,714926919,1442400657,1168567212,803302014,1143621732],[43,1706,33505,434360,4180930,31856084,199979598,1062682920,611547629,379182913,1224726853,148430969,1056859764,1934448709,323568423],[30,1170,22650,290186,2766647,20919171,130504920,689811720,1016792584,1912693364,1723985732,790118615,1834741781],[710235497,744,14268,181716,1727271,13050492,81481918,431383296,1971520617,65253991,77999827],[11,421,8075,103341,990675,7568757,47856207,256660305,1187217372],[5,194,3801,49980,494445,3909150,25600113],[710235479,56,1190,1420488012,185045],[],[1]]]
private def bands52_17 := Fast.bands [(24,24,1),(25,25,2),(26,26,3),(27,27,4),(28,28,5),(29,29,6),(30,30,7),(31,31,8),(32,32,9),(33,33,10),(34,34,11),(35,35,12),(36,36,13),(37,37,13),(38,38,13),(39,39,13),(40,40,13),(41,41,12),(42,43,10),(43,45,8),(44,47,6),(45,49,4),(46,51,2)]
private theorem vec_52_17_0 : Fast.vectorOK 52 17 b52_17 0 bands52_17 = true := by decide +kernel
private theorem vec_52_17_1 : Fast.vectorOK 52 17 b52_17 1 bands52_17 = true := by decide +kernel
private theorem vec_52_17_2 : Fast.vectorOK 52 17 b52_17 2 bands52_17 = true := by decide +kernel
private theorem vec_52_17_3 : Fast.vectorOK 52 17 b52_17 3 bands52_17 = true := by decide +kernel
theorem cut_52_17 : (CJ0.blockMatrix source 52 ((17 : ℤ) - 28)).rank ≤ 165 :=
  Fast.cell (z := b52_17) bands52_17 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 52 17 b52_17 j bands52_17) = true
    simp [vec_52_17_0, vec_52_17_1, vec_52_17_2, vec_52_17_3])
private def b53_16 : CJ1.Block where
  bank := .leftLow
  cap := 163
  free := [(10,3),(10,4),(11,0),(11,1),(11,2),(12,0)]
  vectors := [
    [[1373794347,326092244,1722381141,1827849718,1259611119,1638653432,642981245,241154191,430097862,1520157754,695092115,905914529,1353579634,810853657,123271361,1345581929,961619496,1559603663,404720890,394823358,1512437054,2017763108,1477446825,314435785,542727082],[1312967815,660638173,1662271236,2094638356,1225133132,1605185399,137847498,1993657003,1228286713,1884314000,240077960,235309611,1545005264,1595420469,1163916021,329801021,2045052433,2080608872,356901219,1880942657,534244377,728725467,1078710568],[2083467456,520026027,1547060062,94745013,1611317111,94931704,1315949437,1955246376,911153447,141522238,1293790477,91591053,789758533,965268934,2122175059,153750588,1228795942,367759973,1967595961,2127756511,825865061],[692105434,2126218364,1330477370,1381421674,108437062,1838295527,2112734681,1166280324,162848979,553539676,1673992196,730799406,137473181,1363241267,1038698159,735094769,153371300,647070050,1764808107],[537813212,497571189,686171493,878936457,1945744787,1332589994,1626334643,1018014256,1878691625,1092486244,14638604,1360900086,1355243088,1632671892,1740369462,399589570,404540253],[758109387,494485418,1036427481,625634919,1747385233,534404834,1188597732,1627697437,1115553554,1256895481,1809985579,2061271727,436905158,1389519171,749763076],[490512556,1904461847,1188765937,21794329,116306923,708660758,502479173,707217773,629008147,739797950,387105215,839706122,786810804],[1003247749,1572807585,1495367585,1196399568,1321547601,273421979,1563332767,541598935,1017760162,577642469,81696717],[1433833563,1925461786,1620378539,1793657027,254761780,2073064272,350346968,40484871,647405373],[919788595,315463484,437922005,747723699,913159810,844510087,897609332],[729337875,1807190191,191522849,1]],
    [[987376251,1811861481,509787314,599993367,1632033716,1870255197,1942698188,2075893217,175246355,251339243,499209553,1769007709,1366964679,1454898568,1834439772,625629894,785631899,443814293,439348716,1403588409,12481174,1624530072,1518732338,1375931513,2027348285],[672792602,513424549,961251516,2127637206,61968039,525361633,1687394605,1239705823,1036978927,1466378711,1502285871,1228946677,1917451393,300531175,2097003770,494200999,1144022958,398424116,151250048,1776849227,2054344110,1978248998,775057247],[1493075485,14824767,292304786,1821440039,1077418453,665929477,1737358916,1044040148,132394684,694075230,634316740,977212506,1153527198,1156764462,1773458019,58738698,1275176774,349700889,1263600626,1422665194,575322356],[360202641,59567552,606001340,698552818,601789997,1195357195,342204678,1756219484,1230877976,1495610088,398122508,784019878,2041108905,1760444379,329927020,1429673985,1922962130,1178752812,96172731],[578271110,2089715192,785030529,2114198250,945923031,1435837576,2011538126,893747283,1998441540,1057200015,929874185,1219861049,411667599,1041297287,1158290441,2123372545,468632885],[1189965066,723061114,1833503610,2034124168,441296580,787478790,188230979,1951579563,706430443,594310818,1180354554,1892610980,759341580,372582256,1338290701],[1237968683,798781348,1565208352,584079855,1145446519,1045173010,1555667587,553320924,333911155,1889181362,14632785,1601478600,450307898],[1895672568,331783063,2076102240,785012393,1113544689,1632611757,1723999407,853978604,1624782410,1902550790,1939967390],[75054462,1166236732,171154215,866102336,1651278024,1792643321,1810779058,2085756787,199915641],[1210917838,452750400,1228957177,1462703037,304386645,677422279,1233090556],[84534004,1301901849,1105743993,0,1]],
    [[880771450,563139421,628246221,1748350058,1042328741,623585940,258972781,432860317,881011450,2054786220,1511219332,927413578,865125571,1996055567,1164123031,1184252612,1984534894,1175706801,1386792381,267649187,1820300221,1804568873,1204688309,170586026,1143841361],[518099731,427216012,1543195268,1761882381,411746689,1895474063,30972144,446748288,1958979730,2080904051,919984215,919836607,1986508221,972893566,581250852,516101167,1789019811,1939782027,2085997643,1719864828,1168527158,890550661,728405969],[634674741,835286709,1700016902,1030713070,457529330,1700527743,892947867,213730006,260660072,1619022556,530673489,872375198,1316593398,67481690,595790792,939961586,1637428735,1393462540,306443588,1581416765,1521805229],[1606122569,84083765,1208873375,1783905199,975451407,1118944383,874582957,1471497688,244085646,85876249,1728730691,1326217307,559235463,1857213133,699105993,684189266,1940705005,1195728426,709097833],[1677362871,1359954376,1358609043,1431980478,1493080338,1400336467,1580784934,1511296770,1713432150,764164077,1289654625,1455387377,1595581419,73652632,103503800,2051945656,1498604680],[1224021736,2085328516,1980891957,1044425346,952768178,1533524120,1793917337,239555546,2058647894,1552915521,1646419692,1203050627,806829791,101929522,1709232061],[621725253,310838236,945061887,2053262418,470864561,18883483,963977708,1001208200,1397487497,1634185516,2008623343,1039478822,1591425228],[246099511,1107436963,45097645,1836219451,1012999407,1341971256,846057430,396758419,737517792,1355379698,1760838027],[472770599,1651454469,233052243,963734427,609522777,219965479,1296495940,268553370,577383846],[1677364606,1878129036,1113900917,802732423,2127308558,62016854,2106039696],[2104801188,220194590,440389151],[1]],
    [[1262881152,854892204,816425433,1326967568,1103461547,704242645,1077687752,2041809154,541286358,425835007,27540308,1519244346,2029731832,603731137,804712157,425555118,1084219338,592197523,1058965337,2025467323,2109008979,130466629,347817035,705405501,1311420612],[492199992,1897573272,511924443,1526040577,424404725,1206131236,911176415,54961127,1161606962,882980298,1413597864,1791355656,2026586075,138758538,1649997243,645439194,639067307,2041017105,67923355,109716166,1155858360,2093789299,799348766],[1881368686,900217295,233354268,384927199,889973306,48479000,1386814369,403565888,208294238,894779862,844520488,1916081841,728951445,1729351543,1766515238,961056087,1551153099,80661993,798127494,2018853177,1790721851],[673536548,1891089793,1470262343,1724573317,1650746040,12282153,1877684952,876102999,553586397,1901905060,1665522262,307901904,2098899975,1686530794,1745847633,1011484954,1950179959,782031073,1274571283],[634678624,226675401,226760815,953207035,646403596,1834035717,1606754630,677765732,624923274,2125961154,250777319,835661102,124336023,433551144,1146165824,1611722449,806119451],[1269357094,1768035766,1243506240,1749315770,589818930,1465939652,1612289315,84685080,1230408886,1697932122,659196928,1061268576,872485911,305245573,2118289485],[2082134138,1573745217,259082785,39251084,1360610026,2089178946,347562086,750884964,330055848,61385370,283147981,2033147943,94172525],[446865503,945542229,362688358,1321360679,1951253537,124847500,1909816324,1913611931,663312630,1917544670,2100434964],[129526235,1036210124,647637109,1023335266,1017554925,414209421,721756263,1524355974,1922073719],[634678514,718870638,1910513395,336789030,215730,727178245,1463947040],[1466884520,848396787,1696793580],[0,1]],
    [[80137537,674497281,2025231944,1719913927,1435932064,784425726,1723638157,151206865,1614113987,132289106,349410446,387791643,1435283576,310302767,1864590109,655830612,575497389,490907764,1914773047,23544441,1329713704,2006892615,1751392024,755703006,237166941],[586750170,196393270,1882420883,1405683511,2005264387,288398749,834592644,1184239361,1895341939,1438980310,2039514640,292881711,1838120045,2046185016,1129397925,236731186,814594014,1900621970,1126384014,1623739183,748125929,17833098,879296372],[421245950,1477915720,81725968,1006142290,646968150,1235454618,972544940,81693796,255765591,1146822760,1507329469,319009223,1421833551,1102194616,465875093,2048261462,111347278,1908394721,968624416,1318988050,733499968],[1645842957,1733662990,979402775,651003833,1704362026,1912382604,1469388802,1046317510,428544208,1252448878,620435958,682084107,2093854958,249870870,162176501,1902628436,569702616,557584186,1313080185],[2061346405,582893284,394290387,533942678,1008176228,566492118,86854723,1791757155,1114013747,314950839,865287597,1638724828,580648779,1976316880,1108266097,170022561,611920302],[1599267941,49524651,1968579328,1469430149,16118620,390059707,1320039419,971095115,2049011168,2019884597,105087674,2080593283,1595714410,416306154,2089995711],[191119212,300722119,1567983002,427217934,1653228502,1781653153,1287748695,639790816,1513905260,1689162082,335709469,238309404,140593846],[2029824731,1777604128,1511799194,220827321,370870745,1590224349,2105779113,274028911,1569363118,922784356,1489733657],[654776846,933829664,1365200808,1389447597,249287282,1576146064,759053514,920260098,101572407],[258900070,889130424,1515765203,1841720806,1217539909,198118982,1187349589],[773706050,775778651,357884230],[0,0,1]],
    [[644392497,1845727805,792899220,1683972992,296201387,802700030,1996431103,512602918,1779191936,292393351,610361979,682008168,1908526432,149959689,1408222193,1470495086,716567110,1344337732,475868702,1957895108,1927339894,308429482,249809335,1791017518,315882180],[1256404043,77700489,1249607181,908705130,536971428,758960695,790624207,1371918262,29114057,1429821934,162635518,1063097387,1446428209,1009732273,1577788170,1536652267,399439049,1381731455,161617663,376994838,1250686706,2095680691,770541627],[260671274,1120391108,2052768446,579834688,37233701,523268846,533243978,1981327878,737276353,593874842,1055200456,491718817,1188893125,304224558,208606125,353028222,440523173,1532106747,1209594202,614316937,141151396],[485723173,790102696,220046556,134013382,1566797925,2017984891,1500547990,2103995284,1737634671,399936219,1588587816,65929784,2093059110,1577729997,1507873674,26321955,793583931,660261184,730416060],[498675857,634673819,634584676,1812123085,486370949,32697324,1162767058,920464301,250900660,298389588,1579347480,1828295011,356857242,1669638195,1839445114,1714727560,1861296016],[997351876,1541359276,1716166765,1547106888,1929236173,183406003,1344406048,8604088,714076809,758686263,223330083,1544195295,1857855670,1506771309,918230315],[548867347,1606123666,268736643,2117358522,1497011834,1413856911,1880835062,1130008155,493061689,1288937493,684050414,835635169,993937166],[1981751253,395054254,589329924,1690128615,768818933,658773895,718278426,1828742045,46560833,1828493240,2076617411],[1732413278,1075067404,139235186,369076444,1080803599,1988660717,1862624277,1459081112,1350770446],[498675972,1891082847,783632337,1308196419,2130509573,1176967580,213868391],[1109068318,427436547,854873084],[],[1]]]
private def bands53_16 := Fast.bands [(25,25,1),(26,26,2),(27,27,3),(28,28,4),(29,29,5),(30,30,6),(31,31,7),(32,32,8),(33,33,9),(34,34,10),(35,35,11),(36,36,12),(37,37,13),(38,38,13),(39,39,13),(40,40,13),(41,41,13),(42,43,11),(43,45,9),(44,47,7),(45,49,5),(46,51,3),(47,53,1)]
private theorem vec_53_16_0 : Fast.vectorOK 53 16 b53_16 0 bands53_16 = true := by decide +kernel
private theorem vec_53_16_1 : Fast.vectorOK 53 16 b53_16 1 bands53_16 = true := by decide +kernel
private theorem vec_53_16_2 : Fast.vectorOK 53 16 b53_16 2 bands53_16 = true := by decide +kernel
private theorem vec_53_16_3 : Fast.vectorOK 53 16 b53_16 3 bands53_16 = true := by decide +kernel
private theorem vec_53_16_4 : Fast.vectorOK 53 16 b53_16 4 bands53_16 = true := by decide +kernel
private theorem vec_53_16_5 : Fast.vectorOK 53 16 b53_16 5 bands53_16 = true := by decide +kernel
theorem cut_53_16 : (CJ0.blockMatrix source 53 ((16 : ℤ) - 28)).rank ≤ 163 :=
  Fast.cell (z := b53_16) bands53_16 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 53 16 b53_16 j bands53_16) = true
    simp [vec_53_16_0, vec_53_16_1, vec_53_16_2, vec_53_16_3, vec_53_16_4, vec_53_16_5])
private def b56_13 : CJ1.Block where
  bank := .rightHigh
  cap := 153
  free := [(22,3),(24,2),(26,1),(28,0)]
  vectors := [
    [[0,0,0,0,2130706432],[0,0,0,0,2130706424,4],[0,0,0,2130706397,45,2130706427],[0,0,0,2130706349,216,2130706343,4],[0,0,2130706307,588,2130705893,90,2130706432],[0,0,2130706307,1008,2130704669,720,2130706388],[0,2130706349,1134,2130702905,2940,2130705893,9],[0,2130706397,840,2130701897,7056,2130703493,216],[2130706424,396,2130702653,10584,2130697613,1764,2130706397],[2130706432,108,2130704453,10080,2130690557,7056,2130705845],[13,2130705839,5940,2130688793,15876,2130702905,84],[0,2130706355,1980,2130694553,21168,2130695849,1008],[0,286,2130701978,16632,2130688793,4536,2130706307],[0,0,2130705718,7128,2130689801,10080,2130705299],[0,0,1287,2130698117,11880,2130702653,126],[0,0,0,2130704717,7128,2130700493,840],[0,0,0,1716,2130701978,1980,2130706349],[0,0,0,2130705146,1980,2130706037],[0,0,0,715,2130705839,36],[0,0,0,2130706147,108],[0,0,0,78,2130706424],[0,0,0,2130706420],[0,0,0,1]],
    [[0,0,0,0,2130706423],[0,0,0,0,2130706343,39],[0,0,0,2130706073,440,2130706376],[0,0,0,2130705593,2115,2130705573,37],[0,0,2130705173,5760,2130701258,840,2130706424],[0,0,2130705173,9870,2130689513,6750,2130706023],[0,2130705593,11088,2130672623,27600,2130701483,80],[0,2130706073,8190,2130663089,66150,2130679433,1935],[2130706343,3840,2130670523,98784,2130625583,15840,2130706118],[2130706423,1035,2130687833,93240,2130561785,63210,2130701273],[120,2130700988,54000,2130547673,141120,2130675563,720],[2130706432,2130705773,17325,2130602033,185220,2130614705,8610],[13,2200,2130669308,141120,2130556493,38304,2130705383],[0,2130706355,2130701483,56430,2130570353,83160,2130697109],[0,286,7920,2130644063,93600,2130676193,1008],[0,0,2130705718,2130697193,50490,2130661433,6510],[0,0,1287,7920,2130676733,14400,2130705803],[0,0,2130704717,2130701483,12375,2130703673],[0,0,1716,2200,2130702968,240],[0,0,2130705146,2130705773,585],[0,0,715,120,2130706388],[0,0,2130706147,2130706423],[0,0,78],[0,0,2130706420],[0,0,1]],
    [[0,0,0,0,2130706378],[0,0,0,0,2130705938,209],[0,0,0,2130704453,2365,2130706135],[0,0,0,2130701813,11385,2130701912,189],[0,0,2130699503,31020,2130679153,4323,2130706388],[0,0,2130699503,53130,2130617168,34870,2130704365],[0,2130701813,59598,2130528233,142725,2130681353,396],[0,2130704453,43890,2130478667,341550,2130569483,9625],[2130705938,20460,2130518861,507738,2130297233,78870,2130704893],[2130706378,5445,2130610403,474936,2129978783,313830,2130681188],[605,2130679043,270270,2129917337,695310,2130555953,3465],[2130706422,2130703408,83325,2130199553,899052,2130263375,41250],[132,9075,2130535658,665280,2129994953,181566,2130701483],[2130706432,2130705707,2130688283,248490,2130082733,386232,2130663005],[13,2420,25410,2130443093,417780,2130568757,4620],[0,2130706355,2130700988,2130681023,204930,2130510413,29106],[0,286,8712,18150,2130590108,61380,2130703661],[0,2130705718,2130696269,2130697358,47025,2130694883],[0,1287,8712,3025,2130693563,990],[0,2130704717,2130700988,2130705828,2145],[0,1716,2420,55,2130706268],[0,2130705146,2130705707],[0,715,132],[0,2130706147,2130706422],[0,78],[0,2130706420],[0,1]],
    [[0,0,0,0,2130706213],[0,0,0,0,2130704453,814],[0,0,0,2130698513,9240,2130705299],[0,0,0,2130687953,44550,2130689141,705],[0,0,2130678713,121440,2130601823,16224,2130706268],[0,0,2130678713,207900,2130363893,131274,2130698801],[0,2130687953,232848,2130023333,537680,2130613571,1440],[0,2130698513,170940,2129836025,1284525,2130199113,35112],[2130704453,79200,2129994029,1900800,2129194208,287760,2130700889],[2130706213,20790,2130346073,1762068,2128033433,1141470,2130615573],[2200,2130606443,985248,2127841109,2510640,2130166883,12320],[2130706367,2130696533,291555,2128907009,3201660,2129131145,146025],[726,26400,2130131738,2306304,2128216253,636768,2130689108],[2130706421,2130702803,2130660233,807840,2128588625,1331484,2130555953],[144,10890,55440,2129874833,1393920,2130237965,15840],[2130706432,2130705641,2130684653,2130660233,632610,2130061745,97944],[13,2640,30492,26400,2130353003,199584,2130697193],[2130706355,2130700493,2130675941,2130696533,141570,2130669209],[286,9504,21780,2200,2130667823,3168],[2130705718,2130695345,2130695543,2130706213,6435],[1287,9504,3630,0,2130705938],[2130704717,2130700493,2130705707],[1716,2640,66],[2130705146,2130705641],[715,144],[2130706147,2130706421],[78],[2130706420],[1]]]
private def bands56_13 := Fast.bands [(0,32,25),(1,33,23),(2,34,21),(3,35,19),(4,36,17),(5,37,15),(6,38,13),(7,39,11),(8,40,9),(9,41,7),(10,42,5),(11,43,3),(12,44,1)]
private theorem vec_56_13_0 : Fast.vectorOK 56 13 b56_13 0 bands56_13 = true := by decide +kernel
private theorem vec_56_13_1 : Fast.vectorOK 56 13 b56_13 1 bands56_13 = true := by decide +kernel
private theorem vec_56_13_2 : Fast.vectorOK 56 13 b56_13 2 bands56_13 = true := by decide +kernel
private theorem vec_56_13_3 : Fast.vectorOK 56 13 b56_13 3 bands56_13 = true := by decide +kernel
theorem cut_56_13 : (CJ0.blockMatrix source 56 ((13 : ℤ) - 28)).rank ≤ 153 :=
  Fast.cell (z := b56_13) bands56_13 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 56 13 b56_13 j bands56_13) = true
    simp [vec_56_13_0, vec_56_13_1, vec_56_13_2, vec_56_13_3])
private def b56_14 : CJ1.Block where
  bank := .leftLow
  cap := 150
  free := [(10,0),(10,1),(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [[304350965,1215905396,1028036239,353933487,786593704,1385692730,2129930436,775130164,727780944,665709430,1721538564,843669691,244865553,1245792402,1804709891,218993137,1023411741,1649712701,2067708137,1325205172,732162577,171940430,350517474,202359692],[1065326294,1368523458,1799136363,512443224,638330121,1751557392,36831399,1336823047,1265504297,738832703,102775514,246642487,986437098,556281285,216055306,67757037,1531043932,875725819,332580315,265283805,1774774777,1753068755],[304366904,1521057523,589529260,1547032974,32333075,1964456369,211588890,2072991102,1447899877,1186340362,750403121,1412710142,449982965,589483014,1914780674,619881621,250105249,2073968992,1667796817,780829247],[2130692495,2130098375,2117552369,1942524329,1649652483,736838945,1244665321,909317950,1377102165,99589243,2088138174,381561200,326401639,2122710502,61999364,817112123,699412403,1167490470],[2130697035,2130303029,752364179,791626757,1459775337,2074218966,398873153,1951666690,1979948017,1242471442,181063911,1845233412,717232550,1205430494,890850883,878068700],[152187358,1065101164,299076899,534491578,1354449455,2062005470,164012763,938952666,1341481743,1678037293,1392539725,1554669640,1186610937,1762750567],[304383164,1217401556,1823292633,2088597095,1691851658,608962306,1221571653,352326181,1033603223,1831665974,1002990328,1794979786],[304384854,1217472779,2129171720,891790612,384936058,860161851,2066002414,674836275,585050713,713198569],[2130705695,304356071,760326806,904138803,1730027379,1606418158,2090978927,1952111104],[1369739655,456571767,608597617,1823751339,1949714872,801415030],[1]],
    [[1978515996,1522065641,802027058,197336272,121255142,1824144511,1862911951,1384703275,362162243,1449414089,1226467694,888434400,526244556,38551932,1131651699,1078545395,926034128,2048330106,196511114,834078291,1844171978,1027966972,1209190686,432775446],[1712176980,2092756040,1143638679,1325915704,239055336,2109349370,410642898,1786654163,1349380582,335187047,1184160995,845886431,529669187,743894067,1926428274,259219522,589715454,1236390666,465512868,142305904,1112020218,239715517],[1521934750,304456922,153738424,22433055,1155187932,1765261756,378956050,1836987982,439622949,594045456,1053977942,1781135922,1530858779,1180919249,1924169473,440146434,1796231962,1352230087,1682141395,1412314101],[1065354331,1065401851,1052607,15068582,236617971,2041984007,1492093583,1423573010,1957223846,250820370,141138660,1522736204,1851531256,34725633,32600011,31245185,850633695,1908857587],[748,32126,571410567,1531629545,254416243,856676616,1680498317,966916433,1534047682,667800687,1961791606,1306266915,836640868,1062131494,1964579274,524704421],[114145459,494648245,304807784,1223447376,1127124436,1580435704,365047851,1950281050,261997381,273021904,69030288,2072105487,621584008,882545737],[1065353489,913171307,1293881861,1068680781,1632793981,290071310,1402557437,1553757016,2054224963,596078721,2048156609,1873163023],[380483430,989262311,1598149908,686547579,1235180901,757353823,1043545854,182676236,1693132291,733101309],[1978513173,1826322156,342484524,761668907,692404704,2043681367,1651654684,197915013],[1255594877,1636078775,684883346,532874327,116379360,1580617571],[0,1]],
    [[2029244070,1724850601,1952988680,1722476136,937416992,1187634005,671533981,594093518,655891982,1767163918,2025573861,1875802922,607952066,1353785203,1397040483,263511312,876281019,1495275758,941066561,1778361343,680779548,1373669485,2096894559,1376826877],[1445836394,989251403,1978397888,1976813749,1325769479,2045516269,1281962257,1226737366,678390718,2020743496,1664559270,1535802740,1810213970,1607786518,1352769635,1148874356,2031158442,1255925266,691998788,1785236474,557690319,1464042075],[1217546450,913156209,1318927589,1723678839,2117982293,1717442510,905029125,563215018,1776730440,891007958,1329041807,284768128,868958976,536543353,865699535,248655478,161884459,1180284727,1841981899,267115914],[1420470897,1420468409,1420415818,2129916611,143773017,1602873932,567013897,234641888,1792630318,1916269050,1282166099,1853967504,1326701216,1874628385,2043252427,1699699343,913967294,1038213067],[2130706394,2130704757,76060861,608266518,2023895886,2085829225,1819025663,999447274,1214571205,1549593453,1876078190,1184842958,2060526521,2045908352,1264947310,1432983636],[1293643167,228288938,710213577,2028936920,2127484364,1393557585,523836426,1335272465,1238212682,2083902923,1598134968,956485985,1609661790,1831313356],[1116084308,1116083733,355105390,710062934,1773781913,695123971,1924213780,797471418,337883664,206395432,912063347,91468947],[1674126476,1369739555,1065347044,1369653331,2028331730,2122992415,1771966250,788499043,1476862956,1632656601],[913159897,1521933047,25363028,202888459,456192146,1315638194,1167650490,759938037],[1039987663,1800954216,963890331,659494347,887680051,1647696831],[0,0,1]],
    [[1674126487,304386814,1331695630,1065414820,381168278,1680152672,1527574707,268439325,969873753,264664648,173902257,578604983,1100374547,617625619,1714410312,912853193,1026553093,1027324827,866964252,1617014542,1577272052,348750633,1002215305,885757905],[722918257,1864368262,684872901,837107144,723399067,346604922,790794470,637531134,150978804,767622430,87957655,1208061967,1647658767,1410232156,611476420,1657387611,1932841193,3795355,688633874,1624831922,190383973,1593698784],[913159902,913159995,1978515209,913190307,913488297,915971547,1465710566,271437664,1304486664,1917331563,2062885936,521578029,1879969568,1278175594,1890656839,25208172,1736839992,630294787,1045190397,1237179712],[1065353218,1065353282,1419,20339,532893597,1447674130,1610893178,1674540058,394434227,1788713355,1889475879,1622576446,1980891580,888207497,1434401497,871869779,1641064017,1290388337],[1,43,1864369048,1217559556,1978650701,1155711,8035754,47532243,1309268674,1101716330,813634967,143547001,888877661,397311724,365203986,870201966],[799014913,114145014,304387194,913167778,1065435937,1066045194,1070152984,1093715479,31399714,1685109055,667530929,2090794752,1795777940,1758724900],[152193317,15,228290290,1065357627,532722887,387860,1220247701,320439375,539522250,1899576230,997500433,230956835],[1141449875,837063249,532676765,532678812,913183212,608970913,1218942930,1530369769,1946787935,1803737291],[456579950,3,1483884901,1369740762,2054619657,1674212739,1560611597,3948048],[1179498204,1712174813,1445836525,380483545,1712177725,1179525508],[0,0,0,1]],
    [[304381579,1217314386,527404222,1747357569,2014257481,1719765164,2123312213,1098068917,1076435317,1990876013,1168064944,780033945,1813123246,2116307666,413278452,127278255,1543519622,1924826827,1318260404,1736564052,661883877,1978890480,1579747273,525898182],[837059482,75927041,1974725422,1618294835,1747794026,863413650,732713798,1431022363,471084120,473595540,1204992094,1896734185,1703685697,1105991560,370445198,1381791038,1640695084,1435093341,1861054019,137527229,1873289528,1463856857],[1217543826,1521813127,1823681937,2092395323,2021358007,1326666404,1263656429,1632115867,165307783,954122098,232232600,94131737,114048001,204141046,2116784456,1516697940,993199045,298033575,234743023,973560200],[2130704561,2130624776,2128938374,2105365144,1708032266,598904880,2039614780,1186128017,1720958862,943956618,1833035671,1667635752,924792162,29209504,1824614297,499883955,543852329,504959873],[2130705204,2130653619,988127636,1201540896,1657016428,706065779,725745958,779490458,1623227749,1412201195,1620394535,1633178925,1245925661,538684461,1552812295,85223330],[1902415705,1141417920,1521256855,1816801629,2030532731,1290284333,542705674,1219157117,1153468850,1089417527,215850034,57284965,949034289,1066148524],[2130706014,304369009,1673755428,2125494676,1010448989,1668441601,112459459,1361895640,864710646,458871896,930579460,316422398],[1369739648,152184849,1065174517,758439680,1799415474,683444607,495501719,87116001,922476941,1369817827],[304386557,608770036,1445767250,607772219,750009575,207718208,1188351464,953086374],[1750223124,989255799,760949623,1065094864,1899400814,1112734710],[],[1]],
    [[1521933300,1826325934,1598169141,1828406479,479771546,204016049,1251317772,270268979,1214751620,303971132,1778265358,1881380664,1321152780,1516143609,1955728536,253408558,2096018757,1610088411,992511911,940587235,1628935297,1110823744,1546395345,218609386],[684870024,1141454346,152293171,153665533,92219140,63786364,697062580,2126072299,1018341302,159700605,371604173,919674176,453074072,1023677907,484330121,1753877159,969027940,799334263,1391831291,1909400256,2069784041,783407301],[913159971,1217549688,1522002512,1827327368,10887360,397700375,1117202799,927936763,1360196237,1631613666,861735440,2113050886,1597789965,1351648304,1613897105,1743670049,1968991462,153052579,1116043277,821536787],[49,2138,46316,664312,1985610006,516800722,1487969966,1455959803,258756268,1843856354,1865554343,2082182009,447398300,83220455,1070722586,519346330,700804470,1439749369],[32,1376,2054639214,1522351035,1526359310,37301640,260366892,1546824466,1583348916,592857707,418457266,586874011,1127380441,804625618,385183716,447926612],[837063261,1902417285,17530,1522180340,2606825,21919379,152913805,604793726,662859237,1657707596,1917303525,1203579229,689379657,701056480],[304386644,304387085,1065362753,134361,1066773313,11996600,1606186913,505094252,502303440,833299459,1505322045,55795598],[456579955,760966797,1065357751,761031044,1522623165,5922072,346749815,563526895,314366183,1146821720],[1217546535,608773346,684871645,1217571643,1674403917,1524402002,246666872,1334797292],[380483292,1750223159,456580353,760972860,532751302,1903139368],[],[0,1]]]
private def bands56_14 := Fast.bands [(28,28,1),(29,29,2),(30,30,3),(31,31,4),(32,32,5),(33,33,6),(34,34,7),(35,35,8),(36,36,9),(37,37,10),(38,38,11),(39,39,12),(40,40,13),(41,41,13),(42,42,13),(43,44,12),(44,46,11),(45,48,9),(46,50,7),(47,52,5),(48,54,3),(49,56,1)]
private theorem vec_56_14_0 : Fast.vectorOK 56 14 b56_14 0 bands56_14 = true := by decide +kernel
private theorem vec_56_14_1 : Fast.vectorOK 56 14 b56_14 1 bands56_14 = true := by decide +kernel
private theorem vec_56_14_2 : Fast.vectorOK 56 14 b56_14 2 bands56_14 = true := by decide +kernel
private theorem vec_56_14_3 : Fast.vectorOK 56 14 b56_14 3 bands56_14 = true := by decide +kernel
private theorem vec_56_14_4 : Fast.vectorOK 56 14 b56_14 4 bands56_14 = true := by decide +kernel
private theorem vec_56_14_5 : Fast.vectorOK 56 14 b56_14 5 bands56_14 = true := by decide +kernel
theorem cut_56_14 : (CJ0.blockMatrix source 56 ((14 : ℤ) - 28)).rank ≤ 150 :=
  Fast.cell (z := b56_14) bands56_14 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 56 14 b56_14 j bands56_14) = true
    simp [vec_56_14_0, vec_56_14_1, vec_56_14_2, vec_56_14_3, vec_56_14_4, vec_56_14_5])
private def b59_12 : CJ1.Block where
  bank := .leftLow
  cap := 138
  free := [(9,3),(9,4),(10,0),(10,1),(10,2),(11,0)]
  vectors := [
    [[305243256,38882794,1899772649,1944551952,1595289847,1554616921,1917989703,393033515,1452643378,1203670463,346421349,1719248355,82126765,868898774,1802716697,1228450949,1413532643,1612957558,1382618360,139975528,1740464046,1878759684,36261369],[413167882,343786356,1879843890,502708562,1236754540,1994265847,1678419226,1286352156,585515596,2112600108,1455439091,154556408,1956697535,464068612,1333371921,1005970208,427758825,1114035504,1153651197,1142219477,772574435],[2010877704,760169036,1774193767,924403634,1193405654,156897627,2127941065,1638254101,1293668766,222344589,1855554007,1791808871,1200700942,1458202214,507771546,1485944606,674235579,490571518,1636959706],[834941377,993293515,1440573666,1548611130,1739274205,433982829,1290535611,1766114963,1851025256,32171449,1391780019,319091469,1361731806,1675059935,1012493345,2113591032,21665385],[1144753288,756496390,1491724889,1974328217,115503376,1436608997,1915543957,1810987451,1981750781,1575266801,241138478,1551381216,1614350,1880481006,1165937755],[807588525,1901894607,1144487431,119385515,1023770996,401579184,365321935,1500210074,1622736020,286223538,1482150555,1003306071,1807176285],[1952135042,2028266162,330321623,2103865523,2075025200,1490122610,1322450266,1133192478,1477702809,849204053,1102657265],[314961494,873169400,1805829775,213294130,998428031,330623793,734700541,708303021,250790094],[155462268,312943015,479039221,2039156098,1102089456,367362212,2130697139],[1471618885,101293184,434868993,1]],
    [[1953821340,1769052001,1604904322,745841342,2077382883,500016347,2080079669,1498169774,810013467,1766166048,1330079012,178437330,455075384,944688767,716785004,516651011,950752568,849903568,1851555635,1091486838,1580343298,185436527,1615411370],[867213721,1487302493,1341404971,940932814,1734660494,1328503035,1407086534,445163050,965892333,442485344,1273565895,1125392157,161828267,866250908,321012321,437792215,955167083,1982078484,436024542,1047764680,612246504],[651038714,768929496,1867257149,763353685,508907731,1625939691,1126801469,710182108,1338289950,375575793,1872556853,328075921,233723778,302298977,680686843,1046565227,77733725,1067044479,112120368],[1940947227,897853455,542659298,517376888,1193401937,707835144,306686493,998509042,1236281878,1502049512,885207576,1476819820,956152133,249815575,79947700,732821481,1609603326],[1111177302,615391183,1827081071,1241032428,1708799508,1028319641,1536210680,230457004,1783357193,1787126190,1850292148,997895564,140443276,1794769381,1753287454],[928086280,381668727,198001649,933881582,2027551683,425554286,1217021335,135413725,469125677,1789324062,1488559449,338419487,1553861142],[2027325069,244914935,1422363852,1509543702,1435149838,1940731734,242851962,1935184811,1244940257,286579986,603155942],[783131711,1972167889,1213899590,904498425,1983862765,2090490147,1408357004,766122173,1442271144],[2092569980,526449173,112464675,173053352,2034031922,64965386,1637280666],[199171485,1112415337,1317722169,0,1]],
    [[80098261,1048336562,1274872145,1673475767,1482301059,1089377331,100544033,1045466210,1899625850,760256799,590757182,1638543948,201604169,552110607,29663578,1891821085,635815265,1038542570,1189132081,849710980,1655206164,1514270951,9720627],[1126393731,939556161,717545336,549637330,1871155658,208241389,1817338049,409463040,123682,1790137671,1682816052,782444544,2027548904,1513747371,1450984831,320996990,1001886235,220494340,1488081094,1843796618,126623927],[1904762485,34167398,414058965,2062715619,718022121,1716024573,1326086737,133403382,485610696,1467422880,1509725820,577537385,561572750,2130501556,682063709,1388171993,1857180093,60878722,1405230317],[2072700528,1453930100,613603293,215388756,836159902,2122988081,1147076726,1793314368,395332658,852468798,450888538,931354000,1782094479,52051577,735493871,231404205,1852840362],[1287703865,1167794342,2100112187,1380683240,1511664292,1173931143,1108027247,1054235917,638230895,92537719,276592422,2037131903,1596709933,1129158632,2002209264],[1337974934,776139045,636516737,1612750539,1651994100,877185020,1041713345,946411705,354381125,505840652,34353197,1047629011,1440636217],[1881009740,1118652677,585356770,637613644,188371170,1061167354,1621908137,2006793841,255523692,825974785,1125319999],[443597855,143626820,830208735,1386929193,920769806,453126423,132617033,1156983616,1726825874],[944648150,1430781902,2004177918,1466884464,1295030548,1625038513,440420125],[910950197,1407028599,934152059],[1]],
    [[444564884,1388807972,852755933,1113360296,888210027,1218167028,1113217168,1609040858,599255815,1162081953,200438756,310460041,1944357067,1719949380,951215660,1154088474,546405938,1480830872,590108430,910838721,437259497,1776276811,1918325046],[766767197,1460758755,1470715948,69852525,32201279,166413519,2405754,1650841408,1708629458,971878931,1592264113,1961900598,1761336286,252776604,2108740681,180466280,170474507,1501547108,384277055,1355434027,524531817],[6076784,285608808,1166278545,778910485,1143102417,568843573,460969697,1235580340,47447959,1361678361,362608189,2095581030,538991229,1424861302,1209810211,787531503,1397692897,719320956,594024971],[100541568,1350546111,212753773,665487082,1400731001,1706293634,1136219369,380414748,1009803039,1624897976,566572573,2030861124,343026873,499317907,1748759092,902237271,684800030],[857503039,390566952,1314954242,1849056969,1462132460,434328460,1989215771,966554162,762783289,1761750608,658057347,1528401343,1430483753,732673990,629304841],[2084302687,303420958,1290490724,511628397,973520100,1421257721,189913434,1954137988,2102649234,346811443,1784631106,2017149650,2081303367],[1457575569,496078930,1927425651,1425989596,1992539809,1595901735,1215854921,1071842760,1529789320,557763493,1911398676],[915369608,1146145709,1665568716,115115995,793573011,473768759,1669210868,794011275,1300518670],[265026294,1071153743,62011072,825344137,1796452246,806686894,860729731],[1444593550,1989975953,125953098],[0,1]],
    [[1376209601,1880648507,1656708520,1465194996,1051918005,1309131415,1933578589,1011631350,2053457970,179920732,1405014661,1960154358,174582369,1336203515,1905101535,368930730,1690876849,599860733,1222619673,617369331,528218557,1157748761,1273299943],[791753696,1402077830,1577044086,685453096,1822681774,1467363250,1691343696,516662713,806910947,938163499,1895414514,1816947705,369391548,575380781,320901855,664923246,1461023011,506089760,469761737,1797738008,842288549],[1179556631,40794400,1764360273,1830823123,66654851,309577126,1394101876,1197523131,1180002767,528316308,1499853229,1204824151,465210633,292810773,1459477,1731262055,131737163,2113836358,1373910548],[205842362,1062973455,883008348,1109030591,1798382214,576674890,549925569,379585834,2059691234,1483445564,1908221892,1259715247,755744107,1902481737,147440688,1169385144,1801465128],[1928954144,24242945,1324577905,1287985065,510622451,405750065,887975748,1354888980,1420857350,1919700225,1752816500,117824084,683826693,14712893,939211179],[1884409500,1815334996,785081456,1812202138,1539928708,427235992,1876985618,325939796,504603348,500352392,393350740,164951583,415533189],[1999845252,1485728013,887790486,1503443360,1878332005,1489787874,1953023525,1301052012,913720250,1227679372,1466034186],[2072191789,1289298144,891126477,1061335521,1421241422,96463986,13834977,500655128,1521391010],[1898379500,30787115,2050084097,1102556422,191408976,7669531,1513386044],[1275338774,1588627962,1324122224],[0,0,1]],
    [[564717089,1932927516,52092664,955076834,707975535,724345534,35317159,2115694045,864720008,467384506,264901933,1038421289,764740191,285484039,684275978,126237875,1904206560,387241208,350165603,1797025199,265928486,825274599,1090898163],[1170590182,1694696980,1154949294,219935744,1256553939,769556148,375896913,608970443,23608934,1180496949,861737908,1005257764,788700012,865006856,2062071547,1624878466,788865464,628603933,468035887,778690407,1599741089],[805989182,1659482226,1459393692,1011375956,440826884,224427778,1924311577,887507949,1986525588,180458164,1117419021,1922211759,948862039,387538551,388580999,542628269,1478483283,1967789246,544190532],[1519723394,1217129029,510368391,1639177297,1920279386,177222463,1902440774,1312523548,1230907527,867633539,462062344,2022764486,206517709,930448042,1340222997,685627545,1526811541],[1099189257,85071676,1527276004,1878696358,1886412768,212243471,1528100661,1660207505,1740576040,979035871,1128590694,1017994755,1345386287,684425530,911040450],[1593196076,439039399,2062182212,404849274,1714005275,2116213729,1667373494,97744857,288341852,771651729,1499516019,2059312158,1119774402],[789140290,520937076,1703670216,256156363,1259651405,1211664042,1171933669,752350380,350631339,1763632039,183606649],[735831204,1030964530,1257869457,1021784294,1901776971,1750093314,818092231,920660090,658710267],[1351371690,866203663,1929484336,1189356547,1540785383,1502112667,934406715],[423158187,1382031322,241410068],[],[1]]]
private def bands59_12 := Fast.bands [(31,31,1),(32,32,2),(33,33,3),(34,34,4),(35,35,5),(36,36,6),(37,37,7),(38,38,8),(39,39,9),(40,40,10),(41,41,11),(42,42,12),(43,43,13),(44,45,12),(45,47,11),(46,49,10),(47,51,9),(48,53,7),(49,55,5),(50,57,3),(51,59,1)]
private theorem vec_59_12_0 : Fast.vectorOK 59 12 b59_12 0 bands59_12 = true := by decide +kernel
private theorem vec_59_12_1 : Fast.vectorOK 59 12 b59_12 1 bands59_12 = true := by decide +kernel
private theorem vec_59_12_2 : Fast.vectorOK 59 12 b59_12 2 bands59_12 = true := by decide +kernel
private theorem vec_59_12_3 : Fast.vectorOK 59 12 b59_12 3 bands59_12 = true := by decide +kernel
private theorem vec_59_12_4 : Fast.vectorOK 59 12 b59_12 4 bands59_12 = true := by decide +kernel
private theorem vec_59_12_5 : Fast.vectorOK 59 12 b59_12 5 bands59_12 = true := by decide +kernel
theorem cut_59_12 : (CJ0.blockMatrix source 59 ((12 : ℤ) - 28)).rank ≤ 138 :=
  Fast.cell (z := b59_12) bands59_12 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 59 12 b59_12 j bands59_12) = true
    simp [vec_59_12_0, vec_59_12_1, vec_59_12_2, vec_59_12_3, vec_59_12_4, vec_59_12_5])
private def b64_9 : CJ1.Block where
  bank := .leftLow
  cap := 116
  free := [(8,4),(9,0),(9,1),(9,2),(10,0)]
  vectors := [
    [[0,0,693942988,167259340,276937481,165510223,1627471876,1664613359,1331683299,1154077953,75783593,378917965,37470394,1932191395,1368010437,259282778,587495211,1268310219,1388549352,935040400,1723553067],[56626506,700618867,427618621,1270089464,1268005866,1028210807,421702337,1319008622,1496565093,558018971,1077879679,1546440032,446219304,468447559,1640471049,376544197,1063242496,837337386,251434126],[1164449602,1659663240,1401474665,1187344801,254805342,1900221379,88779536,1154133084,1162670063,912912014,704322096,719572474,680720321,837265775,476363615,1513692233,1495904730],[1192762855,1854249782,1562531988,580899033,732430339,696577125,580481061,1574616190,663653443,872191473,64385266,286667645,606704275,937113587,1732507135],[141566265,261495156,903578132,155364011,1742808598,453458059,90145426,251705154,1985833639,981561015,881672497,2084936829,1297023918],[141566265,119928891,1463167313,799656020,408469025,547561471,809467896,1388472132,1436767027,504285801,157901782],[1192762855,406667650,933501122,1597855611,1711432663,392409998,110173034,1602671577,1187027446],[1164449602,98828096,1183254257,2101480299,1425923854,2059292660,1406032198],[56626506,304233325,1865455224,340344395,1]],
    [[1000,52956,1324300424,169576091,1277364865,1713080143,1782398268,1218834389,640531294,1540718508,581475078,1810399934,1496128194,2001795758,220094925,962340772,683933153,1350088052,1955373218,301663872,782713080],[1128907221,1046995526,37813918,2061241390,1712671903,1454953358,1280471499,1980028632,1469389059,1453358830,2043871912,2027233549,1466569347,1110286643,824019724,803297169,1903329666,121965098,1865729385],[1975586859,921968118,1537702087,1281619905,129360424,949982730,229911057,183512896,1243000755,1122118515,2048966215,361860496,929360712,1955164564,1587795823,1033335171,1257233824],[409333481,471650481,845063587,1088498207,635608952,55909044,1452195191,1710897724,1181848275,409059715,214773158,1158764547,1852603299,1811003410,1353022633],[691559953,542722364,1941169741,1602986031,1538960961,488907943,914476954,481406839,27273361,1107032567,1682634987,913414859,464806900],[691559842,1981863516,721813075,501075673,841991747,1111035363,1769909185,260746995,1728982999,2062079494,1921670005],[409333148,1374340820,2042958782,97320686,1765989421,489109685,619924604,772836942,1788367041],[1975586304,1697540458,544386825,1644275978,1256998559,1998256682,1546176230],[1128906444,1667435746,1956756267,1762644343],[1]],
    [[2130706388,2130704049,1880402924,1463357681,764659017,1997669451,2117744856,703152856,269622334,1497366692,65829150,342222436,795563267,536178898,1874118802,824533332,2040730487,1189673240,909421906,1165988168,789501416],[1525905211,1720535316,1619307742,69873340,610940343,1417327408,413881396,666470673,121591812,67294920,1552015319,1656737636,405808351,1821920928,1376952241,1949483797,1935775211,1675083917,980156362],[6951113,340604468,1931861286,468782906,994916745,57547950,1809907269,1446490641,787975996,1408460779,1572915332,1246230809,478987450,1098168164,2000164993,1814667118,1358872991],[1835256960,733370268,537881803,504718234,61959819,1223443274,1022950673,1771101510,511015831,2092701170,1159084578,2112570118,594766114,871138705,1103768043],[618703453,1379878613,325802179,465870558,1554191702,1691600668,1595778490,994405456,1315254400,1741435996,9918589,1938889524,1099505322],[618703458,761175400,829844207,1571987536,1894123381,770725603,842292658,1833138807,1974841814,1691538877,924822233],[1835256975,1619719392,360725020,200957429,1908714981,1058497184,1283940309,60577823,1141351990],[6951138,305850053,267069957,1291751177,579729372,915489404,940298278],[1525905246,1692732579,673999697,1917474413],[0,1]],
    [[1,53,9074455,127423333,597941781,1652572839,1242944540,1056571591,1444862860,789557201,1541329604,1349848011,1022646181,522313900,1276908460,2108143135,672840352,1606633829,2101481003,1140819829,1391448329],[135138932,601572462,1927810903,1673540042,1890893561,707974218,115150148,405118081,1509978534,465692967,952093161,848500287,2061562488,613027156,1130448726,1358411107,217415124,457538443,1924115826],[2130454404,461140899,115079486,1925373772,198793819,1990567771,2114184373,891468301,396266548,650760781,810509478,630661304,634574937,915250038,676476266,58151722,1050173506],[1724533551,390295040,1972004950,1146196504,1176429849,2118085902,234049588,1940612874,2068368729,259367000,150456789,1357550694,2020408775,1312925585,991219898],[1048082806,1200624561,492294091,1605432972,85655593,1164343108,1516124797,1102907473,784146965,634649133,1552371604,1325391880,23717694],[101102169,1573012705,1961419384,1761133851,379514966,1069742213,740272333,195009970,142699174,1831705437,1589747379],[1014298073,188342715,388141787,1095981110,529233172,1743316721,448949558,1605493901,645996461],[1656964085,2119617133,942281504,691880499,231030403,537437020,493701781],[2029100205,1786306336,778360088,1673847603],[0,0,1]],
    [[36,1908,523946333,1858547631,1149937111,399768078,634473328,1149415981,350907562,1293981222,754579940,782981274,1206447947,1864865398,2071271749,1223318630,1562655055,1505592200,1031314443,15463653,579091070],[1243051484,362087707,1939247088,598532265,1288109485,1217668616,283485176,1191320462,1549825105,952286437,364252575,2048972530,758368569,1989684643,711413404,541475785,709858585,4118854,1247313663],[44633636,56341787,1879445827,851299113,1520615053,1439310255,2068521421,664650710,589530351,1372255867,1156056903,1570422355,2018369845,1614484169,1132465740,1798577623,496599399],[666159358,15052737,1948007640,1689466745,2001219720,119298028,1091143616,1292640104,1080294115,1617721459,888573042,708504425,1059872298,569115461,428063415],[976922217,1170509146,1883820439,1198697192,1477374632,1990175853,935758275,2042128877,1133598430,1947543399,1368102992,1491232356,2107215782],[976922213,193586737,1691901391,1716031009,1568352952,1963570664,1044435605,632391631,676105833,686769257,1073908783],[666159346,147280532,1643396918,153277307,2120530825,1700747990,316017135,373359396,1880698124],[44633616,1963879120,144876264,1758174548,424051130,857406115,1820990868],[1243051456,183551791,130450794,1914954845],[],[1]]]
private def bands64_9 := Fast.bands [(36,36,1),(37,37,2),(38,38,3),(39,39,4),(40,40,5),(41,41,6),(42,42,7),(43,43,8),(44,44,9),(45,45,10),(46,47,10),(47,49,10),(48,51,10),(49,53,9),(50,55,8),(51,57,7),(52,59,6),(53,61,4),(54,63,2)]
private theorem vec_64_9_0 : Fast.vectorOK 64 9 b64_9 0 bands64_9 = true := by decide +kernel
private theorem vec_64_9_1 : Fast.vectorOK 64 9 b64_9 1 bands64_9 = true := by decide +kernel
private theorem vec_64_9_2 : Fast.vectorOK 64 9 b64_9 2 bands64_9 = true := by decide +kernel
private theorem vec_64_9_3 : Fast.vectorOK 64 9 b64_9 3 bands64_9 = true := by decide +kernel
private theorem vec_64_9_4 : Fast.vectorOK 64 9 b64_9 4 bands64_9 = true := by decide +kernel
theorem cut_64_9 : (CJ0.blockMatrix source 64 ((9 : ℤ) - 28)).rank ≤ 116 :=
  Fast.cell (z := b64_9) bands64_9 (by decide +kernel) (by
    change [0,1,2,3,4].all (fun j => Fast.vectorOK 64 9 b64_9 j bands64_9) = true
    simp [vec_64_9_0, vec_64_9_1, vec_64_9_2, vec_64_9_3, vec_64_9_4])
end Koala6978.ScalarCore

end

-- merged module: ScalarBlocks6978A
section
set_option Elab.async true
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Koala6978.ScalarCore
private def b15_52 : CJ1.Block where
  bank := .leftLow
  cap := 129
  free := [(13,0)]
  vectors := [
    [[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,0,1],[0,1],[1]]]
private def bands15_52 := Fast.bands [(0,0,13),(1,1,13),(2,2,13),(3,3,13),(4,4,12),(5,5,11),(6,6,10),(7,7,9),(8,8,8),(9,9,7),(10,10,6),(11,11,5),(12,12,4),(13,13,3),(14,14,2),(15,15,1)]
private theorem vec_15_52_0 : Fast.vectorOK 15 52 b15_52 0 bands15_52 = true := by decide +kernel
theorem cut_15_52 : (CJ0.blockMatrix source 15 ((52 : ℤ) - 28)).rank ≤ 129 :=
  Fast.cell (z := b15_52) bands15_52 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 15 52 b15_52 j bands15_52) = true
    simp [vec_15_52_0])
private def b17_50 : CJ1.Block where
  bank := .leftLow
  cap := 150
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands17_50 := Fast.bands [(0,0,12),(1,1,13),(2,2,13),(3,3,13),(4,4,13),(5,5,13),(6,6,12),(7,7,11),(8,8,10),(9,9,9),(10,10,8),(11,11,7),(12,12,6),(13,13,5),(14,14,4),(15,15,3),(16,16,2),(17,17,1)]
private theorem vec_17_50_0 : Fast.vectorOK 17 50 b17_50 0 bands17_50 = true := by decide +kernel
theorem cut_17_50 : (CJ0.blockMatrix source 17 ((50 : ℤ) - 28)).rank ≤ 150 :=
  Fast.cell (z := b17_50) bands17_50 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 17 50 b17_50 j bands17_50) = true
    simp [vec_17_50_0])
private def b18_49 : CJ1.Block where
  bank := .leftLow
  cap := 159
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands18_49 := Fast.bands [(0,0,11),(1,1,12),(2,2,13),(3,3,13),(4,4,13),(5,5,13),(6,6,13),(7,7,12),(8,8,11),(9,9,10),(10,10,9),(11,11,8),(12,12,7),(13,13,6),(14,14,5),(15,15,4),(16,16,3),(17,17,2),(18,18,1)]
private theorem vec_18_49_0 : Fast.vectorOK 18 49 b18_49 0 bands18_49 = true := by decide +kernel
theorem cut_18_49 : (CJ0.blockMatrix source 18 ((49 : ℤ) - 28)).rank ≤ 159 :=
  Fast.cell (z := b18_49) bands18_49 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 18 49 b18_49 j bands18_49) = true
    simp [vec_18_49_0])
private def b19_48 : CJ1.Block where
  bank := .leftLow
  cap := 167
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands19_48 := Fast.bands [(0,0,10),(1,1,11),(2,2,12),(3,3,13),(4,4,13),(5,5,13),(6,6,13),(7,7,13),(8,8,12),(9,9,11),(10,10,10),(11,11,9),(12,12,8),(13,13,7),(14,14,6),(15,15,5),(16,16,4),(17,17,3),(18,18,2),(19,19,1)]
private theorem vec_19_48_0 : Fast.vectorOK 19 48 b19_48 0 bands19_48 = true := by decide +kernel
theorem cut_19_48 : (CJ0.blockMatrix source 19 ((48 : ℤ) - 28)).rank ≤ 167 :=
  Fast.cell (z := b19_48) bands19_48 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 19 48 b19_48 j bands19_48) = true
    simp [vec_19_48_0])
private def b20_47 : CJ1.Block where
  bank := .leftLow
  cap := 174
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands20_47 := Fast.bands [(0,0,9),(1,1,10),(2,2,11),(3,3,12),(4,4,13),(5,5,13),(6,6,13),(7,7,13),(8,8,13),(9,9,12),(10,10,11),(11,11,10),(12,12,9),(13,13,8),(14,14,7),(15,15,6),(16,16,5),(17,17,4),(18,18,3),(19,19,2),(20,20,1)]
private theorem vec_20_47_0 : Fast.vectorOK 20 47 b20_47 0 bands20_47 = true := by decide +kernel
theorem cut_20_47 : (CJ0.blockMatrix source 20 ((47 : ℤ) - 28)).rank ≤ 174 :=
  Fast.cell (z := b20_47) bands20_47 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 20 47 b20_47 j bands20_47) = true
    simp [vec_20_47_0])
private def b21_46 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands21_46 := Fast.bands [(0,0,8),(1,1,9),(2,2,10),(3,3,11),(4,4,12),(5,5,13),(6,6,13),(7,7,13),(8,8,13),(9,9,13),(10,10,12),(11,11,11),(12,12,10),(13,13,9),(14,14,8),(15,15,7),(16,16,6),(17,17,5),(18,18,4),(19,19,3),(20,20,2),(21,21,1)]
private theorem vec_21_46_0 : Fast.vectorOK 21 46 b21_46 0 bands21_46 = true := by decide +kernel
theorem cut_21_46 : (CJ0.blockMatrix source 21 ((46 : ℤ) - 28)).rank ≤ 180 :=
  Fast.cell (z := b21_46) bands21_46 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 21 46 b21_46 j bands21_46) = true
    simp [vec_21_46_0])
private def b22_45 : CJ1.Block where
  bank := .leftLow
  cap := 185
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands22_45 := Fast.bands [(0,0,7),(1,1,8),(2,2,9),(3,3,10),(4,4,11),(5,5,12),(6,6,13),(7,7,13),(8,8,13),(9,9,13),(10,10,13),(11,11,12),(12,12,11),(13,13,10),(14,14,9),(15,15,8),(16,16,7),(17,17,6),(18,18,5),(19,19,4),(20,20,3),(21,21,2),(22,22,1)]
private theorem vec_22_45_0 : Fast.vectorOK 22 45 b22_45 0 bands22_45 = true := by decide +kernel
theorem cut_22_45 : (CJ0.blockMatrix source 22 ((45 : ℤ) - 28)).rank ≤ 185 :=
  Fast.cell (z := b22_45) bands22_45 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 22 45 b22_45 j bands22_45) = true
    simp [vec_22_45_0])
private def b23_44 : CJ1.Block where
  bank := .leftLow
  cap := 189
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands23_44 := Fast.bands [(0,0,6),(1,1,7),(2,2,8),(3,3,9),(4,4,10),(5,5,11),(6,6,12),(7,7,13),(8,8,13),(9,9,13),(10,10,13),(11,11,13),(12,12,12),(13,13,11),(14,14,10),(15,15,9),(16,16,8),(17,17,7),(18,18,6),(19,19,5),(20,20,4),(21,21,3),(22,22,2),(23,23,1)]
private theorem vec_23_44_0 : Fast.vectorOK 23 44 b23_44 0 bands23_44 = true := by decide +kernel
theorem cut_23_44 : (CJ0.blockMatrix source 23 ((44 : ℤ) - 28)).rank ≤ 189 :=
  Fast.cell (z := b23_44) bands23_44 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 23 44 b23_44 j bands23_44) = true
    simp [vec_23_44_0])
private def b24_43 : CJ1.Block where
  bank := .leftLow
  cap := 192
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands24_43 := Fast.bands [(0,0,5),(1,1,6),(2,2,7),(3,3,8),(4,4,9),(5,5,10),(6,6,11),(7,7,12),(8,8,13),(9,9,13),(10,10,13),(11,11,13),(12,12,13),(13,13,12),(14,14,11),(15,15,10),(16,16,9),(17,17,8),(18,18,7),(19,19,6),(20,20,5),(21,21,4),(22,22,3),(23,23,2),(24,24,1)]
private theorem vec_24_43_0 : Fast.vectorOK 24 43 b24_43 0 bands24_43 = true := by decide +kernel
theorem cut_24_43 : (CJ0.blockMatrix source 24 ((43 : ℤ) - 28)).rank ≤ 192 :=
  Fast.cell (z := b24_43) bands24_43 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 24 43 b24_43 j bands24_43) = true
    simp [vec_24_43_0])
private def b25_42 : CJ1.Block where
  bank := .leftLow
  cap := 194
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands25_42 := Fast.bands [(0,0,4),(1,1,5),(2,2,6),(3,3,7),(4,4,8),(5,5,9),(6,6,10),(7,7,11),(8,8,12),(9,9,13),(10,10,13),(11,11,13),(12,12,13),(13,13,13),(14,14,12),(15,15,11),(16,16,10),(17,17,9),(18,18,8),(19,19,7),(20,20,6),(21,21,5),(22,22,4),(23,23,3),(24,24,2),(25,25,1)]
private theorem vec_25_42_0 : Fast.vectorOK 25 42 b25_42 0 bands25_42 = true := by decide +kernel
theorem cut_25_42 : (CJ0.blockMatrix source 25 ((42 : ℤ) - 28)).rank ≤ 194 :=
  Fast.cell (z := b25_42) bands25_42 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 25 42 b25_42 j bands25_42) = true
    simp [vec_25_42_0])
private def b26_41 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands26_41 := Fast.bands [(0,0,3),(1,1,4),(2,2,5),(3,3,6),(4,4,7),(5,5,8),(6,6,9),(7,7,10),(8,8,11),(9,9,12),(10,10,13),(11,11,13),(12,12,13),(13,13,13),(14,14,13),(15,15,12),(16,16,11),(17,17,10),(18,18,9),(19,19,8),(20,20,7),(21,21,6),(22,22,5),(23,23,4),(24,24,3),(25,25,2),(26,26,1)]
private theorem vec_26_41_0 : Fast.vectorOK 26 41 b26_41 0 bands26_41 = true := by decide +kernel
theorem cut_26_41 : (CJ0.blockMatrix source 26 ((41 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b26_41) bands26_41 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 26 41 b26_41 j bands26_41) = true
    simp [vec_26_41_0])
private def b28_38 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands28_38 := Fast.bands [(0,0,1),(1,1,2),(2,2,3),(3,3,4),(4,4,5),(5,5,6),(6,6,7),(7,7,8),(8,8,9),(9,9,10),(10,10,11),(11,11,12),(12,12,13),(13,13,13),(14,14,13),(15,15,13),(16,16,13),(17,17,12),(18,18,11),(19,19,10),(20,20,9),(21,21,8),(22,22,7),(23,23,6),(24,24,5),(25,25,4),(26,26,3),(27,27,2),(28,28,1)]
private theorem vec_28_38_0 : Fast.vectorOK 28 38 b28_38 0 bands28_38 = true := by decide +kernel
private theorem vec_28_38_1 : Fast.vectorOK 28 38 b28_38 1 bands28_38 = true := by decide +kernel
theorem cut_28_38 : (CJ0.blockMatrix source 28 ((38 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b28_38) bands28_38 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 28 38 b28_38 j bands28_38) = true
    simp [vec_28_38_0, vec_28_38_1])
private def b30_37 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands30_37 := Fast.bands [(2,2,1),(3,3,2),(4,4,3),(5,5,4),(6,6,5),(7,7,6),(8,8,7),(9,9,8),(10,10,9),(11,11,10),(12,12,11),(13,13,12),(14,14,13),(15,15,13),(16,16,13),(17,17,13),(18,18,13),(19,19,12),(20,20,11),(21,21,10),(22,22,9),(23,23,8),(24,24,7),(25,25,6),(26,26,5),(27,27,4),(28,28,3),(29,29,2),(30,30,1)]
private theorem vec_30_37_0 : Fast.vectorOK 30 37 b30_37 0 bands30_37 = true := by decide +kernel
theorem cut_30_37 : (CJ0.blockMatrix source 30 ((37 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b30_37) bands30_37 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 30 37 b30_37 j bands30_37) = true
    simp [vec_30_37_0])
private def b32_34 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands32_34 := Fast.bands [(4,4,1),(5,5,2),(6,6,3),(7,7,4),(8,8,5),(9,9,6),(10,10,7),(11,11,8),(12,12,9),(13,13,10),(14,14,11),(15,15,12),(16,16,13),(17,17,13),(18,18,13),(19,19,13),(20,20,13),(21,21,12),(22,22,11),(23,23,10),(24,24,9),(25,25,8),(26,26,7),(27,27,6),(28,28,5),(29,29,4),(30,30,3),(31,31,2),(32,32,1)]
private theorem vec_32_34_0 : Fast.vectorOK 32 34 b32_34 0 bands32_34 = true := by decide +kernel
private theorem vec_32_34_1 : Fast.vectorOK 32 34 b32_34 1 bands32_34 = true := by decide +kernel
theorem cut_32_34 : (CJ0.blockMatrix source 32 ((34 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b32_34) bands32_34 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 32 34 b32_34 j bands32_34) = true
    simp [vec_32_34_0, vec_32_34_1])
private def b34_33 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands34_33 := Fast.bands [(6,6,1),(7,7,2),(8,8,3),(9,9,4),(10,10,5),(11,11,6),(12,12,7),(13,13,8),(14,14,9),(15,15,10),(16,16,11),(17,17,12),(18,18,13),(19,19,13),(20,20,13),(21,21,13),(22,22,13),(23,23,12),(24,24,11),(25,25,10),(26,26,9),(27,27,8),(28,28,7),(29,29,6),(30,30,5),(31,31,4),(32,32,3),(33,33,2),(34,34,1)]
private theorem vec_34_33_0 : Fast.vectorOK 34 33 b34_33 0 bands34_33 = true := by decide +kernel
theorem cut_34_33 : (CJ0.blockMatrix source 34 ((33 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b34_33) bands34_33 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 34 33 b34_33 j bands34_33) = true
    simp [vec_34_33_0])
private def b36_30 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands36_30 := Fast.bands [(8,8,1),(9,9,2),(10,10,3),(11,11,4),(12,12,5),(13,13,6),(14,14,7),(15,15,8),(16,16,9),(17,17,10),(18,18,11),(19,19,12),(20,20,13),(21,21,13),(22,22,13),(23,23,13),(24,24,13),(25,25,12),(26,26,11),(27,27,10),(28,28,9),(29,29,8),(30,30,7),(31,31,6),(32,32,5),(33,33,4),(34,34,3),(35,35,2),(36,36,1)]
private theorem vec_36_30_0 : Fast.vectorOK 36 30 b36_30 0 bands36_30 = true := by decide +kernel
private theorem vec_36_30_1 : Fast.vectorOK 36 30 b36_30 1 bands36_30 = true := by decide +kernel
theorem cut_36_30 : (CJ0.blockMatrix source 36 ((30 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b36_30) bands36_30 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 36 30 b36_30 j bands36_30) = true
    simp [vec_36_30_0, vec_36_30_1])
private def b38_29 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands38_29 := Fast.bands [(10,10,1),(11,11,2),(12,12,3),(13,13,4),(14,14,5),(15,15,6),(16,16,7),(17,17,8),(18,18,9),(19,19,10),(20,20,11),(21,21,12),(22,22,13),(23,23,13),(24,24,13),(25,25,13),(26,26,13),(27,27,12),(28,28,11),(29,29,10),(30,30,9),(31,31,8),(32,32,7),(33,33,6),(34,34,5),(35,35,4),(36,36,3),(37,37,2),(38,38,1)]
private theorem vec_38_29_0 : Fast.vectorOK 38 29 b38_29 0 bands38_29 = true := by decide +kernel
theorem cut_38_29 : (CJ0.blockMatrix source 38 ((29 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b38_29) bands38_29 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 38 29 b38_29 j bands38_29) = true
    simp [vec_38_29_0])
private def b40_26 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands40_26 := Fast.bands [(12,12,1),(13,13,2),(14,14,3),(15,15,4),(16,16,5),(17,17,6),(18,18,7),(19,19,8),(20,20,9),(21,21,10),(22,22,11),(23,23,12),(24,24,13),(25,25,13),(26,26,13),(27,27,13),(28,28,13),(29,29,12),(30,30,11),(31,31,10),(32,32,9),(33,33,8),(34,34,7),(35,35,6),(36,36,5),(37,37,4),(38,38,3),(39,40,1)]
private theorem vec_40_26_0 : Fast.vectorOK 40 26 b40_26 0 bands40_26 = true := by decide +kernel
private theorem vec_40_26_1 : Fast.vectorOK 40 26 b40_26 1 bands40_26 = true := by decide +kernel
theorem cut_40_26 : (CJ0.blockMatrix source 40 ((26 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b40_26) bands40_26 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 40 26 b40_26 j bands40_26) = true
    simp [vec_40_26_0, vec_40_26_1])
private def b42_25 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands42_25 := Fast.bands [(14,14,1),(15,15,2),(16,16,3),(17,17,4),(18,18,5),(19,19,6),(20,20,7),(21,21,8),(22,22,9),(23,23,10),(24,24,11),(25,25,12),(26,26,13),(27,27,13),(28,28,13),(29,29,13),(30,30,13),(31,31,12),(32,32,11),(33,33,10),(34,34,9),(35,35,8),(36,36,7),(37,37,6),(38,38,5),(39,39,4),(40,41,2)]
private theorem vec_42_25_0 : Fast.vectorOK 42 25 b42_25 0 bands42_25 = true := by decide +kernel
theorem cut_42_25 : (CJ0.blockMatrix source 42 ((25 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b42_25) bands42_25 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 42 25 b42_25 j bands42_25) = true
    simp [vec_42_25_0])
private def b44_23 : CJ1.Block where
  bank := .leftLow
  cap := 194
  free := [(12,2),(13,0)]
  vectors := [
    [[1411724213,351619042,640261541,1931280734,1301515509,682247748,1962780055,1291074543,1758330550,1475563673,34249601,2033527451,1887758978,1979927956,391185039,1982556930,558271970,68974156,802201019,298230781,967265789,967265789,298230781,802201019,68974156,558271970,1982556930],[1411724213,1070601262,1700366712,230914022,1070601487,1742352694,220427361,1070647182,687683368,787880305,1377075729,656451722,1950289476,29638480,361546559,1621010371,1067968032,1131712557,1801194895,627742319,339523470,627742319,1801194895,1131712557,1067968032],[1411724213,1789583482,2041489663,320130792,750470695,991881999,1359251795,1842101820,976287981,1942298757,1565483405,1940656970,9632506,20005974,341540585,1279469786,1919204679,1343214311,457980584,169761735,169761735,457980584,1343214311],[1411724213,377859269,1663630394,787206831,2093970297,1028618135,330633660,1511468160,1595526254,346772503,1937693122,2963848,6668658,13337316,328203269,951266517,967938162,375276149,82704435,87057300,82704435],[1411724213,1096841489,566788905,220417926,1873552371,1285772197,1175567896,335900264,1259625990,1936835166,857956,2105892,4562766,8774550,319428719,631837798,336100364,39175785,43528650],[1411724213,1815823709,881671629,1469452730,404099641,881672556,293895340,42004924,1936603286,231880,626076,1479816,3082950,5691600,313737119,318100679,17999685],[1411724213,404099496,477572133,991880597,1542925477,1469453512,955148261,1936545316,57970,173910,452166,1027650,2055300,3636300,310100819],[1411724213,1123081716,1485196850,1637390180,2036241730,1563918215,110212266,1826333050,304431353,1826448990,304709609,1827024474,305737259],[1411724213,1842063936,1773839347,1994257266,41984464,110209538,2728,1826330322,608807464,1217641526,1217774516],[1411724213,430339723,1343499624,650757642,110209042,496,2232,1826328090,913185807],[1411724213,1149321943,194177681,1175562181,1065353294,1065353635,1065355030],[1411724213,1868304163,1175562171,10,1065353284],[1411724213,1175562170,1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands44_23 := Fast.bands [(16,16,1),(17,17,2),(18,18,3),(19,19,4),(20,20,5),(21,21,6),(22,22,7),(23,23,8),(24,24,9),(25,25,10),(26,26,11),(27,27,12),(28,28,13),(29,29,13),(30,30,13),(31,31,13),(32,32,13),(33,33,12),(34,34,11),(35,35,10),(36,36,9),(37,37,8),(38,38,7),(39,39,6),(40,41,4),(41,43,2)]
private theorem vec_44_23_0 : Fast.vectorOK 44 23 b44_23 0 bands44_23 = true := by decide +kernel
private theorem vec_44_23_1 : Fast.vectorOK 44 23 b44_23 1 bands44_23 = true := by decide +kernel
theorem cut_44_23 : (CJ0.blockMatrix source 44 ((23 : ℤ) - 28)).rank ≤ 194 :=
  Fast.cell (z := b44_23) bands44_23 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 44 23 b44_23 j bands44_23) = true
    simp [vec_44_23_0, vec_44_23_1])
private def b47_19 : CJ1.Block where
  bank := .rightHigh
  cap := 192
  free := [(25,0),(26,0),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,1,3,3,1],[0,0,0,0,9,20,9,2130706427,2130706429],[0,0,0,36,36,2130706373,2130706352,2130706418,6],[0,0,0,84,2130706361,2130706073,2130706293,129,60,2130706429],[0,0,126,2130705971,2130705839,630,770,45,2130706358,1],[0,0,126,2130705425,378,2772,630,2130705341,2130706100,42],[0,84,2130705173,3024,3234,2130702275,2130702905,280,381,2130706424],[0,36,2130705449,5400,2130703697,2130694883,0,4788,860,2130706244],[9,2130705956,5175,2130694058,2130699107,16632,8316,2130704093,2130705398,36],[1,2130706301,2901,2130690483,13950,26928,2130698117,2130694553,2130705578,480],[2130706417,900,2130695744,31265,1782,2130667229,2130698117,7128,1620,2130706349],[120,2130702653,26481,2130667901,2130674753,28512,16632,2130705641,2130705677],[2130705873,10920,2130660296,24167,51975,2130702275,2130694883,2130705047,126],[1820,2130683501,57057,7150,2130661883,2130695345,3234,756],[2130702065,36036,2130657956,2130674258,19800,10296,378,2130706307],[8008,2130663533,24453,34320,2130705641,2130702545,2130705971],[2130694993,38610,2130705146,2130686270,2130702248,414,84],[12870,2130680693,2130697424,6318,2250,144],[2130694993,12012,7917,2130706108,2130705983,2130706397],[8008,2130703157,2130702884,2130705933],[2130702065,0,861,165,9],[1820,420,2130706364,2130706419],[2130705873,2130706253,2130706418,2130706432],[120,36,3],[2130706417,2130706430],[1]],
    [[0,0,0,0,16,49,50,17],[0,0,0,0,144,330,158,2130706337,2130706365],[0,0,0,576,621,2130705493,2130705077,2130706163,102],[0,0,0,1344,2130705401,2130700553,2130703893,2074,1040,2130706365],[0,0,2016,2130699251,2130696269,9630,13020,1010,2130705143,17],[0,0,2016,2130690557,4452,45144,12600,2130688681,2130700499,720],[0,1344,2130686483,46032,56364,2130642677,2130645575,3220,6652,2130706279],[0,576,2130690809,84120,2130672017,2130517013,2130695345,79128,16140,2130703159],[144,2130698846,81330,2130519458,2130569417,259182,149688,2130671513,2130687973,621],[16,2130704331,45806,2130459433,192300,451308,2130601097,2130505265,2130687353,8430],[2130706178,14252,2130539225,472810,82632,2130081545,2130534569,113256,29925,2130704969],[1904,2130646973,409122,2130150761,2130142133,418176,293832,2130700889,2130692897],[2130697593,170380,2130006097,293722,857835,2130695345,2130514703,2130678845,2226],[28560,2130352261,842478,211640,2130013433,2130487445,47124,13944],[2130638365,549276,2130026897,2130127283,272250,180576,10668,2130704165],[123760,2130064077,294866,566280,24288,2130643697,2130697445],[2130531401,563420,48906,2130396695,2130622808,4392,1554],[194480,2130346073,2130528827,83928,39420,3204],[2130536263,155012,134680,4030,2130699533,2130705737],[116688,2130674037,2130651287,2130695833,2130706133],[2130644553,2130698789,11592,2910,189],[24752,8540,2130706155,2130706249],[2130699293,2130703413,2130706049,2130706407],[1360,516,54],[2130706297,2130706405,1],[0,2130706431],[1]],
    [[0,0,0,0,136,424,441,153],[0,0,0,0,1224,2880,1459,2130705623,2130705821],[0,0,0,4896,5616,2130698648,2130694446,2130703868,918],[0,0,0,11424,2130698561,2130655718,2130682373,17539,9540,2130705821],[0,0,17136,2130646961,2130615419,77490,115920,11365,2130694688,153],[0,0,17136,2130573377,26334,387156,127980,2130554981,2130650514,6534],[0,11424,2130538433,374094,509586,2130193019,2130156065,14070,61471,2130705038],[0,4896,2130574529,698250,2130479345,2129077883,2130517937,684558,159660,2130676410],[1224,2130642281,680445,2129196038,2129415077,2116422,1399860,2130442373,2130532193,5671],[136,2130688641,384831,2128666343,1422600,3931488,2130060557,2128929977,2130489893,78380],[2130704273,120043,2129313026,3825315,1046562,2125510715,2128935125,926244,292320,2130692924],[16065,2130208509,3373083,2126396621,2125606283,3164832,2686068,33264,2130578102],[2130632177,1416820,2125018478,1901757,7308675,382536,2129066333,2130417683,20826],[238680,2127786621,6683859,2355210,2125138673,2128533185,331254,136212],[2130140945,4478656,2125551998,2125513388,1871100,1621026,141498,2130684803],[1021020,2125545069,1926639,4753320,516318,2130198257,2130613907],[2129274353,4433572,781209,2128288160,2129879708,7524,15246],[1575288,2127963693,2129073230,537498,346200,37152],[2129345073,1103102,1127763,111345,2130656963,2130699287],[918918,2130532597,2130283010,2130599693,2130699983],[2130229073,2130612157,73143,24615,2109],[185640,74228,4833,2130705719],[2130655025,2130683353,2130702320,2130706082],[9180,3236,405],[2130705617,2130706405,27],[0,2130706405],[0,2130706432],[1]],
    [[0,0,0,0,816,2584,2736,969],[0,0,0,0,7344,17680,9424,2130701645,2130702557],[0,0,0,29376,35496,2130661073,2130632067,2130689333,5814],[0,0,0,68544,2130664001,2130398993,2130548093,103588,61560,2130702557],[0,0,102816,2130358001,2130137249,437535,721980,86830,2130631193,969],[0,0,102816,2129918177,98784,2330328,884520,2129806541,2130336009,41724],[0,68544,2129706833,2155104,3201660,2127806921,2127241685,2130694253,399646,2130697541],[0,29376,2129919809,4101600,2129671577,2120902793,2129049569,4111128,1107060,2130512709],[7344,2130323321,4025520,2122047608,2122375385,12116412,9025632,2129396123,2129549573,36442],[816,2130600081,2285136,2118773213,7491660,23870088,2128244897,2119870289,2129024873,512820],[2130693513,714448,2122491107,21973380,7859742,2100476585,2118526265,5121072,2007180,2130618709],[95760,2127758061,19703124,2106869321,2098970333,16684272,16798320,820512,2129850137],[2130265538,8338540,2097908759,8652072,43349625,4756752,2121198473,2128592321,137151],[1410864,2113649421,37772280,16447860,2099442233,2116369649,1345344,936600],[2127380825,25920076,2102698739,2098814573,8812980,9771696,1237068,2130561161],[5969040,2101199709,9003852,27696240,4510968,2128057337,2130036617],[2122392413,24912316,6108102,2117513825,2125415258,2130488057,105420],[9069840,2115711453,2120616353,2349828,1959900,299304],[2122946681,5697692,6514326,958620,2130523583,2130654665],[5173168,2130055237,2128429613,2130053513,2130633293],[2128061063,2130055237,327474,119880,16599],[1007760,434084,48024,5676],[2130435113,2130582373,2130684311,2130703157],[46512,15476,756],[2130702557,2130706405,378],[0,2130706405],[0,2130706405],[],[1]]]
private def bands47_19 := Fast.bands [(0,20,28),(1,21,26),(2,22,24),(3,23,22),(4,24,20),(5,25,18),(6,26,16),(7,27,14),(8,28,12),(9,29,10),(10,30,8),(11,31,6),(12,32,4),(13,33,2)]
private theorem vec_47_19_0 : Fast.vectorOK 47 19 b47_19 0 bands47_19 = true := by decide +kernel
private theorem vec_47_19_1 : Fast.vectorOK 47 19 b47_19 1 bands47_19 = true := by decide +kernel
private theorem vec_47_19_2 : Fast.vectorOK 47 19 b47_19 2 bands47_19 = true := by decide +kernel
private theorem vec_47_19_3 : Fast.vectorOK 47 19 b47_19 3 bands47_19 = true := by decide +kernel
theorem cut_47_19 : (CJ0.blockMatrix source 47 ((19 : ℤ) - 28)).rank ≤ 192 :=
  Fast.cell (z := b47_19) bands47_19 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 47 19 b47_19 j bands47_19) = true
    simp [vec_47_19_0, vec_47_19_1, vec_47_19_2, vec_47_19_3])
private def b48_19 : CJ1.Block where
  bank := .leftLow
  cap := 186
  free := [(10,6),(11,0),(11,1),(11,2),(11,3),(11,4),(12,0),(12,1),(12,2),(13,0)]
  vectors := [
    [[2098621656,465460300,1641703032,2018265318,461417218,311381992,583123496,129707969,1978654301,964681619,2799215,2009289226,315312725,1622449151,1829506800,1711257847,1714682812,1054374546,887137693,1636695666,604207891,1294680847,1141858695,965656043,134950435,1351513447,600489973],[1748851380,1259775781,1565439662,966389493,1767334063,1249129886,62024761,1251367418,1819542971,1817524014,1977892262,1113906101,1621411523,864690,1911282696,1525943681,526404363,1951242450,2000589247,1893510408,1263275949,1696909752,969368241,1699217477,341677239],[1237177817,700816487,713020569,901706677,199016983,1108041923,1048569259,22198099,314542471,1235971785,1304047381,707983981,1909553316,1494793944,1633796466,472793042,193944673,1974569930,1452552152,1906797185,76329637,68638999,350644565],[563600967,1404998712,1577164612,390499119,1621435095,1525902754,1469570019,1655932937,1000980327,1189880362,1344364668,2047743170,1023981253,323380,2048394851,2065688957,57871277,100234807,1147839015,119598916,1128022264],[1858827263,1727325884,1417758062,1808316252,1129114525,445012531,1228512795,1729476296,314764385,248558688,852293540,716723818,1812566354,27865321,1898680514,1840964549,1730909968,329925695,698529779],[861443839,22801431,784680334,174768965,1229754554,202450984,1595135373,48425290,248555876,2109,30445382,332077309,1771026022,929877345,484493326,1245682710,1114591526],[1832863561,1038548080,1387097554,1818213937,2030817263,902343335,1912793294,1313908593,760966940,1521934435,1369743859,1867838418,251839702,1162270230,373704813],[511673563,998862826,1832049693,426309311,1781806471,1646454973,400748616,608773318,207,1826320534,1674128801,1123469947,1355920774],[1159286711,389455530,1885863433,2102818327,1380116667,400748606,6,1217546561,1217546646,1674126887,1704566434],[1644996572,1826742486,343445734,1418164996,218116625,1156669207,1034914556,608773280,1674126539],[1968803146,1535020689,1420403133,236021721,1414502590,1095791880,1]],
    [[1407941163,785616428,1384555689,459919795,1309769897,1746090180,1526512510,2058050388,593473838,388217671,516914583,1006930442,1602131828,573568611,1328250976,1872927614,1788264868,253916894,1498806243,1785271800,7772576,1879195181,1606539992,922739080,1427662107,150369687,1089642884],[1291386167,1442649659,1490815827,1932763675,1980470141,494806039,1191219746,580819478,157626028,1377435246,1290872055,124700021,1613333624,869106771,1346693108,809028807,1860227114,1681080798,112493011,807856670,827359249,1169085677,264066599,891618575,1025262949],[1153233213,1490035234,1798866015,888029529,512356868,1130784040,993451248,1685461353,575064633,854023600,1309428233,166690206,2125846505,1400457714,714943697,814101878,299115619,1832017292,570268032,790485644,1416941685,994590711,204117096],[1348575834,281493702,146952776,2086024875,548053043,1434054903,1593642557,1400917405,396910924,657061856,1274371560,699631868,700454598,1635758083,1431200045,1508909170,1076751881,739725316,132367084,1195431060,130349697],[1522274183,11853569,640216318,338832077,521379635,742888876,852891034,1812800847,140686951,2115808897,68544314,862569326,1004716994,304704969,301986730,1286643105,403199150,1434204576,885685474],[608955033,745392466,865874251,2020255685,1386915563,847505078,1919475547,1797873162,1332313595,779563180,92000256,1441649338,770839141,1747113924,1949011154,330409605,1565736063],[1094424643,1836297616,415501099,1122158736,561050018,876199339,1879923132,596871716,1365339831,1591225800,1802214902,41447451,64045370,1649416239,761049209],[492843026,1218419868,884513545,767255739,1546249730,1484519871,849540357,1508607508,1051414101,1828328004,1549526936,684630673,841827887],[2000256114,1087147030,1610274275,631915427,1948275685,659533034,385038697,2011258261,17474370,1717002232,1233523282],[1710357160,797038604,1802346586,705618772,1809235245,1635295927,679854119,1307865673,89751204],[1398725336,412992686,542074026,456801105,851257449,762044729],[1]],
    [[386163367,1445929484,1988146731,247159520,1819805888,70465890,932957615,715262945,246420043,1139334061,2126776571,1580696783,1050831828,1364753362,1436532062,628820019,813454882,744309986,2118728118,1770337731,1541689151,1178274242,1773569606,625456791,1775219193,1405387202,1206202083],[1623938881,2097455325,469507304,1496562436,2023518621,626322631,661797956,2032083977,2024394285,1901746728,1514094574,1116664911,1157998823,1947699300,1940487001,571013124,1644825526,194960492,1947220177,675389465,1050424793,2045762071,2097953775,2073392968,716689040],[1619256741,823891033,1674125579,1557350870,1834708411,1985496457,1790020376,28821612,1503092582,1588809877,1412547718,729173964,83788257,488654449,659795226,1442925840,287265286,63923431,1995449903,965576636,2034670245,859062436,56337703],[17002613,2062962827,1807854637,1001495147,1951698047,1589158598,1705517026,128879512,283081367,178303607,1919523697,1246619498,234996097,1264827519,10792271,393451408,1172131586,799397566,253658290,746756540,444000848],[1433710207,1019312208,274718078,158514719,1692788398,2049222399,527291481,2063857613,1021105969,1942666217,850461090,426835794,436785807,103184273,106550341,252528826,1682533804,1068964387,1652478156],[542616246,1420384399,1807698449,888375410,74342211,1332651416,830057039,1148786395,1606027414,261987440,1214912863,109241420,1374734699,283369670,799230432,880606553,915435862],[1250018363,1311720290,1553869713,541588965,265061435,741094177,1968283616,1331534009,449447478,183050042,362896021,708389933,2084463623,1052696638,826662088],[1780330070,159312713,2120121718,123825199,726358165,1387297109,1518632641,1694480762,408732996,242452688,1543935871,1688310835,1295291875],[1068200057,1690549851,788990109,1806805516,1803768894,529453831,1447142829,1475609844,456630102,1168065949,1823765627],[889218625,1820213616,172252508,757136630,2023292470,1968632915,1679181891,831085111,1103008587],[1598504820,14248790,1818868735,2000303982,254207588,12259663],[0,1]],
    [[1466277230,355185716,91127207,756281516,941678991,412802875,409566212,554789186,1932653385,2013181962,1287636035,729437631,143394239,834696676,127451579,1564759525,1097970727,503584448,126682622,31560163,590801586,1245605997,127418847,305936054,1955114533,268407662,1335827016],[511658397,1778005483,368048724,189987465,1769864015,1302413676,1176478829,1103316703,1469018648,287114149,719840492,2025223597,686413212,1810593007,1987314426,1231665076,357073903,1633637506,1162991033,702259329,320179262,1665321565,113431744,303317822,1517321754],[2065081678,223649023,20488073,1846284222,2041705324,1543902201,1937302246,1690698915,1987169749,196620269,958459566,2063109280,1877929793,1371427141,1583581751,1551335039,862469449,250595919,421071420,661688885,433326341,984418276,2066041682],[1652063216,1804499144,1322102443,985350559,1230575883,1851946781,207235904,1651260288,1914739146,1103338868,92924791,286769717,1602566311,3530077,493356481,163589992,712894357,77642449,1292761547,567468778,535894728],[1190238484,700985043,287800439,1192978762,1708043072,1146852976,1826670875,1559967754,898728789,159680576,1294172852,129454174,2084238208,1957689519,1208056799,1620930449,256988085,1606000095,265611254],[466536553,468646481,1588678676,2084201951,231223394,1558417741,95809568,604404834,1657551483,1374909152,1176147472,1424226486,1668954052,1283663716,1843743246,2074798160,382357525],[1398592958,1253895030,1506362343,1921887800,5553216,2062763363,1142331929,1759630299,489528420,448132431,1607392300,1790701764,2053628488,315391670,1958755966],[1642630399,1924720351,717236294,235352541,1774155380,526431458,784212638,2130692632,1588999872,583762058,1137412015,616490435,2091064795],[985578040,70690039,31025140,438994167,567589547,1608499897,1765691569,92752172,1015914523,1031706117,1430524380],[1345071509,525775200,390786672,1797411584,1799274791,734201167,442794932,931017810,193158495],[377333599,453405265,742199316,1879810039,1392666185,522327604],[0,0,1]],
    [[680093355,1018280126,1255566289,419574914,984449292,112058329,2086669623,849988532,1996288441,811659034,478381170,1233069246,1936702590,1747332729,1543737000,851519196,1359305466,67881816,1626400571,333651878,1431548563,2024066959,1826245220,471315071,1812353208,2067476326,1784005428],[93254394,129762563,2044292469,1733017722,2106786499,829175606,1528730727,1404320847,171364376,1800819004,1867114738,1086853266,1823007159,741945308,1483390785,1565406159,848718,2067967052,1202532358,1904783911,48377571,470552079,1585624522,954012215,318877217],[1819604502,1778838770,2036859848,1212690203,505107661,982216490,1041715006,1310712832,703282229,1505551317,1952137284,793588728,299733900,1287426726,651043348,585354195,1768329749,330000526,31107753,1040362272,1038268714,1953334745,2124496784],[1881825027,1014601670,1468302002,526902266,2056079695,1514913181,762367976,2127507453,507887287,247530330,2045426209,2079002609,747994198,1622999623,91620897,1387762496,1134346671,2016705257,1356806810,1049381468,1513113169],[848104372,1124875567,2094685440,1730324096,220117487,926248389,1489715841,900838014,69661158,1271028788,1312148180,943957995,2040936219,533457255,1903035999,1316023890,902209262,1763536525,2116132212],[1701431562,1562213036,800990865,1177759520,454453353,1965936168,331457471,735691356,726810802,1411831354,118332080,712108027,1427740943,975502288,756601251,72430864,252886817],[1316770512,784836844,254645868,1193804895,1198111102,1530464085,2010757316,699977659,248750914,1519293462,1701107448,831451203,609977814,1005852725,1873927176],[1114592192,1228288304,382699694,1855913274,1031864485,411039588,1237966663,768195188,138953054,81585858,699981571,712812631,190164897],[668755328,1492837031,502530142,1300283029,52586363,2031971900,2099553883,1417001065,242493700,2079962199,1885355226],[1967919268,1315129296,1452550434,999393615,677298133,181626519,1494373525,463365795,1201747586],[892718250,147717081,1330796754,2050137506,1199664023,60956002],[0,0,0,1]],
    [[312921455,1745301518,768009099,888962074,1925789018,116793488,1052390742,1342146849,1650829827,373750972,1667033051,654972339,829754749,1603163409,901496981,1195657695,1362546779,365862863,507647166,668039227,1220294060,994855591,590717468,188618533,183154416,802986852,874077856],[24022712,1150241205,796537084,2093649480,219423604,1209351790,429449503,1107409650,172082571,1899256904,89168155,1578433297,590286801,617136145,1883635888,1577016594,2049045685,1403235242,1725558683,1266709347,1088137806,1086885335,128985919,528135128,2089648816],[213355525,1459933725,518357549,1562646182,739764207,221131278,2047221752,1155738279,292691777,117568409,782923156,1282119168,831009288,1305333171,1177995754,1821596275,1518668420,815765668,944761963,1101830888,459997099,1922758207,1333600202],[1875249562,529448907,372885038,1092453814,1932869797,1711002613,1894321310,1665651967,1894903439,809061444,1062096888,1114072391,888998403,1832676386,1636639616,125238428,1330591170,1966217421,1140071787,1363536797,1812384938],[1458527434,2037787502,1112075845,1420642417,1409606892,208313296,1851595643,1988783536,743575692,1455452148,122801652,911483957,1022468962,2077704983,847156980,944815352,83887273,866035278,1207223731],[1520036860,1993407107,1669721563,1704947341,2027366224,1272944897,458887311,522280501,778907064,240105777,1027239484,1366454580,347583849,2066560678,679375457,237792824,478919394],[71118502,808225285,1292155500,422837148,997247432,1322853297,159871336,594573895,1205321818,1958068326,215208180,1801035285,838868337,1830222312,475441947],[1231138130,456677654,1668959096,1242729902,1079662958,1414484788,1275269214,14036232,1766857681,245250796,651400295,1629961552,182121774],[312541591,1634775976,540842609,1849558036,1254232395,562419661,853252020,5169715,592303278,312722366,453277347],[866506273,919166246,222470833,1236455677,192944386,1960280953,57044245,1990027136,1498636249],[1898702507,710425379,1210343786,1262471921,827214727,1789790920],[0,0,0,0,1]],
    [[520959481,673742157,1769790995,1100860729,1719700530,1162947408,1933066257,1538942495,444079130,573776261,2043875981,1120464610,1713817202,1358458610,71785048,1778904951,1753153045,732085906,1496306562,1424426576,1173525004,986296825,505682505,978311600,104527085,1916078786,1842838237],[1144259826,1978421008,2125260805,2084640456,399247465,783142564,1811095124,1068938333,1551226669,886312897,1714690962,1265830563,1588651449,1423983362,513277119,1507570528,1983487874,777499924,1995744366,473983092,373812571,942357060,2058701523,77338232,727726641],[1032980804,1086907871,1728245615,254581454,233339896,377157980,553235002,670977346,1534748252,406172741,774633510,1102049761,623882264,1570326424,1662675084,768907901,1662823560,113933741,1750468637,929709420,1908942210,2001611859,1652927402],[1252465665,202596437,957166203,1247168790,1600990064,317018128,1505967287,1247690313,991127107,1365355699,746505361,212929370,965447743,458600790,725639768,1720275337,579309387,1354015541,981691775,1508548351,592721149],[737352125,1528949930,46192457,696364240,155686004,298073051,529215068,264025407,1464297820,718493997,1920687203,1822529407,1987769218,358088424,526819801,281460589,1628190321,1540450887,1061373263],[552985232,877377313,1215706303,96751401,764393838,1192618345,1910522077,964565993,2032969563,865213137,885294493,941998568,1942933607,1008761173,665986340,2002628889,1046665042],[1764710933,451467391,149245953,1360233838,1264072401,1191347921,1300638569,1891580387,1100917027,1511470938,373742604,1877038070,763210783,383226137,576275336],[1176463208,324158584,908234401,1373319131,367421464,1634459939,1546691483,974213197,1618037201,1420099223,60498246,351441175,1036159383],[1984296235,568440865,1016831342,1469902388,952096861,1383896374,752621116,1527749218,1392309058,1669499723,1172982846],[992145792,1257351265,2115275772,1989627697,944039422,1719598041,602316853,1944243782,1577879930],[1396067855,333262945,1436884176,767440284,742639792,393527904],[],[1]],
    [[662791948,1921799696,2058236113,1109937677,402012118,647338492,424139285,604700781,117313474,1662026296,2033758019,20987149,390164560,835357843,12992897,72356403,1955650785,538458550,1887197224,477404045,1638047691,450964971,278181291,1858359731,2023563688,504940605,1170297720],[552333964,1654459937,1983552287,1395250540,784837875,518602162,197422541,193745107,1448540782,1188955503,1091806610,1611324344,1325961521,474743256,1462086988,662549181,1615148638,1748609676,1882573102,1649124695,112174614,542616964,1676255699,1752009403,438056644],[1420418072,140050313,515207107,1674693329,121634128,1636052625,1723098409,464430674,1928964434,502083238,1439091680,1870434757,870465712,676971971,540782379,1047856667,702397235,1472243187,368028231,600088568,536007018,1542151502,1586920645],[1562479805,1261228600,400393188,1063940873,641422969,940403383,316351925,2073660349,636334217,1028261132,1351130004,1369967219,812748731,1668420135,860596698,1617339008,1313116129,377211840,1476792534,157439457,437868647],[1404661067,803963365,1734606081,2006020842,1442205052,541181685,1089714308,1039949184,1516083874,40733517,1862614468,1324231660,1387606698,772419033,1237431822,1385006969,1404605363,1694687698,835317171],[1373103700,1372479307,1961660987,486267663,1496413770,2079456197,413938763,1445282755,603724237,1084608470,1961961192,243107790,1323920606,354073423,489263334,1203156035,1246159522],[1893949484,1735725402,135121407,1815711214,287988334,1977076961,341119555,1680749182,1807102705,1944289718,1186286407,1322206699,888316268,650022743,659010441],[1262633704,1088788079,1179726862,192415909,342567499,1116016797,2034934230,1421249641,1710647184,1631598937,1697542828,154310712,1365345617],[2036004449,1183597963,976461786,876910365,997356311,176988440,813255552,862125790,593373480,27900078,1549472537],[378790447,2067517319,1277513551,1884158934,1182416529,1030429653,1144242963,698777716,564742433],[978546096,2083340362,1183458799,1969995684,1869910778,1207529911],[],[0,1]],
    [[934946214,297740637,1233168793,1758546190,9518805,1866322580,1404890018,1091633565,2064951973,562348963,974798792,1576203508,88675101,1917256742,1291767855,1657348031,775526753,1148316513,872177676,1188289655,1968222749,1913680405,1156024657,639948205,584927312,89114353,940978406],[542376445,1257879646,1262727238,209046442,2086092592,5574424,723035624,464134997,1157916374,739646162,1490931312,94786910,1141204849,1595875836,1074146153,398875577,204147827,891387752,1580769917,76399580,1562318210,1798824260,1332313618,1934478137,674710135],[346912072,462877355,523533893,2072470744,314710611,458802982,456270783,360648423,1313336992,482768234,1972357976,121855305,1956984823,584688289,148659243,1629728139,774180360,816268888,1423801579,1854544139,162819169,493144205,1908820674],[1129812098,1724876763,510188373,1746775124,215485838,582985370,1146205722,1083392111,1367982308,1925193353,1373852199,1555625933,19913005,1864926252,1730594599,487545316,777853175,1802898162,2108290797,681764051,1671859784],[1257534904,617289486,1343079049,462887771,480352014,1359432509,595794920,768266015,897212606,1042414933,1955549938,154833989,1063406988,92634168,1097414046,1725040612,1985161436,1638696359,1223794559],[943151115,810211733,1768382493,52229787,1729189230,784314222,1580751210,180916699,1061766581,475443878,1844534047,234418461,1510328412,94402950,528111520,1950187491,975873948],[115637167,575950220,1288769387,265414737,466672070,1474909821,104580567,1645338302,341105855,1212513925,1761631663,1762747505,437945794,1734769309,356167554],[550581740,601612414,163404030,1062597880,1976022546,653131806,1784663816,1632212276,1839739671,242302659,1826737208,1044701332,1206091044],[1608772892,1148164612,1538650309,642413799,2078063839,997153419,28575118,1308854418,303566354,100421307,1028759959],[236198059,1340196453,794539103,1283505478,343283143,1888114923,1366215500,1967822529,1213203000],[1617576220,586391863,459712914,1423451613,823614456,1339231347],[],[0,0,1]],
    [[1637255,1984427454,2112049546,264487240,787015324,1070565066,1297000936,971216466,80739574,586204608,940018812,1380281653,1597147634,460651915,1990261957,493590505,1207791354,1088663435,116826587,1621742225,2032563589,434135465,1725106295,2097117081,282734645,1357358166,1755288130],[1066714072,828947446,1909811855,545468428,1706710976,309690595,756805063,833644623,1343853436,654636781,319059331,624864925,118331701,1976076603,812011452,236492176,158483892,879165684,1215848731,1910028842,1698352557,2053474337,341018990,75379208,175328035],[775913116,1767007097,1595011253,740435315,2098073414,1081458040,601012211,2106283277,345278683,1432002926,1863861620,327868830,1513017361,82307321,6342303,1662221160,565839749,407867327,1341606782,868928980,1161373074,1734843088,608450539],[1046869845,1195685122,408210802,81415001,258707581,1469062702,1607118604,536492229,1710339503,2129812866,686651639,473969497,1846097824,458756221,776753254,349777433,104695947,1675852144,1491858785,1405798198,1156943058],[1666513315,625758025,108299913,1062413262,1111164742,442671772,1345027683,1661495928,1846600203,1930292341,1104625546,677020599,789567960,1531304314,1815924245,1255475448,469112985,960725073,1029778008],[291066180,289580645,711073203,1690943252,403069269,623538928,1620958102,81018844,2000137147,1801895244,1123304202,463372157,1268538208,492969294,1928406286,983458671,502189386],[968870424,1271792434,489222683,523813852,1837164883,221572542,647254949,821033386,1964781741,1868990717,1467734159,1148504403,1319468110,1165292020,1643646459],[1356148763,1247904436,233743277,1702937983,13983554,488258178,1442265999,709470593,961765810,2046051871,1426458023,1359905286,805002454],[1239830377,876418431,1123219507,814801901,565760575,345218097,1682465745,1175828471,521418430,1071100238,1281415949],[406844477,1668120347,462406210,579842348,1279721547,366075613,543668538,500910907,1372805505],[774826738,1724667239,205048318,411607144,998835903,400848918],[],[],[1]]]
private def bands48_19 := Fast.bands [(20,20,1),(21,21,2),(22,22,3),(23,23,4),(24,24,5),(25,25,6),(26,26,7),(27,27,8),(28,28,9),(29,29,10),(30,30,11),(31,31,12),(32,32,13),(33,33,13),(34,34,13),(35,35,13),(36,36,13),(37,37,12),(38,38,11),(39,39,10),(40,41,8),(41,43,6),(42,45,4),(43,47,2)]
private theorem vec_48_19_0 : Fast.vectorOK 48 19 b48_19 0 bands48_19 = true := by decide +kernel
private theorem vec_48_19_1 : Fast.vectorOK 48 19 b48_19 1 bands48_19 = true := by decide +kernel
private theorem vec_48_19_2 : Fast.vectorOK 48 19 b48_19 2 bands48_19 = true := by decide +kernel
private theorem vec_48_19_3 : Fast.vectorOK 48 19 b48_19 3 bands48_19 = true := by decide +kernel
private theorem vec_48_19_4 : Fast.vectorOK 48 19 b48_19 4 bands48_19 = true := by decide +kernel
private theorem vec_48_19_5 : Fast.vectorOK 48 19 b48_19 5 bands48_19 = true := by decide +kernel
private theorem vec_48_19_6 : Fast.vectorOK 48 19 b48_19 6 bands48_19 = true := by decide +kernel
private theorem vec_48_19_7 : Fast.vectorOK 48 19 b48_19 7 bands48_19 = true := by decide +kernel
private theorem vec_48_19_8 : Fast.vectorOK 48 19 b48_19 8 bands48_19 = true := by decide +kernel
private theorem vec_48_19_9 : Fast.vectorOK 48 19 b48_19 9 bands48_19 = true := by decide +kernel
theorem cut_48_19 : (CJ0.blockMatrix source 48 ((19 : ℤ) - 28)).rank ≤ 186 :=
  Fast.cell (z := b48_19) bands48_19 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7,8,9].all (fun j => Fast.vectorOK 48 19 b48_19 j bands48_19) = true
    simp [vec_48_19_0, vec_48_19_1, vec_48_19_2, vec_48_19_3, vec_48_19_4, vec_48_19_5, vec_48_19_6, vec_48_19_7, vec_48_19_8, vec_48_19_9])
private def b51_18 : CJ1.Block where
  bank := .leftLow
  cap := 167
  free := [(11,2),(12,0)]
  vectors := [
    [[2063860741,1286779572,1128021068,376007235,2005373042,777099945,1804959853,1379404235,630118909,181578366,1950263814,1379128208,16138670,1370764234,1154913806,2041049380,1842326095,1189878088,747723540,2079031838,1143603993,1470347991,1201280186,23685262,23685262],[648960260,172684705,543121261,453993845,2058292184,643405224,1952552757,1894521516,27715762,1060923214,1933346302,1897906282,600161556,323946990,1059490040,1438605788,1232116994,444829459,2098849845,1764951007,544261037,1345050541,197386739],[1364766212,1888390800,1554162351,882920341,1829902416,83569698,1389914297,1320639586,1313868611,178029211,237641752,1368651379,2005052496,1490815786,886689052,1821654819,1099827212,273412008,562277407,2119896611,803455899],[2080572164,41778558,2047149328,284094325,752015352,1395413975,1712984797,835909114,1856497607,1635380968,162855380,1484294685,885095011,1282598434,245227757,74321573,2086269732,185494377,1376683365],[665671683,1024967278,2038793615,807718890,849498409,1704573248,568238342,936098304,1630509881,477903440,772514183,2033423378,25072390,761002946,621885048,1074083665,451303020],[1381477635,576544094,1545806635,1740773321,1796478835,509704781,16749986,1629559425,849927,950186395,436757149,173173311,318086321,1610912718,1111342907],[2097283587,827215439,584899811,1637719528,233960603,802153250,777110522,146224,852905853,1848917707,1712044504,305550126,765008551],[682383106,1776981313,1303490999,451208479,1871679903,1629367506,142069076,142154842,1278875467,1753554949,1899181908],[1398189058,1295135283,1587585189,1662786633,1629364139,1278426657,710251622,78144,1278746855],[2113995010,1512383782,1453893804,1629363775,287,426143304,852294154],[699094529,298020377,919128267,236745181,236745356],[1414900481,1913457934,1]],
    [[1420470947,1420470586,2130698403,2130592253,2129512108,2120905873,2065002949,1760687993,344514168,1728616643,642974210,297237543,1608925376,2078873048,152180365,447502334,1845143679,1932825196,450626168,285621573,1595358215,417604447,1520843369,1203284629,1187406692],[1657216107,1657215787,710228511,473393406,472498490,702271419,1604967063,2079487090,770326269,325954973,1299904983,1647941878,1923393040,1708016676,968763554,266525644,875775293,1027447616,444128338,1126439972,1542425056,1015204220,2064985787],[1893961267,1420470668,2130700456,946899300,2129891927,1414070090,1852854774,488440675,394669993,1316871613,1711038916,859506734,2103692076,117055498,732870590,440279384,956735270,1650577131,365342641,474252634,297817499],[2130706427,710235229,710230419,1420403606,2130046333,705156343,1388523646,1251606606,1365571075,1245085916,900173168,447717170,76690639,1673591,651050801,775999111,1845911425,1850061658,172382898],[236745154,1657215903,1420466746,946925788,1656689629,2126736649,685755143,1293572894,1566784438,1608007032,2058093616,373492544,401457704,993971443,313884037,792080923,258333486],[473490314,2130706257,710232051,1893917536,709823811,1417424622,691786883,2036757513,1720548113,1757349718,1196780579,264544274,1878047163,899252536,418814357],[710235474,2130706291,1420468247,1420437034,1420157183,2128421683,2117080184,2062346713,1836759637,1742629076,658855622,1619523275,2116529431],[946980634,1657216005,2130704381,2130681125,710004425,2129043135,700419723,661507267,1923523897,892872647,2027626059],[1183725794,710235399,1420469500,1420453146,2130544558,2129544041,1413625758,2096831009,1987427781],[1420470954,1420470906,2130705517,2130695093,2130601713,2129941977,2126140641],[1657216114,1657216093,710235046,1893955456,1893903096],[1893961274,1420470960],[1]]]
private def bands51_18 := Fast.bands [(23,23,1),(24,24,2),(25,25,3),(26,26,4),(27,27,5),(28,28,6),(29,29,7),(30,30,8),(31,31,9),(32,32,10),(33,33,11),(34,34,12),(35,35,13),(36,36,13),(37,37,13),(38,38,13),(39,39,13),(40,40,12),(41,41,11),(42,43,9),(43,45,7),(44,47,5),(45,49,3),(46,51,1)]
private theorem vec_51_18_0 : Fast.vectorOK 51 18 b51_18 0 bands51_18 = true := by decide +kernel
private theorem vec_51_18_1 : Fast.vectorOK 51 18 b51_18 1 bands51_18 = true := by decide +kernel
theorem cut_51_18 : (CJ0.blockMatrix source 51 ((18 : ℤ) - 28)).rank ≤ 167 :=
  Fast.cell (z := b51_18) bands51_18 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 51 18 b51_18 j bands51_18) = true
    simp [vec_51_18_0, vec_51_18_1])
private def b52_15 : CJ1.Block where
  bank := .rightHigh
  cap := 170
  free := [(26,1),(28,0)]
  vectors := [
    [[0,0,0,0,0,2130706432],[0,0,0,0,0,2130706422,4],[0,0,0,0,2130706378,55,2130706427],[0,0,0,0,2130706268,330,2130706323,4],[0,0,0,2130706103,1155,2130705608,110,2130706432],[0,0,0,2130705971,2640,2130702968,1100,2130706378],[0,0,2130705971,4158,2130697193,5775,2130705608,11],[0,0,2130706103,4620,2130689801,18480,2130700658,330],[0,2130706268,3630,2130685643,38808,2130683333,3465,2130706378],[0,2130706378,1980,2130688283,55440,2130648221,18480,2130705278],[2130706422,715,2130695543,54450,2130609413,58212,2130697193,165],[2130706432,154,2130702143,36300,2130597533,116424,2130667625,2640],[15,2130705432,15730,2130624758,152460,2130609413,16632,2130706103],[0,2130706328,4004,2130667108,130680,2130553973,55440,2130702275],[0,455,2130695422,70785,2130553973,108900,2130685643,462],[0,2130705068,22022,2130612053,130680,2130651983,4620],[0,3003,2130673400,94380,2130624758,18150,2130705971],[0,2130701428,37752,2130635648,36300,2130702803],[0,6435,2130673400,39325,2130695543,330],[0,2130699998,22022,2130690703,1980],[0,5005,2130695422,4290,2130706268],[0,2130703430,4004,2130705718],[0,1365,2130705432,55],[0,2130705978,154],[0,105,2130706422],[0,2130706418],[0,1]],
    [[0,0,0,0,0,2130706421],[0,0,0,0,0,2130706301,47],[0,0,0,0,2130705773,648,2130706364],[0,0,0,0,2130704453,3894,2130705161,45],[0,0,0,2130702473,13640,2130696863,1248,2130706422],[0,0,0,2130700889,31185,2130666173,12540,2130705821],[0,0,2130700889,49104,2130599018,66000,2130697193,120],[0,0,2130702473,54516,2130513185,211365,2130641533,3630],[0,2130704453,42768,2130465269,443520,2130446558,38280,2130705839],[0,2130705773,23265,2130496553,632016,2130052241,204435,2130693893],[2130706301,8360,2130581198,617760,2129619809,643104,2130605948,1760],[2130706421,1782,2130657593,408375,2129494673,1280664,2130285089,28215],[168,2130695279,174240,2129808008,1663200,2129658617,177408,2130702968],[2130706432,2130705341,42900,2130282933,1404810,2129076497,587664,2130662873],[15,4368,2130593177,740520,2129105603,1140480,2130490217,4752],[2130706328,2130694421,217074,2129748113,1339470,2130148073,47124],[455,24024,2130394979,929280,2129889683,182160,2130701813],[2130705068,2130670397,339768,2130031253,353925,2130670793],[3003,41184,2130423293,363000,2130602978,3168],[2130701428,2130670397,179322,2130566073,18315],[6435,24024,2130621491,36960,2130704948],[2130699998,2130694421,29172,2130700493],[5005,4368,2130699569,440],[2130703430,2130705341,990],[1365,168,2130706367],[2130705978,2130706421],[105],[2130706418],[1]]]
private def bands52_15 := Fast.bands [(0,26,27),(1,27,25),(2,28,23),(3,29,21),(4,30,19),(5,31,17),(6,32,15),(7,33,13),(8,34,11),(9,35,9),(10,36,7),(11,37,5),(12,38,3),(13,39,1)]
private theorem vec_52_15_0 : Fast.vectorOK 52 15 b52_15 0 bands52_15 = true := by decide +kernel
private theorem vec_52_15_1 : Fast.vectorOK 52 15 b52_15 1 bands52_15 = true := by decide +kernel
theorem cut_52_15 : (CJ0.blockMatrix source 52 ((15 : ℤ) - 28)).rank ≤ 170 :=
  Fast.cell (z := b52_15) bands52_15 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 52 15 b52_15 j bands52_15) = true
    simp [vec_52_15_0, vec_52_15_1])
private def b53_15 : CJ1.Block where
  bank := .rightHigh
  cap := 166
  free := [(23,2),(24,2),(25,1),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,1,1],[0,0,0,0,9,4,2130706429],[0,0,0,36,2130706415,2130706398,6],[0,0,0,84,2130706265,2130706352,80,2130706429],[0,0,126,2130705887,168,360,2130706348,1],[0,0,126,2130705425,1344,504,2130705848,44],[0,84,2130705257,3402,2130705257,2130704753,486,2130706424],[0,36,2130705545,4830,2130700385,2130705257,2184,2130706226],[9,2130706010,4224,2130695093,5292,4116,2130704921,36],[1,2130706317,2268,2130694553,16380,0,2130701729,552],[2130706419,689,2130699107,21780,2130692321,2130701141,2856,2130706349],[0,91,2130703937,15840,2130679505,5292,6048,2130705509],[0,2130706069,6149,2130682376,22176,2520,2130703031,126],[0,0,1001,2130695565,26136,2130695345,2130702023,1008],[0,0,2130704431,14157,2130686237,1980,2520,2130706307],[0,0,3003,2130692705,10692,1320,2130705719],[0,0,2130703001,9867,2130702968,2130705377,84],[0,0,3003,2130701285,396,312],[0,0,2130704431,1859,162,2130706397],[0,0,1001,2130706017,2130706361],[0,0,2130706069,39,9],[0,0,91,4],[0,0,2130706419,2130706432],[0,0,1]],
    [[0,0,0,0,14,15],[0,0,0,0,126,66,2130706373],[0,0,0,504,2130706226,2130705893,90],[0,0,0,1176,2130704201,2130705029,1220,2130706373],[0,0,1764,2130698999,1512,5715,2130705143,15],[0,0,1764,2130692573,17136,9576,2130697343,666],[0,1176,2130690179,45360,2130695849,2130678713,7479,2130706297],[0,504,2130694121,65520,2130630833,2130678209,34776,2130703265],[126,2130700556,57816,2130557123,52920,72324,2130682745,549],[14,2130704819,31212,2130546713,204120,31752,2130628817,8568],[2130706238,9516,2130606839,285120,2130552965,2130600593,45864,2130705137],[0,1260,2130672269,211860,2130369041,21168,105840,2130691817],[0,2130701428,83226,2130391910,255024,79380,2130649733,1974],[0,0,13650,2130561431,330264,2130606641,2130619493,16380],[0,0,2130679406,185328,2130465269,2130694553,44730,2130704417],[0,0,40040,2130531401,114048,38280,2130694337],[0,0,2130661388,120978,2130680198,2130685049,1386],[0,0,38610,2130647231,2130702077,5688],[0,0,2130681408,18876,5238,2130705809],[0,0,12012,2130703469,2130704885],[0,0,2130702338,2130706199,171],[0,0,910,186],[0,0,2130706328,2130706409],[],[0,0,1]],
    [[0,0,0,0,11,12],[0,0,0,0,99,55,2130706386],[0,0,0,396,2130706290,2130706004,69],[0,0,0,924,2130704750,2130705267,946,2130706388],[0,0,1386,2130700757,858,4510,2130705454,11],[0,0,1386,2130695807,12474,8019,2130699448,495],[0,924,2130693959,33726,2130700427,2130684653,5621,2130706334],[0,396,2130696995,48972,2130652841,2130681947,26499,2130704101],[99,2130701945,43164,2130598325,32340,56826,2130688811,396],[11,2130705212,23133,2130590603,141372,32340,2130647759,6237],[2130706290,6919,2130634922,199980,2130609413,2130622349,33726,2130705509],[1,858,2130682607,147015,2130479525,0,79464,2130695939],[2130706419,2130703287,55539,2130496256,160776,66528,2130665315,1386],[0,91,7865,2130614110,211266,2130653765,2130641291,11550],[0,2130706069,2130692276,112167,2130560507,2130688613,31878,2130705047],[0,1001,18876,2130606245,63162,29370,2130698117],[0,2130704431,2130687557,64977,2130695543,2130691517,924],[0,3003,14157,2130677030,2130701714,3762],[0,2130703001,2130698568,8349,3597,2130706037],[0,3003,3146,2130705487,2130705476],[0,2130704431,2130705575,2130706202,99],[0,1001,143,99],[0,2130706069,2130706422,2130706422],[0,91],[0,2130706419],[0,1]],
    [[0,0,0,0,165,190],[0,0,0,0,1485,924,2130705688],[0,0,0,5940,2130704728,2130699503,1095],[0,0,0,13860,2130682343,2130686303,15180,2130705718],[0,0,20790,2130623273,4785,74250,2130690758,175],[0,0,20790,2130549353,171270,144540,2130592858,7920],[0,13860,2130521171,485100,2130671783,2130339308,90915,2130704849],[0,5940,2130565853,716100,2129985713,2130228263,437910,2130668813],[1485,2130639443,636570,2129167973,291060,990990,2130417848,6380],[165,2130688173,343035,2129023433,1898820,776160,2129715443,101640],[2130704288,103070,2129655548,2836350,2129639213,2129154113,561330,2130691418],[14,12870,2130353333,2132625,2127629513,2130240737,1386000,2130533183],[2130706238,2130659243,817355,2127717128,1954260,1386000,2130006503,22770],[0,1260,117975,2129360913,2907630,2130373793,2129507543,194040],[0,2130701428,2130494078,1611720,2128822463,2130112433,561330,2130683333],[0,13650,283140,2129297993,686070,603900,2130563213],[0,2130679406,2130423293,880275,0,2130428243,15708],[0,40040,212355,2130336173,2130563048,67320],[0,2130661388,2130588458,85910,75735,2130699503],[0,38610,47190,1540,2130688118],[0,2130681408,2130693563,2130698678,1815],[0,12012,2145,2200],[0,2130702338,2130706268,2130706213],[0,910],[0,2130706328],[],[0,1]],
    [[0,0,0,0,66,78],[0,0,0,0,594,396,2130706134],[0,0,0,2376,2130705905,2130703607,430],[0,0,0,5544,2130697325,2130697853,6036,2130706158],[0,0,8316,2130674357,2130705861,30096,2130700331,66],[0,0,8316,2130645449,61479,61864,2130661619,3024],[0,5544,2130634361,180972,2574,2130558153,35112,2130705839],[0,2376,2130651785,269808,2130456953,2130497642,171644,2130692177],[594,2130680495,239976,2130150185,55440,400356,2130595861,2376],[66,2130699437,128403,2130093425,641256,360360,2130320234,38192],[2130705641,37774,2130326867,990792,2130421841,2130074417,213246,2130700889],[12,4356,2130582837,741015,2129694257,2130421841,537768,2130641984],[2130706277,2130691913,272734,2129712671,565488,580272,2130443093,8316],[1,936,32670,2130279545,914166,0,2130241661,71280],[2130706419,2130703001,2130654161,484242,2130163517,2130428441,208824,2130698117],[91,8580,60984,2130308585,156222,236808,2130654689],[2130706069,2130690989,2130654161,230142,38610,2130604265,5544],[1001,20592,32670,2130620765,2130645944,23760],[2130704431,2130685841,2130691913,13794,27522,2130704057],[3003,15444,4356,4004,2130700196],[2130703001,2130697853,2130705641,2130703507,594],[3003,3432,66,704],[2130704431,2130705497,0,2130706367],[1001,156],[2130706069,2130706421],[91],[2130706419],[1]],
    [[0,0,0,0,1056,1302],[0,0,0,0,9504,6864,2130701431],[0,0,0,38016,2130700295,2130658553,7209],[0,0,0,88704,2130566645,2130555161,101940,2130701813],[0,0,133056,2130203117,2130655261,516780,2130603413,1111],[0,0,133056,2129741777,903474,1116984,2129942153,51084],[0,88704,2129561597,2794176,324819,2128120553,597366,2130696389],[0,38016,2129836025,4231920,2127125801,2126793557,2960804,2130464081],[9504,2130292415,3794472,2122196393,2130623273,7125921,2128808141,40392],[1056,2130594497,2041578,2121131153,9203040,7234920,2123948099,654192],[2130693695,603944,2124709112,15135120,2128028681,2119113929,3702501,2130611569],[180,70488,2128733957,11588940,2115979985,2123876225,9596664,2129592089],[2130704093,2130469757,4337124,2115437366,6952176,11198880,2126066105,143451],[14,14040,537240,2123960925,13575276,2128896,2122168673,1247400],[2130706238,2130654953,2129837411,7566372,2123287967,2124718913,3756060,2130561497],[1260,128700,1028016,2124616745,1382832,4565880,2129786129],[2130701428,2130474773,2129809097,3377352,1330560,2128811177,97944],[13650,308880,574992,2129582585,2129416859,432432],[2130679406,2130397553,2130441443,75504,537867,2130663665],[40040,231660,84216,124564,2130588821],[2130661388,2130577733,2130689405,2130642677,10989],[38610,51480,1848,14124],[2130681408,2130692393,2130706367,2130705157],[12012,2340],[2130702338,2130706253],[910],[2130706328],[],[1]]]
private def bands53_15 := Fast.bands [(0,28,26),(1,29,24),(2,30,22),(3,31,20),(4,32,18),(5,33,16),(6,34,14),(7,35,12),(8,36,10),(9,37,8),(10,38,6),(11,39,4),(12,40,2)]
private theorem vec_53_15_0 : Fast.vectorOK 53 15 b53_15 0 bands53_15 = true := by decide +kernel
private theorem vec_53_15_1 : Fast.vectorOK 53 15 b53_15 1 bands53_15 = true := by decide +kernel
private theorem vec_53_15_2 : Fast.vectorOK 53 15 b53_15 2 bands53_15 = true := by decide +kernel
private theorem vec_53_15_3 : Fast.vectorOK 53 15 b53_15 3 bands53_15 = true := by decide +kernel
private theorem vec_53_15_4 : Fast.vectorOK 53 15 b53_15 4 bands53_15 = true := by decide +kernel
private theorem vec_53_15_5 : Fast.vectorOK 53 15 b53_15 5 bands53_15 = true := by decide +kernel
theorem cut_53_15 : (CJ0.blockMatrix source 53 ((15 : ℤ) - 28)).rank ≤ 166 :=
  Fast.cell (z := b53_15) bands53_15 (by decide +kernel) (by
    change [0,1,2,3,4,5].all (fun j => Fast.vectorOK 53 15 b53_15 j bands53_15) = true
    simp [vec_53_15_0, vec_53_15_1, vec_53_15_2, vec_53_15_3, vec_53_15_4, vec_53_15_5])
private def b53_17 : CJ1.Block where
  bank := .leftLow
  cap := 155
  free := [(11,1)]
  vectors := [
    [[1834774984,1006166928,1834775014,1953148014,177563824,1953190173,888092613,1244659072,1961882494,688900553,913256955,1134858455,1273868932,1954542671,789720254,458960699,917921398,1924528012,366604776,1344551765,1882372471,289486744,1891725376,1500386774],[1834774984,1302098377,532676637,1420471377,887798880,1065391293,1953407753,1421957752,539924742,148975811,764281144,370577311,903291621,1051251050,1869175637,720491495,197429903,1727098109,770213100,574338665,1308033806,1112159371],[1834774984,1598029826,1065353244,355118133,532680747,532710546,1420697207,1260545,538664197,1741018047,1153969530,1347314214,1686683840,1495273643,373901994,346589501,1981546835,1876257707,1024661826,1680383272],[1834774984,1893961275,1302098402,1183726164,1479661016,1183755963,236941244,1895025734,774344896,966673151,187296379,1160017835,526666005,968607638,1536000789,941295145,1040251690,836006017],[1834774984,59186291,1242912111,2071520486,1538846963,1775615433,592032244,1302993490,1602057839,1495321745,822681067,337336768,189329237,779278401,756722388,184572757],[1834774984,355117740,887794371,1183726115,355120848,1420494585,1302244092,749398,1601308441,2024719737,928667763,1539375438,780660232,2129324602],[1834774984,651049189,236745182,946980933,1538846348,2012354670,1420595855,710859976,890448465,1134271272,1925102924,1744978947],[1834774984,946980638,1420470977,1657216389,2012336392,18278,1420577577,1420988832,1600166066,1664811639],[1834774984,1242912087,177558890,1479657499,532678893,1598045818,1953238192,1598457073],[1834774984,1538843536,769421787,710235712,1953149614,1775602637],[1834774984,1834774985,1065353235,1775588910],[1834774984,1]]]
private def bands53_17 := Fast.bands [(25,25,1),(26,26,2),(27,27,3),(28,28,4),(29,29,5),(30,30,6),(31,31,7),(32,32,8),(33,33,9),(34,34,10),(35,35,11),(36,36,12),(37,37,13),(38,38,13),(39,39,13),(40,40,13),(41,41,13),(42,42,12),(43,44,10),(44,46,8),(45,48,6),(46,50,4),(47,52,2)]
private theorem vec_53_17_0 : Fast.vectorOK 53 17 b53_17 0 bands53_17 = true := by decide +kernel
theorem cut_53_17 : (CJ0.blockMatrix source 53 ((17 : ℤ) - 28)).rank ≤ 155 :=
  Fast.cell (z := b53_17) bands53_17 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 53 17 b53_17 j bands53_17) = true
    simp [vec_53_17_0])
private def b54_15 : CJ1.Block where
  bank := .leftLow
  cap := 160
  free := [(10,0),(10,1),(10,2),(10,3),(10,4),(11,0),(11,1),(11,2),(12,0)]
  vectors := [
    [[1066072435,1096665624,674710245,1074500278,1267249919,1196665115,998602450,300128082,1332584375,1419463145,659350417,854343147,1662823032,1016982753,1056571144,1033616572,103366315,832163302,1807514128,459010347,698758857,1763521747,864759957,809656565,1216445941],[1065857924,21564000,456490890,2124864440,390674152,842991839,1925417715,902169797,213217611,1434917661,685556073,2061508149,267601274,751539481,165528609,1530856757,1658493507,1240101095,578958429,748236421,1392097744,980284224,1856828730],[341820,14337909,298381851,1978575352,1660302088,319413647,998598144,605102699,415619503,607432931,1580195725,539607945,795737932,1364970676,555406984,1104147069,53343476,2001916210,859680191,1991326732,1112855021],[221607,9131402,186992841,407676547,134720464,415073185,2120146272,1554218932,1316550759,349857885,498043657,1151929700,1608440205,1099378331,846836953,2045477414,1929049583,792879045,1719437289],[135961,5508678,111159405,1490092520,15535429,2081839813,550507731,1370989207,466699916,1267282051,232115384,656560832,1784164057,1641685756,31072393,15319932,626549220],[77616,3096660,61701960,818923530,1753106961,825154578,2110088900,1986022412,1751271961,2121918127,1323028003,1862421781,291405060,1474796104,1347062480],[1065393364,1066934004,1096550674,1476898015,1951226922,496073400,142064462,1908628843,2092938751,1425348822,1347500139,1869932820,999323872],[1065371189,700809,1079116885,181526260,1808013285,1711144122,1454375028,1861902293,1801153560,769570762,1933685406],[1065359566,1065599791,4856091,64646340,653994075,1096042538,744757868,1098549973,1594920306],[1065354595,53828,1077480,14731710,154661430,1329222132,1213729264],[1]],
    [[2130623999,2127119476,2053445623,1031969516,1175182362,788839745,983063846,1921877517,1457908108,1522381872,1454370676,720710337,72346122,283644481,629927537,1307323391,683553883,1140275170,446874760,224233250,813033239,2057152286,1528539589,186581634,1413269855],[2130648815,2128245753,2078629517,1402208903,942774302,1336063614,1139682813,1989282090,1271291851,1237738146,2006420069,1168035297,1848952748,1365363271,1928916729,1921364989,801132079,603512738,1516698666,1415020425,1176050987,48647517,1598884775],[2130667589,850653719,818387846,1663853249,1602627207,1441192322,1229932797,743420033,38663172,1170659322,344629106,905366831,1561732403,1581163588,1639802116,896205743,1106511239,1469459260,2105127162,1643395767,1854161166],[1278398811,425109237,2109568813,1843655165,1352993534,1689669069,63551750,1928410148,161103236,1712826265,1919523781,599660406,2110647495,106663296,225762966,1333039304,638728981,789285258,1621078870],[852267302,2130087570,2118212315,1963096634,449618857,1895723700,191900934,825409512,1996218710,847044375,2116226806,2085101414,16381716,853151583,965623379,1962135811,1510931566],[2130697781,2130361025,2123817533,2039162507,1218838535,1262131652,892197247,19022644,517712229,2103901137,1048769939,603586766,1257881675,1551256683,1186392127],[2130701999,2130531628,2127251095,2085039185,1676791813,643840596,1507332816,1275478165,2104057286,1801676652,495201602,432191957,921598139],[2130704471,852205902,850773008,2110742057,1931269845,526771919,1552898171,875388005,1539778854,1200778864,277014526],[1278423177,426114676,2130180359,2123675264,2059284761,1969330203,1042722354,1176770985,1312714913],[852282428,2130700729,2130591589,2129127359,2114036255,1560502660,1069659173],[0,1]],
    [[1521940098,811999160,1934273368,1309844010,975160627,1775516462,1096041779,122807294,1371637897,1591682910,934348447,1234865901,1455394343,993517457,1536929465,1473234101,2119763659,822228996,395977316,1392940482,201933045,1656586458,1709217422,1807913084,35527779],[608778094,206085,613133840,60996795,634751325,980915621,1702035532,498003270,456486275,1635116550,217817692,1612101143,1598723786,1214216590,1729131525,1411905527,971208393,578179285,1077671510,462682547,644999142,1282559510,243515973],[1217549774,1339437052,428968360,1459415600,399668874,1128897301,556897126,811746346,1780692844,1710592778,1814941438,907647684,1226152313,866878322,333801156,270431024,1471671562,1795145896,1425727143,352501782,1657960183],[1704567226,568274060,711990573,23843888,951969253,2092866134,1972037752,1277617847,1239605682,1012430232,2068088151,972958194,802848059,1386153494,1269029291,373614982,1991077511,356059164,1411924793],[426142547,51089,1031937,13853820,139084957,261415646,1014401879,1570535745,1266559709,1022962285,147279738,1784852351,612086675,1901358160,439525725,114830955,1166118204],[709,28323,913725313,2036766887,683814774,1511655007,1132228416,1256438528,977850679,225886584,281298899,1301743944,260408698,1233850487,1134339998],[913160260,1116098538,101743659,1221273177,2066362830,1006730941,1976790400,952703264,1689726290,2084234175,325981256,1410463210,1371463347],[1521933324,1948080624,1643809622,1219161828,16183726,130557037,1734606344,807617425,1790165312,816856957,331531556],[182632034,1278425973,608815203,1421033692,5739757,1325837532,756064596,767535160,1991192947],[1643687831,202924867,710244485,124555,1322441,863776767,85140516],[0,0,1]],
    [[304386253,2130689900,1217190636,2125646802,1164089862,1682916461,1163358610,664396093,975358912,172052674,146034053,575761616,373141626,402954544,1588652209,1125465435,1215678255,74438189,576614793,1547375503,834742960,356734977,678044827,854769070,2022233150],[2130706169,1826308533,1826081445,240175175,2096005610,1844035994,172575830,1410884067,933706884,1381207088,153187640,1100659904,2114570049,532962623,1465999147,1489329974,1737361014,825964352,554364596,1012451801,1845435288,463416962,688001026],[608773090,547888539,121600658,2128584706,2108924981,1952974877,1356196766,156685669,2028693016,1711163891,1122733401,739991681,826924306,820740011,1632159999,109148119,1758057619,2033503512,216739136,576166703,414838017],[1278423747,852277926,2130611217,2129412353,2117579053,1598544993,1846885873,208391814,1183161102,1278943036,1610515428,1750304397,1162768448,417785859,216131644,114660883,157693776,1152356921,1227196286],[2130706365,2130703676,2130650717,2129957896,2123184491,244088888,207262422,152160106,1478982402,1656827345,356256719,1660236612,1274540513,983238074,852029265,756904388,631463417],[2130706395,2130704914,1217516181,2130302128,1822281057,1489671265,394230868,910099123,333985867,786082795,1994949519,997883687,2036179038,1238354801,457459363],[1217546514,608772510,2130691431,1460856837,606787106,897260053,2024453949,1217393452,1698022326,1371148089,337509214,1715539515,864586558],[304386625,852282248,1643681385,2130620865,1216686728,2123749184,1657401017,2099142003,724631915,1835459510,1723936100],[1278423857,547895830,1826317610,1521903664,2130404263,423634655,1687049524,2024882474,46033744],[608773266,1826319777,1826319337,2130699996,2130637674,2130105164,2126226104],[0,0,0,1]],
    [[1369739860,1674126927,1826329354,913295717,914594891,12022134,83195970,184732531,819238453,1908219658,1240759333,370343798,1197254407,497791616,324543821,1104382130,1149259282,370757711,323821940,293976532,333279691,1730409460,1876493133,406310421,858768475],[456579957,304386935,1826326182,1887286405,929338,7679628,52477458,913730962,1872847834,747923056,913158148,743522727,1377982183,557715243,372492186,588954184,1703156122,1601312792,1816915338,285016767,107056696,1592926336,355621923],[304386638,1521933364,730532031,56653,581790,4749522,32104230,1158803354,1532603904,1639086598,1117858067,1412745724,596943666,196016780,358222042,1491142247,9695116,539954947,451813643,1422390145,106279095],[3,1704565270,2533,34440,349566,2825228,871217800,108201296,537802330,229330155,725494986,1541158383,146522656,607672451,212013124,1583295924,536645031,895460797,904060804],[852282575,73,1476,19844,199588,123356282,1532610691,1887108602,301440282,1321188674,1339921129,1225421174,1597994730,1623623543,1122172040,1118405885,108489711],[1,40,800,1521943835,1826426514,1827173514,1527619515,32406400,161120570,708930508,1877010745,1987897366,525446138,970267984,1395538875],[1065353217,760966603,1674126876,517462498,913212114,1217965395,2805179,16112057,1115808020,1273120304,825338197,1196697398,1575852530],[1369739850,608773275,1187108037,913162129,913182362,182286,1239389,250758964,950323794,777948208,994650784],[456579950,943598566,1826319856,608774028,7831,65231,1278881535,1220322548,1536750160],[91315990,1521933167,304386645,164,1763,1704580660,116292],[0,0,0,0,1]],
    [[217878,9464026,203565890,761267941,706264970,2108846789,1753793665,1142564295,1158120304,1644529903,1247121412,2125772235,836674870,1522133445,232248445,1782191781,1538897781,1924668966,372183751,430998229,1755782707,1671000201,699500386,1227149187,1746472500],[150777,6428970,135901737,1899716148,584265258,1240217218,1987885899,1567648236,298339082,1799335283,341859776,37074159,1129853285,1336513130,2052129064,1804508603,1674028154,2073630992,1354697070,1038085854,1740723923,1712821888,1959015390],[100468,430348585,513617737,1204472388,1705310639,666001949,313421123,457170461,614936563,1821681042,1726362235,2078678702,1996720795,1123144550,1967748138,1833539487,831837603,1124181927,476141720,556526279,1760143596],[1704629041,1281053911,53847920,731436300,1024752800,1079060806,948643,1041342982,641646043,578992752,2068129221,1374078515,108930972,1947513854,1463012553,1031039775,59107006,622845398,470929814],[426179593,1551816,31340694,420873138,2097537139,1079665939,1986682779,1055586722,12018399,1994097652,1296051814,1870485465,1564999540,993781315,575365215,923358052,1826694805],[21259,849198,16960335,225863672,125453593,979978796,596543982,809491400,699189592,291810562,1580504242,1212256561,1100335229,1001087862,638483813],[10614,419290,8312366,110269434,1100861620,294356616,1434978729,1581494126,266880568,1263748193,1808742795,2015667871,1852665488],[4539,426319429,429667093,46909032,471693066,1689643555,1212233528,1001622619,1861050918,2044172554,1047843875],[1704566654,1278483093,1181298,15934822,163421244,505317934,1405122059,2115066404,1818209369],[426141586,11938,243821,3399228,36374961,1170834404,246154102],[],[1]],
    [[1217534298,1927250826,1104663043,1664097000,417902821,573142320,933830419,1605962719,978364354,391960536,2083730990,564309762,1778022388,1633961348,432383476,1768324984,560934209,1383714324,2123024098,1010260360,155397631,243970209,1769382451,1046619144,1823486663],[913151466,2130346979,905563335,2024524337,1026087968,1529488753,1590363594,1255659672,1391319963,524198689,771258153,448060154,1192243497,382159114,2127211167,1408573149,1174993609,397563683,1029377324,1934649147,991992272,1425839501,427912000],[1826314206,2008717603,1699696648,643191723,1442549909,775920861,536034741,8396589,39156754,1320270802,93730822,463044055,722464006,589495477,411498333,1936035882,1024905961,1300843903,2085311997,1779040974,1090189186],[426137749,1562372450,1417489430,2090190535,1009367216,797095343,1594537222,1255186231,1173354943,399810102,1986061240,1033873909,424698420,254582415,922957304,577898130,794867023,1069539771,1659130122],[1704563040,2130621084,2128981821,2107527989,1897598641,1112028659,305747230,1354203510,858653126,832131718,963346944,2056495110,1340105782,465376454,1765198676,1955060984,275818610],[2130705274,2130660105,303460399,1611043726,789575841,1445858052,507783850,728885394,188262509,614520386,1205517035,2083939882,839726014,901925118,871967622],[304386061,1318986105,506861419,1820342142,1563571988,940042522,1039447054,30742039,1415976137,1461230279,263632020,2059768656,1132949981],[1217546292,791395758,1399990153,1823805422,2105332357,1924418702,2003601584,1255607898,2078439952,1078749475,1364852076],[1339301108,852279477,913097857,709394341,2122034777,779856605,1194909416,1464299469,429612580],[1400178498,1014621504,1420458468,2130531029,2128814982,1261730519,2005186817],[],[0,1]],
    [[1826320136,710250071,203238106,4454700,960193085,393868174,594554347,1413655868,751572876,1785533656,737348612,644644542,82735291,244578891,1643036765,1254824569,23355582,399215279,196851199,220263698,915902094,1846966331,1465360301,421901478,856304633],[231,304396475,304594583,1890103681,30241053,249860688,1707670008,1405536976,374341058,1049956725,1986005012,517083673,1542305155,234342791,1198025940,310778260,1270602125,69849838,608898813,626067692,429248215,319362261,1877518529],[1521933319,304393019,730660672,712063879,18773700,153296376,326573069,1467626374,1896129988,363641726,727383508,1181598085,2075347128,1780024877,60137645,323153038,143501187,1973738094,1752551576,1982298681,235936046],[96,284098142,1420551875,1100076,1431640230,800573511,1458434396,2048458794,1648363086,1388225909,801259812,1615626676,1698511825,1603010924,597134323,648516204,1147829753,1767802582,39124272],[852282630,2302,46540,625988,6302192,172400646,1860205283,1625795201,1073438452,1697942999,2109698716,1201569945,2111516973,497022272,931100541,822661265,770906098],[31,1240,913184717,710566871,307707753,635406278,279364413,1017155880,813885089,1415028189,1233844239,1934922811,2066568561,1377990200,1079720229],[913159915,101462811,1420482892,669809631,103057745,520158589,86403564,802932139,2028247256,596467167,112985181,1400556597,641016399],[1826319806,248,1339306125,66152,913829957,5468580,37407333,1681262676,1136346072,1251253713,93208938],[2,2008951859,304388231,1319030525,225828,1896990,1291849147,82154652,1964421727],[243509307,1014622126,1724857901,4428,48187,1704994284,3255000],[],[0,0,1]],
    [[1521938525,1522165345,1222530806,1288258166,746042355,1983435269,589019240,1118220771,1308116454,1352894595,2013035559,125799621,1995310044,134833880,371213260,1831286479,856981832,548257962,862941986,1522282167,743204283,1148311069,939224930,523922875,1789162011],[608776918,155340,612051748,45786636,476154765,1802836807,1319926764,254002113,1668830848,210459459,1464908697,183146752,1007552132,1886295645,678284522,963835072,1760963962,1097584800,867827752,401169966,1705972538,1661980506,180940513],[1217548922,913259751,2073870,28548210,293084550,263017825,1284361291,565099055,638412036,2120526257,1659702934,1830667411,257469322,1161648502,1921461513,1100008587,1091363984,1383228771,1976396061,1523191588,1409120128],[1486,61092,1250490,16997720,172634610,1397306988,863440634,529154215,2034242135,189854605,1499847403,2117872708,291861287,270566756,529307280,1782784440,132886002,68348511,1988021139],[867,35115,709860,9552180,96257760,774638256,921996554,1943110351,732717708,1464442160,2053513504,2026765114,1176140685,760256060,946334825,619619115,851554480],[465,18600,913532397,613753558,658773778,1315049757,561210067,524679169,604339587,46001806,1724006183,1134505952,1396025573,1032019531,720022436],[913160122,1826328609,1522108750,1219891437,632367748,190648770,1287242970,1372080530,70414216,744839096,197203288,1288498206,1732919002],[1521933256,1521936709,1217617301,1218498116,9681750,79414452,546235218,190857610,969935452,493099693,740154907],[608773294,1092,608795368,302970,3161115,26739567,190671804,2089347297,2127252074],[1217546538,913160097,4110,58620,642825,5774904,44217480],[],[],[1]]]
private def bands54_15 := Fast.bands [(26,26,1),(27,27,2),(28,28,3),(29,29,4),(30,30,5),(31,31,6),(32,32,7),(33,33,8),(34,34,9),(35,35,10),(36,36,11),(37,37,12),(38,38,13),(39,39,13),(40,40,13),(41,41,13),(42,43,12),(43,45,10),(44,47,8),(45,49,6),(46,51,4),(47,53,2)]
private theorem vec_54_15_0 : Fast.vectorOK 54 15 b54_15 0 bands54_15 = true := by decide +kernel
private theorem vec_54_15_1 : Fast.vectorOK 54 15 b54_15 1 bands54_15 = true := by decide +kernel
private theorem vec_54_15_2 : Fast.vectorOK 54 15 b54_15 2 bands54_15 = true := by decide +kernel
private theorem vec_54_15_3 : Fast.vectorOK 54 15 b54_15 3 bands54_15 = true := by decide +kernel
private theorem vec_54_15_4 : Fast.vectorOK 54 15 b54_15 4 bands54_15 = true := by decide +kernel
private theorem vec_54_15_5 : Fast.vectorOK 54 15 b54_15 5 bands54_15 = true := by decide +kernel
private theorem vec_54_15_6 : Fast.vectorOK 54 15 b54_15 6 bands54_15 = true := by decide +kernel
private theorem vec_54_15_7 : Fast.vectorOK 54 15 b54_15 7 bands54_15 = true := by decide +kernel
private theorem vec_54_15_8 : Fast.vectorOK 54 15 b54_15 8 bands54_15 = true := by decide +kernel
theorem cut_54_15 : (CJ0.blockMatrix source 54 ((15 : ℤ) - 28)).rank ≤ 160 :=
  Fast.cell (z := b54_15) bands54_15 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7,8].all (fun j => Fast.vectorOK 54 15 b54_15 j bands54_15) = true
    simp [vec_54_15_0, vec_54_15_1, vec_54_15_2, vec_54_15_3, vec_54_15_4, vec_54_15_5, vec_54_15_6, vec_54_15_7, vec_54_15_8])
private def b58_12 : CJ1.Block where
  bank := .rightHigh
  cap := 144
  free := [(20,4),(22,3),(24,2),(26,1),(28,0)]
  vectors := [
    [[0,0,0,0,1],[0,0,0,8,2130706429],[0,0,0,28,2130706393,6],[0,0,56,2130706265,80,2130706429],[0,0,70,2130706041,420,2130706353,1],[0,56,2130705873,1176,2130705873,40],[0,28,2130705929,1960,2130704473,420,2130706425],[8,2130706153,2016,2130702513,1960,2130706265],[1,2130706345,1260,2130701729,4900,2130705257,28],[2130706421,440,2130703073,7056,2130702513,392],[0,66,2130705113,5880,2130699377,1960,2130706377],[0,2130706213,2640,2130699377,4704,2130705873],[0,0,495,2130702737,5880,2130704417,70],[0,0,2130705641,3696,2130703073,504],[0,0,0,924,2130703793,1260,2130706377],[0,0,0,2130705641,1320,2130706153],[0,0,0,0,495,2130705993,28],[0,0,0,0,2130706213,88],[0,0,0,0,66,2130706425],[0,0,0,0,2130706421],[0,0,0,0,1]],
    [[0,0,0,0,9],[0,0,0,72,2130706398],[0,0,0,252,2130706082,51],[0,0,504,2130704957,684,2130706400],[0,0,630,2130702989,3600,2130705767,8],[0,504,2130701519,10080,2130701753,324],[0,252,2130702023,16758,2130690053,3420,2130706370],[72,2130703997,17136,2130673799,15960,2130705101],[9,2130705677,10584,2130667625,39690,2130697109,216],[2130706334,3600,2130679217,56448,2130675563,3024],[1,495,2130696173,45864,2130651749,14994,2130706013],[2130706421,2130704948,19440,2130653513,35280,2130702275],[0,66,2970,2130680729,42336,2130691817,504],[0,2130706213,2130702275,24192,2130683249,3528],[0,0,495,4158,2130690233,8316,2130706055],[0,0,2130705641,2130703463,7560,2130704669],[0,0,0,924,1485,2130704093,168],[0,0,0,2130705641,2130705938,432],[0,0,0,495,99,2130706397],[0,0,0,2130706213,2130706424],[0,0,0,66],[0,0,0,2130706421],[0,0,0,1]],
    [[0,0,0,0,45],[0,0,0,360,2130706263],[0,0,0,1260,2130704723,241],[0,0,2520,2130699233,3250,2130706281],[0,0,3150,2130689633,17145,2130703343,36],[0,2520,2130682493,48000,2130684653,1470],[0,1260,2130685013,79590,2130630233,15570,2130706153],[360,2130694673,80892,2130555233,72600,2130700493],[45,2130702833,49350,2130528269,179550,2130664913,945],[2130705983,16320,2130583793,252252,2130569933,13200],[10,2025,2130662153,199920,2130468293,64890,2130704633],[2130706323,2130701033,79920,2130482993,149940,2130688793],[1,550,9450,2130605633,173460,2130645701,2100],[2130706421,2130704783,2130695093,90720,2130614033,14364],[0,66,3300,9450,2130648113,32340,2130704921],[0,2130706213,2130701813,2130701033,26280,2130699713],[0,0,495,4620,2025,2130698513,630],[0,0,2130705641,2130703133,2130705983,1440],[0,0,924,1650,45,2130706313],[0,0,2130705641,2130705883],[0,0,495,110],[0,0,2130706213,2130706423],[0,0,66],[0,0,2130706421],[0,0,1]],
    [[0,0,0,0,165],[0,0,0,1320,2130705828],[0,0,0,4620,2130700328,836],[0,0,9240,2130680693,11330,2130705917],[0,0,11550,2130646373,59895,2130695884,120],[0,9240,2130620963,167640,2130631908,4928],[0,4620,2130630203,277200,2130445898,52305,2130705509],[1320,2130664853,279972,2130191633,243540,2130686798],[165,2130693893,168630,2130105371,598950,2130569483,3080],[2130704948,54120,2130300335,831600,2130259283,42900],[55,5940,2130566183,643566,2129937203,209220,2130700658],[2130705883,2130692573,242880,2130004655,475860,2130650333],[11,2475,20790,2130410753,533610,2130516551,6600],[2130706312,2130699833,2130685643,258720,2130426923,44352],[1,605,11550,13860,2130543413,96558,2130701813],[2130706421,2130704618,2130692573,2130700493,72600,2130686567],[0,66,3630,11550,1485,2130684653,1848],[0,2130706213,2130701351,2130699833,2130706268,3960],[0,495,5082,2475,0,2130706103],[0,2130705641,2130702803,2130705883],[0,924,1815,55],[0,2130705641,2130705828],[0,495,121],[0,2130706213,2130706422],[0,66],[0,2130706421],[0,1]],
    [[0,0,0,0,495],[0,0,0,3960,2130704673],[0,0,0,13860,2130688613,2376],[0,0,27720,2130631193,32340,2130704993],[0,0,34650,2130530873,171270,2130676865,330],[0,27720,2130456953,479160,2130497213,13608],[0,13860,2130484673,790020,2129975813,144606,2130703913],[3960,2130586313,792792,2129268953,672100,2130652841],[495,2130670793,471240,2129043233,1643895,2130333533,8316],[2130702473,146520,2129603177,2257200,2129496653,115500],[220,13860,2130342113,1708476,2128651193,559350,2130691033],[2130704453,2130678713,610632,2128876913,1255320,2130557933],[66,7920,34650,2129980169,1372140,2130210641,17325],[2130705773,2130687953,2130678713,626472,2129994953,114840],[12,2970,27720,13860,2130314393,243936,2130694553],[2130706301,2130698513,2130678713,2130702473,174240,2130656537],[1,660,13860,18480,495,2130654161,4620],[2130706421,2130704453,2130689801,2130698513,0,9504],[66,3960,13860,1980,0,2130705641],[2130706213,2130700889,2130698513,2130706213],[495,5544,2970],[2130705641,2130702473,2130705773],[924,1980,66],[2130705641,2130705773],[495,132],[2130706213,2130706421],[66],[2130706421],[1]]]
private def bands58_12 := Fast.bands [(0,35,24),(1,36,22),(2,37,20),(3,38,18),(4,39,16),(5,40,14),(6,41,12),(7,42,10),(8,43,8),(9,44,6),(10,45,4),(11,46,2)]
private theorem vec_58_12_0 : Fast.vectorOK 58 12 b58_12 0 bands58_12 = true := by decide +kernel
private theorem vec_58_12_1 : Fast.vectorOK 58 12 b58_12 1 bands58_12 = true := by decide +kernel
private theorem vec_58_12_2 : Fast.vectorOK 58 12 b58_12 2 bands58_12 = true := by decide +kernel
private theorem vec_58_12_3 : Fast.vectorOK 58 12 b58_12 3 bands58_12 = true := by decide +kernel
private theorem vec_58_12_4 : Fast.vectorOK 58 12 b58_12 4 bands58_12 = true := by decide +kernel
theorem cut_58_12 : (CJ0.blockMatrix source 58 ((12 : ℤ) - 28)).rank ≤ 144 :=
  Fast.cell (z := b58_12) bands58_12 (by decide +kernel) (by
    change [0,1,2,3,4].all (fun j => Fast.vectorOK 58 12 b58_12 j bands58_12) = true
    simp [vec_58_12_0, vec_58_12_1, vec_58_12_2, vec_58_12_3, vec_58_12_4])
private def b59_13 : CJ1.Block where
  bank := .leftLow
  cap := 131
  free := [(10,1)]
  vectors := [
    [[1507085038,155905350,1766927317,1870864693,1143311986,519741790,1143745146,1873687968,1782458092,230108089,1818736547,1161610170,1741327467,962569535,1699528838,1067135032,270347389,180590548,814605798,1526984093,1164750689,400385130],[1507085038,779526745,987400572,883464121,259847865,259893925,883851221,989836747,792621345,1568193177,250543370,911066800,830260667,132308868,1567219970,1630621495,770432327,1540864654,1404447577,122536516],[1507085038,1403148140,1714958865,1299211689,1091342609,1299257749,1715299905,1405243275,1518084503,50108674,200434696,710632104,119628563,12680305,1554539665,76081830,694350497,846514157],[1507085038,2026769535,1818895763,1611022359,1611026683,1818937499,2027068839,1508880869,9203634,40905040,159529656,551102448,1699232548,444154190,1110385475,1096402788],[1507085038,519684497,1299211266,311811093,1299215590,519721909,1507346930,1533939,7669695,33235345,126294311,424808137,1274424411,1300436212],[1507085038,1143305892,155905374,155905719,1143309871,1507118471,228459,1305480,6364215,26871130,99423181,325384956],[1507085038,1766927287,519684520,1766927632,1507088672,29799,198660,1106820,5257395,21613735],[1507085038,259842249,259842271,1507085361,3311,26488,172172,934648],[1507085038,883463644,1507085060,301,3010,23478],[1507085038,1507085039,21,280],[1507085038,1]]]
private def bands59_13 := Fast.bands [(31,31,1),(32,32,2),(33,33,3),(34,34,4),(35,35,5),(36,36,6),(37,37,7),(38,38,8),(39,39,9),(40,40,10),(41,41,11),(42,42,12),(43,43,13),(44,44,13),(45,46,12),(46,48,11),(47,50,10),(48,52,8),(49,54,6),(50,56,4),(51,58,2)]
private theorem vec_59_13_0 : Fast.vectorOK 59 13 b59_13 0 bands59_13 = true := by decide +kernel
theorem cut_59_13 : (CJ0.blockMatrix source 59 ((13 : ℤ) - 28)).rank ≤ 131 :=
  Fast.cell (z := b59_13) bands59_13 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 59 13 b59_13 j bands59_13) = true
    simp [vec_59_13_0])
private def b60_11 : CJ1.Block where
  bank := .rightHigh
  cap := 135
  free := [(18,5),(20,4),(22,3),(24,2),(26,1)]
  vectors := [
    [[0,0,0,2130706432],[0,0,0,2130706426,4],[0,0,2130706412,35,2130706427],[0,0,2130706398,126,2130706363,4],[0,2130706398,245,2130706118,70,2130706432],[0,2130706412,280,2130705698,420,2130706398],[2130706426,189,2130705453,1225,2130706118,7],[2130706432,70,2130705677,1960,2130705208,126],[11,2130706118,1764,2130703983,735,2130706412],[0,2130706378,840,2130703787,1960,2130706188],[0,165,2130704963,2646,2130705453,35],[0,0,2130706103,1764,2130704669,280],[0,0,462,2130704963,756,2130706398],[0,0,0,2130705971,840,2130706244],[0,0,0,330,2130706118,21],[0,0,0,0,2130706268,70],[0,0,0,0,55,2130706426],[0,0,0,0,0,2130706422],[0,0,0,0,0,1]],
    [[0,0,0,2130706425],[0,0,0,2130706377,31],[0,0,2130706265,272,2130706388],[0,0,2130706153,980,2130705905,29],[0,2130706153,1904,2130704053,512,2130706426],[0,2130706265,2170,2130700889,3080,2130706185],[2130706377,1456,2130699083,8960,2130704193,48],[2130706425,532,2130700833,14210,2130697753,868],[80,2130704165,12544,2130689283,5040,2130706293],[2130706432,2130706073,5712,2130688401,13230,2130704809],[11,960,2130697025,17248,2130700063,224],[0,2130706378,2130704753,10584,2130695457,1750],[0,165,2016,2130698201,4480,2130706223],[0,0,2130706103,2130704753,4368,2130705369],[0,0,462,960,2130704921,112],[0,0,0,2130705971,2130706073,308],[0,0,0,330,80,2130706405],[0,0,0,0,2130706268,2130706425],[0,0,0,0,55],[0,0,0,0,2130706422],[0,0,0,0,1]],
    [[0,0,0,2130706397],[0,0,0,2130706181,135],[0,0,2130705677,1188,2130706243],[0,0,2130705173,4284,2130704192,119],[0,2130705173,8316,2130696317,2115,2130706405],[0,2130705677,9450,2130682913,12744,2130705434],[2130706181,6300,2130675437,36960,2130697397,189],[2130706397,2268,2130683123,58086,2130671573,3420],[324,2130697277,50274,2130638393,19740,2130705893],[2130706424,2130705137,21840,2130636755,51030,2130700217],[90,3024,2130672329,64386,2130682493,840],[2130706432,2130706028,2130701897,36456,2130666743,6426],[11,1080,4536,2130679385,15750,2130705677],[0,2130706378,2130704543,2130703409,13776,2130702779],[0,165,2268,1296,2130701813,378],[0,0,2130706103,2130704543,2130706109,924],[0,0,462,1080,36,2130706349],[0,0,0,2130705971,2130706028],[0,0,0,330,90],[0,0,0,2130706268,2130706424],[0,0,0,55],[0,0,0,2130706422],[0,0,0,1]],
    [[0,0,0,2130706313],[0,0,0,2130705593,435],[0,0,2130703913,3840,2130705838],[0,0,2130702233,13860,2130699383,364],[0,2130702233,26880,2130674573,6500,2130706349],[0,2130703913,30450,2130632513,39195,2130703423],[2130705593,20160,2130609623,113280,2130679208,560],[2130706313,7140,2130634613,176400,2130601913,10125],[960,2130679133,149688,2130504833,58080,2130704858],[2130706388,2130703073,61950,2130505085,148050,2130688433],[405,6720,2130613823,181440,2130638183,2400],[2130706423,2130704813,2130698033,95550,2130596813,18060],[100,3780,6720,2130637343,42840,2130704333],[2130706432,2130705983,2130700763,2130703073,34650,2130696605],[11,1200,5670,960,2130694883,1008],[0,2130706378,2130704333,2130702653,2130706313,2310],[0,165,2520,1620,0,2130706223],[0,0,2130706103,2130704333,2130706028],[0,0,462,1200,45],[0,0,2130705971,2130705983],[0,0,330,100],[0,0,2130706268,2130706423],[0,0,55],[0,0,2130706422],[0,0,1]],
    [[0,0,0,2130706103],[0,0,0,2130704123,1155],[0,0,2130699503,10230,2130704893],[0,0,2130694883,36960,2130688118,924],[0,2130694883,71610,2130623603,16555,2130706223],[0,2130699503,80850,2130514703,99825,2130698887],[2130704123,53130,2130456953,287430,2130638233,1386],[2130706103,18480,2130523943,443520,2130445898,25025],[2310,2130639443,369138,2130209453,142725,2130702583],[2130706268,2130699503,145530,2130221333,359370,2130662708],[1320,11550,2130495761,429660,2130542753,5775],[2130706378,2130701813,2130694883,212982,2130450023,42900],[495,9240,6930,2130553973,99330,2130701483],[2130706422,2130704453,2130694883,2130704123,76230,2130683795],[110,4620,9240,330,2130681023,2310],[2130706432,2130705938,2130699503,2130701813,0,5082],[11,1320,6930,1320,0,2130705971],[0,2130706378,2130704123,2130701813,2130706268],[0,165,2772,1980],[0,2130706103,2130704123,2130705938],[0,462,1320,55],[0,2130705971,2130705938],[0,330,110],[0,2130706268,2130706422],[0,55],[0,2130706422],[0,1]]]
private def bands60_11 := Fast.bands [(0,38,23),(1,39,21),(2,40,19),(3,41,17),(4,42,15),(5,43,13),(6,44,11),(7,45,9),(8,46,7),(9,47,5),(10,48,3),(11,49,1)]
private theorem vec_60_11_0 : Fast.vectorOK 60 11 b60_11 0 bands60_11 = true := by decide +kernel
private theorem vec_60_11_1 : Fast.vectorOK 60 11 b60_11 1 bands60_11 = true := by decide +kernel
private theorem vec_60_11_2 : Fast.vectorOK 60 11 b60_11 2 bands60_11 = true := by decide +kernel
private theorem vec_60_11_3 : Fast.vectorOK 60 11 b60_11 3 bands60_11 = true := by decide +kernel
private theorem vec_60_11_4 : Fast.vectorOK 60 11 b60_11 4 bands60_11 = true := by decide +kernel
theorem cut_60_11 : (CJ0.blockMatrix source 60 ((11 : ℤ) - 28)).rank ≤ 135 :=
  Fast.cell (z := b60_11) bands60_11 (by decide +kernel) (by
    change [0,1,2,3,4].all (fun j => Fast.vectorOK 60 11 b60_11 j bands60_11) = true
    simp [vec_60_11_0, vec_60_11_1, vec_60_11_2, vec_60_11_3, vec_60_11_4])
private def b62_11 : CJ1.Block where
  bank := .leftLow
  cap := 120
  free := [(10,0)]
  vectors := [
    [[1,53,1378,23426,292825,2869685,22957480,154143080,886322710,170200684,322741723,1649027905,444831585,1894631868,543047776,985782931,2074896157,881215956,1762431912,443024005,1818494025],[1,52,1326,22100,270725,2598960,20358520,133784560,752538150,1548368967,905079189,743948716,1831589302,63042566,480005210,505777721,1569118436,1442803953,319627959],[1,51,1275,20825,249900,2349060,18009460,115775100,636763050,911605917,2124179705,750475444,1081113858,1112635141,1498076502,1138407652,430710784],[1,50,1225,19600,230300,2118760,15890700,99884400,536878650,374727267,1749452438,1131729439,2080090852,1163250722,334825780],[1,49,1176,18424,211876,1906884,13983816,85900584,450978066,2054455634,1825703237,1436732635,643358217],[1,48,1128,17296,194580,1712304,12271512,73629072,377348994,1677106640,148596597],[1,47,1081,16215,178365,1533939,10737573,62891499,314457495],[1,46,1035,15180,163185,1370754,9366819],[1,45,990,14190,148995],[1,44,946],[1]]]
private def bands62_11 := Fast.bands [(34,34,1),(35,35,2),(36,36,3),(37,37,4),(38,38,5),(39,39,6),(40,40,7),(41,41,8),(42,42,9),(43,43,10),(44,44,11),(45,45,12),(46,47,12),(47,49,11),(48,51,10),(49,53,9),(50,55,8),(51,57,6),(52,59,4),(53,61,2)]
private theorem vec_62_11_0 : Fast.vectorOK 62 11 b62_11 0 bands62_11 = true := by decide +kernel
theorem cut_62_11 : (CJ0.blockMatrix source 62 ((11 : ℤ) - 28)).rank ≤ 120 :=
  Fast.cell (z := b62_11) bands62_11 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 62 11 b62_11 j bands62_11) = true
    simp [vec_62_11_0])
private def b63_10 : CJ1.Block where
  bank := .leftLow
  cap := 119
  free := [(9,2),(10,0)]
  vectors := [
    [[1445067855,2013871160,1425082884,1445068026,790177565,1761774488,183115432,1443204769,523708218,725803174,83373707,1465443412,1453678310,653965917,1863381673,1820469887,1429199624,2028808702,715312327,244382632,481922823],[235207853,656429760,916234521,857817022,1299025585,2076918568,1162346958,883385327,1964186952,416177881,602762304,173431158,700898517,1776267102,295841894,206791636,1504140214,2123963288,754108291],[1156054284,1718708364,1388187532,1869364498,527297554,2066154212,1635809642,1571899171,391828356,1679370609,334643522,1999698725,222352934,1855960728,477268362,635712587,243970540],[2076900715,939294106,1342068344,2033856244,215224120,645680480,473582804,1808479778,3432175,1910875921,1730788374,1253507100,1636108660,2116048668,633116723],[867040713,448893419,1409709817,1614171625,1463516540,1506569582,387474088,710708235,1423104992,723033797,1948806049,1478952761,650167015],[1787887144,247506303,92238378,1451217148,814773103,83021977,202981046,2029607232,1998769,347796887,784592342],[578027142,335132758,152193320,833220029,1249830584,1217552247,761009746,1014896582,1980010533],[1498873573,711772784,90701070,1757141059,1877051368,1471206323,1065385359],[289013571,1377426381,539594488,405848872,405849172],[1209860002,201387116,1]],
    [[1217546527,608772942,1826311350,1217402040,1824494245,894988017,1982302723,1108395793,330993189,559449055,1050523364,63166188,1179174865,517254822,750887919,1841284895,811416407,1560957019,1878979894,1036477166,305457819],[1521933161,2130706151,608766046,913038413,911649207,2115901643,2011649313,1323013313,1676213559,1511146496,185862003,408696125,1165596913,1223008113,1697060470,809880859,209174531,1164810207,942475372],[1826319795,913159659,2130700364,913059357,2129474783,2118811193,2036408453,1500007793,631036516,922483797,1998195957,468487223,1164947241,1461573525,1001154956,1839420759,808110765],[2130706429,1217546332,913154907,2130624883,2129720833,2121310193,2057155193,1644905033,1500322666,1211756631,1731661577,1980296883,670429538,708877460,1140212034],[304386630,913159737,2130702443,2130642033,2129936573,2123442113,2074407953,1762561073,59888783,488629725,720785793,763815520,1888088768],[608773264,2130706307,304383575,1521884179,912578013,907700541,1479859411,30907223,602903189,779273217,656426269],[913159898,608773176,608771071,1826284590,608353993,604828852,882700254,1019449268,416839684],[1217546532,608773210,1826318400,1217523566,1826040054,910474341,2109622931],[1521933166,2130706409,608772598,913147737,912998742],[1826319800,913159907],[1]]]
private def bands63_10 := Fast.bands [(35,35,1),(36,36,2),(37,37,3),(38,38,4),(39,39,5),(40,40,6),(41,41,7),(42,42,8),(43,43,9),(44,44,10),(45,45,11),(46,47,11),(47,49,11),(48,51,10),(49,53,9),(50,55,8),(51,57,7),(52,59,5),(53,61,3),(54,63,1)]
private theorem vec_63_10_0 : Fast.vectorOK 63 10 b63_10 0 bands63_10 = true := by decide +kernel
private theorem vec_63_10_1 : Fast.vectorOK 63 10 b63_10 1 bands63_10 = true := by decide +kernel
theorem cut_63_10 : (CJ0.blockMatrix source 63 ((10 : ℤ) - 28)).rank ≤ 119 :=
  Fast.cell (z := b63_10) bands63_10 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 63 10 b63_10 j bands63_10) = true
    simp [vec_63_10_0, vec_63_10_1])
end Koala6978.ScalarCore

end

-- merged module: ScalarBlocks6978D
section
set_option Elab.async true
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Koala6978.ScalarCore
private def b17_49 : CJ1.Block where
  bank := .leftLow
  cap := 153
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,14],[0,0,0,13],[0,0,0,12],[0,0,0,11],[0,0,0,10],[0,0,0,9],[0,0,0,8],[0,0,0,7],[0,0,0,6],[0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands17_49 := Fast.bands [(0,0,12),(1,1,13),(2,2,13),(3,3,13),(4,4,13),(5,5,13),(6,6,12),(7,7,11),(8,8,10),(9,9,9),(10,10,8),(11,11,7),(12,12,6),(13,13,5),(14,14,4),(15,15,3),(16,16,2),(17,17,1)]
private theorem vec_17_49_0 : Fast.vectorOK 17 49 b17_49 0 bands17_49 = true := by decide +kernel
private theorem vec_17_49_1 : Fast.vectorOK 17 49 b17_49 1 bands17_49 = true := by decide +kernel
theorem cut_17_49 : (CJ0.blockMatrix source 17 ((49 : ℤ) - 28)).rank ≤ 153 :=
  Fast.cell (z := b17_49) bands17_49 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 17 49 b17_49 j bands17_49) = true
    simp [vec_17_49_0, vec_17_49_1])
private def b19_47 : CJ1.Block where
  bank := .leftLow
  cap := 172
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,14],[0,0,0,0,0,13],[0,0,0,0,0,12],[0,0,0,0,0,11],[0,0,0,0,0,10],[0,0,0,0,0,9],[0,0,0,0,0,8],[0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands19_47 := Fast.bands [(0,0,10),(1,1,11),(2,2,12),(3,3,13),(4,4,13),(5,5,13),(6,6,13),(7,7,13),(8,8,12),(9,9,11),(10,10,10),(11,11,9),(12,12,8),(13,13,7),(14,14,6),(15,15,5),(16,16,4),(17,17,3),(18,18,2),(19,19,1)]
private theorem vec_19_47_0 : Fast.vectorOK 19 47 b19_47 0 bands19_47 = true := by decide +kernel
private theorem vec_19_47_1 : Fast.vectorOK 19 47 b19_47 1 bands19_47 = true := by decide +kernel
theorem cut_19_47 : (CJ0.blockMatrix source 19 ((47 : ℤ) - 28)).rank ≤ 172 :=
  Fast.cell (z := b19_47) bands19_47 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 19 47 b19_47 j bands19_47) = true
    simp [vec_19_47_0, vec_19_47_1])
private def b21_45 : CJ1.Block where
  bank := .leftLow
  cap := 187
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands21_45 := Fast.bands [(0,0,8),(1,1,9),(2,2,10),(3,3,11),(4,4,12),(5,5,13),(6,6,13),(7,7,13),(8,8,13),(9,9,13),(10,10,12),(11,11,11),(12,12,10),(13,13,9),(14,14,8),(15,15,7),(16,16,6),(17,17,5),(18,18,4),(19,19,3),(20,20,2),(21,21,1)]
private theorem vec_21_45_0 : Fast.vectorOK 21 45 b21_45 0 bands21_45 = true := by decide +kernel
private theorem vec_21_45_1 : Fast.vectorOK 21 45 b21_45 1 bands21_45 = true := by decide +kernel
theorem cut_21_45 : (CJ0.blockMatrix source 21 ((45 : ℤ) - 28)).rank ≤ 187 :=
  Fast.cell (z := b21_45) bands21_45 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 21 45 b21_45 j bands21_45) = true
    simp [vec_21_45_0, vec_21_45_1])
private def b23_43 : CJ1.Block where
  bank := .leftLow
  cap := 198
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands23_43 := Fast.bands [(0,0,6),(1,1,7),(2,2,8),(3,3,9),(4,4,10),(5,5,11),(6,6,12),(7,7,13),(8,8,13),(9,9,13),(10,10,13),(11,11,13),(12,12,12),(13,13,11),(14,14,10),(15,15,9),(16,16,8),(17,17,7),(18,18,6),(19,19,5),(20,20,4),(21,21,3),(22,22,2),(23,23,1)]
private theorem vec_23_43_0 : Fast.vectorOK 23 43 b23_43 0 bands23_43 = true := by decide +kernel
private theorem vec_23_43_1 : Fast.vectorOK 23 43 b23_43 1 bands23_43 = true := by decide +kernel
theorem cut_23_43 : (CJ0.blockMatrix source 23 ((43 : ℤ) - 28)).rank ≤ 198 :=
  Fast.cell (z := b23_43) bands23_43 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 23 43 b23_43 j bands23_43) = true
    simp [vec_23_43_0, vec_23_43_1])
private def b25_41 : CJ1.Block where
  bank := .leftLow
  cap := 205
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands25_41 := Fast.bands [(0,0,4),(1,1,5),(2,2,6),(3,3,7),(4,4,8),(5,5,9),(6,6,10),(7,7,11),(8,8,12),(9,9,13),(10,10,13),(11,11,13),(12,12,13),(13,13,13),(14,14,12),(15,15,11),(16,16,10),(17,17,9),(18,18,8),(19,19,7),(20,20,6),(21,21,5),(22,22,4),(23,23,3),(24,24,2),(25,25,1)]
private theorem vec_25_41_0 : Fast.vectorOK 25 41 b25_41 0 bands25_41 = true := by decide +kernel
private theorem vec_25_41_1 : Fast.vectorOK 25 41 b25_41 1 bands25_41 = true := by decide +kernel
theorem cut_25_41 : (CJ0.blockMatrix source 25 ((41 : ℤ) - 28)).rank ≤ 205 :=
  Fast.cell (z := b25_41) bands25_41 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 25 41 b25_41 j bands25_41) = true
    simp [vec_25_41_0, vec_25_41_1])
private def b27_39 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands27_39 := Fast.bands [(0,0,2),(1,1,3),(2,2,4),(3,3,5),(4,4,6),(5,5,7),(6,6,8),(7,7,9),(8,8,10),(9,9,11),(10,10,12),(11,11,13),(12,12,13),(13,13,13),(14,14,13),(15,15,13),(16,16,12),(17,17,11),(18,18,10),(19,19,9),(20,20,8),(21,21,7),(22,22,6),(23,23,5),(24,24,4),(25,25,3),(26,26,2),(27,27,1)]
private theorem vec_27_39_0 : Fast.vectorOK 27 39 b27_39 0 bands27_39 = true := by decide +kernel
private theorem vec_27_39_1 : Fast.vectorOK 27 39 b27_39 1 bands27_39 = true := by decide +kernel
theorem cut_27_39 : (CJ0.blockMatrix source 27 ((39 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b27_39) bands27_39 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 27 39 b27_39 j bands27_39) = true
    simp [vec_27_39_0, vec_27_39_1])
private def b30_36 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands30_36 := Fast.bands [(2,2,1),(3,3,2),(4,4,3),(5,5,4),(6,6,5),(7,7,6),(8,8,7),(9,9,8),(10,10,9),(11,11,10),(12,12,11),(13,13,12),(14,14,13),(15,15,13),(16,16,13),(17,17,13),(18,18,13),(19,19,12),(20,20,11),(21,21,10),(22,22,9),(23,23,8),(24,24,7),(25,25,6),(26,26,5),(27,27,4),(28,28,3),(29,29,2),(30,30,1)]
private theorem vec_30_36_0 : Fast.vectorOK 30 36 b30_36 0 bands30_36 = true := by decide +kernel
private theorem vec_30_36_1 : Fast.vectorOK 30 36 b30_36 1 bands30_36 = true := by decide +kernel
theorem cut_30_36 : (CJ0.blockMatrix source 30 ((36 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b30_36) bands30_36 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 30 36 b30_36 j bands30_36) = true
    simp [vec_30_36_0, vec_30_36_1])
private def b32_35 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands32_35 := Fast.bands [(4,4,1),(5,5,2),(6,6,3),(7,7,4),(8,8,5),(9,9,6),(10,10,7),(11,11,8),(12,12,9),(13,13,10),(14,14,11),(15,15,12),(16,16,13),(17,17,13),(18,18,13),(19,19,13),(20,20,13),(21,21,12),(22,22,11),(23,23,10),(24,24,9),(25,25,8),(26,26,7),(27,27,6),(28,28,5),(29,29,4),(30,30,3),(31,31,2),(32,32,1)]
private theorem vec_32_35_0 : Fast.vectorOK 32 35 b32_35 0 bands32_35 = true := by decide +kernel
theorem cut_32_35 : (CJ0.blockMatrix source 32 ((35 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b32_35) bands32_35 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 32 35 b32_35 j bands32_35) = true
    simp [vec_32_35_0])
private def b34_32 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands34_32 := Fast.bands [(6,6,1),(7,7,2),(8,8,3),(9,9,4),(10,10,5),(11,11,6),(12,12,7),(13,13,8),(14,14,9),(15,15,10),(16,16,11),(17,17,12),(18,18,13),(19,19,13),(20,20,13),(21,21,13),(22,22,13),(23,23,12),(24,24,11),(25,25,10),(26,26,9),(27,27,8),(28,28,7),(29,29,6),(30,30,5),(31,31,4),(32,32,3),(33,33,2),(34,34,1)]
private theorem vec_34_32_0 : Fast.vectorOK 34 32 b34_32 0 bands34_32 = true := by decide +kernel
private theorem vec_34_32_1 : Fast.vectorOK 34 32 b34_32 1 bands34_32 = true := by decide +kernel
theorem cut_34_32 : (CJ0.blockMatrix source 34 ((32 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b34_32) bands34_32 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 34 32 b34_32 j bands34_32) = true
    simp [vec_34_32_0, vec_34_32_1])
private def b36_31 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands36_31 := Fast.bands [(8,8,1),(9,9,2),(10,10,3),(11,11,4),(12,12,5),(13,13,6),(14,14,7),(15,15,8),(16,16,9),(17,17,10),(18,18,11),(19,19,12),(20,20,13),(21,21,13),(22,22,13),(23,23,13),(24,24,13),(25,25,12),(26,26,11),(27,27,10),(28,28,9),(29,29,8),(30,30,7),(31,31,6),(32,32,5),(33,33,4),(34,34,3),(35,35,2),(36,36,1)]
private theorem vec_36_31_0 : Fast.vectorOK 36 31 b36_31 0 bands36_31 = true := by decide +kernel
theorem cut_36_31 : (CJ0.blockMatrix source 36 ((31 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b36_31) bands36_31 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 36 31 b36_31 j bands36_31) = true
    simp [vec_36_31_0])
private def b38_28 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13,0),(13,1)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1]]]
private def bands38_28 := Fast.bands [(10,10,1),(11,11,2),(12,12,3),(13,13,4),(14,14,5),(15,15,6),(16,16,7),(17,17,8),(18,18,9),(19,19,10),(20,20,11),(21,21,12),(22,22,13),(23,23,13),(24,24,13),(25,25,13),(26,26,13),(27,27,12),(28,28,11),(29,29,10),(30,30,9),(31,31,8),(32,32,7),(33,33,6),(34,34,5),(35,35,4),(36,36,3),(37,37,2),(38,38,1)]
private theorem vec_38_28_0 : Fast.vectorOK 38 28 b38_28 0 bands38_28 = true := by decide +kernel
private theorem vec_38_28_1 : Fast.vectorOK 38 28 b38_28 1 bands38_28 = true := by decide +kernel
theorem cut_38_28 : (CJ0.blockMatrix source 38 ((28 : ℤ) - 28)).rank ≤ 208 :=
  Fast.cell (z := b38_28) bands38_28 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 38 28 b38_28 j bands38_28) = true
    simp [vec_38_28_0, vec_38_28_1])
private def b40_27 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13,0)]
  vectors := [
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1],[0,0,0,0,0,1],[0,0,0,0,1],[0,0,0,1],[0,0,1],[0,1],[1]]]
private def bands40_27 := Fast.bands [(12,12,1),(13,13,2),(14,14,3),(15,15,4),(16,16,5),(17,17,6),(18,18,7),(19,19,8),(20,20,9),(21,21,10),(22,22,11),(23,23,12),(24,24,13),(25,25,13),(26,26,13),(27,27,13),(28,28,13),(29,29,12),(30,30,11),(31,31,10),(32,32,9),(33,33,8),(34,34,7),(35,35,6),(36,36,5),(37,37,4),(38,38,3),(39,39,2)]
private theorem vec_40_27_0 : Fast.vectorOK 40 27 b40_27 0 bands40_27 = true := by decide +kernel
theorem cut_40_27 : (CJ0.blockMatrix source 40 ((27 : ℤ) - 28)).rank ≤ 195 :=
  Fast.cell (z := b40_27) bands40_27 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 40 27 b40_27 j bands40_27) = true
    simp [vec_40_27_0])
private def b42_24 : CJ1.Block where
  bank := .leftLow
  cap := 206
  free := [(12,2),(12,3),(13,0),(13,1)]
  vectors := [
    [[524481583,1199751603,1960249561,1534104318,1789755273,852019370,1873544180,78292853,909730492,926320332,1837285481,999512973,62438767,370500210,1966390179,990787127,2127435339,333872332,862812557,1455608378,259755730,1475589588,2059529065,256482888,397129194,1737248644,306572659,1903997421],[144232435,1520996575,1593112500,1003067388,491670174,1763359054,1434620046,132432942,2018491903,914436506,136822456,1380003344,293837634,408262269,7856610,633202870,59314912,924318738,696548690,2117724403,1030792631,1094558275,1660759666,376702008,600862319,268234397],[1894689720,472033410,1429212049,327797950,1245618335,839004466,1598786753,1149941584,1624155710,541283482,1819922635,1871850008,894734117,1633794220,1095644321,727661837,968045096,1100349372,1340884892,390818652,1784049709,946900587,1903962367,1194321572],[1514440572,183568541,327800764,1671782541,1114502983,635804474,1054850461,488811903,1497228418,2063879572,691391441,1468580201,1610778773,2089363091,1792221950,1601015321,468552795,674349287,237962036,195409326,559456970,922312618],[1134191424,655601968,1409544067,196678558,393345097,1678241696,163401061,2063045759,189138786,1451641051,1640605649,1976653793,1800777029,188281657,228772552,1151573078,639172428,886243291,202785177,1314816860],[753942276,1888133691,1402988081,1107965722,708037668,983328054,2084447710,942564696,453663845,410194862,2088341957,1179059907,1497621100,1975865040,2115361020,1345208158,437867314,155539365],[373693128,1750457277,1298091795,478588181,983393526,1389820948,78408612,1572390248,422536334,2120026313,824585462,788952698,1150094127,1538843238,1595192532,1040336976],[2124150413,242572726,2084814198,163899541,1934018899,1861869988,557076726,425416730,2128279133,2123661869,1686691588,812384234,1199718927,190187602],[1743901265,1625892904,491701413,1409543567,2032361240,1671757629,426015464,2130220973,2129104415,2126132321,414752395,1253561835],[1363652117,1639004945,1770125295,590041317,655598728,426123257,2130624218,2130390884,2129672090,2127782972],[983402969,281908849,517925534,491701207,2130704481,2130695471,426090496,1278226335],[603153821,1816017482,327800977,2130706308,2130705488,1704559363],[222904673,163900495,1]],
    [[531766050,1550134460,525574292,123107948,222544563,1278452261,610961984,1335991468,130842326,644891075,268441867,1846762566,2032714927,1647208760,2020763119,1504152860,1541469264,904473450,1286539454,1761166860,1688373207,84899533,2071479728,1825925076,281022700,1348078182,1712752815,506656905],[1485666930,90691609,1985381361,1828765692,1393157586,1104712040,886279369,1583845276,1077394982,189565612,391383357,1476049493,806774410,1117747629,1677889253,1918344201,766122788,1742859861,1060489253,1848749579,1356433288,332975444,750795576,1036503661,19392802,1421701658],[308861377,984859864,1347990543,1693638775,1486033900,1182286849,1651119669,1250438068,1039642385,690013708,604492703,340943749,1579088571,833420860,324580354,2075026047,1483538699,1202094836,432430403,1990355162,308851800,685859169,546198607,2101123448],[1262762257,2101932792,1475104478,1333057629,824968028,1248935773,1457694093,54946239,1935179353,1475148062,2073645475,1517039591,56272006,2077687630,687878775,1558129854,416161788,1237953779,1447198312,995177581,1935133595,1052414589],[85956704,1311203960,967012940,677455599,508093276,1271878602,710289583,1213091261,1934843127,1696181120,1498424897,16689036,35731654,1215639635,608835099,2114387811,1888846730,475467893,2098091263,353452638],[1039857584,743379801,554712136,103075376,785266834,637398939,446577565,130554947,188145503,1351177506,1425066044,1573291547,1869039535,1505803630,211130331,1960251674,1327967182,1005195862],[1993758464,398460315,969198273,431968997,1566161310,139867760,1742473028,1522568110,639603717,711395787,1991666912,1285296535,155964095,1806115537,1187544087,177878921],[816952911,276445502,810761125,801291412,797649831,378068127,726645682,639290865,264306,711002025,428084565,1282757759,150588075,834421725],[1770853791,377335362,810396899,794006917,1364016876,2061507001,1704578904,53041,1065528072,710734123,2060922816,1565221224],[594048238,701129895,1699101802,438889154,200323185,1704567130,1065362250,1065387828,1065466447,1775908076],[1547949118,1247829101,2077165608,1748271976,1065353434,1218,639217553,852304358],[371143565,2017432980,100161415,1065353231,1065353325,1491495159],[1325044445,582757315,0,1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,14],[0,0,0,0,0,0,0,0,0,0,0,0,13],[0,0,0,0,0,0,0,0,0,0,0,12],[0,0,0,0,0,0,0,0,0,0,11],[0,0,0,0,0,0,0,0,0,10],[0,0,0,0,0,0,0,0,9],[0,0,0,0,0,0,0,8],[0,0,0,0,0,0,7],[0,0,0,0,0,6],[0,0,0,0,5],[0,0,0,4],[0,0,3],[0,2],[1]],
    [[1606224850,930954830,170456872,596602115,340951160,1278687063,257162253,2052413580,1220975941,1204386101,293420952,1131193460,2068267666,1760206223,164316255,1139919306,3271094,1796834101,1267893876,675098055,1870950703,655116845,71177368,1874223545,1733577239,393457789,1824133774,226709012],[1986473998,609709858,537593933,1127639045,1639036259,367347379,696086387,1998273491,112214530,1216269927,1993883977,750703089,1836868799,1722444165,2122849823,1497503563,2071391521,1206387695,1434157743,12982030,1099913802,1036148158,469946767,1754004425,1529844114,1862472036],[236016713,1658673023,701494384,1802908483,885088098,1291701967,531919680,980764849,506550723,1589422951,310783798,258856425,1235972317,496912213,1035062112,1403044596,1162661337,1030357061,789821541,1739887781,346656724,1183805846,226744066,936384861],[616265861,1947137892,1802905669,458923892,1016203450,1494901959,1075855972,1641894530,633478015,66826861,1439314992,662126233,519927660,41343342,338484483,529691112,1662153638,1456357146,1892744397,1935297107,1571249463,1208393815],[996515009,1475104465,721162366,1934027875,1737361336,452464737,1967305372,67660674,1941567647,679065382,490100785,154052640,329929404,1942424776,1901933881,979133355,1491534005,1244463142,1927921256,815889573],[1376764157,242572742,727718352,1022740711,1422668765,1147378379,46258723,1188141737,1677042588,1720511572,42364476,951646526,633085333,154841393,15345413,785498275,1692839119,1975167068],[1757013305,380249156,832614638,1652118252,1147312907,740885485,2052297821,558316185,1708170100,10680120,1306120971,1341753735,980612306,591863195,535513901,1090369457],[6556020,1888133707,45892235,1966806892,196687534,268836445,1573629707,1705289704,2427300,7044564,444014845,1318322199,930987506,1940518831],[386805168,504813529,1639005020,721162866,98345193,458948804,1704690970,485460,1602018,4574112,1715954038,877144598],[767054316,491701488,360581138,1540665116,1475107705,1704583177,82215,315549,1034343,2923461],[1147303464,1848797584,1612780899,1639005226,1953,10962,1704615937,852480098],[1527552612,314688951,1802905456,126,945,426147070],[1907801760,1966805938],[0,1]]]
private def bands42_24 := Fast.bands [(14,14,1),(15,15,2),(16,16,3),(17,17,4),(18,18,5),(19,19,6),(20,20,7),(21,21,8),(22,22,9),(23,23,10),(24,24,11),(25,25,12),(26,26,13),(27,27,13),(28,28,13),(29,29,13),(30,30,13),(31,31,12),(32,32,11),(33,33,10),(34,34,9),(35,35,8),(36,36,7),(37,37,6),(38,38,5),(39,40,3),(40,42,1)]
private theorem vec_42_24_0 : Fast.vectorOK 42 24 b42_24 0 bands42_24 = true := by decide +kernel
private theorem vec_42_24_1 : Fast.vectorOK 42 24 b42_24 1 bands42_24 = true := by decide +kernel
private theorem vec_42_24_2 : Fast.vectorOK 42 24 b42_24 2 bands42_24 = true := by decide +kernel
private theorem vec_42_24_3 : Fast.vectorOK 42 24 b42_24 3 bands42_24 = true := by decide +kernel
theorem cut_42_24 : (CJ0.blockMatrix source 42 ((24 : ℤ) - 28)).rank ≤ 206 :=
  Fast.cell (z := b42_24) bands42_24 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 42 24 b42_24 j bands42_24) = true
    simp [vec_42_24_0, vec_42_24_1, vec_42_24_2, vec_42_24_3])
private def b47_21 : CJ1.Block where
  bank := .leftLow
  cap := 181
  free := [(12,1)]
  vectors := [
    [[824789587,1374649313,1168451944,343662726,1305920827,1237215432,1443578437,1238223868,1310594540,361853360,1230301424,1560197839,1319585660,1179898328,397647127,626737350,31437146,801943620,448127529,253214154,1156139558,1976483565,1976483565,1156139558,253214154,448127529],[824789587,549859726,618592218,1855776941,1580850319,1787071546,1787213324,1581716977,1859583996,632975797,597325627,962872212,356713448,823184880,1705168680,1052275103,1109868476,1822781577,756052385,1627868202,1658977789,317505776,1658977789,1627868202],[824789587,1855776572,893522079,962254862,618595457,1168476089,618737235,962979742,896604254,1867077976,860954084,101918128,254795320,568389560,1136779120,2046202416,1194372493,628409084,127643301,1500224901,158752888,158752888],[824789587,1030986985,1993241527,1099719768,1649582122,1649600400,1099843268,1993842907,1033467780,833610196,27343888,74574240,180221080,388168480,748610640,1297591776,2027487150,731628367,1526721367,2104209967],[824789587,206197398,1787044129,1443382072,206200050,1443400350,1787149351,206693556,826774224,6835972,20507916,54066324,126154756,262013724,486596916,810994860,1216492290,1645842510],[824789587,1512114244,274929885,1168452187,1168454296,274946054,1512203297,825196692,1577532,5258440,15249476,38816848,87337908,174675816,311921100,499073760],[824789587,687324657,1718311661,1580846959,1718313770,687338717,824864580,332112,1245420,4013020,11236456,27580392,59757516,114918300],[824789587,1993241503,1855776591,1855776801,1993243402,824801748,62832,269280,976140,3036880,8199576,19380816],[824789587,1168451916,687324675,1168452126,824791276,10472,52360,216920,759220,2277660],[824789587,343662329,343662346,824789780,1496,8976,43384,173536],[824789587,1649579175,824789604,176,1320,7656],[824789587,824789588,16,160],[824789587,1]]]
private def bands47_21 := Fast.bands [(19,19,1),(20,20,2),(21,21,3),(22,22,4),(23,23,5),(24,24,6),(25,25,7),(26,26,8),(27,27,9),(28,28,10),(29,29,11),(30,30,12),(31,31,13),(32,32,13),(33,33,13),(34,34,13),(35,35,13),(36,36,12),(37,37,11),(38,38,10),(39,39,9),(40,40,8),(41,42,6),(42,44,4),(43,46,2)]
private theorem vec_47_21_0 : Fast.vectorOK 47 21 b47_21 0 bands47_21 = true := by decide +kernel
theorem cut_47_21 : (CJ0.blockMatrix source 47 ((21 : ℤ) - 28)).rank ≤ 181 :=
  Fast.cell (z := b47_21) bands47_21 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 47 21 b47_21 j bands47_21) = true
    simp [vec_47_21_0])
private def b48_18 : CJ1.Block where
  bank := .rightHigh
  cap := 188
  free := [(26,0),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,0,1,2,1],[0,0,0,0,10,14,0,2130706429],[0,0,0,0,45,20,2130706373,2130706403,6],[0,0,0,120,2130706313,2130706133,10,80,2130706429],[0,0,0,210,2130705773,2130705983,700,290,2130706343,1],[0,0,252,2130704837,792,2520,2130706153,2130705827,48],[0,0,210,2130704081,4620,2772,2130702023,2130705173,556,2130706423],[0,120,2130704153,9360,2130701813,2130695345,2520,2380,2130706183],[0,45,2130704963,11025,2130686633,2130699503,16632,2520,2130704533,45],[10,2130705823,8200,2130675533,20460,27720,2130695345,2130701033,750],[1,2130706285,3816,2130679003,54120,2376,2130667625,2130705641,4005,2130706313],[2130706417,1020,2130691859,60840,2130649013,2130668417,27720,7128,2130704993],[120,2130702093,37856,2130613483,26235,55440,2130699503,2130701021,210],[2130705873,12740,2130635999,97240,19800,2130664853,2130701813,1848],[1820,2130679133,96096,2130642083,2130661883,15840,4620,2130706181],[2130702065,44044,2130610051,17160,36960,2130705905,2130704837],[8008,2130652093,69498,12870,2130689768,2130704201,210],[2130694993,51480,2130672971,2130689273,3420,900],[12870,2130669253,8008,9230,300,2130706313],[2130694993,20020,1638,2130703833,2130706133],[8008,2130698789,2130704249,270,45],[2130702065,1820,826,40],[1820,2130706293,2130706289,2130706423],[2130705873,2130706373,6],[120,20,1],[2130706417,2130706431],[1]],
    [[0,0,0,0,0,16,33,17],[0,0,0,0,160,235,6,2130706365],[0,0,0,0,720,375,2130705462,2130705908,102],[0,0,0,1920,2130704678,2130701413,2130706428,1380,2130706365],[0,0,0,3360,2130696203,2130698243,11200,5245,2130704888,17],[0,0,4032,2130681359,10164,42300,2130703493,2130695802,822],[0,0,3360,2130669263,69762,52074,2130635873,2130682423,9655,2130706262],[0,1920,2130670283,145008,2130648683,2130517937,33390,42700,2130702114],[0,720,2130683078,172605,2130411413,2130560903,268884,54180,2130672953,775],[160,2130696728,129110,2130231833,269280,485100,2130545657,2130606173,13100],[16,2130704076,60297,2130279708,804210,136026,2130066101,2130663269,72000,2130704348],[2130706178,16156,2130478100,930540,2129914763,2129993633,424116,140976,2130680918],[1904,2130638133,586677,2129321478,240075,948024,2130637133,2130606179,3690],[2130697593,198940,2129630540,1382810,491040,2130041153,2130597863,33396],[28560,2130284193,1438437,2129889188,2129884733,220770,90090,2130701939],[2130638365,673036,2129307464,85800,624030,20592,2130676739],[123760,2129889045,956241,323895,2130448868,2130657653,3822],[2130531401,757900,2130298454,2130384683,40200,17568],[194480,2130175903,51051,155545,11730,2130704183],[2130536263,271700,59241,2130667693,2130699983],[116688,2130612157,2130662480,2175,885],[2130644553,17108,14217,1190],[24752,1400,2130704360,2130706218],[2130699293,2130704773,2130706430],[1360,380,27],[2130706297,2130706405],[0,2130706432],[1]],
    [[0,0,0,0,0,136,288,153],[0,0,0,0,1360,2080,108,2130705821],[0,0,0,0,6120,3600,2130698163,2130701573,918],[0,0,0,16320,2130692753,2130662333,2130704757,12600,2130705821],[0,0,0,28560,2130621953,2130629888,93660,50110,2130692393,153],[0,0,34272,2130496769,68376,370440,2130697613,2130607737,7452],[0,0,28560,2130393953,562716,493416,2130120533,2130465773,88750,2130704885],[0,16320,2130401633,1197720,2130327593,2129049569,204120,405300,2130666933],[0,6120,2130509153,1439175,2128353401,2129251133,2239776,599130,2130394133,7066],[1360,2130624353,1081980,2126814893,1896840,4324320,2129564369,2129722553,121140],[136,2130686481,506898,2127167573,6405630,1760616,2125312121,2130011057,685260,2130687253],[2130704273,136108,2128801061,7605000,2124821213,2124124913,3226608,1466784,2130467033],[16065,2130134253,4850118,2119638233,938025,8149680,2130623273,2129723297,34335],[2130632177,1655500,2121920201,10613460,5088600,2125417457,2129412833,319704],[238680,2127221133,11549538,2125069373,2123362613,1370160,928620,2130663977],[2130140945,5499676,2119756637,2130397553,5157240,523512,2130413609],[1021020,2124112989,7158294,3260400,2128830218,2130150233,36876],[2129274353,6008860,2127967697,2127900773,123900,181800],[1575288,2126602333,54054,1223820,184350,2130684041],[2129345073,2022020,619164,2130461513,2130633293],[918918,2130055237,2130331331,2130691673,9255],[2130229073,91364,104328,17100],[185640,22820,2130696551,2130703973],[2130655025,2130692533,2130704741],[9180,2420,378],[2130705617,2130706405],[0,2130706405],[],[1]]]
private def bands48_18 := Fast.bands [(0,21,28),(1,22,26),(2,23,24),(3,24,22),(4,25,20),(5,26,18),(6,27,16),(7,28,14),(8,29,12),(9,30,10),(10,31,8),(11,32,6),(12,33,4),(13,34,2)]
private theorem vec_48_18_0 : Fast.vectorOK 48 18 b48_18 0 bands48_18 = true := by decide +kernel
private theorem vec_48_18_1 : Fast.vectorOK 48 18 b48_18 1 bands48_18 = true := by decide +kernel
private theorem vec_48_18_2 : Fast.vectorOK 48 18 b48_18 2 bands48_18 = true := by decide +kernel
theorem cut_48_18 : (CJ0.blockMatrix source 48 ((18 : ℤ) - 28)).rank ≤ 188 :=
  Fast.cell (z := b48_18) bands48_18 (by decide +kernel) (by
    change [0,1,2].all (fun j => Fast.vectorOK 48 18 b48_18 j bands48_18) = true
    simp [vec_48_18_0, vec_48_18_1, vec_48_18_2])
private def b49_18 : CJ1.Block where
  bank := .rightHigh
  cap := 183
  free := [(23,1),(24,1),(25,0),(25,1),(26,0),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,2130706432,2130706430,2130706430,2130706432],[0,0,0,2130706425,2130706416,2130706427,7,4],[0,0,0,2130706405,2130706413,63,71,10,2130706427],[0,0,2130706377,84,280,63,2130706301,2130706383,4],[0,0,2130706363,350,294,2130705803,2130705866,15,65,2130706432],[0,2130706377,602,2130705845,2130704571,0,945,218,2130706396],[0,2130706405,588,2130704347,2130705355,3528,2016,2130705950,2130706154,8],[2130706425,340,2130703721,3226,6160,2130704417,2130703073,2130706070,144],[2130706432,109,2130704558,7063,88,2130695345,2130703493,2220,612,2130706405],[15,2130705747,6175,2130695621,2130696753,9240,6300,2130706313,2130706125],[0,2130706328,2639,2130693043,7986,18876,2130705509,2130701645,2130705733,56],[0,455,2130699517,19734,3124,2130688085,2130700889,1372,392],[0,2130705068,13013,2130687128,2130691682,8778,5390,294,2130706363],[0,3003,2130688415,10725,17424,154,2130704277,2130706139],[0,2130701428,18447,0,2130695257,2130703683,210,56],[0,6435,2130692705,2130700713,3696,1522,112],[0,2130699998,7007,5291,2130706346,2130706117,2130706405],[0,5005,2130704431,2130703898,2130706021,2130706429],[0,2130703430,2130706342,650,138,8],[0,1365,364,2130706383,2130706421],[0,2130705978,2130706272,2130706418,2130706432],[0,105,34,3],[0,2130706418,2130706430],[0,1]],
    [[0,0,0,0,2130706418,2130706387,2130706386,2130706417],[0,0,0,2130706313,2130706169,2130706331,106,64],[0,0,0,2130706013,2130706097,936,1122,175,2130706337],[0,0,2130705593,1176,4320,1176,2130704419,2130705613,64],[0,0,2130705383,5124,4914,2130697193,2130697319,30,1055,2130706417],[0,2130705593,8904,2130698621,2130677621,2130704753,14616,3726,2130705835],[0,2130706013,8736,2130676361,2130687029,52038,33600,2130699797,2130701815,129],[2130706313,5064,2130666689,43272,97020,2130682241,2130653345,2130699497,2358],[2130706418,1626,2130678758,101256,13266,2130540113,2130651749,32880,10449,2130705977],[224,2130696267,90050,2130558089,2130545393,127512,103320,840,2130701297],[0,2130704873,38794,2130514488,93456,291852,5544,2130632345,2130693713,924],[0,6720,2130605787,275340,79728,2130438737,2130606641,18312,6720],[0,2130686413,186914,2130450606,2130460121,112266,87780,6762,2130705257],[0,43680,2130452179,121550,268488,20328,2130674093,2130701141],[0,2130634361,253682,32175,2130545921,2130656273,1764,966],[0,91520,2130525395,2130603473,45408,24744,2268],[0,2130616343,84942,83655,4536,2130701951,2130705929],[0,68640,2130688415,2130669695,2130698489,2130706145],[0,2130666393,2130700063,8125,2256,156],[0,17472,6734,2130706333,2130706289],[0,2130700973,2130703927,2130706088,2130706409],[0,1120,454,50],[0,2130706313,2130706407,1],[0,0,2130706431],[0,1]],
    [[0,0,0,0,2130706421,2130706394,2130706391,2130706418],[0,0,0,2130706337,2130706201,2130706322,84,59],[0,0,0,2130706097,2130706076,708,1011,198,2130706346],[0,0,2130705761,720,3675,1488,2130704816,2130705641,57],[0,0,2130705593,3738,5076,2130699818,2130697981,2130705968,978,2130706419],[0,2130705761,6720,2130702779,2130682073,2130701078,12072,3879,2130705893],[0,2130706097,6678,2130685937,2130683795,37548,33327,2130702965,2130702014,114],[2130706337,3888,2130677831,21216,84546,2130702401,2130660632,2130697825,2169],[2130706421,1245,2130686183,66423,37488,2130581693,2130641417,23175,10512,2130706025],[168,2130699014,62100,2130626306,2130550673,69300,95760,6615,2130701585],[2130706432,2130705341,26835,2130584143,10989,233640,47124,2130647753,2130692363,840],[15,4368,2130640952,155208,128469,2130529025,2130598325,8112,6594],[2130706328,2130694421,113061,2130594959,2130478337,38808,77154,9828,2130705341],[455,24024,2130566150,5500,202554,51744,2130683795,2130700889],[2130705068,2130670397,123123,84150,2130610337,2130653633,2130704795,924],[3003,41184,2130635648,2130606113,11088,20640,2730],[2130701428,2130670397,18447,61842,14103,2130703937,2130705929],[6435,24024,8151,2130685517,2130698006,2130705809],[2130699998,2130694421,2130695474,2250,1773,168],[5005,4368,5421,1000,2130706406],[2130703430,2130705341,2130705008,2130706043,2130706403],[1365,168,159,36],[2130705978,2130706421,9,2],[105,0,2130706430],[2130706418],[1]],
    [[0,0,0,0,2130706313,2130706058,2130706042,2130706297],[0,0,0,2130705473,2130704258,2130705523,850,544],[0,0,0,2130703073,2130703493,7380,9390,1615,2130705617],[0,0,2130699713,8820,35280,11220,2130690203,2130699293,544],[0,0,2130698033,40110,42630,2130634733,2130629153,2130704833,9095,2130706297],[0,2130699713,70350,2130650741,2130471401,2130679553,119070,33750,2130701299],[0,2130703073,69300,2130474173,2130530873,404838,293160,2130660233,2130665843,1105],[2130705473,40260,2130394913,312540,799260,2130563801,2130266273,2130637253,20510],[2130706313,12945,2130488138,778620,179520,2129396663,2130189581,252120,94680,2130702488],[1785,2130625963,702950,2129609153,2129335283,914760,883008,33600,2130660938],[0,2130694057,304954,2129229828,586740,2346300,199584,2130111965,2130584213,8100],[0,53040,2129922027,2070120,818400,2128674953,2129791673,117012,61200],[0,2130549353,1440894,2128866738,2128633373,720720,736890,77742,2130695933],[0,340340,2128774867,747890,2122560,302610,2130461573,2130655865],[0,2130149513,1887314,418275,2129525693,2130247733,2130703913,8862],[0,700128,2129404275,2129822693,269280,203100,24108],[0,2130025753,569712,658515,81300,2130676673,2130701603],[0,510510,2130619775,2130440843,2130632513,2130701423],[0,2130414713,2130637455,47905,17820,1620],[0,123760,54782,4400,2130705953],[0,2130669305,2130688387,2130703028,2130706133],[0,7140,2694,350],[0,2130705753,2130706407,25],[0,0,2130706407],[0,0,2130706432],[0,1]],
    [[0,0,0,0,2130706241,2130705800,2130705741,2130706182],[0,0,0,2130704897,2130702641,2130704531,1344,988],[0,0,0,2130701057,2130700406,11168,16716,3468,2130704975],[0,0,2130695681,10800,59640,26208,2130680471,2130692961,956],[0,0,2130692993,58758,85176,2130603743,2130565601,2130696383,16548,2130706198],[0,2130695681,106512,2130655949,2130311921,2130603113,195392,67518,2130697313],[0,2130701057,106218,2130387905,2130321125,584136,564102,2130661025,2130630725,1924],[2130704897,61968,2130255641,302016,1375836,2016,2129955977,2130549665,36954],[2130706241,19875,2130385373,1029693,679008,2128745243,2129566385,353160,183392,2130699500],[2688,2130588339,977200,2129517101,2128132433,970200,1598688,143640,2130622865],[2130706418,2130688961,425544,2128804653,13464,3728736,948024,2129772305,2130453278,14400],[224,69888,2129673311,2361648,2227764,2128019969,2128838105,87024,115584],[2130704873,2130514241,1771120,2129108749,2126978192,399168,1269114,189720,2130687491],[6720,384384,2128532339,2130599953,3181464,994224,2130367325,2130606641],[2130686413,2130129857,1873872,1475100,2129302547,2129798273,2130657125,16296],[43680,658944,2129670255,2129066993,66528,332352,51660],[2130634361,2130129857,225654,963732,275643,2130675425,2130697319],[91520,384384,163878,2130406097,2130561341,2130692849],[2130616343,2130514241,2130523081,17540,27468,3168],[68640,69888,85098,21200,468],[2130666393,2130688961,2130685817,2130699653,2130705818],[17472,2688,1718,496],[2130700973,2130706241,288,52],[1120,0,2130706379],[2130706313,0,2130706432],[],[1]],
    [[0,0,0,0,2130705753,2130704273,2130704138,2130705617],[0,0,0,2130700993,2130693793,2130700763,4794,3264],[0,0,0,2130687393,2130688513,41085,55290,10455,2130701537],[0,0,2130668353,47040,203000,73320,2130614723,2130662573,3264],[0,0,2130658833,222880,257250,2130314153,2130247373,2130685283,55335,2130705617],[0,2130668353,394240,2130423773,2129358541,2130482273,677880,215310,2130675323],[0,2130687393,389760,2129430963,2129619501,2217978,1777440,2130496223,2130454703,6681],[2130700993,226880,2128972793,1612040,4609220,2130173201,2128167953,2130226073,125910],[2130705753,73040,2129484758,4260920,1343540,2123457653,2127396581,1316400,604980,2130682343],[10080,2130254683,3898570,2124905873,2122625833,4592280,5204808,379680,2130421993],[0,2130636818,1701674,2122619848,2610960,13193070,1894200,2127448325,2129880993,50125],[0,297024,2126361547,11115780,5362280,2119885073,2125057097,417872,393400],[0,2129831273,7907354,2121204798,2118679913,3169320,4191880,606522,2130640233],[0,1884960,2120235427,3296150,11705760,2322320,2129503693,2130365645],[0,2127643373,10055474,2966535,2124611553,2127950383,2130558173,57442],[0,3818880,2123958835,2125564153,1083720,1086440,179060],[0,2127030761,2781922,3595735,621960,2130605013,2130673701],[0,2722720,2130425295,2129355863,2130280593,2130656073],[0,2129174903,2130266175,200525,82320,11890],[0,636480,302302,38020,4440],[0,2130520793,2130614607,2130689048,2130703833],[0,34272,12214,650],[0,2130703373,2130706407,325],[0,0,2130706407],[0,0,2130706407],[],[0,1]],
    [[0,0,0,0,2130704801,2130700985,2130700391,2130704206],[0,0,0,2130693377,2130673601,2130689222,11364,8772],[0,0,0,2130660737,2130652841,93288,146235,32178,2130693479],[0,0,2130615041,86400,512085,242528,2130486566,2130584921,8500],[0,0,2130592193,491568,751716,2129864123,2129467361,2130595988,148458,2130704342],[0,2130615041,897792,2130334859,2127332489,2129682053,1665312,623223,2130624773],[0,2130660737,898128,2128067657,2127278855,4794084,5026392,2130426865,2130018554,17214],[2130693377,524928,2126925011,2305344,11787006,582624,2124243767,2129194145,333855],[2130704801,168600,2127999143,8515713,6278448,2114469443,2120250953,2772540,1697472,2130643970],[22848,2129707154,8187380,2121232961,2108445953,6999300,13988016,1601460,2129942305],[2130706313,2130557921,3589263,2114928443,2129788307,31230936,9610524,2122984937,2128288913,130920],[1785,594048,2122029350,19247208,19846794,2109430145,2113883165,257376,1075389],[2130694057,2129072801,14789619,2118315879,2098965152,1485792,10839444,1938132,2130532091],[53040,3267264,2112703838,2128688813,26074224,9698304,2128170515,2129752073],[2130549353,2125805537,15306291,13078890,2120102477,2122642553,2130033215,152628],[340340,5601024,2122478642,2116891313,2130342311,2724672,519750],[2130149513,2125805537,1552551,7762722,2690703,2130562097,2130618779],[700128,3267264,1516515,2128505357,2129439761,2130551297],[2130025753,2129072801,2129164958,2130701343,205938,31848],[510510,594048,678015,213480,15678],[2130414713,2130557921,2130556586,2130649043,2130699698],[123760,22848,7407,2516],[2130669305,2130704801,3297,702],[7140,0,2130706028],[2130705753,0,2130706406],[],[],[1]],
    [[0,0,0,0,2130696641,2130673385,2130669281,2130692510],[0,0,0,2130628097,2130506241,2130597137,67464,54876],[0,0,0,2130432257,2130372281,548928,899406,210168,2130625343],[0,0,2130158081,489600,3094560,1567008,2129402045,2129934161,53244],[0,0,2130020993,2907408,4648896,2125844408,2123060321,2129876003,938448,2130693326],[0,2130158081,5346432,2128773089,2110418417,2123743673,9921312,4053528,2130191273],[0,2130432257,5363568,2115231617,2109420245,27678672,31296132,2129801825,2126301779,108504],[2130628097,3139968,2108281601,12521376,70883736,6651072,2091903977,2120439905,2125404],[2130696641,1009800,2114576993,49883643,40002336,2036195093,2064214721,14716890,11076192,2130309911],[137088,2124734609,48509640,2076997421,1996018913,34927200,84992544,12285000,2125781345],[2130705753,2129815361,21390462,2037995513,2120456567,183607776,65424744,2086995809,2114428493,838880],[10080,3564288,2079179309,111439728,122486364,2012267585,2026357265,2128525121,7056504],[2130636818,2120904641,87407658,2061880049,1941766022,2129775041,63373464,13918464,2129575016],[297024,19603584,2025021737,2113967513,150018264,63379008,2118701825,2124264305],[2129831273,2101301057,88918830,79940520,2074323557,2082140993,2124726725,1008720],[1884960,33606144,2083895669,2049463073,2124282521,14748192,3691800],[2127643373,2101301057,7894458,43942272,17136693,188064,2130110789],[3818880,19603584,9389952,2119250297,2123458301,2129470049],[2127030761,2120904641,2121709835,2130094793,893718,226656],[2722720,3564288,3804372,1305840,197388],[2129174903,2129815361,2129918735,2130417713,2130654188],[636480,137088,25416,2130701609],[2130520793,2130696641,17226,6552],[34272,0,2130705677],[2130703373,0,2130706055],[],[],[],[1]]]
private def bands49_18 := Fast.bands [(0,23,27),(1,24,25),(2,25,23),(3,26,21),(4,27,19),(5,28,17),(6,29,15),(7,30,13),(8,31,11),(9,32,9),(10,33,7),(11,34,5),(12,35,3),(13,36,1)]
private theorem vec_49_18_0 : Fast.vectorOK 49 18 b49_18 0 bands49_18 = true := by decide +kernel
private theorem vec_49_18_1 : Fast.vectorOK 49 18 b49_18 1 bands49_18 = true := by decide +kernel
private theorem vec_49_18_2 : Fast.vectorOK 49 18 b49_18 2 bands49_18 = true := by decide +kernel
private theorem vec_49_18_3 : Fast.vectorOK 49 18 b49_18 3 bands49_18 = true := by decide +kernel
private theorem vec_49_18_4 : Fast.vectorOK 49 18 b49_18 4 bands49_18 = true := by decide +kernel
private theorem vec_49_18_5 : Fast.vectorOK 49 18 b49_18 5 bands49_18 = true := by decide +kernel
private theorem vec_49_18_6 : Fast.vectorOK 49 18 b49_18 6 bands49_18 = true := by decide +kernel
private theorem vec_49_18_7 : Fast.vectorOK 49 18 b49_18 7 bands49_18 = true := by decide +kernel
theorem cut_49_18 : (CJ0.blockMatrix source 49 ((18 : ℤ) - 28)).rank ≤ 183 :=
  Fast.cell (z := b49_18) bands49_18 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7].all (fun j => Fast.vectorOK 49 18 b49_18 j bands49_18) = true
    simp [vec_49_18_0, vec_49_18_1, vec_49_18_2, vec_49_18_3, vec_49_18_4, vec_49_18_5, vec_49_18_6, vec_49_18_7])
private def b51_16 : CJ1.Block where
  bank := .rightHigh
  cap := 175
  free := [(25,1),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,0,2130706432,2130706432],[0,0,0,0,2130706423,2130706428,4],[0,0,0,0,2130706388,15,40,2130706427],[0,0,0,2130706313,195,120,2130706343,4],[0,0,0,2130706223,750,2130706328,2130705958,95,2130706432],[0,0,2130706181,1638,2130704753,2130705488,750,2130706384],[0,0,2130706223,2310,2130701141,840,2625,2130705818,10],[0,2130706313,2190,2130697193,8568,3360,2130703178,260],[0,2130706388,1395,2130696203,20790,2130701141,2130698453,2205,2130706388],[2130706423,575,2130699053,28050,2130678713,2130701141,8400,2130705638],[2130706432,139,2130703053,23430,2130656933,19404,14112,2130701513,120],[15,2130705537,12090,2130656933,57420,0,2130692825,1560],[0,2130706328,3549,2130677118,72765,2130664853,2130692573,7182,2130706223],[0,455,2130696787,50765,2130631193,13860,13860,2130704375],[0,2130705068,19019,2130642083,53460,4950,2130699503,252],[0,3003,2130678405,60060,2130682673,2130698183,1848],[0,2130701428,31317,2130665678,4125,4290,2130706223],[0,6435,2130679835,19305,1980,2130705323],[0,2130699998,17017,2130700713,2130704903,120],[0,5005,2130698425,650,420],[0,2130703430,2639,195,2130706388],[0,1365,2130705887,2130706348],[0,2130705978,49,10],[0,105,4],[0,2130706418,2130706432],[0,1]],
    [[0,0,0,0,0,2130706418,2130706417],[0,0,0,0,2130706283,2130706347,64],[0,0,0,0,2130705758,170,655,2130706337],[0,0,0,2130704633,2760,2130,2130704973,64],[0,0,0,2130703283,10920,2130706013,2130698483,1535,2130706417],[0,0,2130702653,24108,2130683873,2130688793,12350,2130705643],[0,0,2130703283,34188,2130631211,3360,45150,2130696383,161],[0,2130704633,32520,2130572453,111888,68880,2130651833,4230],[0,2130705758,20760,2130556613,291060,2130665861,2130563633,36540,2130705703],[2130706283,8570,2130597713,402600,2130346073,2130568841,144480,2130693353],[2130706418,2074,2130656448,340560,2130018383,194040,269892,2130623393,1965],[224,2130693147,177060,2130000233,752400,116424,2130463505,26040],[0,2130704873,52234,2130282438,1009800,2130235193,2130401513,124362,2130702953],[0,6720,2130565747,722150,2129708513,55440,263340,2130671405],[0,2130686413,274274,2129811968,649440,183150,2130581693,4242],[0,43680,2130308035,806520,2130480713,2130528233,32340],[0,2130634361,436722,2130189488,2130686633,82500,2130702821],[0,91520,2130345215,218790,66000,2130686153],[0,2130616343,222222,2130659958,2130672593,2130],[0,68640,2130608335,2130700453,8280],[0,2130666393,28574,7215,2130705593],[0,17472,2130702247,2130704443],[0,2130700973,2130706167,205],[0,1120,214],[0,2130706313,2130706407],[],[0,1]],
    [[0,0,0,0,0,2130706421,2130706420],[0,0,0,0,2130706313,2130706361,51],[0,0,0,0,2130705893,114,528,2130706358],[0,0,0,2130704993,2120,1770,2130705281,49],[0,0,0,2130703913,8505,60,2130700073,1188,2130706421],[0,0,2130703409,18864,2130689738,2130691793,9660,2130705833],[0,0,2130703913,26796,2130649265,2130706118,35900,2130698723,120],[0,2130704993,25488,2130603869,80640,57645,2130664073,3186],[0,2130705893,16245,2130591593,216216,2130687281,2130593348,27780,2130705893],[2130706313,6680,2130623318,300960,2130451409,2130587489,111195,2130696673],[2130706421,1602,2130668513,253935,2130207473,116424,213696,2130643928,1440],[168,2130696539,130560,2130194108,522720,116424,2130520961,19215],[2130706432,2130705341,37440,2130403053,709830,2130407057,2130462497,92520,2130703913],[15,4368,2130609557,500280,2130032243,0,199584,2130680945],[2130706328,2130694421,181038,2130108473,412830,154440,2130614957,3024],[455,24024,2130455039,517440,2130584663,2130571793,23100],[2130705068,2130670397,262548,2130391613,2130674258,59400,2130703913],[3003,41184,2130500513,122760,50985,2130692321],[2130701428,2130670397,119262,2130686193,2130682628,1440],[6435,24024,2130657527,2130699713,5535],[2130699998,2130694421,12792,4980,2130705893],[5005,4368,2130705029,2130705193],[2130703430,2130705341,2130706163,120],[1365,168,114],[2130705978,2130706421,2130706421],[105],[2130706418],[1]],
    [[0,0,0,0,0,2130706241,2130706214],[0,0,0,0,2130704513,2130705161,860],[0,0,0,0,2130697793,1230,9048,2130705167],[0,0,0,2130683393,32160,31884,2130686801,828],[0,0,0,2130666113,132615,13280,2130595763,20208,2130706230],[0,0,2130658049,297072,2130467033,2130435233,166440,2130696233],[0,0,2130666113,424116,2129834513,2130604373,636000,2130574163,2040],[0,2130683393,404640,2129111609,1119168,1116360,2129967073,54540],[0,2130697793,258435,2128903841,3251556,92736,2128654523,481440,2130697199],[2130704513,106440,2129394413,4641120,2127180449,2128204577,1973160,2130537953],[2130706241,25566,2130105433,3964950,2123245793,892584,4017888,2129609333,24800],[2688,2130549053,2054640,2122835933,7318080,3027024,2127339713,335160],[2130706418,2130688961,593034,2125978193,10622205,2127380033,2125833257,1651392,2130662648],[224,69888,2129180441,7689880,2121095513,2129242817,3747744,2130255857],[2130704873,2130514241,2830542,2121705353,5233140,3516480,2129034917,53136],[6720,384384,2126816261,7524000,2129934233,2128029473,415800],[2130686413,2130129857,4002570,2126424353,2129456558,1124640,2130661493],[43680,658944,2127638225,1397880,1142460,2130445793],[2130634361,2130129857,1709994,2130697193,2130227543,26208],[91520,384384,2130056069,2130473073,106380],[2130616343,2130514241,138606,114000,2130696308],[68640,69888,1560,2130680873],[2130666393,2130688961,2130696107,2360],[17472,2688,2748],[2130700973,2130706241,2130706175],[1120],[2130706313],[],[1]]]
private def bands51_16 := Fast.bands [(0,25,27),(1,26,25),(2,27,23),(3,28,21),(4,29,19),(5,30,17),(6,31,15),(7,32,13),(8,33,11),(9,34,9),(10,35,7),(11,36,5),(12,37,3),(13,38,1)]
private theorem vec_51_16_0 : Fast.vectorOK 51 16 b51_16 0 bands51_16 = true := by decide +kernel
private theorem vec_51_16_1 : Fast.vectorOK 51 16 b51_16 1 bands51_16 = true := by decide +kernel
private theorem vec_51_16_2 : Fast.vectorOK 51 16 b51_16 2 bands51_16 = true := by decide +kernel
private theorem vec_51_16_3 : Fast.vectorOK 51 16 b51_16 3 bands51_16 = true := by decide +kernel
theorem cut_51_16 : (CJ0.blockMatrix source 51 ((16 : ℤ) - 28)).rank ≤ 175 :=
  Fast.cell (z := b51_16) bands51_16 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 51 16 b51_16 j bands51_16) = true
    simp [vec_51_16_0, vec_51_16_1, vec_51_16_2, vec_51_16_3])
private def b52_16 : CJ1.Block where
  bank := .rightHigh
  cap := 170
  free := [(22,2),(23,2),(24,1),(24,2),(25,1),(26,0),(26,1),(27,0),(28,0)]
  vectors := [
    [[0,0,0,0,1,2,1],[0,0,0,8,10,2130706431,2130706429],[0,0,0,28,0,2130706380,2130706413,6],[0,0,56,2130706321,2130706265,52,60,2130706429],[0,0,70,2130706069,2130706391,504,115,2130706363,1],[0,56,2130705845,812,1008,2130705929,2130706107,38],[0,28,2130705873,2058,2130706265,2130704081,2130706265,325,2130706425],[8,2130706113,2472,2130702793,2130703745,2352,840,2130706281],[1,2130706331,1657,2130700185,2520,5880,2130705845,2130705641,28],[2130706419,598,2130701317,9680,2520,2130700553,2130705425,336],[0,91,2130704301,10406,2130697721,2130698789,2688,1092,2130706377],[0,2130706069,5148,2130691957,2640,8064,168,2130705985],[0,0,1001,2130697567,13695,3696,2130702023,2130705621,70],[0,0,2130704431,11154,2130698249,2130700889,980,364],[0,0,3003,2130696137,2112,3520,210,2130706377],[0,0,2130703001,6864,968,2130705289,2130706265],[0,0,3003,2130703287,2130705256,120,28],[0,0,2130704431,858,500,32],[0,0,1001,2130706381,2130706335,2130706425],[0,0,2130706069,2130706381,4],[0,0,91,18,1],[0,0,2130706419,2130706431],[0,0,1]],
    [[0,0,0,0,14,29,15],[0,0,0,112,149,2130706409,2130706373],[0,0,0,392,36,2130705673,2130706118,90],[0,0,784,2130704949,2130703913,647,920,2130706373],[0,0,980,2130701463,2130705299,7224,1970,2130705368,15],[0,784,2130698327,10360,15456,2130699881,2130701284,576],[0,392,2130698677,27636,1050,2130672329,2130702401,5036,2130706312],[112,2130701989,33720,2130660303,2130662753,31752,13944,2130704098],[14,2130705014,22775,2130623185,23940,87612,2130702317,2130693833,428],[2130706238,8256,2130637077,123640,51660,2130624113,2130687617,5256],[0,1260,2130677274,138358,2130606245,2130585305,32340,18144,2130705565],[0,2130701428,69576,2130519609,10032,118188,8400,2130699237],[0,0,13650,2130588458,167673,73920,2130647213,2130691663,1106],[0,0,2130679406,145288,2130617993,2130617729,9310,6104],[0,0,40040,2130576446,9372,51260,5460,2130705523],[0,0,2130661388,82368,24244,2130691737,2130703367],[0,0,38610,2130672256,2130686490,624,476],[0,0,2130681408,6864,7396,760],[0,0,12012,1131,2130705223,2130706285],[0,0,2130702338,2130705289,2130706417],[0,0,910,291,23],[0,0,2130706328,2130706409],[0,0,0,2130706432],[0,0,1]],
    [[0,0,0,0,11,24,13],[0,0,0,88,129,2130706421,2130706382],[0,0,0,308,81,2130705827,2130706144,75],[0,0,616,2130705405,2130704267,366,796,2130706384],[0,0,770,2130702765,2130704795,5667,1975,2130705539,12],[0,616,2130700343,6496,13482,2130702293,2130701862,472],[0,308,2130700567,19404,5418,2130679595,2130701180,4276,2130706336],[88,2130703069,24324,2130678405,2130666113,21546,12954,2130704509],[11,2130705365,16529,2130650179,2772,70560,2478,2130695534,344],[2130706290,5932,2130658530,74800,58212,2130647633,2130687071,4368],[1,858,2130686520,89815,2130662081,2130602945,16044,16218,2130705733],[2130706419,2130703287,44892,2130595212,2130680825,88704,13272,2130700371],[0,91,7865,2130635131,85998,76692,2130669011,2130692293,896],[0,2130706069,2130692276,81136,2130677195,2130634361,1078,5264],[0,1001,18876,2130640994,2130690659,35750,6468,2130705691],[0,2130704431,2130687557,35376,26290,2130698469,2130703661],[0,3003,14157,2130696049,2130690846,2130705707,392],[0,2130703001,2130698568,2130705773,4741,784],[0,3003,3146,2057,2130705892,2130706309],[0,2130704431,2130705575,2130705565,2130706360],[0,1001,143,162,20],[0,2130706069,2130706422,2130706425],[0,91,0,2130706432],[0,2130706419],[0,1]],
    [[0,0,0,0,105,224,120],[0,0,0,840,1176,2130706289,2130705953],[0,0,0,2940,504,2130700661,2130703793,720],[0,0,5880,2130695849,2130686561,4056,7520,2130705953],[0,0,7350,2130669977,2130694589,54432,17790,2130697793,120],[0,5880,2130646457,71400,122976,2130663089,2130663113,4656],[0,2940,2130648809,199836,27720,2130448889,2130661073,41604,2130705457],[840,2130673337,247248,2130389753,2130348593,218736,122976,2130687305],[105,2130695849,168108,2130108209,115290,670320,10584,2130599585,3489],[2130704977,61176,2130200465,856680,468720,2130120785,2130522977,43848],[0,9360,2130492089,993036,2130076793,2129750345,176400,160524,2130699257],[0,2130669473,506376,2129398313,2130646241,867888,123480,2130644777],[0,0,100100,2129858729,1123452,643104,2130322763,2130564473,9324],[0,0,2130509873,1026168,2130177377,2130024521,15960,54600],[0,0,288288,2129810681,2130687029,357720,66780,2130698537],[0,0,2130386113,545688,215688,2130624593,2130676697],[0,0,270270,2130497081,2130556613,2130697649,4326],[0,0,2130534833,30888,48144,9048],[0,0,80080,13416,2130701381,2130704969],[0,0,2130680225,2130698009,2130705305],[0,0,5460,1656,276],[0,0,2130705873,2130706409],[0,0,0,2130706409],[],[0,0,1]],
    [[0,0,0,0,165,369,205],[0,0,0,1320,2015,2130706298,2130705628],[0,0,0,4620,1530,2130697223,2130701738,1185],[0,0,9240,2130691733,2130672578,4530,12750,2130705658],[0,0,11550,2130652463,2130677363,85740,33425,2130692168,190],[0,9240,2130616091,89250,212310,2130650948,2130631868,7521],[0,4620,2130619073,281820,107730,2130298823,2130609263,69060,2130704888],[1320,2130656213,358290,2130322973,2130058793,303030,217095,2130675493],[165,2130690458,245145,2129893313,2130664853,1084860,85050,2130527513,5520],[2130704288,88405,2130002648,1037850,984060,2129850893,2130365603,71085],[14,12870,2130411118,1300365,2130189653,2129076497,170100,272790,2130695093],[2130706238,2130659243,661290,2129137118,2130150053,1330560,267120,2130606143],[0,1260,117975,2129666218,1144440,1275120,2130200543,2130458423,14700],[0,2130701428,2130494078,1166275,2130418343,2129583773,2130667163,89250],[0,13650,283140,2129789198,2130362903,521400,124740,2130694043],[0,2130679406,2130423293,470580,441870,2130611723,2130657461],[0,40040,212355,2130591428,2130464378,2130682673,6720],[0,2130661388,2130588458,2130677228,67155,15090],[0,38610,47190,36575,2130701378,2130704213],[0,2130681408,2130693563,2130692763,2130704498],[0,12012,2145,2235,390],[0,2130702338,2130706268,2130706398],[0,910,0,2130706408],[0,2130706328],[],[0,1]],
    [[0,0,0,0,66,156,91],[0,0,0,528,888,0,2130706083],[0,0,0,1848,972,2130702725,2130704249,505],[0,0,3696,2130701489,2130691749,696,5628,2130706109],[0,0,4620,2130686441,2130690044,33640,16506,2130700313,78],[0,3696,2130672161,25152,92286,2130692217,2130672833,3156],[0,1848,2130673001,97944,70560,2130547034,2130652285,29928,2130705797],[528,2130687185,129528,2130602945,2130416633,93420,101108,2130693377],[66,2130700349,89481,2130436625,2130599249,430920,75969,2130627697,2280],[2130705641,31936,2130464303,287232,480480,2130416633,2130537647,30240],[12,4356,2130605769,413259,2130682673,2130033761,2130704921,123039,2130701729],[2130706277,2130691913,211036,2130267797,2130324689,480480,153720,2130663257],[1,936,32670,2130399665,232056,576576,2130574301,2130589553,6132],[2130706419,2130703001,2130654161,310068,64548,2130274001,2130647297,39144],[91,8580,60984,2130499061,2130481703,168168,64680,2130701225],[2130706069,2130690989,2130654161,73128,192192,2130693497,2130684257],[1001,20592,32670,10428,2130619346,2130689009,2856],[2130704431,2130685841,2130691913,2130678185,18942,7296],[3003,15444,4356,16016,471,2130705473],[2130703001,2130697853,2130705641,2130701869,2130705293],[3003,3432,66,536,174],[2130704431,2130705497,0,36],[1001,156,0,2130706421],[2130706069,2130706421],[91],[2130706419],[1]],
    [[0,0,0,0,1320,3015,1720],[0,0,0,10560,16680,2130705767,2130699673],[0,0,0,36960,14445,2130632353,2130665858,9960],[0,0,73920,2130593873,2130427193,26880,108660,2130699913],[0,0,92400,2130282023,2130444353,682980,300600,2130585338,1600],[0,73920,2129990753,658980,1753200,2130333113,2130059113,63750],[0,36960,2130011963,2191728,1026270,2127465713,2129760023,593520,2130693344],[10560,2130306353,2821320,2127878993,2125308593,2172240,1936680,2130441713],[1320,2130578948,1941960,2124405413,2129874833,8670060,1154160,2129142773,47120],[2130689273,703270,2125175513,7768200,8426880,2124338393,2127516113,615720],[105,102960,2128366858,10096680,2127448343,2117511713,575820,2444400,2130608678],[2130704977,2130328913,5209980,2118772313,2125376273,10178784,2807280,2129822753],[0,9360,943800,2122574188,8300160,10616760,2127435473,2128387823,128400],[0,2130669473,2129007593,9014170,2129193713,2121891473,2129782433,806820],[0,100100,2265120,2123748218,2127514673,3740550,1275120,2130596183],[0,2130509873,2128441313,3438600,3606240,2130285353,2130244433],[0,288288,1698840,2129977298,2128875593,2130371813,61488],[0,2130386113,2129762633,2130408443,436920,154920],[0,270270,377520,293315,2760,2130685163],[0,2130534833,2130603473,2130608253,2130681113],[0,80080,17160,12225,4080],[0,2130680225,2130705113,1030],[0,5460,0,2130706108],[0,2130705873],[],[],[0,1]],
    [[0,0,0,0,1056,2538,1508],[0,0,0,8448,14574,252,2130700622],[0,0,0,29568,16956,2130646721,2130669563,8400],[0,0,59136,2130630425,2130465757,5556,94380,2130701034],[0,0,73920,2130390845,2130425255,538392,284880,2130603923,1302],[0,59136,2130161861,369096,1515267,2130519593,2130136367,52872],[0,29568,2130173537,1531992,1233828,2128155365,2129737045,505416,2130695771],[8448,2130398969,2050632,2129191073,2125915913,1357641,1742604,2130486305],[1056,2130609035,1425144,2126494049,2128682873,6935040,1493658,2129362769,38424],[2130693695,511292,2126870180,4305840,8066520,2126303993,2127724886,513968],[180,70488,2129095955,6483840,125928,2119762577,2130245777,2130408,2130626633],[2130704093,2130469757,3369612,2123971892,2124042545,7506576,2849112,2129964776],[14,14040,537240,2125828791,3286998,9557856,2128987793,2128637093,104916],[2130706238,2130654953,2129837411,4887696,1466982,2123787521,2129426693,682464],[1260,128700,1028016,2127502199,2126828009,2505360,1191960,2130616301],[2130701428,2130474773,2129809097,1050456,3162390,2130666569,2130310961],[13650,308880,574992,251526,2129338781,2130351617,50232],[2130679406,2130397553,2130441443,2130217373,261591,135312],[40040,231660,84216,262702,27624,2130689129],[2130661388,2130577733,2130689405,2130636125,2130683360],[38610,51480,1848,6522,3270],[2130681408,2130692393,2130706367,1112],[12012,2340,0,2130706187],[2130702338,2130706253],[910],[2130706328],[],[1]],
    [[0,0,0,0,8976,21888,13263],[0,0,0,71808,126624,4572,2130655237],[0,0,0,251328,154656,2130198377,2130375893,74130],[0,0,502656,2130083585,2128623857,2130697553,840120,2130658709],[0,0,628320,2128056065,2128184660,4534352,2613000,2129795273,11527],[0,502656,2126105921,2899176,13086792,2129552273,2125569857,469932],[0,251328,2126191937,12767832,11167128,2109308285,2121478385,4530936,2130611621],[71808,2128096769,17271504,2118786833,2089261793,9929736,15964304,2128736849],[8976,2129878145,12066069,2095632977,2111607353,58252320,15509898,2118526769,343560],[2130597665,4348572,2098364165,34686960,70297920,2096540273,2102673881,4637808],[1440,605088,2117015605,54248370,4081968,2038265777,2122020497,19612908,2129987953],[2130687713,2128662017,28606632,2075263397,2071461665,60119136,28137312,2123937881],[105,112320,4675440,2089413401,25480323,81541152,2121004433,2111194913,953211],[2130704977,2130294593,2123074721,41152276,14549832,2074091105,2116218113,6329064],[9360,1029600,9130176,2104040189,2096991389,18337440,11725560,2129877401],[2130669473,2128853153,2122621697,8409456,26359080,1698576,2126947601],[100100,2471040,5279472,2395536,2120009516,2126858897,470232],[2130509873,2128235393,2128208993,2126554373,1585716,1341744],[288288,1853280,824736,2124012,483474,2130540017],[2130386113,2129676833,2130529025,2130192105,2130456245],[270270,411840,21648,22872,32925],[2130534833,2130594113,2130705377,16332],[80080,18720,0,2130703717],[2130680225,2130704993],[5460],[2130705873],[],[],[1]]]
private def bands52_16 := Fast.bands [(0,27,26),(1,28,24),(2,29,22),(3,30,20),(4,31,18),(5,32,16),(6,33,14),(7,34,12),(8,35,10),(9,36,8),(10,37,6),(11,38,4),(12,39,2)]
private theorem vec_52_16_0 : Fast.vectorOK 52 16 b52_16 0 bands52_16 = true := by decide +kernel
private theorem vec_52_16_1 : Fast.vectorOK 52 16 b52_16 1 bands52_16 = true := by decide +kernel
private theorem vec_52_16_2 : Fast.vectorOK 52 16 b52_16 2 bands52_16 = true := by decide +kernel
private theorem vec_52_16_3 : Fast.vectorOK 52 16 b52_16 3 bands52_16 = true := by decide +kernel
private theorem vec_52_16_4 : Fast.vectorOK 52 16 b52_16 4 bands52_16 = true := by decide +kernel
private theorem vec_52_16_5 : Fast.vectorOK 52 16 b52_16 5 bands52_16 = true := by decide +kernel
private theorem vec_52_16_6 : Fast.vectorOK 52 16 b52_16 6 bands52_16 = true := by decide +kernel
private theorem vec_52_16_7 : Fast.vectorOK 52 16 b52_16 7 bands52_16 = true := by decide +kernel
private theorem vec_52_16_8 : Fast.vectorOK 52 16 b52_16 8 bands52_16 = true := by decide +kernel
theorem cut_52_16 : (CJ0.blockMatrix source 52 ((16 : ℤ) - 28)).rank ≤ 170 :=
  Fast.cell (z := b52_16) bands52_16 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7,8].all (fun j => Fast.vectorOK 52 16 b52_16 j bands52_16) = true
    simp [vec_52_16_0, vec_52_16_1, vec_52_16_2, vec_52_16_3, vec_52_16_4, vec_52_16_5, vec_52_16_6, vec_52_16_7, vec_52_16_8])
private def b54_16 : CJ1.Block where
  bank := .leftLow
  cap := 154
  free := [(11,0),(11,1)]
  vectors := [
    [[355117672,1420467846,1065282176,2129643810,1053648689,2029466459,349259360,2686889,643404642,18634276,593803045,383193886,568787785,787833593,226426640,1169635376,85544327,634369470,698828612,774065707,1870462839,56698083,339969302,31314897],[710235417,2130703668,2130644540,2129799313,2120915333,2047710542,1555370518,908091664,279045454,851622369,1086786437,597726037,215396908,1703168588,123201464,1192563327,108290806,414700922,814921250,1750648540,727244343,1197594307],[1065353162,2130704000,2130653078,2129940173,1057247179,2063350760,1672954061,1645685026,1027958347,671806083,911444054,491136871,1294446742,2099973477,62626201,1367374760,1849494651,1737369223,697595501,1224513648],[1420470907,1420468842,2130661025,709596297,703605752,2076677535,1060278302,1531952371,944058248,1258544057,749273908,1581050373,1575102097,354417283,1918061229,1738311720,930763347,1028481979],[1775588652,2130704627,1065315183,1419945911,2125362780,2087957209,430386848,590045415,182878780,646889119,1627534858,267552856,724511195,42490037,1542133121,687908426],[2130706397,2130704922,2130675220,2130283395,2126476053,2097433375,1916479875,970638329,1005446475,1680873328,1563087348,1663489897,1911078162,2086058259],[355117709,1420469727,2130681505,1420138582,1417197447,2105328171,1969585863,1270397529,1389616340,676120278,2118529598,1272422160],[710235454,2130705475,2130687273,709983191,2128248783,2111843537,2012118769,1503953813,1425261301,226829926],[1065353199,2130705733,1065339326,2130524394,1063584820,2117162435,980429059,1683727082],[1420470944,1420470501,2130697332,2130585517,2129514145,2121450032],[1775588689,2130706212,2130701660,2130638205],[1]],
    [[1775588696,710235563,1065355167,29187,1065674814,2782494,1085038767,117090677,1662822457,1945183369,103140714,24457896,1349280778,1392264625,1051547528,492281128,761490455,99494956,828243172,146735203,670517283,1017481390,1364445497,74734115],[1420470957,76,1702,24955,269445,2284590,15839824,92330073,461650365,589678138,1319895011,742511885,1579138466,2028445591,592286713,1969164744,1869159159,651985741,1947098130,1145724382,199415797,537228666],[1065353218,67,1470,21120,1065576709,1857471,12624843,72141960,1418936089,1508872365,1410031198,1902127568,210440023,1369189442,1241098173,779235998,1984880749,193797348,1997449125,1850214223],[710235479,710235536,1254,1420488614,1420654164,1493261,720190551,766035603,268243976,1832708782,584250575,749889282,561967577,1387695336,1290930268,232654159,1902835749,1797751229],[355117740,50,1065354270,710250026,148092,1184736,1428225217,42675178,1266753929,116850115,1923433357,1063848183,492850405,480587391,531421415,724502635],[1,42,868,11767,117670,925288,5954676,32224114,149504901,603265390,9574255,340847032,1860161280,759423530],[1775588695,710235512,697,710244771,710326976,708890,4496388,23980736,1174952674,1145510816,97684493,426821022],[1420470956,27,540,1420478062,69160,530062,3326596,17546880,79235130,1730938017],[1065353217,20,1065353613,5187,1065403481,383838,1067752204,12584403],[710235478,710235491,266,3515,34447,265734],[355117739,7,148,2072],[0,1]]]
private def bands54_16 := Fast.bands [(26,26,1),(27,27,2),(28,28,3),(29,29,4),(30,30,5),(31,31,6),(32,32,7),(33,33,8),(34,34,9),(35,35,10),(36,36,11),(37,37,12),(38,38,13),(39,39,13),(40,40,13),(41,41,13),(42,42,13),(43,44,11),(44,46,9),(45,48,7),(46,50,5),(47,52,3),(48,54,1)]
private theorem vec_54_16_0 : Fast.vectorOK 54 16 b54_16 0 bands54_16 = true := by decide +kernel
private theorem vec_54_16_1 : Fast.vectorOK 54 16 b54_16 1 bands54_16 = true := by decide +kernel
theorem cut_54_16 : (CJ0.blockMatrix source 54 ((16 : ℤ) - 28)).rank ≤ 154 :=
  Fast.cell (z := b54_16) bands54_16 (by decide +kernel) (by
    change [0,1].all (fun j => Fast.vectorOK 54 16 b54_16 j bands54_16) = true
    simp [vec_54_16_0, vec_54_16_1])
private def b55_15 : CJ1.Block where
  bank := .leftLow
  cap := 152
  free := [(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [[419007170,373075173,1322437573,857737666,744257810,444745970,1963302068,771465539,161808831,1536229447,1005425091,1712661206,1692666903,1984994923,15427522,733957838,1954740609,756110506,61677516,2023059636,1536884030,793502657,1705314802,881050036],[1333065815,400927548,777300774,96746186,2108122740,1050671436,93999158,550862379,1108632875,639592860,1470702007,1671831113,975436110,1780305458,318715352,357997418,370772467,569662350,46991457,1130850599,526429934,335321179],[1862993834,1259403612,2020762646,1515019323,108261126,621448686,1787912489,122511289,1070497165,1132962578,1213956969,417424138,1290237510,189219429,2042622361,58505941,1642598858,1355313781,1194635253,3334489],[2008791227,1970188810,797090742,1980692285,1434006828,1901091175,221929819,1862459544,600773367,1000034714,1660794573,2028821879,221935161,1258179586,513801592,1903438243,534524733,2073461416],[1770457994,1554968587,1199301024,352734055,1081828257,823706790,1040226995,768192504,662096182,890243554,1789643758,735147592,947541172,1696839952,1103306092,1535709113],[1147994135,1166134821,754212832,1322253651,2081953855,323143569,320416513,873768951,1621929459,1732324724,1383738051,384612283,123031006,1562004068],[141399650,1956079390,1075981049,77448489,1763854556,620391341,807327668,164838968,1711961249,1063025667,280870929,1233329686],[881380972,815781306,1473976802,1059855674,2089656919,1754666062,83323283,1043080959,849435589,1152675910],[1237231668,1028338880,1083493895,498593930,1441358273,856442797,1430786458,678110199],[1208951738,1615437557,996455242,905202025,1953146802,752006226],[796541182,1598762782,1]],
    [[227025223,355523838,324695094,248765104,109680990,1014940366,947566700,635042351,414396190,1717170611,465464689,334680895,609252165,1562250514,457670553,762151646,91939656,55984633,926660047,642199787,1532446669,1233458573,1831976782,1585412593],[2085050136,455265439,1893258054,1173900545,665266278,1557486197,1174122748,1332775605,2048781296,1535972491,1479632772,1693361080,1131349810,684020466,1051095075,2091724731,1535845793,8921418,539041853,121145421,2024581107,1151341071],[1514116136,1059752038,1636970667,932143460,2083210550,1225165797,93522969,543411001,583293358,517749369,1713538489,964877335,761491768,1573540461,615347321,302892400,1677731707,247554492,773902008,586907245],[644929656,933034642,95591492,983285312,783800579,1528905548,843237944,1734516610,1213416295,743352447,202937118,1492525395,1650440723,799214643,2113298903,920625541,789070191,2027734252],[1608197129,969870691,280777074,821045853,143165727,698321396,1534978786,1036482261,440906760,587684103,1503395702,1261342966,1585628287,412478770,1184567895,146019091],[142505689,2065017625,1283962645,955597924,588476365,180077312,1070901886,752310634,367036408,1997852649,386703993,794532448,495454772,241730774],[509268202,851820018,407068557,1634679389,134300124,228320981,1740806185,1462439867,32281647,1885317428,962797708,1711180884],[577778235,355741743,1685326014,1564705069,1098703111,1504030964,1796498010,83674322,1901513939,239328772],[348035788,1471540240,972332041,893291542,1692031760,1900925949,1201144866,2078551490],[1950747294,832560083,854994515,2061075510,177558947,1253357470],[1124499887,1464265145,0,1]],
    [[1810404406,1295146665,1170057859,1967442936,543796358,870465910,1466480089,989445834,866398263,148143483,65353579,1470142533,387347544,1692084106,637496181,546939650,2041179138,1128892415,1312170496,532901580,357995493,667746719,1536684980,1295702430],[501342892,1086251608,1880237938,1632333189,2037531674,1026895648,1429689409,1939429268,171801045,1232706860,1420433963,938144048,1649143727,343182878,1107054875,1371417810,538540809,476060936,1796223386,1932052635,1247517391,1142740719],[1629363904,1754706547,376162819,1255597050,2029225959,1579317212,635853550,1226241093,1383479921,887205564,698251732,1980785835,879562064,1609285388,2107554431,767896546,1161821878,1843485469,2055631441,804207172],[933054576,250676770,1002801768,154833503,560367820,686051015,1281657410,911805789,681713683,252210573,2091487329,1605792133,30298091,501519477,1049067733,1814214963,1635443919,1492120114],[543121341,2047153297,1420554877,1546974878,1766774898,1769973868,792163459,1514179765,1406701775,970999242,2111058599,371088141,650769626,595851297,615624574,1701477358],[459564199,1963594983,1128078796,961700189,1971702913,2071148932,2069837263,1248750950,257682226,999924377,763450975,2033752910,1353181747,156426674],[682383150,1211579982,1462286733,223325668,1550954001,2088737385,612240424,325492614,1492196731,1738037699,414889499,2020817732],[1211578194,1002686448,1336935588,125630969,86562116,1779110222,1668564476,567787189,926917045,1927860714],[2047149331,417786102,1504038819,1629511104,377532693,514032998,1341323901,1021201803],[1058390128,668457098,292453576,668509080,572242,757144860],[376007018,835571157],[1]],
    [[1327629710,97483005,609263915,1333332142,1147806196,429076941,742682304,1540049269,903272544,469311677,600076858,216408637,855707752,1813254779,572697114,1735169145,1920582483,654717162,395386258,1586414869,1896782694,864055622,1798444885,113311439],[616233718,1364765974,1023569360,2047071748,1931418375,828396095,1996782961,954611706,613268529,2057906369,477240725,1940321388,1072208846,188004738,1158573615,1746741539,871094037,864831308,1764756058,118365593,731721442,2031214956],[449119489,1890479540,1838252438,919069436,1576514512,1467433954,548554244,1124574940,1029165532,195477147,1078469912,254350964,12368956,1528083935,653049545,1283190284,706920438,1037507553,1141476070,663032156],[826287023,41778414,522228891,538435704,1747281094,1388851488,1761534544,1077603956,2035386685,13255701,1789699408,1862599823,561531075,784159657,1798049149,1324598983,2086142654,1012402505],[1747736320,577936606,2071517905,1737260571,1002364408,1933118861,3250965,700204565,1572829786,654404096,828285822,1894602941,1155443356,1159099108,1822054322,822982787],[1082760947,1866108827,1963590646,278502380,1510773712,1752942030,2035425126,434998926,2108981231,13695524,2127053227,1905787562,77269984,1247139291],[962067337,142743355,1072315291,589528065,494240088,1287051000,521740266,1169464939,1768123211,127726508,1144185643,238723191],[1385655490,167114200,1406544162,1796469789,487333905,1002019846,1666691249,1687573931,1023866860,1116380249],[222818973,306376073,1848700860,804233046,62625098,1148559376,384046532,247043582],[1734970652,1058390118,285486698,1768624062,1242895624,125191144],[1660697661,790311046],[0,1]]]
private def bands55_15 := Fast.bands [(27,27,1),(28,28,2),(29,29,3),(30,30,4),(31,31,5),(32,32,6),(33,33,7),(34,34,8),(35,35,9),(36,36,10),(37,37,11),(38,38,12),(39,39,13),(40,40,13),(41,41,13),(42,42,13),(43,44,12),(44,46,10),(45,48,8),(46,50,6),(47,52,4),(48,54,2)]
private theorem vec_55_15_0 : Fast.vectorOK 55 15 b55_15 0 bands55_15 = true := by decide +kernel
private theorem vec_55_15_1 : Fast.vectorOK 55 15 b55_15 1 bands55_15 = true := by decide +kernel
private theorem vec_55_15_2 : Fast.vectorOK 55 15 b55_15 2 bands55_15 = true := by decide +kernel
private theorem vec_55_15_3 : Fast.vectorOK 55 15 b55_15 3 bands55_15 = true := by decide +kernel
theorem cut_55_15 : (CJ0.blockMatrix source 55 ((15 : ℤ) - 28)).rank ≤ 152 :=
  Fast.cell (z := b55_15) bands55_15 (by decide +kernel) (by
    change [0,1,2,3].all (fun j => Fast.vectorOK 55 15 b55_15 j bands55_15) = true
    simp [vec_55_15_0, vec_55_15_1, vec_55_15_2, vec_55_15_3])
private def b56_15 : CJ1.Block where
  bank := .leftLow
  cap := 143
  free := [(11,0)]
  vectors := [
    [[1,49,1176,18424,211876,1906884,13983816,85900584,450978066,2054455634,1825703237,1436732635,643358217,519892505,1945639708,988648597,769186748,615777509,1568205890,1325084833,922274033,461918833,1168998451],[1,48,1128,17296,194580,1712304,12271512,73629072,377348994,1677106640,148596597,1288136038,1485928612,1164670326,780969382,207679215,561507533,54269976,1513935914,1941855352,1111125114],[1,47,1081,16215,178365,1533939,10737573,62891499,314457495,1362649145,916653885,371482153,1114446459,50223867,730745515,1607640133,1084573833,1100402576,413533338],[1,46,1035,15180,163185,1370754,9366819,53524680,260932815,1101716330,1945643988,556544598,557901861,1623028439,1238423509,369216624,715357209],[1,45,990,14190,148995,1221759,8145060,45379620,215553195,886163135,1059480853,1627770178,1060838116,562190323,676233186],[1,44,946,13244,135751,1086008,7059052,38320568,177232627,708930508,350550345,1277219833,1914324716],[1,43,903,12341,123410,962598,6096454,32224114,145008513,563921995,1917334783],[1,42,861,11480,111930,850668,5245786,26978328,118030185],[1,41,820,10660,101270,749398,4496388],[1,40,780,9880,91390],[1,39,741],[1]]]
private def bands56_15 := Fast.bands [(28,28,1),(29,29,2),(30,30,3),(31,31,4),(32,32,5),(33,33,6),(34,34,7),(35,35,8),(36,36,9),(37,37,10),(38,38,11),(39,39,12),(40,40,13),(41,41,13),(42,42,13),(43,43,13),(44,45,12),(45,47,10),(46,49,8),(47,51,6),(48,53,4),(49,55,2)]
private theorem vec_56_15_0 : Fast.vectorOK 56 15 b56_15 0 bands56_15 = true := by decide +kernel
theorem cut_56_15 : (CJ0.blockMatrix source 56 ((15 : ℤ) - 28)).rank ≤ 143 :=
  Fast.cell (z := b56_15) bands56_15 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 56 15 b56_15 j bands56_15) = true
    simp [vec_56_15_0])
private def b57_13 : CJ1.Block where
  bank := .leftLow
  cap := 147
  free := [(9,3),(9,4),(9,5),(10,0),(10,1),(10,2),(10,3),(11,0),(11,1)]
  vectors := [
    [[63325721,1894985698,736607723,783232228,1180075584,31504263,1600505508,1774481478,1649937402,323292955,760061378,1445448702,1086037883,56233243,817930337,1983291028,1044919905,217781094,1358394132,1950760805,944773591,1653319692,101849487,1527087621],[1938214932,1780814353,813642254,1204655309,525414020,26181199,1528730189,1945955680,2044676413,244606798,1254274849,986097880,242652676,718283466,1050392616,623879861,1753956606,861313074,1686400944,555626836,1673412310,2069526721],[1973091479,179466404,378437979,1977215393,946196165,1683524843,1219299309,754044583,17489458,169374411,973017689,1754904624,1347771696,1253669684,639087920,446661691,889318453,662051807,1908514541,1357890737],[811503503,1614851204,957346665,1969697322,629079746,1502804720,1713250444,1641369207,138212351,1852525946,99816229,1327820288,1335269139,1865486417,75547231,1995080679,1122192844,1542096934],[2047391458,1651719068,1861961323,1139952020,188177039,1410245380,181125141,1926197838,132411718,968500950,1245948210,10302123,541728653,878830389,1179889143,824363739],[1571555946,1973589770,33730728,2014122438,761898267,762237361,692800650,1327994357,638879291,4746393,75671758,1481357048,564599930,297443272],[355896315,2022910277,53155706,1510806283,1441588964,1269977520,1877769222,676866446,1156161711,1340764213,1240559518,730038796],[191997793,1294744648,222264260,1950223422,2098905981,1024066267,482518610,527787194,31052215,429393075],[1560425055,1630463933,1595907061,1905849996,482163255,1961390342,1648720926,1665785628],[1500015790,988610340,1609157510,1]],
    [[567290186,232779807,474919431,1839765790,933718658,765286180,964153522,287503855,1039600433,449112754,1967460422,744931213,973431986,1053927591,1128256283,475201591,1902729520,274758119,182325458,1503889440,1221170382,2090263097,452041400,452937570],[443535662,425249998,749614419,1681096093,823033009,338747135,127062950,112477395,1734799373,1611206417,803951756,147079742,1647112885,826466856,1648475309,1369267796,1898812610,1817156892,1914460443,962795660,810933563,1549667622],[1473045878,169678045,230005685,332168407,1033022917,673546564,1694634554,1904632536,21521091,537385933,633162783,574228323,968738284,117827702,230774639,1606969968,617475884,655507314,376308939,1552744919],[1593725485,1941315484,1053492189,1036264358,363259877,1387661623,73149267,1191183583,1416173193,1589330562,1769350654,2040186523,145675974,1889325797,1971131549,1824636475,661268710,403991149],[2031806163,1951218367,717730378,104789183,428241310,612941320,1600531499,77054758,297520916,1450585518,271860912,68176799,2122961334,1853494236,973954781,841044689],[909727322,1403795746,804420117,2015155805,677424955,1263174638,1454886657,400745708,1293613528,479430395,2128897786,1994037883,2116387338,484235761],[1768961834,708706693,1106803065,181938747,1820541647,1953925310,1302937917,1301208549,1286768744,91924652,1700124969,597729555],[785777435,84876619,467937826,73430840,1815172169,1917511502,1849272130,1957746910,44540166,710997827],[1686181756,164513593,68339009,1542753205,600767627,869650740,1994954765,1080195925],[830977292,466418228,640154465,0,1]],
    [[985739190,1137019667,465429242,596813747,1113793681,1037537512,543794504,652583710,48492867,1874420974,1376357378,284845314,936633374,1667721186,1079412313,1914725843,1039549634,297851275,1934436365,743148021,512634843,47219744,1771646372,1564037312],[1326540114,762486456,941493254,1972465457,2079318778,1595242977,1255389247,295635349,1072183634,1565979949,96688961,234549783,580836072,1355523154,1218114111,1438708626,1345745715,1826171043,235501787,106281103,720796964,236310221],[1367657645,1387451456,508241056,749575388,1965190755,1682336287,1482799799,1729149472,1384071714,1827868135,342899975,833864410,1249347982,1512398842,1105114450,1871902526,1543912406,1922192757,833150982,1402175653],[41706938,1835105272,396825658,242053931,836451244,861711503,530157178,1066290266,2102193184,502024429,91496241,1614307841,965454360,982823328,60165610,338235081,1299903053,1971692300],[130592253,1909589808,1250805213,919267922,1082517283,472994474,694199604,1442751664,2038692905,1447524199,1785144019,2059068488,180631980,878974111,1947904117,752296225],[1873387656,195204206,442496868,1595914774,5126934,324189951,1012171185,159590920,1670469387,445246135,846355305,2117596554,325525806,25783922],[835630586,378436517,253125664,2050136588,1669132478,1767654591,690457419,1904835116,1115275556,1544920131,71531143,389435471],[693560453,524343908,1348291289,187141548,1518415088,2086037701,1219462267,961028904,66104037,824772502],[449880040,1529290766,725110581,303370668,514330457,1701246921,1210846526,737996588],[825874802,658741771,523155080,0,0,1]],
    [[1831646539,109565117,1168548601,1200954601,915860407,1565299656,769740595,1610913618,2040883484,264476532,1753219130,239438733,8351981,1016880675,1912242244,1816175251,1453891422,2013776878,1499640560,41876514,285217221,104980679,184626619,524806190],[666572873,51868796,1177452264,2057659143,1572827223,2095401566,1576863744,881562583,200048859,545318737,671151416,822117481,170536880,408691927,1079041290,1796132103,1162995243,1973655556,244059578,1273671686,1481485901,2058783136],[2096927129,968777261,868477539,538229826,1914670004,1727761749,1015845006,391878895,1813230517,276613701,826668289,1761350054,973762979,1622167251,610692008,1535816689,630274091,1934748197,179629097,269596624],[823243861,711088,1490983211,300472944,1457175537,411633125,1807149553,1987296631,1824047601,405712811,871552459,1295392540,1308301485,2012441127,1669122297,15415020,1662765337,1208590605],[1938385619,1037577180,611276949,615693426,1548048211,1924322010,1788395786,1932579599,1754708908,1858500235,1982064856,1048513394,1918575562,1553019685,1961623479,544431845],[1751185052,1109844581,1530991554,1887976254,706442250,1735651961,889882896,1614085278,1997989082,2096075256,1081330798,1255830748,1302342256,945346709],[570683506,217391053,1741747208,2024353068,866202097,1845369925,1848548961,1555233782,654685855,530212122,1496391511,1721771518],[575424591,504817488,899521951,1320825605,1963671505,759407467,2066246099,51632403,1711491624,1275056722],[1552041315,1175349454,619546757,1568621124,1555713752,385579543,265813161,1990803974],[895256084,1927564473,353138075],[1]],
    [[544051211,1276595867,827835794,67550083,1470236816,242773948,975841706,789552209,337395039,1352971032,887344955,1631359052,1312116687,1822073810,74527143,94686753,202890490,1091888886,873893620,1976828326,1207501909,659356605,228242668,1987279878],[1604748339,568744431,1895615870,849283060,79747385,973332455,1513955647,2007950864,994493405,1630721169,1045361497,1379237651,2028576711,1614791031,222330265,324214572,10783907,133694770,103386368,547909986,1472904661,1111033407],[2111922901,63958153,1886259547,55995072,1856742617,1212553747,486555347,1557367223,987879474,1495684191,720758033,1736351385,2058376859,1986543300,1686741829,1492386344,1863550496,1794645597,2027576588,108267950],[1641073013,1893901032,1765451513,498691492,1838406358,1080416779,1836754846,1754548956,415217857,2089785121,866815118,1426788274,378797064,821655536,1444578292,1399072035,785480778,896063652],[958502404,931296252,131257157,501596097,1320333283,1936216834,354946166,971037248,791043072,340376369,275326497,149768707,708304443,71907168,382879833,1668581199],[2021320416,142962447,1355157755,1010549970,1505903487,550516724,442060496,1029785862,478994785,1787018521,2084598631,38426178,445062685,1352552704],[1585322705,374372770,1101747624,262504737,1250379483,677061348,1842288706,834365,1907148033,283253545,2121344170,93139904],[1858523406,787746127,364047636,389813107,690067583,1156485017,2077843919,2037198196,552545711,1088219483],[1978329401,1430844844,1138893566,1326771724,21489063,1521465224,1059726640,1101723509],[142246752,1544359468,788050738],[0,1]],
    [[1849194711,1528207478,750453235,1731162796,927828319,430540385,618920649,18699964,436269004,491706960,1217132676,596501879,766863093,1402773279,1797849837,497345219,1353762143,1259922813,1291951335,435644895,971048382,132185308,1350768977,352116381],[2020965177,2107462537,1692655748,807975800,954208456,593028484,1326200708,1883245406,728780249,2103135897,1139110605,1208556742,1991875956,362226616,528478973,1233486911,1728235063,449061589,181118354,1538982686,1730582916,296970709],[1358538402,536358257,1291854485,1314432307,2055861184,1106771008,341763171,1063988451,1190302481,1771675315,1392701088,1493255626,1069306932,2017804878,2115467401,1945175,1656229563,721948344,1988639335,1541522095],[455083175,847301764,915468683,1619441215,1148918572,1831600015,481039194,766063301,151757332,1004348054,51972306,1103201363,1567633156,348876066,1908643679,799686349,364498122,915342590],[761500561,1929574431,200366458,2007372725,851861079,1609469431,554276113,1330500328,1682898845,1287488376,495701061,1198807161,1008817007,39231665,1970581442,206110560],[325011035,1763496230,1949109163,1560516525,5556466,65845897,880963604,80284568,759450774,538254080,61472584,170430185,1458600887,313843575],[181273781,1654590084,62289824,1117694279,1286800283,368611274,640272082,1617837780,1530435067,2099576822,919070036,265373751],[92973826,1944920487,1643920046,1464754658,803392059,116141020,13150053,2093423921,352925598,638737711],[680528473,1985844990,182314502,827624181,1645692107,1581735319,1551610871,1892151920],[1291380868,110765687,2080381789],[0,0,1]],
    [[788861036,64384903,589288033,1124837926,1692687063,657464169,1866098226,897462807,1551336743,2005944909,1858540227,329503007,1837187607,1365120199,1086349418,672622808,1243916228,769107736,688646312,1419253879,1826719537,348079322,674861109,1868235275],[665675078,889801331,1685387416,2040787926,2113144532,62586109,1582980690,1068676245,2050853298,395864333,1554091136,1544354418,1655282223,1360063760,869613630,970605479,1822036255,1290357025,1019987342,852007974,508829502,1795462615],[1054505568,584989847,1660661697,49983372,2054053192,1386642448,486346262,1535706178,784256575,849188560,515108363,338010873,481787801,198079353,201066417,1334584935,642910546,1250620047,1021742834,2554131],[1296687187,1655868971,1686830547,683846473,58981812,1213802900,1339372103,1443361513,1591287539,1261682950,942068168,1842712370,1366317228,498686139,894830491,578834798,910767362,1925529671],[921156736,1644556148,506670966,310770843,366573038,608105033,352288523,602394411,135274681,824942975,2038676572,977079623,388220858,1691466334,684479754,1881459259],[1775159569,714182880,1209209252,1615181543,105548556,2129949426,195848054,1328264272,1922728791,1124357279,1189936206,1216364090,1402576829,2078379222],[1632130294,710884126,1642586873,1481040659,1430120460,2030051864,1685482027,30023783,657628192,572315186,452690565,1957195694],[583812072,2095081269,425196737,112091474,103788327,1469269247,1713542287,446553277,842833265,1307699422],[1040256617,872765083,1509438396,1384996271,399907221,1008788740,1768430484,1439389634],[1337704897,441723731,252440720],[0,0,0,1]],
    [[2104234335,718038014,1355309591,307555160,735663579,992082009,1591578300,2112246792,908780390,241815641,175359197,243317164,914053213,53822176,223836012,1184446023,227691927,394973001,753848069,1525172961,2012972358,244656575,1545253009,1331144703],[1179831249,618385934,569249076,1655196078,2007350251,1895204936,2001186865,1690265404,421929243,930093347,764412318,1228608517,2025096884,1476870389,1404451158,1995099194,1199104143,507517876,1417528840,1713782817,241714174,793370801],[592679301,1272641691,1014037054,440105501,263838240,1563865920,481611910,1173620960,1442194452,1825961642,1602001076,987369693,1987289710,246608712,425216664,601711537,556958123,1668269286,247479976,946055925],[1711024347,710344883,603577515,2101246258,329876800,1267140648,1953106350,1664798192,978163346,490861891,1914691735,681726477,1974676898,1498185648,1248089463,1485723261,628471596,2009727828],[60608949,138837281,360797923,500394113,44446339,2090985836,467608685,1628440381,1721441358,1127667900,1655705217,880699946,593668561,30752286,595930410,857041982],[239617406,1195182804,1032030579,38603098,286434287,1380008587,883843010,1636100119,1115848980,178858862,176842988,1572119627,1342637152,1626198713],[1003730723,1067381061,1553514760,100084417,1841821015,492652388,1207165976,1530906772,309917094,594930946,228604949,1731200564],[1658245910,399819491,1500726067,1423076767,742395829,912872516,1847476980,520557035,625461549,93390065],[2058075982,545193338,1128413683,246202870,218546918,2019793230,1631696685,1778333332],[477043526,816425626,1132051974],[],[1]],
    [[1416801443,63959408,2059866652,2108843233,730116387,621415931,474787427,1922032155,1805826045,1411037243,200354520,1429355848,1700857241,1537003360,799338931,284798030,755571505,310748349,895209556,1368606175,1601747649,1282722085,139666759,1428950912],[1630726402,968451077,1699371425,353850824,11117026,1310195451,1449649248,1409547585,699376462,1664685877,1607450450,2019991052,2040275189,307020605,1498425198,1163165293,951405688,1995906008,422584372,1144877973,830770419,29046408],[543031554,1752741479,979962679,1648452245,2065578413,1851696614,6840271,1094638320,866375522,331790328,1911055752,1321591294,1737840138,1798354890,222262444,200584328,1933165439,304030624,1771081325,2100691639],[2017714356,1420467943,1539488742,2086310016,1957178577,1587658977,1557720125,1429117992,638732749,816291775,299057562,355137701,1638903769,609819519,1324617770,703988530,56730804,245924198],[18121322,97407030,2076967290,1289573709,1023587868,187449543,1581556884,1995877769,787580252,1280438644,682170936,990514411,1937198976,755459327,1254586364,799227162],[2044718786,1659187722,480449387,2020243363,1014486241,761420940,1632921699,1224881368,724838561,197344949,680538746,1607814341,454526287,1124414502],[1435909273,1444059580,855982556,924806957,1637545633,1564695943,343499476,1187480618,430525628,1857998954,764061799,1757663690],[805802262,1664844531,2019902118,1590382862,2051806114,2081800111,419998867,1900487205,2034752002,2071085265],[1390682021,1252411459,1545753727,123753739,2020486342,591737848,1127236447,1243948342],[918301174,614095827,450902070],[],[0,1]]]
private def bands57_13 := Fast.bands [(29,29,1),(30,30,2),(31,31,3),(32,32,4),(33,33,5),(34,34,6),(35,35,7),(36,36,8),(37,37,9),(38,38,10),(39,39,11),(40,40,12),(41,41,13),(42,42,13),(43,44,12),(44,46,11),(45,48,10),(46,50,8),(47,52,6),(48,54,4),(49,56,2)]
private theorem vec_57_13_0 : Fast.vectorOK 57 13 b57_13 0 bands57_13 = true := by decide +kernel
private theorem vec_57_13_1 : Fast.vectorOK 57 13 b57_13 1 bands57_13 = true := by decide +kernel
private theorem vec_57_13_2 : Fast.vectorOK 57 13 b57_13 2 bands57_13 = true := by decide +kernel
private theorem vec_57_13_3 : Fast.vectorOK 57 13 b57_13 3 bands57_13 = true := by decide +kernel
private theorem vec_57_13_4 : Fast.vectorOK 57 13 b57_13 4 bands57_13 = true := by decide +kernel
private theorem vec_57_13_5 : Fast.vectorOK 57 13 b57_13 5 bands57_13 = true := by decide +kernel
private theorem vec_57_13_6 : Fast.vectorOK 57 13 b57_13 6 bands57_13 = true := by decide +kernel
private theorem vec_57_13_7 : Fast.vectorOK 57 13 b57_13 7 bands57_13 = true := by decide +kernel
private theorem vec_57_13_8 : Fast.vectorOK 57 13 b57_13 8 bands57_13 = true := by decide +kernel
theorem cut_57_13 : (CJ0.blockMatrix source 57 ((13 : ℤ) - 28)).rank ≤ 147 :=
  Fast.cell (z := b57_13) bands57_13 (by decide +kernel) (by
    change [0,1,2,3,4,5,6,7,8].all (fun j => Fast.vectorOK 57 13 b57_13 j bands57_13) = true
    simp [vec_57_13_0, vec_57_13_1, vec_57_13_2, vec_57_13_3, vec_57_13_4, vec_57_13_5, vec_57_13_6, vec_57_13_7, vec_57_13_8])
private def b62_10 : CJ1.Block where
  bank := .rightHigh
  cap := 126
  free := [(16,5),(18,5),(20,4),(22,3),(24,2)]
  vectors := [
    [[0,0,0,1],[0,0,6,2130706429],[0,0,15,2130706403,6],[0,20,2130706343,60,2130706429],[0,15,2130706293,225,2130706373,1],[6,2130706313,420,2130706133,30],[1,2130706379,420,2130705733,225,2130706427],[2130706423,216,2130705593,700,2130706343],[0,45,2130705929,1050,2130706013,15],[0,2130706313,756,2130705593,140],[0,0,210,2130705677,420,2130706413],[0,0,2130706181,504,2130706313],[0,0,0,210,2130706217,15],[0,0,0,2130706313,54],[0,0,0,0,45,2130706427],[0,0,0,0,2130706423],[0,0,0,0,0,1]],
    [[0,0,0,7],[0,0,42,2130706406],[0,0,105,2130706230,39],[0,140,2130705824,392,2130706408],[0,105,2130705488,1470,2130706055,6],[42,2130705628,2730,2130704543,182],[7,2130706076,2695,2130702058,1365,2130706398],[2130706370,1344,2130701288,4200,2130705908],[1,252,2130703493,6125,2130704018,84],[2130706423,2130705845,4116,2130701778,770],[0,45,882,2130702611,2205,2130706328],[0,2130706313,2130705551,2352,2130705838],[0,0,210,588,2130705509,70],[0,0,2130706181,2130706181,210],[0,0,0,210,63,2130706412],[0,0,0,2130706313,2130706426],[0,0,0,0,45],[0,0,0,0,2130706423],[0,0,0,0,0,1]],
    [[0,0,0,28],[0,0,168,2130706329],[0,0,420,2130705649,145],[0,560,2130704081,1464,2130706343],[0,420,2130702793,5488,2130705065,21],[168,2130703353,10136,2130699601,640],[28,2130705089,9870,2130690753,4788,2130706313],[2130706209,4760,2130688373,14560,2130704641],[8,784,2130696633,20650,2130698313,280],[2130706361,2130704865,12936,2130691313,2520],[1,288,1960,2130695065,6930,2130706097],[2130706423,2130705761,2130704865,6664,2130704613],[0,45,1008,784,2130703913,210],[0,2130706313,2130705425,2130706209,560],[0,0,210,672,28,2130706377],[0,0,2130706181,2130706145],[0,0,0,210,72],[0,0,0,2130706313,2130706425],[0,0,0,0,45],[0,0,0,0,2130706423],[0,0,0,0,1]],
    [[0,0,0,84],[0,0,504,2130706133],[0,0,1260,2130704165,405],[0,1680,2130699629,4104,2130706188],[0,1260,2130695933,15372,2130702698,56],[504,2130697613,28224,2130687821,1710],[84,2130702653,27090,2130664097,12744,2130706118],[2130705845,12600,2130658679,38304,2130701753],[36,1764,2130681863,52920,2130685517,720],[2130706145,2130703493,30996,2130668633,6384],[9,1008,2940,2130680099,17010,2130705593],[2130706352,2130704417,2130704669,15120,2130702023],[1,324,2520,588,2130700763,504],[2130706423,2130705677,2130704417,2130706349,1260],[0,45,1134,1008,0,2130706307],[0,2130706313,2130705299,2130706145],[0,0,210,756,36],[0,0,2130706181,2130706109],[0,0,0,210,81],[0,0,0,2130706313,2130706424],[0,0,0,45],[0,0,0,2130706423],[0,0,0,1]],
    [[0,0,0,210],[0,0,1260,2130705713],[0,0,3150,2130700973,945],[0,4200,2130690053,9600,2130705873],[0,3150,2130681233,35910,2130697883,126],[1260,2130685433,65520,2130663953,3850],[210,2130697613,61950,2130610673,28575,2130705733],[2130705173,27720,2130600593,84960,2130696083],[120,3150,2130654773,114660,2130660713,1575],[2130705593,2130702233,63252,2130625793,13800],[45,2520,3150,2130653513,35910,2130704633],[2130706073,2130702233,2130705173,30240,2130697193],[10,1260,4200,210,2130695093,1050],[2130706343,2130703913,2130703913,0,2520],[1,360,3150,840,0,2130706181],[2130706423,2130705593,2130703913,2130706313],[0,45,1260,1260],[0,2130706313,2130705173,2130706073],[0,0,210,840,45],[0,0,2130706181,2130706073],[0,0,210,90],[0,0,2130706313,2130706423],[0,0,45],[0,0,2130706423],[0,0,1]]]
private def bands62_10 := Fast.bands [(0,41,22),(1,42,20),(2,43,18),(3,44,16),(4,45,14),(5,46,12),(6,47,10),(7,48,8),(8,49,6),(9,50,4),(10,51,2)]
private theorem vec_62_10_0 : Fast.vectorOK 62 10 b62_10 0 bands62_10 = true := by decide +kernel
private theorem vec_62_10_1 : Fast.vectorOK 62 10 b62_10 1 bands62_10 = true := by decide +kernel
private theorem vec_62_10_2 : Fast.vectorOK 62 10 b62_10 2 bands62_10 = true := by decide +kernel
private theorem vec_62_10_3 : Fast.vectorOK 62 10 b62_10 3 bands62_10 = true := by decide +kernel
private theorem vec_62_10_4 : Fast.vectorOK 62 10 b62_10 4 bands62_10 = true := by decide +kernel
theorem cut_62_10 : (CJ0.blockMatrix source 62 ((10 : ℤ) - 28)).rank ≤ 126 :=
  Fast.cell (z := b62_10) bands62_10 (by decide +kernel) (by
    change [0,1,2,3,4].all (fun j => Fast.vectorOK 62 10 b62_10 j bands62_10) = true
    simp [vec_62_10_0, vec_62_10_1, vec_62_10_2, vec_62_10_3, vec_62_10_4])
private def b65_9 : CJ1.Block where
  bank := .leftLow
  cap := 109
  free := [(9,1)]
  vectors := [
    [[694795576,1991747319,509516788,1899108478,1250639451,1250707662,1899738118,513928228,952862935,1898374924,635840205,470458042,1014777343,1717566263,891285923,873663472,53452247,1751989486,1094447719,337013825],[694795576,1296951743,1343271478,555837000,694802451,555905211,1343832907,1300801754,1782767614,115607310,520232895,2080931580,1064552196,653014067,238271856,635391616,1548767064,203222422],[694795576,602156167,741115311,1945428122,880080762,1806530882,1668008458,1763499729,19267885,96339425,423893470,1657038110,1538220519,1245499981,1123478308,1642619741],[694795576,2038067024,833754720,1111673402,1899113793,2038123522,1760591369,2908360,16359525,79979900,343913570,1313124540,225095979,1020404002],[694795576,1343271448,1621189705,1621190130,277923663,1760199859,391510,2516850,13842675,66137225,277776345,1035348195],[694795576,648475872,972713833,648476297,1760153799,46060,345450,2171400,11671275,54465950],[694795576,2084386729,1019033537,1760149193,4606,41454,303996,1867404],[694795576,1389591153,1760148817,376,4230,37224],[694795576,694795577,1065353240,1065353569],[694795576,1]]]
private def bands65_9 := Fast.bands [(37,37,1),(38,38,2),(39,39,3),(40,40,4),(41,41,5),(42,42,6),(43,43,7),(44,44,8),(45,45,9),(46,46,10),(47,48,10),(48,50,10),(49,52,10),(50,54,9),(51,56,8),(52,58,7),(53,60,6),(54,62,4),(55,64,2)]
private theorem vec_65_9_0 : Fast.vectorOK 65 9 b65_9 0 bands65_9 = true := by decide +kernel
theorem cut_65_9 : (CJ0.blockMatrix source 65 ((9 : ℤ) - 28)).rank ≤ 109 :=
  Fast.cell (z := b65_9) bands65_9 (by decide +kernel) (by
    change [0].all (fun j => Fast.vectorOK 65 9 b65_9 j bands65_9) = true
    simp [vec_65_9_0])
end Koala6978.ScalarCore

end

-- merged module: ScalarGrade6978
section
set_option Elab.async true
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

namespace Koala6978.ScalarCore
open CJ1 (total total_eq_sum)
open CJ0 (blockMatrix)
open Finset
open scoped BigOperators

private def allowance : ℕ → ℕ → ℕ
  | 15, 52 => 129
  | 16, 50 => 142
  | 16, 51 => 140
  | 17, 49 => 153
  | 17, 50 => 150
  | 18, 48 => 163
  | 18, 49 => 159
  | 19, 47 => 172
  | 19, 48 => 167
  | 20, 46 => 180
  | 20, 47 => 174
  | 21, 45 => 187
  | 21, 46 => 180
  | 22, 44 => 193
  | 22, 45 => 185
  | 23, 43 => 198
  | 23, 44 => 189
  | 24, 42 => 202
  | 24, 43 => 192
  | 25, 41 => 205
  | 25, 42 => 194
  | 26, 40 => 207
  | 26, 41 => 195
  | 27, 39 => 208
  | 27, 40 => 195
  | 28, 38 => 208
  | 28, 39 => 195
  | 29, 37 => 208
  | 29, 38 => 195
  | 30, 36 => 208
  | 30, 37 => 195
  | 31, 35 => 208
  | 31, 36 => 195
  | 32, 34 => 208
  | 32, 35 => 195
  | 33, 33 => 208
  | 33, 34 => 195
  | 34, 32 => 208
  | 34, 33 => 195
  | 35, 31 => 208
  | 35, 32 => 195
  | 36, 30 => 208
  | 36, 31 => 195
  | 37, 29 => 208
  | 37, 30 => 195
  | 38, 28 => 208
  | 38, 29 => 195
  | 39, 27 => 208
  | 39, 28 => 195
  | 40, 26 => 208
  | 40, 27 => 195
  | 41, 25 => 207
  | 41, 26 => 195
  | 42, 24 => 206
  | 42, 25 => 195
  | 43, 24 => 195
  | 44, 23 => 194
  | 45, 21 => 199
  | 46, 20 => 196
  | 47, 19 => 192
  | 47, 21 => 181
  | 48, 18 => 188
  | 48, 19 => 186
  | 48, 20 => 180
  | 49, 17 => 183
  | 49, 18 => 183
  | 49, 19 => 178
  | 50, 16 => 178
  | 50, 17 => 179
  | 50, 18 => 176
  | 50, 19 => 168
  | 51, 16 => 175
  | 51, 17 => 173
  | 51, 18 => 167
  | 52, 15 => 170
  | 52, 16 => 170
  | 52, 17 => 165
  | 53, 15 => 166
  | 53, 16 => 163
  | 53, 17 => 155
  | 54, 14 => 162
  | 54, 15 => 160
  | 54, 16 => 154
  | 55, 14 => 157
  | 55, 15 => 152
  | 56, 13 => 153
  | 56, 14 => 150
  | 56, 15 => 143
  | 57, 13 => 147
  | 57, 14 => 142
  | 58, 12 => 144
  | 58, 13 => 140
  | 59, 12 => 138
  | 59, 13 => 131
  | 60, 11 => 135
  | 60, 12 => 130
  | 61, 11 => 128
  | 62, 10 => 126
  | 62, 11 => 120
  | 63, 10 => 119
  | 64, 9 => 116
  | 65, 9 => 109
  | 66, 8 => 108
  | 67, 8 => 99
  | 68, 7 => 96
  | 69, 7 => 88
  | 70, 6 => 84
  | 70, 7 => 80
  | 71, 6 => 77
  | 72, 5 => 72
  | 72, 6 => 70
  | 73, 5 => 66
  | 73, 6 => 63
  | 74, 4 => 60
  | 74, 5 => 60
  | 75, 4 => 55
  | 75, 5 => 54
  | 76, 3 => 48
  | 76, 4 => 50
  | 76, 5 => 48
  | 77, 3 => 44
  | 77, 4 => 45
  | 78, 2 => 36
  | 78, 3 => 40
  | 78, 4 => 40
  | 79, 2 => 33
  | 79, 3 => 36
  | 79, 4 => 35
  | 80, 1 => 24
  | 80, 2 => 30
  | 80, 3 => 32
  | 81, 1 => 22
  | 81, 2 => 27
  | 81, 3 => 28
  | 82, 0 => 12
  | 82, 1 => 20
  | 82, 2 => 24
  | 82, 3 => 24
  | 83, 0 => 10
  | 83, 1 => 17
  | 83, 2 => 20
  | 83, 3 => 19
  | 84, 0 => 9
  | 84, 1 => 15
  | 84, 2 => 17
  | 84, 3 => 15
  | 85, 0 => 7
  | 85, 1 => 11
  | 85, 2 => 12
  | 85, 3 => 11
  | 86, 0 => 6
  | 86, 1 => 9
  | 86, 2 => 9
  | 86, 3 => 8
  | 87, 0 => 4
  | 87, 1 => 5
  | 87, 2 => 5
  | 87, 3 => 5
  | 88, 0 => 3
  | 88, 1 => 3
  | 88, 2 => 3
  | 88, 3 => 3
  | 89, 0 => 1
  | 89, 1 => 1
  | 89, 2 => 1
  | 89, 3 => 1
  | 90, 0 => 0
  | 90, 1 => 0
  | 90, 2 => 0
  | 90, 3 => 0
  | q, u => nominalCut q u

private theorem bound (q u : ℕ) : (blockMatrix source q ((u : ℤ) - 28)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact cut_15_52
  · exact cut_16_50
  · exact cut_16_51
  · exact cut_17_49
  · exact cut_17_50
  · exact cut_18_48
  · exact cut_18_49
  · exact cut_19_47
  · exact cut_19_48
  · exact cut_20_46
  · exact cut_20_47
  · exact cut_21_45
  · exact cut_21_46
  · exact cut_22_44
  · exact cut_22_45
  · exact cut_23_43
  · exact cut_23_44
  · exact cut_24_42
  · exact cut_24_43
  · exact cut_25_41
  · exact cut_25_42
  · exact cut_26_40
  · exact cut_26_41
  · exact cut_27_39
  · exact cut_27_40
  · exact cut_28_38
  · exact cut_28_39
  · exact cut_29_37
  · exact cut_29_38
  · exact cut_30_36
  · exact cut_30_37
  · exact cut_31_35
  · exact cut_31_36
  · exact cut_32_34
  · exact cut_32_35
  · exact cut_33_33
  · exact cut_33_34
  · exact cut_34_32
  · exact cut_34_33
  · exact cut_35_31
  · exact cut_35_32
  · exact cut_36_30
  · exact cut_36_31
  · exact cut_37_29
  · exact cut_37_30
  · exact cut_38_28
  · exact cut_38_29
  · exact cut_39_27
  · exact cut_39_28
  · exact cut_40_26
  · exact cut_40_27
  · exact cut_41_25
  · exact cut_41_26
  · exact cut_42_24
  · exact cut_42_25
  · exact cut_43_24
  · exact cut_44_23
  · exact cut_45_21
  · exact cut_46_20
  · exact cut_47_19
  · exact cut_47_21
  · exact cut_48_18
  · exact cut_48_19
  · exact cut_48_20
  · exact cut_49_17
  · exact cut_49_18
  · exact cut_49_19
  · exact cut_50_16
  · exact cut_50_17
  · exact cut_50_18
  · exact cut_50_19
  · exact cut_51_16
  · exact cut_51_17
  · exact cut_51_18
  · exact cut_52_15
  · exact cut_52_16
  · exact cut_52_17
  · exact cut_53_15
  · exact cut_53_16
  · exact cut_53_17
  · exact cut_54_14
  · exact cut_54_15
  · exact cut_54_16
  · exact cut_55_14
  · exact cut_55_15
  · exact cut_56_13
  · exact cut_56_14
  · exact cut_56_15
  · exact cut_57_13
  · exact cut_57_14
  · exact cut_58_12
  · exact cut_58_13
  · exact cut_59_12
  · exact cut_59_13
  · exact cut_60_11
  · exact cut_60_12
  · exact cut_61_11
  · exact cut_62_10
  · exact cut_62_11
  · exact cut_63_10
  · exact cut_64_9
  · exact cut_65_9
  · exact (block_rank_le_cut 66 8).trans ((rank_le_cut 66 8 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 67 8).trans ((rank_le_cut 67 8 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 68 7).trans ((rank_le_cut 68 7 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 69 7).trans ((rank_le_cut 69 7 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 6).trans ((rank_le_cut 70 6 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 70 7).trans ((rank_le_cut 70 7 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 71 6).trans ((rank_le_cut 71 6 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 5).trans ((rank_le_cut 72 5 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 72 6).trans ((rank_le_cut 72 6 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 5).trans ((rank_le_cut 73 5 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 73 6).trans ((rank_le_cut 73 6 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 4).trans ((rank_le_cut 74 4 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 74 5).trans ((rank_le_cut 74 5 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 4).trans ((rank_le_cut 75 4 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 75 5).trans ((rank_le_cut 75 5 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 3).trans ((rank_le_cut 76 3 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 4).trans ((rank_le_cut 76 4 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 76 5).trans ((rank_le_cut 76 5 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 3).trans ((rank_le_cut 77 3 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 77 4).trans ((rank_le_cut 77 4 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 2).trans ((rank_le_cut 78 2 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 3).trans ((rank_le_cut 78 3 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 78 4).trans ((rank_le_cut 78 4 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 2).trans ((rank_le_cut 79 2 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 3).trans ((rank_le_cut 79 3 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 79 4).trans ((rank_le_cut 79 4 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 1).trans ((rank_le_cut 80 1 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 2).trans ((rank_le_cut 80 2 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 80 3).trans ((rank_le_cut 80 3 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 1).trans ((rank_le_cut 81 1 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 2).trans ((rank_le_cut 81 2 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 81 3).trans ((rank_le_cut 81 3 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 0).trans ((rank_le_cut 82 0 10).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 1).trans ((rank_le_cut 82 1 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 2).trans ((rank_le_cut 82 2 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 82 3).trans ((rank_le_cut 82 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 0).trans ((rank_le_cut 83 0 9).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 1).trans ((rank_le_cut 83 1 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 2).trans ((rank_le_cut 83 2 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 83 3).trans ((rank_le_cut 83 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 0).trans ((rank_le_cut 84 0 8).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 1).trans ((rank_le_cut 84 1 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 2).trans ((rank_le_cut 84 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 84 3).trans ((rank_le_cut 84 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 0).trans ((rank_le_cut 85 0 7).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 1).trans ((rank_le_cut 85 1 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 2).trans ((rank_le_cut 85 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 85 3).trans ((rank_le_cut 85 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 0).trans ((rank_le_cut 86 0 6).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 1).trans ((rank_le_cut 86 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 2).trans ((rank_le_cut 86 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 86 3).trans ((rank_le_cut 86 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 0).trans ((rank_le_cut 87 0 5).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 1).trans ((rank_le_cut 87 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 2).trans ((rank_le_cut 87 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 87 3).trans ((rank_le_cut 87 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 0).trans ((rank_le_cut 88 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 1).trans ((rank_le_cut 88 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 2).trans ((rank_le_cut 88 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 88 3).trans ((rank_le_cut 88 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 0).trans ((rank_le_cut 89 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 1).trans ((rank_le_cut 89 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 2).trans ((rank_le_cut 89 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 89 3).trans ((rank_le_cut 89 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 0).trans ((rank_le_cut 90 0 4).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 1).trans ((rank_le_cut 90 1 3).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 2).trans ((rank_le_cut 90 2 2).trans (by decide +kernel))
  · exact (block_rank_le_cut 90 3).trans ((rank_le_cut 90 3 1).trans (by decide +kernel))
  · exact (block_rank_le_cut _ _).trans (rank_le_nominal_cut _ _)

private def grade (q : ℕ) := total (allowance q) (94 - q)
private def gradeTable : Fin 91 → ℕ := ![66, 195, 384, 630, 930, 1281, 1680, 2124, 2610, 3135, 3696, 4290, 4914, 5512, 6084, 6630, 7150, 7595, 7968, 8272, 8510, 8685, 8800, 8858, 8862, 8815, 8720, 8580, 8398, 8177, 7956, 7735, 7514, 7293, 7072, 6851, 6630, 6409, 6188, 5968, 5749, 5531, 5315, 5107, 4896, 4683, 4479, 4278, 4072, 3877, 3686, 3500, 3318, 3141, 2968, 2801, 2637, 2480, 2326, 2179, 2035, 1898, 1764, 1637, 1513, 1396, 1284, 1175, 1072, 974, 880, 793, 709, 632, 558, 491, 427, 370, 316, 268, 224, 185, 150, 116, 90, 63, 45, 26, 15, 5, 0]
private theorem grade_0 : grade 0 = 66 := by decide +kernel
private theorem grade_1 : grade 1 = 195 := by decide +kernel
private theorem grade_2 : grade 2 = 384 := by decide +kernel
private theorem grade_3 : grade 3 = 630 := by decide +kernel
private theorem grade_4 : grade 4 = 930 := by decide +kernel
private theorem grade_5 : grade 5 = 1281 := by decide +kernel
private theorem grade_6 : grade 6 = 1680 := by decide +kernel
private theorem grade_7 : grade 7 = 2124 := by decide +kernel
private theorem grade_8 : grade 8 = 2610 := by decide +kernel
private theorem grade_9 : grade 9 = 3135 := by decide +kernel
private theorem grade_10 : grade 10 = 3696 := by decide +kernel
private theorem grade_11 : grade 11 = 4290 := by decide +kernel
private theorem grade_12 : grade 12 = 4914 := by decide +kernel
private theorem grade_13 : grade 13 = 5512 := by decide +kernel
private theorem grade_14 : grade 14 = 6084 := by decide +kernel
private theorem grade_15 : grade 15 = 6630 := by decide +kernel
private theorem grade_16 : grade 16 = 7150 := by decide +kernel
private theorem grade_17 : grade 17 = 7595 := by decide +kernel
private theorem grade_18 : grade 18 = 7968 := by decide +kernel
private theorem grade_19 : grade 19 = 8272 := by decide +kernel
private theorem grade_20 : grade 20 = 8510 := by decide +kernel
private theorem grade_21 : grade 21 = 8685 := by decide +kernel
private theorem grade_22 : grade 22 = 8800 := by decide +kernel
private theorem grade_23 : grade 23 = 8858 := by decide +kernel
private theorem grade_24 : grade 24 = 8862 := by decide +kernel
private theorem grade_25 : grade 25 = 8815 := by decide +kernel
private theorem grade_26 : grade 26 = 8720 := by decide +kernel
private theorem grade_27 : grade 27 = 8580 := by decide +kernel
private theorem grade_28 : grade 28 = 8398 := by decide +kernel
private theorem grade_29 : grade 29 = 8177 := by decide +kernel
private theorem grade_30 : grade 30 = 7956 := by decide +kernel
private theorem grade_31 : grade 31 = 7735 := by decide +kernel
private theorem grade_32 : grade 32 = 7514 := by decide +kernel
private theorem grade_33 : grade 33 = 7293 := by decide +kernel
private theorem grade_34 : grade 34 = 7072 := by decide +kernel
private theorem grade_35 : grade 35 = 6851 := by decide +kernel
private theorem grade_36 : grade 36 = 6630 := by decide +kernel
private theorem grade_37 : grade 37 = 6409 := by decide +kernel
private theorem grade_38 : grade 38 = 6188 := by decide +kernel
private theorem grade_39 : grade 39 = 5968 := by decide +kernel
private theorem grade_40 : grade 40 = 5749 := by decide +kernel
private theorem grade_41 : grade 41 = 5531 := by decide +kernel
private theorem grade_42 : grade 42 = 5315 := by decide +kernel
private theorem grade_43 : grade 43 = 5107 := by decide +kernel
private theorem grade_44 : grade 44 = 4896 := by decide +kernel
private theorem grade_45 : grade 45 = 4683 := by decide +kernel
private theorem grade_46 : grade 46 = 4479 := by decide +kernel
private theorem grade_47 : grade 47 = 4278 := by decide +kernel
private theorem grade_48 : grade 48 = 4072 := by decide +kernel
private theorem grade_49 : grade 49 = 3877 := by decide +kernel
private theorem grade_50 : grade 50 = 3686 := by decide +kernel
private theorem grade_51 : grade 51 = 3500 := by decide +kernel
private theorem grade_52 : grade 52 = 3318 := by decide +kernel
private theorem grade_53 : grade 53 = 3141 := by decide +kernel
private theorem grade_54 : grade 54 = 2968 := by decide +kernel
private theorem grade_55 : grade 55 = 2801 := by decide +kernel
private theorem grade_56 : grade 56 = 2637 := by decide +kernel
private theorem grade_57 : grade 57 = 2480 := by decide +kernel
private theorem grade_58 : grade 58 = 2326 := by decide +kernel
private theorem grade_59 : grade 59 = 2179 := by decide +kernel
private theorem grade_60 : grade 60 = 2035 := by decide +kernel
private theorem grade_61 : grade 61 = 1898 := by decide +kernel
private theorem grade_62 : grade 62 = 1764 := by decide +kernel
private theorem grade_63 : grade 63 = 1637 := by decide +kernel
private theorem grade_64 : grade 64 = 1513 := by decide +kernel
private theorem grade_65 : grade 65 = 1396 := by decide +kernel
private theorem grade_66 : grade 66 = 1284 := by decide +kernel
private theorem grade_67 : grade 67 = 1175 := by decide +kernel
private theorem grade_68 : grade 68 = 1072 := by decide +kernel
private theorem grade_69 : grade 69 = 974 := by decide +kernel
private theorem grade_70 : grade 70 = 880 := by decide +kernel
private theorem grade_71 : grade 71 = 793 := by decide +kernel
private theorem grade_72 : grade 72 = 709 := by decide +kernel
private theorem grade_73 : grade 73 = 632 := by decide +kernel
private theorem grade_74 : grade 74 = 558 := by decide +kernel
private theorem grade_75 : grade 75 = 491 := by decide +kernel
private theorem grade_76 : grade 76 = 427 := by decide +kernel
private theorem grade_77 : grade 77 = 370 := by decide +kernel
private theorem grade_78 : grade 78 = 316 := by decide +kernel
private theorem grade_79 : grade 79 = 268 := by decide +kernel
private theorem grade_80 : grade 80 = 224 := by decide +kernel
private theorem grade_81 : grade 81 = 185 := by decide +kernel
private theorem grade_82 : grade 82 = 150 := by decide +kernel
private theorem grade_83 : grade 83 = 116 := by decide +kernel
private theorem grade_84 : grade 84 = 90 := by decide +kernel
private theorem grade_85 : grade 85 = 63 := by decide +kernel
private theorem grade_86 : grade 86 = 45 := by decide +kernel
private theorem grade_87 : grade 87 = 26 := by decide +kernel
private theorem grade_88 : grade 88 = 15 := by decide +kernel
private theorem grade_89 : grade 89 = 5 := by decide +kernel
private theorem grade_90 : grade 90 = 0 := by decide +kernel
private theorem grade_table (q : Fin 91) : grade q.val = gradeTable q := by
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
  · exact grade_85
  · exact grade_86
  · exact grade_87
  · exact grade_88
  · exact grade_89
  · exact grade_90

theorem prefix_bound : CJ0.prefixRank source 91 ≤ 329301 := by
  change (∑ q ∈ range 91, ∑ u ∈ range (94 - q),
    (CJ0.blockMatrix source q ((u : ℤ) - 28)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 91, ∑ u ∈ range (94 - q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 91, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, total_eq_sum]
    _ = ∑ q : Fin 91, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 329301 := by decide +kernel
end Koala6978.ScalarCore

end

-- merged module: ScalarSource6978
section
set_option Elab.async true
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option autoImplicit true
set_option linter.constructorNameAsVariable false

/-! Locked 69.78 order-two scalar source (`m = 66, B = 90, J = 28, C = 12`,
taper `cut(q) = 28 - (q - 81)/2`, prefix rank ≤ 329301, surplus = +1960029). -/

namespace Koala6978.ScalarSource
open Koala6978.ScalarCore (source native_shape moments prefix_bound)
open Finset
open scoped BigOperators

def small6978 : i4.Source := ⟨66, 90, 28, 12, source.E⟩

theorem small6978_shape : i4.Rz small6978 :=
  ⟨native_shape.multiplicity, native_shape.top_pos, native_shape.index_top,
   native_shape.total_index, native_shape.characteristic, native_shape.support, native_shape.lower⟩

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179652 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179652 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 91 := by
    intro x hx hq
    have hb : x.q ≤ 90 := (native_shape.support x hx).1
    omega
  have pre : i4.aWw small6978 91 ≤ 329301 := prefix_bound
  have hrank := (a9M.proof 179652 small6978 91 hs hw le_rfl silent).trans pre
  have hr := (cw9.proof 179652 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179652 small6978 hs hw
  have hc : small6978.E.card = 16977 := moments.1
  have hq : (∑ j ∈ small6978.E, j.q) = 877165 := moments.2.1
  have hv : (∑ j ∈ small6978.E, j.v) = 302824 := moments.2.2
  have hm : small6978.m = 66 := rfl
  have surplus : i4.n * 329301 + i4.N * (∑ j ∈ small6978.E, j.q) <
      small6978.m * 179652 * small6978.E.card + ∑ j ∈ small6978.E, j.v := by
    rw [hc, hq, hv, hm]
    decide +kernel
  rw [← hdim] at surplus
  have hlt : i4.Vv 179652 small6978 w < Fintype.card (i4.apU 179652 small6978) :=
    hr.trans_lt (Nat.lt_of_add_lt_add_right surplus)
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179652) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource

end
