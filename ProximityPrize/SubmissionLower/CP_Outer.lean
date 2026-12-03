import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.CP_ListGeometry
import ProximityPrize.SubmissionLower.FrontBranch3
set_option Elab.async false

-- merge9 module CP_ListRank
section Merged_CP_ListRank

set_option Elab.async false

-- merged module R6960Small6977.Bank
section Merged_R6960Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Small6977.Bank
open CJ1 (Block total total_eq_sum entryZ)
open CJ0 (Jet blockRows blockCols blockMatrix)
open scoped BigOperators
def source : CJ0.Source := ⟨65,89,28,12,
  (CJ0.fullBox 89 28 12).filter fun j => j.b+j.c≤28-(j.q-82)/2⟩
def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 93
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 28)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (29 - (u+b)) / 2
def colHi (q b : ℕ) := min 13 (min (q-b+1) (min ((28-b)/2+1) (28-(q-82)/2+1-b)))
def colLen (q u b : ℕ) := colHi q b - colLo u b
abbrev Row (q u : ℕ) := (h : Fin (q+1)) × Fin (rowLen q u h)
abbrev Col (q u : ℕ) := (b : Fin (min q 28 + 1)) × Fin (colLen q u b)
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
def cols (q u : ℕ) := total (colLen q u) (min q 28 + 1)
def nominal (q u : ℕ) := min (rows q u) (cols q u)
def outer (onRows : Bool) (q : ℕ) := if onRows then q+1 else min q 28+1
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
    (hr : (⟨c,d,h⟩ : Jet) ∈ blockRows 65 q ((u : ℤ)-28)) :
    h < q+1 ∧ rowLo q u h ≤ d ∧ d < rowHi q u h ∧ q-(h+d) = c := by
  simp only [blockRows, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_singleton, Jet.v, Jet.b, Jet.c, Jet.a, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hr
  unfold rowLo rowHi
  omega
private theorem col_bounds (q u c b a : ℕ)
    (hs : (⟨c,b,a⟩ : Jet) ∈ blockCols source q ((u : ℤ)-28)) :
    b < min q 28 + 1 ∧ colLo u b ≤ c ∧ c < colHi q b ∧ q-(b+c) = a := by
  change (⟨c,b,a⟩ : Jet) ∈ ((CJ0.fullBox 89 28 12).filter _).filter _ at hs
  rw [Finset.mem_filter, Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
  simp only [Jet.q, Jet.v, Jet.a, Jet.b, Jet.c, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hs
  unfold colLo colHi
  omega
private def rowIndex (q u : ℕ) :
    ↥(blockRows 65 q ((u : ℤ)-28)) → Row q u
  | ⟨⟨c,d,h⟩, hr⟩ =>
    let H := row_bounds q u c d h hr
    ⟨⟨h,H.1⟩, ⟨d-rowLo q u h, by
      change d - rowLo q u h < rowHi q u h - rowLo q u h
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private def colIndex (q u : ℕ) :
    ↥(blockCols source q ((u : ℤ)-28)) → Col q u
  | ⟨⟨c,b,a⟩, hs⟩ =>
    let H := col_bounds q u c b a hs
    ⟨⟨b,H.1⟩, ⟨c-colLo u b, by
      change c - colLo u b < colHi q b - colLo u b
      obtain ⟨_,hlo,hhi,_⟩ := H
      omega⟩⟩
private theorem rowJet_index (q u : ℕ) (r : ↥(blockRows 65 q ((u : ℤ)-28))) :
    rowJet q u (rowIndex q u r) = r.val := by
  rcases r with ⟨⟨c,d,h⟩,hr⟩
  obtain ⟨_, hlo, _, hc⟩ := row_bounds q u c d h hr
  change (⟨q-(h+(rowLo q u h+(d-rowLo q u h))),rowLo q u h+(d-rowLo q u h),h⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, hc]
private theorem colJet_index (q u : ℕ) (s : ↥(blockCols source q ((u : ℤ)-28))) :
    colJet q u (colIndex q u s) = s.val := by
  rcases s with ⟨⟨c,b,a⟩,hs⟩
  obtain ⟨_, hlo, _, ha⟩ := col_bounds q u c b a hs
  change (⟨colLo u b+(c-colLo u b),b,q-(b+(colLo u b+(c-colLo u b)))⟩ : Jet) = _
  rw [Nat.add_sub_of_le hlo, ha]
theorem block_rank_le (q u : ℕ) :
    (blockMatrix source q ((u : ℤ)-28)).rank ≤ (packet q u).rank := by
  have he : blockMatrix source q ((u : ℤ)-28) =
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
    (CJ0.blockMatrix source q ((u : ℤ)-28)).rank ≤ z.cap := by
  apply (block_rank_le _ _).trans
  apply rank_of_dots guard
  intro j hj
  have h := List.all_eq_true.mp cert j (List.mem_range.mpr hj)
  simp only [vectorOK, Bool.and_eq_true] at h
  exact vector bands _ h.1.1 h.1.2 rfl h.2

def bands (xs : List (ℕ × ℕ × ℕ)) : List Band :=
  xs.map fun (a,lo,n) => (a, List.range' lo n)

end Fast
end Small6977.Bank

end Merged_R6960Small6977.Bank

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Small6977.Bank

open CJ0 (Jet)
open Finset
open scoped BigOperators

private def slots : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (range 90).sigma fun q => (range (min q 28+1)).sigma fun b => range (colHi q b)

private def jet (x : Σ _ : ℕ, Σ _ : ℕ, ℕ) : Jet :=
  ⟨x.2.2, x.2.1, x.1-(x.2.1+x.2.2)⟩

private theorem from_slot {q b c : ℕ}
    (h : (⟨q,b,c⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ slots) :
    jet ⟨q,b,c⟩ ∈ source.E ∧ (jet ⟨q,b,c⟩).q = q := by
  simp only [slots, mem_sigma, mem_range] at h
  have bc : b+c≤q := by
    unfold colHi at h
    omega
  have sumq : (jet ⟨q,b,c⟩).q=q := by simp [jet, Jet.q, Jet.a, Jet.b, Jet.c]; omega
  refine ⟨?_,sumq⟩
  change jet ⟨q,b,c⟩ ∈ (CJ0.fullBox 89 28 12).filter _
  rw [mem_filter, CJ0.mem_fullBox (by decide) (by decide),sumq]
  unfold colHi at h
  simp only [jet,Jet.v,Jet.b,Jet.c]
  omega

private theorem to_slot (j : Jet) (h : j ∈ source.E) :
    (⟨j.q,j.b,j.c⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ slots ∧ jet ⟨j.q,j.b,j.c⟩=j := by
  change j ∈ (CJ0.fullBox 89 28 12).filter _ at h
  rw [mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at h
  rcases j with ⟨c,b,a⟩
  simp only [slots, mem_sigma, mem_range, colHi, jet, Jet.v, Jet.q, Jet.a, Jet.b, Jet.c] at h ⊢
  have arithmetic : a + b + c - (b+c) = a := by omega
  constructor
  · omega
  · exact congrArg (fun x : ℕ => (⟨c,b,x⟩ : Jet)) arithmetic

private theorem slot_sum (f : Jet → ℕ) : (∑ x∈slots,f (jet x)) = ∑ j∈source.E,f j := by
  refine Finset.sum_bij (fun x _ => jet x) ?_ ?_ ?_ ?_
  · rintro ⟨q,b,c⟩ h
    exact (from_slot h).1
  · rintro ⟨q,b,c⟩ h ⟨q',b',c'⟩ h' eq
    have qe := (from_slot h).2.symm.trans ((congrArg Jet.q eq).trans (from_slot h').2)
    have be := congrArg Jet.b eq
    have ce := congrArg Jet.c eq
    cases qe
    cases be
    cases ce
    rfl
  · intro j hj
    exact ⟨⟨j.q,j.b,j.c⟩,(to_slot j hj).1,(to_slot j hj).2⟩
  · intro x _
    rfl

private theorem slot_q (q b c : ℕ) (hb : b < min q 28+1) (hc : c < colHi q b) :
    (jet ⟨q,b,c⟩).q = q := by
  unfold colHi at hc
  simp [jet,Jet.q,Jet.a,Jet.b,Jet.c]
  omega

private theorem size_sum : source.E.card =
    CJ1.total (fun q => CJ1.total (colHi q) (min q 28+1)) 90 := by
  calc
    _ = ∑ j ∈ source.E, (fun _ : Jet => (1 : ℕ)) j := by simp
    _ = _ := by
      rw [← slot_sum]
      simp [slots,CJ1.total_eq_sum]

theorem size_exact : source.E.card = 16776 := by
  rw [size_sum]
  decide +kernel

private theorem jet_sum : (∑ j∈source.E,j.q) =
    CJ1.total (fun q => CJ1.total (fun b => colHi q b*q) (min q 28+1)) 90 := by
  rw [←slot_sum]
  simp only [slots,Finset.sum_sigma,CJ1.total_eq_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_congr rfl (g := fun _ => q) (fun c hc =>
    slot_q q b c (Finset.mem_range.mp hb) (Finset.mem_range.mp hc))]
  simp

theorem jet_exact : (∑ j∈source.E,j.q) = 859045 := by
  rw [jet_sum]
  decide +kernel

private theorem weight_sum : (∑ j∈source.E,j.v) =
    CJ1.total (fun q => CJ1.total (fun b => colHi q b*b + colHi q b*(colHi q b-1))
      (min q 28+1)) 90 := by
  rw [←slot_sum]
  simp only [slots,Finset.sum_sigma,CJ1.total_eq_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro b _
  simp only [jet,Jet.v,Jet.b,Jet.c,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul]
  rw [← Finset.mul_sum,Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  rfl

theorem weight_exact : (∑ j∈source.E,j.v) = 299308 := by
  rw [weight_sum]
  decide +kernel

theorem shape : CJ0.ShapeOK source where
  multiplicity := by decide
  top_pos := by decide
  index_top := by decide
  total_index := by decide
  characteristic := by decide
  support := by
    intro j hj
    have h : j ∈ (CJ0.fullBox 89 28 12).filter _ := hj
    rw [mem_filter,CJ0.mem_fullBox (by decide) (by decide)] at h
    exact h.1
  lower := by
    rintro ⟨c,b,a⟩ hj apos
    change (⟨c,b,a⟩ : Jet) ∈ (CJ0.fullBox 89 28 12).filter _ at hj
    change (⟨c,b,a-1⟩ : Jet) ∈ (CJ0.fullBox 89 28 12).filter _
    rw [mem_filter,CJ0.mem_fullBox (by decide) (by decide)] at hj ⊢
    simp only [Jet.q,Jet.v,Jet.a,Jet.b,Jet.c] at hj ⊢
    omega

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def allowance_0 (u : ℕ) : ℕ :=
  nominal 0 u

private theorem bound_0 (u : ℕ) :
    (CJ0.blockMatrix source 0 ((u : ℤ)-28)).rank ≤ allowance_0 u := by
  unfold allowance_0
  exact (block_rank_le 0 _).trans (rank_le_nominal 0 _)

theorem grade_0 : (∑ u ∈ Finset.range (93-0), (CJ0.blockMatrix source 0 ((u : ℤ)-28)).rank) ≤ 65 := by
  refine (Finset.sum_le_sum fun u _ => bound_0 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_0)]
  decide +kernel

private def allowance_1 (u : ℕ) : ℕ :=
  nominal 1 u

private theorem bound_1 (u : ℕ) :
    (CJ0.blockMatrix source 1 ((u : ℤ)-28)).rank ≤ allowance_1 u := by
  unfold allowance_1
  exact (block_rank_le 1 _).trans (rank_le_nominal 1 _)

theorem grade_1 : (∑ u ∈ Finset.range (93-1), (CJ0.blockMatrix source 1 ((u : ℤ)-28)).rank) ≤ 192 := by
  refine (Finset.sum_le_sum fun u _ => bound_1 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_1)]
  decide +kernel

private def allowance_2 (u : ℕ) : ℕ :=
  nominal 2 u

private theorem bound_2 (u : ℕ) :
    (CJ0.blockMatrix source 2 ((u : ℤ)-28)).rank ≤ allowance_2 u := by
  unfold allowance_2
  exact (block_rank_le 2 _).trans (rank_le_nominal 2 _)

theorem grade_2 : (∑ u ∈ Finset.range (93-2), (CJ0.blockMatrix source 2 ((u : ℤ)-28)).rank) ≤ 378 := by
  refine (Finset.sum_le_sum fun u _ => bound_2 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_2)]
  decide +kernel

private def allowance_3 (u : ℕ) : ℕ :=
  nominal 3 u

private theorem bound_3 (u : ℕ) :
    (CJ0.blockMatrix source 3 ((u : ℤ)-28)).rank ≤ allowance_3 u := by
  unfold allowance_3
  exact (block_rank_le 3 _).trans (rank_le_nominal 3 _)

theorem grade_3 : (∑ u ∈ Finset.range (93-3), (CJ0.blockMatrix source 3 ((u : ℤ)-28)).rank) ≤ 620 := by
  refine (Finset.sum_le_sum fun u _ => bound_3 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_3)]
  decide +kernel

private def allowance_4 (u : ℕ) : ℕ :=
  nominal 4 u

private theorem bound_4 (u : ℕ) :
    (CJ0.blockMatrix source 4 ((u : ℤ)-28)).rank ≤ allowance_4 u := by
  unfold allowance_4
  exact (block_rank_le 4 _).trans (rank_le_nominal 4 _)

theorem grade_4 : (∑ u ∈ Finset.range (93-4), (CJ0.blockMatrix source 4 ((u : ℤ)-28)).rank) ≤ 915 := by
  refine (Finset.sum_le_sum fun u _ => bound_4 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_4)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def allowance_5 (u : ℕ) : ℕ :=
  nominal 5 u

private theorem bound_5 (u : ℕ) :
    (CJ0.blockMatrix source 5 ((u : ℤ)-28)).rank ≤ allowance_5 u := by
  unfold allowance_5
  exact (block_rank_le 5 _).trans (rank_le_nominal 5 _)

theorem grade_5 : (∑ u ∈ Finset.range (93-5), (CJ0.blockMatrix source 5 ((u : ℤ)-28)).rank) ≤ 1260 := by
  refine (Finset.sum_le_sum fun u _ => bound_5 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_5)]
  decide +kernel

private def allowance_6 (u : ℕ) : ℕ :=
  nominal 6 u

private theorem bound_6 (u : ℕ) :
    (CJ0.blockMatrix source 6 ((u : ℤ)-28)).rank ≤ allowance_6 u := by
  unfold allowance_6
  exact (block_rank_le 6 _).trans (rank_le_nominal 6 _)

theorem grade_6 : (∑ u ∈ Finset.range (93-6), (CJ0.blockMatrix source 6 ((u : ℤ)-28)).rank) ≤ 1652 := by
  refine (Finset.sum_le_sum fun u _ => bound_6 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_6)]
  decide +kernel

private def allowance_7 (u : ℕ) : ℕ :=
  nominal 7 u

private theorem bound_7 (u : ℕ) :
    (CJ0.blockMatrix source 7 ((u : ℤ)-28)).rank ≤ allowance_7 u := by
  unfold allowance_7
  exact (block_rank_le 7 _).trans (rank_le_nominal 7 _)

theorem grade_7 : (∑ u ∈ Finset.range (93-7), (CJ0.blockMatrix source 7 ((u : ℤ)-28)).rank) ≤ 2088 := by
  refine (Finset.sum_le_sum fun u _ => bound_7 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_7)]
  decide +kernel

private def allowance_8 (u : ℕ) : ℕ :=
  nominal 8 u

private theorem bound_8 (u : ℕ) :
    (CJ0.blockMatrix source 8 ((u : ℤ)-28)).rank ≤ allowance_8 u := by
  unfold allowance_8
  exact (block_rank_le 8 _).trans (rank_le_nominal 8 _)

theorem grade_8 : (∑ u ∈ Finset.range (93-8), (CJ0.blockMatrix source 8 ((u : ℤ)-28)).rank) ≤ 2565 := by
  refine (Finset.sum_le_sum fun u _ => bound_8 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_8)]
  decide +kernel

private def allowance_9 (u : ℕ) : ℕ :=
  nominal 9 u

private theorem bound_9 (u : ℕ) :
    (CJ0.blockMatrix source 9 ((u : ℤ)-28)).rank ≤ allowance_9 u := by
  unfold allowance_9
  exact (block_rank_le 9 _).trans (rank_le_nominal 9 _)

theorem grade_9 : (∑ u ∈ Finset.range (93-9), (CJ0.blockMatrix source 9 ((u : ℤ)-28)).rank) ≤ 3080 := by
  refine (Finset.sum_le_sum fun u _ => bound_9 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_9)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def allowance_10 (u : ℕ) : ℕ :=
  nominal 10 u

private theorem bound_10 (u : ℕ) :
    (CJ0.blockMatrix source 10 ((u : ℤ)-28)).rank ≤ allowance_10 u := by
  unfold allowance_10
  exact (block_rank_le 10 _).trans (rank_le_nominal 10 _)

theorem grade_10 : (∑ u ∈ Finset.range (93-10), (CJ0.blockMatrix source 10 ((u : ℤ)-28)).rank) ≤ 3630 := by
  refine (Finset.sum_le_sum fun u _ => bound_10 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_10)]
  decide +kernel

private def allowance_11 (u : ℕ) : ℕ :=
  nominal 11 u

private theorem bound_11 (u : ℕ) :
    (CJ0.blockMatrix source 11 ((u : ℤ)-28)).rank ≤ allowance_11 u := by
  unfold allowance_11
  exact (block_rank_le 11 _).trans (rank_le_nominal 11 _)

theorem grade_11 : (∑ u ∈ Finset.range (93-11), (CJ0.blockMatrix source 11 ((u : ℤ)-28)).rank) ≤ 4212 := by
  refine (Finset.sum_le_sum fun u _ => bound_11 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_11)]
  decide +kernel

private def allowance_12 (u : ℕ) : ℕ :=
  nominal 12 u

private theorem bound_12 (u : ℕ) :
    (CJ0.blockMatrix source 12 ((u : ℤ)-28)).rank ≤ allowance_12 u := by
  unfold allowance_12
  exact (block_rank_le 12 _).trans (rank_le_nominal 12 _)

theorem grade_12 : (∑ u ∈ Finset.range (93-12), (CJ0.blockMatrix source 12 ((u : ℤ)-28)).rank) ≤ 4823 := by
  refine (Finset.sum_le_sum fun u _ => bound_12 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_12)]
  decide +kernel

private def allowance_13 (u : ℕ) : ℕ :=
  nominal 13 u

private theorem bound_13 (u : ℕ) :
    (CJ0.blockMatrix source 13 ((u : ℤ)-28)).rank ≤ allowance_13 u := by
  unfold allowance_13
  exact (block_rank_le 13 _).trans (rank_le_nominal 13 _)

theorem grade_13 : (∑ u ∈ Finset.range (93-13), (CJ0.blockMatrix source 13 ((u : ℤ)-28)).rank) ≤ 5408 := by
  refine (Finset.sum_le_sum fun u _ => bound_13 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_13)]
  decide +kernel

private def allowance_14 (u : ℕ) : ℕ :=
  nominal 14 u

private theorem bound_14 (u : ℕ) :
    (CJ0.blockMatrix source 14 ((u : ℤ)-28)).rank ≤ allowance_14 u := by
  unfold allowance_14
  exact (block_rank_le 14 _).trans (rank_le_nominal 14 _)

theorem grade_14 : (∑ u ∈ Finset.range (93-14), (CJ0.blockMatrix source 14 ((u : ℤ)-28)).rank) ≤ 5967 := by
  refine (Finset.sum_le_sum fun u _ => bound_14 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_14)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_15_51 : CJ1.Block where
  bank := .leftLow
  cap := 129
  free := [(13, 0)]
  vectors := [
    [[0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_15_51 : (CJ0.blockMatrix source 15 ((51 : ℤ)-28)).rank ≤ 129 :=
  Fast.cell (z := matrix_15_51) (Fast.bands [(0, 0, 13), (1, 1, 13), (2, 2, 13), (3, 3, 13), (4, 4, 12), (5, 5, 11), (6, 6, 10), (7, 7, 9), (8, 8, 8), (9, 9, 7), (10, 10, 6), (11, 11, 5), (12, 12, 4), (13, 13, 3), (14, 14, 2), (15, 15, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_15 (u : ℕ) : ℕ :=
  match u with
  | 51 => 129
  | u => nominal 15 u

private theorem bound_15 (u : ℕ) :
    (CJ0.blockMatrix source 15 ((u : ℤ)-28)).rank ≤ allowance_15 u := by
  unfold allowance_15
  split
  · exact cell_15_51
  · exact (block_rank_le 15 _).trans (rank_le_nominal 15 _)

theorem grade_15 : (∑ u ∈ Finset.range (93-15), (CJ0.blockMatrix source 15 ((u : ℤ)-28)).rank) ≤ 6500 := by
  refine (Finset.sum_le_sum fun u _ => bound_15 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_15)]
  decide +kernel

private def matrix_16_49 : CJ1.Block where
  bank := .rightLow
  cap := 142
  free := [(16, 0)]
  vectors := [
    [[1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1], [2130706417, 2130706253, 2130705509, 2130703573, 2130700493, 2130697721, 2130697193, 2130699305, 2130702473, 2130704893, 2130706037, 2130706373, 2130706429], [120, 1260, 6006, 17160, 32670, 43560, 41580, 28512, 13860, 4620, 990, 120, 6], [2130705873, 2130700973, 2130682409, 2130643513, 2130597533, 2130575753, 2130595553, 2130639905, 2130678713, 2130698733, 2130705113, 2130706313, 2130706429], [1820, 16380, 66066, 157300, 245025, 261360, 194040, 99792, 34650, 7700, 990, 60, 1], [2130702065, 2130670397, 2130574301, 2130423293, 2130314393, 2130340529, 2130473585, 2130606641, 2130678713, 2130701813, 2130706037, 2130706421], [8008, 60060, 198198, 377520, 457380, 365904, 194040, 66528, 13860, 1540, 66], [2130694993, 2130629213, 2130479921, 2130328913, 2130314393, 2130445073, 2130595553, 2130677921, 2130702473, 2130706213], [12870, 77220, 198198, 283140, 245025, 130680, 41580, 7128, 495], [2130694993, 2130646373, 2130574301, 2130549133, 2130597533, 2130662873, 2130697193, 2130705641], [8008, 36036, 66066, 62920, 32670, 8712, 924], [2130702065, 2130690053, 2130682409, 2130689273, 2130700493, 2130705641], [1820, 5460, 6006, 2860, 495], [2130705873, 2130705173, 2130705509, 2130706213], [120, 180, 66], [2130706417, 2130706421], [1]]
  ]
private theorem cell_16_49 : (CJ0.blockMatrix source 16 ((49 : ℤ)-28)).rank ≤ 142 :=
  Fast.cell (z := matrix_16_49) (Fast.bands [(0, 0, 17), (1, 0, 16), (2, 0, 15), (3, 0, 14), (4, 0, 13), (5, 0, 12), (6, 0, 11), (7, 0, 10), (8, 0, 9), (9, 0, 8), (10, 0, 7), (11, 0, 6), (12, 1, 4), (13, 2, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_16_50 : CJ1.Block where
  bank := .leftLow
  cap := 140
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_16_50 : (CJ0.blockMatrix source 16 ((50 : ℤ)-28)).rank ≤ 140 :=
  Fast.cell (z := matrix_16_50) (Fast.bands [(0, 0, 13), (1, 1, 13), (2, 2, 13), (3, 3, 13), (4, 4, 13), (5, 5, 12), (6, 6, 11), (7, 7, 10), (8, 8, 9), (9, 9, 8), (10, 10, 7), (11, 11, 6), (12, 12, 5), (13, 13, 4), (14, 14, 3), (15, 15, 2), (16, 16, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_16 (u : ℕ) : ℕ :=
  match u with
  | 49 => 142
  | 50 => 140
  | u => nominal 16 u

private theorem bound_16 (u : ℕ) :
    (CJ0.blockMatrix source 16 ((u : ℤ)-28)).rank ≤ allowance_16 u := by
  unfold allowance_16
  split
  · exact cell_16_49
  · exact cell_16_50
  · exact (block_rank_le 16 _).trans (rank_le_nominal 16 _)

theorem grade_16 : (∑ u ∈ Finset.range (93-16), (CJ0.blockMatrix source 16 ((u : ℤ)-28)).rank) ≤ 7007 := by
  refine (Finset.sum_le_sum fun u _ => bound_16 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_16)]
  decide +kernel

private def matrix_17_48 : CJ1.Block where
  bank := .leftLow
  cap := 153
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 14], [0, 0, 0, 13], [0, 0, 0, 12], [0, 0, 0, 11], [0, 0, 0, 10], [0, 0, 0, 9], [0, 0, 0, 8], [0, 0, 0, 7], [0, 0, 0, 6], [0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_17_48 : (CJ0.blockMatrix source 17 ((48 : ℤ)-28)).rank ≤ 153 :=
  Fast.cell (z := matrix_17_48) (Fast.bands [(0, 0, 12), (1, 1, 13), (2, 2, 13), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 12), (7, 7, 11), (8, 8, 10), (9, 9, 9), (10, 10, 8), (11, 11, 7), (12, 12, 6), (13, 13, 5), (14, 14, 4), (15, 15, 3), (16, 16, 2), (17, 17, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_17_49 : CJ1.Block where
  bank := .leftLow
  cap := 150
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_17_49 : (CJ0.blockMatrix source 17 ((49 : ℤ)-28)).rank ≤ 150 :=
  Fast.cell (z := matrix_17_49) (Fast.bands [(0, 0, 12), (1, 1, 13), (2, 2, 13), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 12), (7, 7, 11), (8, 8, 10), (9, 9, 9), (10, 10, 8), (11, 11, 7), (12, 12, 6), (13, 13, 5), (14, 14, 4), (15, 15, 3), (16, 16, 2), (17, 17, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_17 (u : ℕ) : ℕ :=
  match u with
  | 48 => 153
  | 49 => 150
  | u => nominal 17 u

private theorem bound_17 (u : ℕ) :
    (CJ0.blockMatrix source 17 ((u : ℤ)-28)).rank ≤ allowance_17 u := by
  unfold allowance_17
  split
  · exact cell_17_48
  · exact cell_17_49
  · exact (block_rank_le 17 _).trans (rank_le_nominal 17 _)

theorem grade_17 : (∑ u ∈ Finset.range (93-17), (CJ0.blockMatrix source 17 ((u : ℤ)-28)).rank) ≤ 7440 := by
  refine (Finset.sum_le_sum fun u _ => bound_17 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_17)]
  decide +kernel

private def matrix_18_47 : CJ1.Block where
  bank := .leftLow
  cap := 163
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 14], [0, 0, 0, 0, 13], [0, 0, 0, 0, 12], [0, 0, 0, 0, 11], [0, 0, 0, 0, 10], [0, 0, 0, 0, 9], [0, 0, 0, 0, 8], [0, 0, 0, 0, 7], [0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_18_47 : (CJ0.blockMatrix source 18 ((47 : ℤ)-28)).rank ≤ 163 :=
  Fast.cell (z := matrix_18_47) (Fast.bands [(0, 0, 11), (1, 1, 12), (2, 2, 13), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 12), (8, 8, 11), (9, 9, 10), (10, 10, 9), (11, 11, 8), (12, 12, 7), (13, 13, 6), (14, 14, 5), (15, 15, 4), (16, 16, 3), (17, 17, 2), (18, 18, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_18_48 : CJ1.Block where
  bank := .leftLow
  cap := 159
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_18_48 : (CJ0.blockMatrix source 18 ((48 : ℤ)-28)).rank ≤ 159 :=
  Fast.cell (z := matrix_18_48) (Fast.bands [(0, 0, 11), (1, 1, 12), (2, 2, 13), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 12), (8, 8, 11), (9, 9, 10), (10, 10, 9), (11, 11, 8), (12, 12, 7), (13, 13, 6), (14, 14, 5), (15, 15, 4), (16, 16, 3), (17, 17, 2), (18, 18, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_18 (u : ℕ) : ℕ :=
  match u with
  | 47 => 163
  | 48 => 159
  | u => nominal 18 u

private theorem bound_18 (u : ℕ) :
    (CJ0.blockMatrix source 18 ((u : ℤ)-28)).rank ≤ allowance_18 u := by
  unfold allowance_18
  split
  · exact cell_18_47
  · exact cell_18_48
  · exact (block_rank_le 18 _).trans (rank_le_nominal 18 _)

theorem grade_18 : (∑ u ∈ Finset.range (93-18), (CJ0.blockMatrix source 18 ((u : ℤ)-28)).rank) ≤ 7802 := by
  refine (Finset.sum_le_sum fun u _ => bound_18 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_18)]
  decide +kernel

private def matrix_19_46 : CJ1.Block where
  bank := .leftLow
  cap := 172
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_19_46 : (CJ0.blockMatrix source 19 ((46 : ℤ)-28)).rank ≤ 172 :=
  Fast.cell (z := matrix_19_46) (Fast.bands [(0, 0, 10), (1, 1, 11), (2, 2, 12), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 12), (9, 9, 11), (10, 10, 10), (11, 11, 9), (12, 12, 8), (13, 13, 7), (14, 14, 6), (15, 15, 5), (16, 16, 4), (17, 17, 3), (18, 18, 2), (19, 19, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_19_47 : CJ1.Block where
  bank := .leftLow
  cap := 167
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_19_47 : (CJ0.blockMatrix source 19 ((47 : ℤ)-28)).rank ≤ 167 :=
  Fast.cell (z := matrix_19_47) (Fast.bands [(0, 0, 10), (1, 1, 11), (2, 2, 12), (3, 3, 13), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 12), (9, 9, 11), (10, 10, 10), (11, 11, 9), (12, 12, 8), (13, 13, 7), (14, 14, 6), (15, 15, 5), (16, 16, 4), (17, 17, 3), (18, 18, 2), (19, 19, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_19 (u : ℕ) : ℕ :=
  match u with
  | 46 => 172
  | 47 => 167
  | u => nominal 19 u

private theorem bound_19 (u : ℕ) :
    (CJ0.blockMatrix source 19 ((u : ℤ)-28)).rank ≤ allowance_19 u := by
  unfold allowance_19
  split
  · exact cell_19_46
  · exact cell_19_47
  · exact (block_rank_le 19 _).trans (rank_le_nominal 19 _)

theorem grade_19 : (∑ u ∈ Finset.range (93-19), (CJ0.blockMatrix source 19 ((u : ℤ)-28)).rank) ≤ 8096 := by
  refine (Finset.sum_le_sum fun u _ => bound_19 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_19)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_20_45 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_20_45 : (CJ0.blockMatrix source 20 ((45 : ℤ)-28)).rank ≤ 180 :=
  Fast.cell (z := matrix_20_45) (Fast.bands [(0, 0, 9), (1, 1, 10), (2, 2, 11), (3, 3, 12), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 12), (10, 10, 11), (11, 11, 10), (12, 12, 9), (13, 13, 8), (14, 14, 7), (15, 15, 6), (16, 16, 5), (17, 17, 4), (18, 18, 3), (19, 19, 2), (20, 20, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_20_46 : CJ1.Block where
  bank := .leftLow
  cap := 174
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_20_46 : (CJ0.blockMatrix source 20 ((46 : ℤ)-28)).rank ≤ 174 :=
  Fast.cell (z := matrix_20_46) (Fast.bands [(0, 0, 9), (1, 1, 10), (2, 2, 11), (3, 3, 12), (4, 4, 13), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 12), (10, 10, 11), (11, 11, 10), (12, 12, 9), (13, 13, 8), (14, 14, 7), (15, 15, 6), (16, 16, 5), (17, 17, 4), (18, 18, 3), (19, 19, 2), (20, 20, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_20 (u : ℕ) : ℕ :=
  match u with
  | 45 => 180
  | 46 => 174
  | u => nominal 20 u

private theorem bound_20 (u : ℕ) :
    (CJ0.blockMatrix source 20 ((u : ℤ)-28)).rank ≤ allowance_20 u := by
  unfold allowance_20
  split
  · exact cell_20_45
  · exact cell_20_46
  · exact (block_rank_le 20 _).trans (rank_le_nominal 20 _)

theorem grade_20 : (∑ u ∈ Finset.range (93-20), (CJ0.blockMatrix source 20 ((u : ℤ)-28)).rank) ≤ 8325 := by
  refine (Finset.sum_le_sum fun u _ => bound_20 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_20)]
  decide +kernel

private def matrix_21_44 : CJ1.Block where
  bank := .leftLow
  cap := 187
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_21_44 : (CJ0.blockMatrix source 21 ((44 : ℤ)-28)).rank ≤ 187 :=
  Fast.cell (z := matrix_21_44) (Fast.bands [(0, 0, 8), (1, 1, 9), (2, 2, 10), (3, 3, 11), (4, 4, 12), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 12), (11, 11, 11), (12, 12, 10), (13, 13, 9), (14, 14, 8), (15, 15, 7), (16, 16, 6), (17, 17, 5), (18, 18, 4), (19, 19, 3), (20, 20, 2), (21, 21, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_21_45 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_21_45 : (CJ0.blockMatrix source 21 ((45 : ℤ)-28)).rank ≤ 180 :=
  Fast.cell (z := matrix_21_45) (Fast.bands [(0, 0, 8), (1, 1, 9), (2, 2, 10), (3, 3, 11), (4, 4, 12), (5, 5, 13), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 12), (11, 11, 11), (12, 12, 10), (13, 13, 9), (14, 14, 8), (15, 15, 7), (16, 16, 6), (17, 17, 5), (18, 18, 4), (19, 19, 3), (20, 20, 2), (21, 21, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_21 (u : ℕ) : ℕ :=
  match u with
  | 44 => 187
  | 45 => 180
  | u => nominal 21 u

private theorem bound_21 (u : ℕ) :
    (CJ0.blockMatrix source 21 ((u : ℤ)-28)).rank ≤ allowance_21 u := by
  unfold allowance_21
  split
  · exact cell_21_44
  · exact cell_21_45
  · exact (block_rank_le 21 _).trans (rank_le_nominal 21 _)

theorem grade_21 : (∑ u ∈ Finset.range (93-21), (CJ0.blockMatrix source 21 ((u : ℤ)-28)).rank) ≤ 8492 := by
  refine (Finset.sum_le_sum fun u _ => bound_21 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_21)]
  decide +kernel

private def matrix_22_43 : CJ1.Block where
  bank := .leftLow
  cap := 193
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_22_43 : (CJ0.blockMatrix source 22 ((43 : ℤ)-28)).rank ≤ 193 :=
  Fast.cell (z := matrix_22_43) (Fast.bands [(0, 0, 7), (1, 1, 8), (2, 2, 9), (3, 3, 10), (4, 4, 11), (5, 5, 12), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 12), (12, 12, 11), (13, 13, 10), (14, 14, 9), (15, 15, 8), (16, 16, 7), (17, 17, 6), (18, 18, 5), (19, 19, 4), (20, 20, 3), (21, 21, 2), (22, 22, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_22_44 : CJ1.Block where
  bank := .leftLow
  cap := 185
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_22_44 : (CJ0.blockMatrix source 22 ((44 : ℤ)-28)).rank ≤ 185 :=
  Fast.cell (z := matrix_22_44) (Fast.bands [(0, 0, 7), (1, 1, 8), (2, 2, 9), (3, 3, 10), (4, 4, 11), (5, 5, 12), (6, 6, 13), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 12), (12, 12, 11), (13, 13, 10), (14, 14, 9), (15, 15, 8), (16, 16, 7), (17, 17, 6), (18, 18, 5), (19, 19, 4), (20, 20, 3), (21, 21, 2), (22, 22, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_22 (u : ℕ) : ℕ :=
  match u with
  | 43 => 193
  | 44 => 185
  | u => nominal 22 u

private theorem bound_22 (u : ℕ) :
    (CJ0.blockMatrix source 22 ((u : ℤ)-28)).rank ≤ allowance_22 u := by
  unfold allowance_22
  split
  · exact cell_22_43
  · exact cell_22_44
  · exact (block_rank_le 22 _).trans (rank_le_nominal 22 _)

theorem grade_22 : (∑ u ∈ Finset.range (93-22), (CJ0.blockMatrix source 22 ((u : ℤ)-28)).rank) ≤ 8600 := by
  refine (Finset.sum_le_sum fun u _ => bound_22 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_22)]
  decide +kernel

private def matrix_23_42 : CJ1.Block where
  bank := .leftLow
  cap := 198
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_23_42 : (CJ0.blockMatrix source 23 ((42 : ℤ)-28)).rank ≤ 198 :=
  Fast.cell (z := matrix_23_42) (Fast.bands [(0, 0, 6), (1, 1, 7), (2, 2, 8), (3, 3, 9), (4, 4, 10), (5, 5, 11), (6, 6, 12), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 12), (13, 13, 11), (14, 14, 10), (15, 15, 9), (16, 16, 8), (17, 17, 7), (18, 18, 6), (19, 19, 5), (20, 20, 4), (21, 21, 3), (22, 22, 2), (23, 23, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_23_43 : CJ1.Block where
  bank := .leftLow
  cap := 189
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_23_43 : (CJ0.blockMatrix source 23 ((43 : ℤ)-28)).rank ≤ 189 :=
  Fast.cell (z := matrix_23_43) (Fast.bands [(0, 0, 6), (1, 1, 7), (2, 2, 8), (3, 3, 9), (4, 4, 10), (5, 5, 11), (6, 6, 12), (7, 7, 13), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 12), (13, 13, 11), (14, 14, 10), (15, 15, 9), (16, 16, 8), (17, 17, 7), (18, 18, 6), (19, 19, 5), (20, 20, 4), (21, 21, 3), (22, 22, 2), (23, 23, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_23 (u : ℕ) : ℕ :=
  match u with
  | 42 => 198
  | 43 => 189
  | u => nominal 23 u

private theorem bound_23 (u : ℕ) :
    (CJ0.blockMatrix source 23 ((u : ℤ)-28)).rank ≤ allowance_23 u := by
  unfold allowance_23
  split
  · exact cell_23_42
  · exact cell_23_43
  · exact (block_rank_le 23 _).trans (rank_le_nominal 23 _)

theorem grade_23 : (∑ u ∈ Finset.range (93-23), (CJ0.blockMatrix source 23 ((u : ℤ)-28)).rank) ≤ 8652 := by
  refine (Finset.sum_le_sum fun u _ => bound_23 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_23)]
  decide +kernel

private def matrix_24_41 : CJ1.Block where
  bank := .leftLow
  cap := 202
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_24_41 : (CJ0.blockMatrix source 24 ((41 : ℤ)-28)).rank ≤ 202 :=
  Fast.cell (z := matrix_24_41) (Fast.bands [(0, 0, 5), (1, 1, 6), (2, 2, 7), (3, 3, 8), (4, 4, 9), (5, 5, 10), (6, 6, 11), (7, 7, 12), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 12), (14, 14, 11), (15, 15, 10), (16, 16, 9), (17, 17, 8), (18, 18, 7), (19, 19, 6), (20, 20, 5), (21, 21, 4), (22, 22, 3), (23, 23, 2), (24, 24, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_24_42 : CJ1.Block where
  bank := .leftLow
  cap := 192
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_24_42 : (CJ0.blockMatrix source 24 ((42 : ℤ)-28)).rank ≤ 192 :=
  Fast.cell (z := matrix_24_42) (Fast.bands [(0, 0, 5), (1, 1, 6), (2, 2, 7), (3, 3, 8), (4, 4, 9), (5, 5, 10), (6, 6, 11), (7, 7, 12), (8, 8, 13), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 12), (14, 14, 11), (15, 15, 10), (16, 16, 9), (17, 17, 8), (18, 18, 7), (19, 19, 6), (20, 20, 5), (21, 21, 4), (22, 22, 3), (23, 23, 2), (24, 24, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_24 (u : ℕ) : ℕ :=
  match u with
  | 41 => 202
  | 42 => 192
  | u => nominal 24 u

private theorem bound_24 (u : ℕ) :
    (CJ0.blockMatrix source 24 ((u : ℤ)-28)).rank ≤ allowance_24 u := by
  unfold allowance_24
  split
  · exact cell_24_41
  · exact cell_24_42
  · exact (block_rank_le 24 _).trans (rank_le_nominal 24 _)

theorem grade_24 : (∑ u ∈ Finset.range (93-24), (CJ0.blockMatrix source 24 ((u : ℤ)-28)).rank) ≤ 8651 := by
  refine (Finset.sum_le_sum fun u _ => bound_24 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_24)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_25_40 : CJ1.Block where
  bank := .leftLow
  cap := 205
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_25_40 : (CJ0.blockMatrix source 25 ((40 : ℤ)-28)).rank ≤ 205 :=
  Fast.cell (z := matrix_25_40) (Fast.bands [(0, 0, 4), (1, 1, 5), (2, 2, 6), (3, 3, 7), (4, 4, 8), (5, 5, 9), (6, 6, 10), (7, 7, 11), (8, 8, 12), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 12), (15, 15, 11), (16, 16, 10), (17, 17, 9), (18, 18, 8), (19, 19, 7), (20, 20, 6), (21, 21, 5), (22, 22, 4), (23, 23, 3), (24, 24, 2), (25, 25, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_25_41 : CJ1.Block where
  bank := .leftLow
  cap := 194
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_25_41 : (CJ0.blockMatrix source 25 ((41 : ℤ)-28)).rank ≤ 194 :=
  Fast.cell (z := matrix_25_41) (Fast.bands [(0, 0, 4), (1, 1, 5), (2, 2, 6), (3, 3, 7), (4, 4, 8), (5, 5, 9), (6, 6, 10), (7, 7, 11), (8, 8, 12), (9, 9, 13), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 12), (15, 15, 11), (16, 16, 10), (17, 17, 9), (18, 18, 8), (19, 19, 7), (20, 20, 6), (21, 21, 5), (22, 22, 4), (23, 23, 3), (24, 24, 2), (25, 25, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_25 (u : ℕ) : ℕ :=
  match u with
  | 40 => 205
  | 41 => 194
  | u => nominal 25 u

private theorem bound_25 (u : ℕ) :
    (CJ0.blockMatrix source 25 ((u : ℤ)-28)).rank ≤ allowance_25 u := by
  unfold allowance_25
  split
  · exact cell_25_40
  · exact cell_25_41
  · exact (block_rank_le 25 _).trans (rank_le_nominal 25 _)

theorem grade_25 : (∑ u ∈ Finset.range (93-25), (CJ0.blockMatrix source 25 ((u : ℤ)-28)).rank) ≤ 8600 := by
  refine (Finset.sum_le_sum fun u _ => bound_25 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_25)]
  decide +kernel

private def matrix_26_39 : CJ1.Block where
  bank := .leftLow
  cap := 207
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_26_39 : (CJ0.blockMatrix source 26 ((39 : ℤ)-28)).rank ≤ 207 :=
  Fast.cell (z := matrix_26_39) (Fast.bands [(0, 0, 3), (1, 1, 4), (2, 2, 5), (3, 3, 6), (4, 4, 7), (5, 5, 8), (6, 6, 9), (7, 7, 10), (8, 8, 11), (9, 9, 12), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 12), (16, 16, 11), (17, 17, 10), (18, 18, 9), (19, 19, 8), (20, 20, 7), (21, 21, 6), (22, 22, 5), (23, 23, 4), (24, 24, 3), (25, 25, 2), (26, 26, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_26_40 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_26_40 : (CJ0.blockMatrix source 26 ((40 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_26_40) (Fast.bands [(0, 0, 3), (1, 1, 4), (2, 2, 5), (3, 3, 6), (4, 4, 7), (5, 5, 8), (6, 6, 9), (7, 7, 10), (8, 8, 11), (9, 9, 12), (10, 10, 13), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 12), (16, 16, 11), (17, 17, 10), (18, 18, 9), (19, 19, 8), (20, 20, 7), (21, 21, 6), (22, 22, 5), (23, 23, 4), (24, 24, 3), (25, 25, 2), (26, 26, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_26 (u : ℕ) : ℕ :=
  match u with
  | 39 => 207
  | 40 => 195
  | u => nominal 26 u

private theorem bound_26 (u : ℕ) :
    (CJ0.blockMatrix source 26 ((u : ℤ)-28)).rank ≤ allowance_26 u := by
  unfold allowance_26
  split
  · exact cell_26_39
  · exact cell_26_40
  · exact (block_rank_le 26 _).trans (rank_le_nominal 26 _)

theorem grade_26 : (∑ u ∈ Finset.range (93-26), (CJ0.blockMatrix source 26 ((u : ℤ)-28)).rank) ≤ 8502 := by
  refine (Finset.sum_le_sum fun u _ => bound_26 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_26)]
  decide +kernel

private def matrix_27_38 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_27_38 : (CJ0.blockMatrix source 27 ((38 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_27_38) (Fast.bands [(0, 0, 2), (1, 1, 3), (2, 2, 4), (3, 3, 5), (4, 4, 6), (5, 5, 7), (6, 6, 8), (7, 7, 9), (8, 8, 10), (9, 9, 11), (10, 10, 12), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 12), (17, 17, 11), (18, 18, 10), (19, 19, 9), (20, 20, 8), (21, 21, 7), (22, 22, 6), (23, 23, 5), (24, 24, 4), (25, 25, 3), (26, 26, 2), (27, 27, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_27_39 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_27_39 : (CJ0.blockMatrix source 27 ((39 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_27_39) (Fast.bands [(0, 0, 2), (1, 1, 3), (2, 2, 4), (3, 3, 5), (4, 4, 6), (5, 5, 7), (6, 6, 8), (7, 7, 9), (8, 8, 10), (9, 9, 11), (10, 10, 12), (11, 11, 13), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 12), (17, 17, 11), (18, 18, 10), (19, 19, 9), (20, 20, 8), (21, 21, 7), (22, 22, 6), (23, 23, 5), (24, 24, 4), (25, 25, 3), (26, 26, 2), (27, 27, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_27 (u : ℕ) : ℕ :=
  match u with
  | 38 => 208
  | 39 => 195
  | u => nominal 27 u

private theorem bound_27 (u : ℕ) :
    (CJ0.blockMatrix source 27 ((u : ℤ)-28)).rank ≤ allowance_27 u := by
  unfold allowance_27
  split
  · exact cell_27_38
  · exact cell_27_39
  · exact (block_rank_le 27 _).trans (rank_le_nominal 27 _)

theorem grade_27 : (∑ u ∈ Finset.range (93-27), (CJ0.blockMatrix source 27 ((u : ℤ)-28)).rank) ≤ 8360 := by
  refine (Finset.sum_le_sum fun u _ => bound_27 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_27)]
  decide +kernel

private def matrix_28_37 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_28_37 : (CJ0.blockMatrix source 28 ((37 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_28_37) (Fast.bands [(0, 0, 1), (1, 1, 2), (2, 2, 3), (3, 3, 4), (4, 4, 5), (5, 5, 6), (6, 6, 7), (7, 7, 8), (8, 8, 9), (9, 9, 10), (10, 10, 11), (11, 11, 12), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 12), (18, 18, 11), (19, 19, 10), (20, 20, 9), (21, 21, 8), (22, 22, 7), (23, 23, 6), (24, 24, 5), (25, 25, 4), (26, 26, 3), (27, 27, 2), (28, 28, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_28_38 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_28_38 : (CJ0.blockMatrix source 28 ((38 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_28_38) (Fast.bands [(0, 0, 1), (1, 1, 2), (2, 2, 3), (3, 3, 4), (4, 4, 5), (5, 5, 6), (6, 6, 7), (7, 7, 8), (8, 8, 9), (9, 9, 10), (10, 10, 11), (11, 11, 12), (12, 12, 13), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 12), (18, 18, 11), (19, 19, 10), (20, 20, 9), (21, 21, 8), (22, 22, 7), (23, 23, 6), (24, 24, 5), (25, 25, 4), (26, 26, 3), (27, 27, 2), (28, 28, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_28 (u : ℕ) : ℕ :=
  match u with
  | 37 => 208
  | 38 => 195
  | u => nominal 28 u

private theorem bound_28 (u : ℕ) :
    (CJ0.blockMatrix source 28 ((u : ℤ)-28)).rank ≤ allowance_28 u := by
  unfold allowance_28
  split
  · exact cell_28_37
  · exact cell_28_38
  · exact (block_rank_le 28 _).trans (rank_le_nominal 28 _)

theorem grade_28 : (∑ u ∈ Finset.range (93-28), (CJ0.blockMatrix source 28 ((u : ℤ)-28)).rank) ≤ 8177 := by
  refine (Finset.sum_le_sum fun u _ => bound_28 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_28)]
  decide +kernel

private def matrix_29_36 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_29_36 : (CJ0.blockMatrix source 29 ((36 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_29_36) (Fast.bands [(1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 8, 8), (9, 9, 9), (10, 10, 10), (11, 11, 11), (12, 12, 12), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 12), (19, 19, 11), (20, 20, 10), (21, 21, 9), (22, 22, 8), (23, 23, 7), (24, 24, 6), (25, 25, 5), (26, 26, 4), (27, 27, 3), (28, 28, 2), (29, 29, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_29_37 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_29_37 : (CJ0.blockMatrix source 29 ((37 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_29_37) (Fast.bands [(1, 1, 1), (2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5), (6, 6, 6), (7, 7, 7), (8, 8, 8), (9, 9, 9), (10, 10, 10), (11, 11, 11), (12, 12, 12), (13, 13, 13), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 12), (19, 19, 11), (20, 20, 10), (21, 21, 9), (22, 22, 8), (23, 23, 7), (24, 24, 6), (25, 25, 5), (26, 26, 4), (27, 27, 3), (28, 28, 2), (29, 29, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_29 (u : ℕ) : ℕ :=
  match u with
  | 36 => 208
  | 37 => 195
  | u => nominal 29 u

private theorem bound_29 (u : ℕ) :
    (CJ0.blockMatrix source 29 ((u : ℤ)-28)).rank ≤ allowance_29 u := by
  unfold allowance_29
  split
  · exact cell_29_36
  · exact cell_29_37
  · exact (block_rank_le 29 _).trans (rank_le_nominal 29 _)

theorem grade_29 : (∑ u ∈ Finset.range (93-29), (CJ0.blockMatrix source 29 ((u : ℤ)-28)).rank) ≤ 7956 := by
  refine (Finset.sum_le_sum fun u _ => bound_29 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_29)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_30_35 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_30_35 : (CJ0.blockMatrix source 30 ((35 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_30_35) (Fast.bands [(2, 2, 1), (3, 3, 2), (4, 4, 3), (5, 5, 4), (6, 6, 5), (7, 7, 6), (8, 8, 7), (9, 9, 8), (10, 10, 9), (11, 11, 10), (12, 12, 11), (13, 13, 12), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 12), (20, 20, 11), (21, 21, 10), (22, 22, 9), (23, 23, 8), (24, 24, 7), (25, 25, 6), (26, 26, 5), (27, 27, 4), (28, 28, 3), (29, 29, 2), (30, 30, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_30_36 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_30_36 : (CJ0.blockMatrix source 30 ((36 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_30_36) (Fast.bands [(2, 2, 1), (3, 3, 2), (4, 4, 3), (5, 5, 4), (6, 6, 5), (7, 7, 6), (8, 8, 7), (9, 9, 8), (10, 10, 9), (11, 11, 10), (12, 12, 11), (13, 13, 12), (14, 14, 13), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 12), (20, 20, 11), (21, 21, 10), (22, 22, 9), (23, 23, 8), (24, 24, 7), (25, 25, 6), (26, 26, 5), (27, 27, 4), (28, 28, 3), (29, 29, 2), (30, 30, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_30 (u : ℕ) : ℕ :=
  match u with
  | 35 => 208
  | 36 => 195
  | u => nominal 30 u

private theorem bound_30 (u : ℕ) :
    (CJ0.blockMatrix source 30 ((u : ℤ)-28)).rank ≤ allowance_30 u := by
  unfold allowance_30
  split
  · exact cell_30_35
  · exact cell_30_36
  · exact (block_rank_le 30 _).trans (rank_le_nominal 30 _)

theorem grade_30 : (∑ u ∈ Finset.range (93-30), (CJ0.blockMatrix source 30 ((u : ℤ)-28)).rank) ≤ 7735 := by
  refine (Finset.sum_le_sum fun u _ => bound_30 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_30)]
  decide +kernel

private def matrix_31_34 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_31_34 : (CJ0.blockMatrix source 31 ((34 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_31_34) (Fast.bands [(3, 3, 1), (4, 4, 2), (5, 5, 3), (6, 6, 4), (7, 7, 5), (8, 8, 6), (9, 9, 7), (10, 10, 8), (11, 11, 9), (12, 12, 10), (13, 13, 11), (14, 14, 12), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 12), (21, 21, 11), (22, 22, 10), (23, 23, 9), (24, 24, 8), (25, 25, 7), (26, 26, 6), (27, 27, 5), (28, 28, 4), (29, 29, 3), (30, 30, 2), (31, 31, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_31_35 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_31_35 : (CJ0.blockMatrix source 31 ((35 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_31_35) (Fast.bands [(3, 3, 1), (4, 4, 2), (5, 5, 3), (6, 6, 4), (7, 7, 5), (8, 8, 6), (9, 9, 7), (10, 10, 8), (11, 11, 9), (12, 12, 10), (13, 13, 11), (14, 14, 12), (15, 15, 13), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 12), (21, 21, 11), (22, 22, 10), (23, 23, 9), (24, 24, 8), (25, 25, 7), (26, 26, 6), (27, 27, 5), (28, 28, 4), (29, 29, 3), (30, 30, 2), (31, 31, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_31 (u : ℕ) : ℕ :=
  match u with
  | 34 => 208
  | 35 => 195
  | u => nominal 31 u

private theorem bound_31 (u : ℕ) :
    (CJ0.blockMatrix source 31 ((u : ℤ)-28)).rank ≤ allowance_31 u := by
  unfold allowance_31
  split
  · exact cell_31_34
  · exact cell_31_35
  · exact (block_rank_le 31 _).trans (rank_le_nominal 31 _)

theorem grade_31 : (∑ u ∈ Finset.range (93-31), (CJ0.blockMatrix source 31 ((u : ℤ)-28)).rank) ≤ 7514 := by
  refine (Finset.sum_le_sum fun u _ => bound_31 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_31)]
  decide +kernel

private def matrix_32_33 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_32_33 : (CJ0.blockMatrix source 32 ((33 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_32_33) (Fast.bands [(4, 4, 1), (5, 5, 2), (6, 6, 3), (7, 7, 4), (8, 8, 5), (9, 9, 6), (10, 10, 7), (11, 11, 8), (12, 12, 9), (13, 13, 10), (14, 14, 11), (15, 15, 12), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 12), (22, 22, 11), (23, 23, 10), (24, 24, 9), (25, 25, 8), (26, 26, 7), (27, 27, 6), (28, 28, 5), (29, 29, 4), (30, 30, 3), (31, 31, 2), (32, 32, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_32_34 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_32_34 : (CJ0.blockMatrix source 32 ((34 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_32_34) (Fast.bands [(4, 4, 1), (5, 5, 2), (6, 6, 3), (7, 7, 4), (8, 8, 5), (9, 9, 6), (10, 10, 7), (11, 11, 8), (12, 12, 9), (13, 13, 10), (14, 14, 11), (15, 15, 12), (16, 16, 13), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 12), (22, 22, 11), (23, 23, 10), (24, 24, 9), (25, 25, 8), (26, 26, 7), (27, 27, 6), (28, 28, 5), (29, 29, 4), (30, 30, 3), (31, 31, 2), (32, 32, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_32 (u : ℕ) : ℕ :=
  match u with
  | 33 => 208
  | 34 => 195
  | u => nominal 32 u

private theorem bound_32 (u : ℕ) :
    (CJ0.blockMatrix source 32 ((u : ℤ)-28)).rank ≤ allowance_32 u := by
  unfold allowance_32
  split
  · exact cell_32_33
  · exact cell_32_34
  · exact (block_rank_le 32 _).trans (rank_le_nominal 32 _)

theorem grade_32 : (∑ u ∈ Finset.range (93-32), (CJ0.blockMatrix source 32 ((u : ℤ)-28)).rank) ≤ 7293 := by
  refine (Finset.sum_le_sum fun u _ => bound_32 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_32)]
  decide +kernel

private def matrix_33_32 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_33_32 : (CJ0.blockMatrix source 33 ((32 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_33_32) (Fast.bands [(5, 5, 1), (6, 6, 2), (7, 7, 3), (8, 8, 4), (9, 9, 5), (10, 10, 6), (11, 11, 7), (12, 12, 8), (13, 13, 9), (14, 14, 10), (15, 15, 11), (16, 16, 12), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 12), (23, 23, 11), (24, 24, 10), (25, 25, 9), (26, 26, 8), (27, 27, 7), (28, 28, 6), (29, 29, 5), (30, 30, 4), (31, 31, 3), (32, 32, 2), (33, 33, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_33_33 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_33_33 : (CJ0.blockMatrix source 33 ((33 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_33_33) (Fast.bands [(5, 5, 1), (6, 6, 2), (7, 7, 3), (8, 8, 4), (9, 9, 5), (10, 10, 6), (11, 11, 7), (12, 12, 8), (13, 13, 9), (14, 14, 10), (15, 15, 11), (16, 16, 12), (17, 17, 13), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 12), (23, 23, 11), (24, 24, 10), (25, 25, 9), (26, 26, 8), (27, 27, 7), (28, 28, 6), (29, 29, 5), (30, 30, 4), (31, 31, 3), (32, 32, 2), (33, 33, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_33 (u : ℕ) : ℕ :=
  match u with
  | 32 => 208
  | 33 => 195
  | u => nominal 33 u

private theorem bound_33 (u : ℕ) :
    (CJ0.blockMatrix source 33 ((u : ℤ)-28)).rank ≤ allowance_33 u := by
  unfold allowance_33
  split
  · exact cell_33_32
  · exact cell_33_33
  · exact (block_rank_le 33 _).trans (rank_le_nominal 33 _)

theorem grade_33 : (∑ u ∈ Finset.range (93-33), (CJ0.blockMatrix source 33 ((u : ℤ)-28)).rank) ≤ 7072 := by
  refine (Finset.sum_le_sum fun u _ => bound_33 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_33)]
  decide +kernel

private def matrix_34_31 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_34_31 : (CJ0.blockMatrix source 34 ((31 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_34_31) (Fast.bands [(6, 6, 1), (7, 7, 2), (8, 8, 3), (9, 9, 4), (10, 10, 5), (11, 11, 6), (12, 12, 7), (13, 13, 8), (14, 14, 9), (15, 15, 10), (16, 16, 11), (17, 17, 12), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 12), (24, 24, 11), (25, 25, 10), (26, 26, 9), (27, 27, 8), (28, 28, 7), (29, 29, 6), (30, 30, 5), (31, 31, 4), (32, 32, 3), (33, 33, 2), (34, 34, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_34_32 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_34_32 : (CJ0.blockMatrix source 34 ((32 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_34_32) (Fast.bands [(6, 6, 1), (7, 7, 2), (8, 8, 3), (9, 9, 4), (10, 10, 5), (11, 11, 6), (12, 12, 7), (13, 13, 8), (14, 14, 9), (15, 15, 10), (16, 16, 11), (17, 17, 12), (18, 18, 13), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 12), (24, 24, 11), (25, 25, 10), (26, 26, 9), (27, 27, 8), (28, 28, 7), (29, 29, 6), (30, 30, 5), (31, 31, 4), (32, 32, 3), (33, 33, 2), (34, 34, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_34 (u : ℕ) : ℕ :=
  match u with
  | 31 => 208
  | 32 => 195
  | u => nominal 34 u

private theorem bound_34 (u : ℕ) :
    (CJ0.blockMatrix source 34 ((u : ℤ)-28)).rank ≤ allowance_34 u := by
  unfold allowance_34
  split
  · exact cell_34_31
  · exact cell_34_32
  · exact (block_rank_le 34 _).trans (rank_le_nominal 34 _)

theorem grade_34 : (∑ u ∈ Finset.range (93-34), (CJ0.blockMatrix source 34 ((u : ℤ)-28)).rank) ≤ 6851 := by
  refine (Finset.sum_le_sum fun u _ => bound_34 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_34)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_35_30 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_35_30 : (CJ0.blockMatrix source 35 ((30 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_35_30) (Fast.bands [(7, 7, 1), (8, 8, 2), (9, 9, 3), (10, 10, 4), (11, 11, 5), (12, 12, 6), (13, 13, 7), (14, 14, 8), (15, 15, 9), (16, 16, 10), (17, 17, 11), (18, 18, 12), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 12), (25, 25, 11), (26, 26, 10), (27, 27, 9), (28, 28, 8), (29, 29, 7), (30, 30, 6), (31, 31, 5), (32, 32, 4), (33, 33, 3), (34, 34, 2), (35, 35, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_35_31 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_35_31 : (CJ0.blockMatrix source 35 ((31 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_35_31) (Fast.bands [(7, 7, 1), (8, 8, 2), (9, 9, 3), (10, 10, 4), (11, 11, 5), (12, 12, 6), (13, 13, 7), (14, 14, 8), (15, 15, 9), (16, 16, 10), (17, 17, 11), (18, 18, 12), (19, 19, 13), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 12), (25, 25, 11), (26, 26, 10), (27, 27, 9), (28, 28, 8), (29, 29, 7), (30, 30, 6), (31, 31, 5), (32, 32, 4), (33, 33, 3), (34, 34, 2), (35, 35, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_35 (u : ℕ) : ℕ :=
  match u with
  | 30 => 208
  | 31 => 195
  | u => nominal 35 u

private theorem bound_35 (u : ℕ) :
    (CJ0.blockMatrix source 35 ((u : ℤ)-28)).rank ≤ allowance_35 u := by
  unfold allowance_35
  split
  · exact cell_35_30
  · exact cell_35_31
  · exact (block_rank_le 35 _).trans (rank_le_nominal 35 _)

theorem grade_35 : (∑ u ∈ Finset.range (93-35), (CJ0.blockMatrix source 35 ((u : ℤ)-28)).rank) ≤ 6630 := by
  refine (Finset.sum_le_sum fun u _ => bound_35 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_35)]
  decide +kernel

private def matrix_36_29 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_36_29 : (CJ0.blockMatrix source 36 ((29 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_36_29) (Fast.bands [(8, 8, 1), (9, 9, 2), (10, 10, 3), (11, 11, 4), (12, 12, 5), (13, 13, 6), (14, 14, 7), (15, 15, 8), (16, 16, 9), (17, 17, 10), (18, 18, 11), (19, 19, 12), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 12), (26, 26, 11), (27, 27, 10), (28, 28, 9), (29, 29, 8), (30, 30, 7), (31, 31, 6), (32, 32, 5), (33, 33, 4), (34, 34, 3), (35, 35, 2), (36, 36, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_36_30 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_36_30 : (CJ0.blockMatrix source 36 ((30 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_36_30) (Fast.bands [(8, 8, 1), (9, 9, 2), (10, 10, 3), (11, 11, 4), (12, 12, 5), (13, 13, 6), (14, 14, 7), (15, 15, 8), (16, 16, 9), (17, 17, 10), (18, 18, 11), (19, 19, 12), (20, 20, 13), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 12), (26, 26, 11), (27, 27, 10), (28, 28, 9), (29, 29, 8), (30, 30, 7), (31, 31, 6), (32, 32, 5), (33, 33, 4), (34, 34, 3), (35, 35, 2), (36, 36, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_36 (u : ℕ) : ℕ :=
  match u with
  | 29 => 208
  | 30 => 195
  | u => nominal 36 u

private theorem bound_36 (u : ℕ) :
    (CJ0.blockMatrix source 36 ((u : ℤ)-28)).rank ≤ allowance_36 u := by
  unfold allowance_36
  split
  · exact cell_36_29
  · exact cell_36_30
  · exact (block_rank_le 36 _).trans (rank_le_nominal 36 _)

theorem grade_36 : (∑ u ∈ Finset.range (93-36), (CJ0.blockMatrix source 36 ((u : ℤ)-28)).rank) ≤ 6409 := by
  refine (Finset.sum_le_sum fun u _ => bound_36 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_36)]
  decide +kernel

private def matrix_37_28 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_37_28 : (CJ0.blockMatrix source 37 ((28 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_37_28) (Fast.bands [(9, 9, 1), (10, 10, 2), (11, 11, 3), (12, 12, 4), (13, 13, 5), (14, 14, 6), (15, 15, 7), (16, 16, 8), (17, 17, 9), (18, 18, 10), (19, 19, 11), (20, 20, 12), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 12), (27, 27, 11), (28, 28, 10), (29, 29, 9), (30, 30, 8), (31, 31, 7), (32, 32, 6), (33, 33, 5), (34, 34, 4), (35, 35, 3), (36, 36, 2), (37, 37, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_37_29 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_37_29 : (CJ0.blockMatrix source 37 ((29 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_37_29) (Fast.bands [(9, 9, 1), (10, 10, 2), (11, 11, 3), (12, 12, 4), (13, 13, 5), (14, 14, 6), (15, 15, 7), (16, 16, 8), (17, 17, 9), (18, 18, 10), (19, 19, 11), (20, 20, 12), (21, 21, 13), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 12), (27, 27, 11), (28, 28, 10), (29, 29, 9), (30, 30, 8), (31, 31, 7), (32, 32, 6), (33, 33, 5), (34, 34, 4), (35, 35, 3), (36, 36, 2), (37, 37, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_37 (u : ℕ) : ℕ :=
  match u with
  | 28 => 208
  | 29 => 195
  | u => nominal 37 u

private theorem bound_37 (u : ℕ) :
    (CJ0.blockMatrix source 37 ((u : ℤ)-28)).rank ≤ allowance_37 u := by
  unfold allowance_37
  split
  · exact cell_37_28
  · exact cell_37_29
  · exact (block_rank_le 37 _).trans (rank_le_nominal 37 _)

theorem grade_37 : (∑ u ∈ Finset.range (93-37), (CJ0.blockMatrix source 37 ((u : ℤ)-28)).rank) ≤ 6188 := by
  refine (Finset.sum_le_sum fun u _ => bound_37 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_37)]
  decide +kernel

private def matrix_38_27 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_38_27 : (CJ0.blockMatrix source 38 ((27 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_38_27) (Fast.bands [(10, 10, 1), (11, 11, 2), (12, 12, 3), (13, 13, 4), (14, 14, 5), (15, 15, 6), (16, 16, 7), (17, 17, 8), (18, 18, 9), (19, 19, 10), (20, 20, 11), (21, 21, 12), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 12), (28, 28, 11), (29, 29, 10), (30, 30, 9), (31, 31, 8), (32, 32, 7), (33, 33, 6), (34, 34, 5), (35, 35, 4), (36, 36, 3), (37, 37, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_38_28 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_38_28 : (CJ0.blockMatrix source 38 ((28 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_38_28) (Fast.bands [(10, 10, 1), (11, 11, 2), (12, 12, 3), (13, 13, 4), (14, 14, 5), (15, 15, 6), (16, 16, 7), (17, 17, 8), (18, 18, 9), (19, 19, 10), (20, 20, 11), (21, 21, 12), (22, 22, 13), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 12), (28, 28, 11), (29, 29, 10), (30, 30, 9), (31, 31, 8), (32, 32, 7), (33, 33, 6), (34, 34, 5), (35, 35, 4), (36, 36, 3), (37, 37, 2), (38, 38, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_38 (u : ℕ) : ℕ :=
  match u with
  | 27 => 208
  | 28 => 195
  | u => nominal 38 u

private theorem bound_38 (u : ℕ) :
    (CJ0.blockMatrix source 38 ((u : ℤ)-28)).rank ≤ allowance_38 u := by
  unfold allowance_38
  split
  · exact cell_38_27
  · exact cell_38_28
  · exact (block_rank_le 38 _).trans (rank_le_nominal 38 _)

theorem grade_38 : (∑ u ∈ Finset.range (93-38), (CJ0.blockMatrix source 38 ((u : ℤ)-28)).rank) ≤ 5968 := by
  refine (Finset.sum_le_sum fun u _ => bound_38 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_38)]
  decide +kernel

private def matrix_39_26 : CJ1.Block where
  bank := .leftLow
  cap := 208
  free := [(13, 0), (13, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_39_26 : (CJ0.blockMatrix source 39 ((26 : ℤ)-28)).rank ≤ 208 :=
  Fast.cell (z := matrix_39_26) (Fast.bands [(11, 11, 1), (12, 12, 2), (13, 13, 3), (14, 14, 4), (15, 15, 5), (16, 16, 6), (17, 17, 7), (18, 18, 8), (19, 19, 9), (20, 20, 10), (21, 21, 11), (22, 22, 12), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 12), (29, 29, 11), (30, 30, 10), (31, 31, 9), (32, 32, 8), (33, 33, 7), (34, 34, 6), (35, 35, 5), (36, 36, 4), (37, 37, 3), (38, 39, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_39_27 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_39_27 : (CJ0.blockMatrix source 39 ((27 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_39_27) (Fast.bands [(11, 11, 1), (12, 12, 2), (13, 13, 3), (14, 14, 4), (15, 15, 5), (16, 16, 6), (17, 17, 7), (18, 18, 8), (19, 19, 9), (20, 20, 10), (21, 21, 11), (22, 22, 12), (23, 23, 13), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 12), (29, 29, 11), (30, 30, 10), (31, 31, 9), (32, 32, 8), (33, 33, 7), (34, 34, 6), (35, 35, 5), (36, 36, 4), (37, 37, 3), (38, 38, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_39 (u : ℕ) : ℕ :=
  match u with
  | 26 => 208
  | 27 => 195
  | u => nominal 39 u

private theorem bound_39 (u : ℕ) :
    (CJ0.blockMatrix source 39 ((u : ℤ)-28)).rank ≤ allowance_39 u := by
  unfold allowance_39
  split
  · exact cell_39_26
  · exact cell_39_27
  · exact (block_rank_le 39 _).trans (rank_le_nominal 39 _)

theorem grade_39 : (∑ u ∈ Finset.range (93-39), (CJ0.blockMatrix source 39 ((u : ℤ)-28)).rank) ≤ 5749 := by
  refine (Finset.sum_le_sum fun u _ => bound_39 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_39)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_40_25 : CJ1.Block where
  bank := .leftLow
  cap := 207
  free := [(12, 3), (13, 0), (13, 1)]
  vectors := [
    [[2051214693, 1240726746, 1646380471, 580207755, 282728382, 1496411711, 772791895, 793283249, 1209604461, 1901308437, 1039310958, 708512954, 528800930, 39779787, 1745161817, 891013167, 82309059, 1109202986, 2004305628, 1324798291, 2004305628, 1109202986, 82309059, 891013167, 1888574750, 1057601860, 528800930, 708512954], [2051214693, 1320218486, 326161985, 254045770, 28682612, 1467729099, 1435769229, 1488220453, 1852090441, 49217996, 990092962, 1849126425, 1843773558, 103807989, 1641353828, 1380365772, 832649720, 276553266, 1727752362, 1727752362, 276553266, 832649720, 1380365772, 1641353828, 247220922, 810380938], [2051214693, 1399710226, 1057158192, 1327594011, 831795034, 635934065, 799835164, 688385289, 1163705152, 1016219277, 2104580118, 698447187, 922421698, 1312092724, 329261104, 1051104668, 1912251485, 495008214, 1232744148, 495008214, 1912251485, 1051104668, 329261104, 1312092724], [2051214693, 1479201966, 1708662659, 1749637785, 1212863682, 1553776816, 1376764781, 1442326941, 1852084644, 1294841066, 1684148192, 922100755, 320943, 1311771781, 1148195756, 2033615345, 2009342573, 616372074, 616372074, 2009342573, 2033615345, 1148195756], [2051214693, 1558693706, 149968953, 1599668832, 1743901283, 1940581966, 1566889248, 2006144126, 1976646951, 113111515, 1348132004, 1704675184, 426352192, 885419589, 262776167, 1770839178, 238503395, 377868679, 238503395, 1770839178], [2051214693, 1638185446, 642489940, 957178892, 786722391, 1153859575, 413029673, 1593114453, 1098958158, 921955117, 426176887, 1278498297, 1278560328, 1737565694, 655916906, 1114922272, 1254287556, 1254287556], [2051214693, 1717677186, 1055519187, 2032366138, 885062686, 268796889, 144232784, 2084815589, 921944329, 10788, 426166099, 852332198, 426228130, 1311337564, 1475285775, 1770342930], [2051214693, 1797168926, 1389056694, 643309444, 241753242, 27043647, 673631317, 1188279599, 1864371163, 266346058, 159820041, 692512157, 1864422406, 1577621591], [2051214693, 1876660666, 1643102461, 1130913416, 1241546259, 1393154261, 1188278816, 783, 1864370380, 532682111, 1757844363, 1065374227], [2051214693, 1956152406, 1817656488, 1443963361, 195041598, 975207990, 213070826, 1917636390, 2077440423, 585948121], [2051214693, 2035644146, 1912718775, 1979917979, 122925379, 852282611, 1491494648, 426141742], [2051214693, 2115135886, 36058109, 1720955197, 532676615, 319605996], [2051214693, 222904673, 1720955196, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1]]
  ]
private theorem cell_40_25 : (CJ0.blockMatrix source 40 ((25 : ℤ)-28)).rank ≤ 207 :=
  Fast.cell (z := matrix_40_25) (Fast.bands [(12, 12, 1), (13, 13, 2), (14, 14, 3), (15, 15, 4), (16, 16, 5), (17, 17, 6), (18, 18, 7), (19, 19, 8), (20, 20, 9), (21, 21, 10), (22, 22, 11), (23, 23, 12), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 12), (30, 30, 11), (31, 31, 10), (32, 32, 9), (33, 33, 8), (34, 34, 7), (35, 35, 6), (36, 36, 5), (37, 37, 4), (38, 39, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_40_26 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_40_26 : (CJ0.blockMatrix source 40 ((26 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_40_26) (Fast.bands [(12, 12, 1), (13, 13, 2), (14, 14, 3), (15, 15, 4), (16, 16, 5), (17, 17, 6), (18, 18, 7), (19, 19, 8), (20, 20, 9), (21, 21, 10), (22, 22, 11), (23, 23, 12), (24, 24, 13), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 12), (30, 30, 11), (31, 31, 10), (32, 32, 9), (33, 33, 8), (34, 34, 7), (35, 35, 6), (36, 36, 5), (37, 37, 4), (38, 38, 3), (39, 40, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_40 (u : ℕ) : ℕ :=
  match u with
  | 25 => 207
  | 26 => 195
  | u => nominal 40 u

private theorem bound_40 (u : ℕ) :
    (CJ0.blockMatrix source 40 ((u : ℤ)-28)).rank ≤ allowance_40 u := by
  unfold allowance_40
  split
  · exact cell_40_25
  · exact cell_40_26
  · exact (block_rank_le 40 _).trans (rank_le_nominal 40 _)

theorem grade_40 : (∑ u ∈ Finset.range (93-40), (CJ0.blockMatrix source 40 ((u : ℤ)-28)).rank) ≤ 5531 := by
  refine (Finset.sum_le_sum fun u _ => bound_40 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_40)]
  decide +kernel

private def matrix_41_24 : CJ1.Block where
  bank := .leftLow
  cap := 206
  free := [(12, 2), (12, 3), (13, 0), (13, 1)]
  vectors := [
    [[873589637, 490062460, 1704564793, 1917631642, 2066749619, 1853475879, 1404966216, 2124790688, 403188196, 1712688898, 540142113, 1284534224, 1188068617, 331903679, 864661721, 827903387, 1833059693, 1206909469, 1584191046, 662054943, 1466314923, 1332089354, 282032680, 1190987271, 581942230, 1295092718, 2014017565, 1518876175], [95881789, 1448880357, 63920887, 1747175783, 1544733007, 1576532815, 1618331420, 2041031196, 1986095297, 1223686267, 99185018, 201084765, 676164896, 125002243, 1014478384, 1513237852, 1858049596, 1875701933, 1569110765, 953565830, 908884720, 1961432389, 20413140, 1445393037, 362213438, 1996365974], [1448880374, 1832407517, 468755153, 1065350308, 1917612192, 1619187506, 1959481483, 1786490505, 2118602297, 813885564, 489933465, 1826279842, 1345869415, 1013824793, 171486965, 740023929, 1127273947, 1135315333, 1907529737, 1563629873, 1485209560, 2005202304, 316750643, 1232627926], [671172526, 1640643940, 585944047, 639209538, 426122437, 1874905736, 1363072649, 849861746, 630587733, 399545810, 407601160, 1746406279, 1767719900, 1443246527, 963345044, 1201260187, 641387171, 165442098, 1413601575, 865401709, 2044389153, 65211324], [2024171111, 873589626, 213070458, 85226320, 1960235093, 1107878767, 340482660, 850534198, 931452038, 1409396932, 165339999, 741658106, 1903020299, 860409357, 1017857164, 693062848, 154037909, 1607910972, 11404189, 1363657345], [1246463263, 1661951008, 1278423708, 2130704893, 255673328, 1619270435, 170142440, 1703323088, 1519263152, 200821731, 820966088, 355542457, 1989585908, 1879604945, 1305805066, 1990777626, 26866891, 1313944256], [468755415, 1875021653, 1448880253, 1960248723, 1704556516, 1534059870, 596373267, 1618470828, 210218079, 2122572281, 1684285864, 381627841, 339694885, 1555541872, 1902184229, 540192206], [1821754000, 1512801561, 522022982, 2130705534, 159796667, 276957036, 1981400381, 1277832730, 1862461687, 1592709318, 1744869879, 824542310, 320517911, 445290437], [1044046152, 575290732, 426141217, 1917635143, 745742816, 213046691, 1278317929, 2130312845, 531427136, 1594602612, 1270240170, 622113585], [266338304, 1193195599, 958817847, 1576722326, 362217161, 2130690756, 639143052, 2130451958, 691677740, 1276249173], [1619336889, 1235809729, 1917635761, 937510572, 2130704679, 1704555646, 852240149, 2130547664], [841629041, 703133122, 980124947, 2130706317, 532675760, 213065624], [63921193, 1022739088, 1]],
    [[542510638, 1214502669, 1193195642, 2002864511, 63925179, 191790300, 1150727037, 682488622, 1025310465, 1627976506, 1133397161, 1174150071, 494336621, 231781736, 808715176, 1431774913, 898247172, 214785288, 1407816189, 518190231, 428828011, 252101692, 1738020331, 732843393, 985613612, 2001434144, 239375447, 1878051181], [1575903258, 1652116990, 1693092146, 1268590221, 553167435, 1865208908, 1927582482, 715104581, 1801507347, 1317341644, 1859792042, 844191700, 1313487056, 2053108362, 855777813, 1807599961, 1050439449, 1961272680, 423533566, 1071646722, 23401697, 57785800, 781130959, 2051883433, 2111977492, 8036623], [478589445, 22946071, 711328177, 344191365, 49172793, 2071719002, 111538513, 177383043, 1410902359, 1610533715, 588900422, 2051914685, 277233568, 1764320846, 1203181914, 1855002394, 2035351379, 2013640251, 1560577288, 1598788384, 1264527637, 43842510, 718306963, 1322022522], [1511982065, 588402778, 1348081595, 1819295761, 1639007063, 1540677661, 1979983029, 754214111, 17358639, 1805892682, 708740160, 232301548, 40759761, 1716179396, 1606109154, 1511077384, 2102004175, 421624846, 1648941212, 1527577352, 999134429, 1163814717], [414668252, 1217780678, 311410961, 2019254314, 386806833, 1494782466, 1422704669, 950819433, 1069312472, 1937708581, 644578097, 864716822, 25583742, 833673162, 1617758687, 310180146, 821986327, 1079464991, 1730344952, 214093849], [1448060872, 1911079771, 701494135, 1658673181, 1284981167, 124571855, 190159931, 1357235943, 1040420619, 1919014712, 1708089586, 1712507272, 868150103, 814939800, 798724841, 2063117233, 1629488763, 189889464], [350747059, 537593624, 1357096111, 1580000905, 983403942, 2038927655, 537618950, 144330125, 1917957488, 916980, 428426185, 857294678, 862009034, 2081900331, 845173765, 1641256141], [1384139679, 1358735103, 1116981883, 622821982, 1479202680, 208157564, 1112902070, 852349405, 266553727, 533277365, 2078901153, 429267649, 1763727303, 1116156675], [286825866, 113091342, 950622878, 2015976160, 368776617, 2081539004, 852294595, 44631, 1598171352, 533064302, 924462, 1493423267], [1320218486, 1062075207, 1827490523, 593319841, 706411468, 1704566937, 639219786, 28971, 159894078, 1278670383], [222904673, 2074980265, 455643379, 1461992444, 203, 1278424956, 1278428736, 1704583321], [1256297293, 1021100083, 619543872, 14, 1598029926, 1917636381], [158983480, 1907801760, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10], [0, 0, 0, 0, 0, 0, 0, 0, 9], [0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 7], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 5], [0, 0, 0, 4], [0, 0, 3], [0, 2], [1]],
    [[1257116796, 1640643973, 426141640, 213074791, 63956814, 277230554, 725740217, 5915745, 1727518237, 418017535, 1590564320, 846172209, 942637816, 1798802754, 1266044713, 1302803046, 297646740, 923796964, 546515387, 1468651490, 664391510, 798617079, 1848673753, 939719162, 1548764203, 835613715, 116688868, 611830258], [2034824644, 681826076, 2066785546, 383530650, 585973426, 554173618, 512375013, 89675237, 144611136, 907020166, 2031521415, 1929621668, 1454541537, 2005704191, 1116228049, 617468581, 272656837, 255004500, 561595668, 1177140603, 1221821713, 169274044, 2110293293, 685313396, 1768492995, 134340459], [681826059, 298298916, 1661951280, 1065356125, 213094241, 511518927, 171224950, 344215928, 12104136, 1316820869, 1640772968, 304426591, 784837019, 1116881640, 1959219468, 1390682504, 1003432486, 995391100, 223176696, 567076560, 645496873, 125504129, 1813955790, 898078507], [1459533907, 490062493, 1544762386, 1491496895, 1704583996, 255800697, 767633784, 1280844687, 1500118700, 1731160623, 1723105273, 384300155, 362986533, 687459906, 1167361389, 929446246, 1489319262, 1965264335, 717104858, 1265304724, 86317280, 2065495109], [106535322, 1257116807, 1917635975, 2045480113, 170471340, 1022827666, 1790223773, 1280172235, 1199254395, 721309501, 1965366435, 1389048327, 227686134, 1270297076, 1112849269, 1437643585, 1976668524, 522795461, 2119302244, 767049088], [884243170, 468755425, 852282725, 1540, 1875033105, 511435998, 1960563993, 427383345, 611443281, 1929884703, 1309740345, 1775163976, 141120525, 251101488, 824901367, 139928807, 2103839542, 816762177], [1661951018, 255684780, 681826180, 170457710, 426149917, 596646563, 1534333166, 512235605, 1920488355, 8134152, 446420569, 1749078592, 1791011548, 575164561, 228522204, 1590514227], [308952433, 617904872, 1608683451, 899, 1970909766, 1853749397, 149306052, 852873704, 268244746, 537997115, 385836554, 1306164123, 1810188522, 1685415996], [1086660281, 1555415701, 1704565216, 213071290, 1384963617, 1917659742, 852388505, 393588, 1599279297, 536103821, 860466263, 1508592848], [1864368129, 937510834, 1171888586, 553984107, 1768489272, 15678, 1491563381, 254475, 1439028693, 854457260], [511369544, 894896704, 213070672, 1193195861, 1755, 426150787, 1278466284, 158769], [1289077392, 1427573311, 1150581486, 117, 1598030673, 1917640809], [2066785240, 1107967345], [0, 1]]
  ]
private theorem cell_41_24 : (CJ0.blockMatrix source 41 ((24 : ℤ)-28)).rank ≤ 206 :=
  Fast.cell (z := matrix_41_24) (Fast.bands [(13, 13, 1), (14, 14, 2), (15, 15, 3), (16, 16, 4), (17, 17, 5), (18, 18, 6), (19, 19, 7), (20, 20, 8), (21, 21, 9), (22, 22, 10), (23, 23, 11), (24, 24, 12), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 13), (30, 30, 12), (31, 31, 11), (32, 32, 10), (33, 33, 9), (34, 34, 8), (35, 35, 7), (36, 36, 6), (37, 37, 5), (38, 39, 3), (39, 41, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_41_25 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_41_25 : (CJ0.blockMatrix source 41 ((25 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_41_25) (Fast.bands [(13, 13, 1), (14, 14, 2), (15, 15, 3), (16, 16, 4), (17, 17, 5), (18, 18, 6), (19, 19, 7), (20, 20, 8), (21, 21, 9), (22, 22, 10), (23, 23, 11), (24, 24, 12), (25, 25, 13), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 13), (30, 30, 12), (31, 31, 11), (32, 32, 10), (33, 33, 9), (34, 34, 8), (35, 35, 7), (36, 36, 6), (37, 37, 5), (38, 38, 4), (39, 40, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_41 (u : ℕ) : ℕ :=
  match u with
  | 24 => 206
  | 25 => 195
  | u => nominal 41 u

private theorem bound_41 (u : ℕ) :
    (CJ0.blockMatrix source 41 ((u : ℤ)-28)).rank ≤ allowance_41 u := by
  unfold allowance_41
  split
  · exact cell_41_24
  · exact cell_41_25
  · exact (block_rank_le 41 _).trans (rank_le_nominal 41 _)

theorem grade_41 : (∑ u ∈ Finset.range (93-41), (CJ0.blockMatrix source 41 ((u : ℤ)-28)).rank) ≤ 5315 := by
  refine (Finset.sum_le_sum fun u _ => bound_41 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_41)]
  decide +kernel

private def matrix_42_23 : CJ1.Block where
  bank := .leftLow
  cap := 204
  free := [(11, 5), (12, 1), (12, 2), (12, 3), (13, 0), (13, 1)]
  vectors := [
    [[1609508242, 1943517176, 696240690, 1579311797, 2105749069, 663352990, 822893805, 129453121, 258209144, 1600322283, 795892248, 866425310, 1014974950, 1590778086, 24062833, 915700341, 917182265, 614563978, 1529523357, 2038309236, 9866494, 1836103382, 211755776, 920407629, 614171704, 1951715752, 1791074830, 1039252405], [1830500294, 2118595559, 524194511, 975939083, 969677318, 309338676, 1768995218, 1360132896, 134622985, 615873411, 59300841, 887243467, 631162202, 1966477322, 1593071904, 1570276373, 447193367, 588586669, 11884467, 824190175, 387330531, 1869988909, 1572760775, 1595294790, 423656874, 1888594369], [2051492346, 1851689838, 965173861, 1900330697, 1281061344, 1693638479, 796142114, 712173967, 510812570, 297577835, 1579194449, 1310911248, 818843875, 655901964, 702974950, 1218437916, 2108612866, 282745312, 1258728291, 1095051020, 1095051020, 1524088871, 399808397, 961291403], [141777965, 1142800013, 551448463, 378666661, 1953618546, 1354157217, 679339421, 1074369640, 1613977821, 959994983, 1990776234, 818738475, 94860, 164086161, 796414742, 515633714, 117813161, 1312163218, 328923142, 1913358945, 1967938950, 1780466894], [362770017, 2122632517, 2076700906, 75984521, 1154839122, 405543849, 1304924342, 1910558055, 1870548333, 1250205398, 818706855, 1420499062, 1420530682, 1803018951, 452871138, 827604202, 1311614208, 1257081261, 328374132, 1475683629], [583762069, 529774484, 1942494480, 1642647182, 1672359195, 1040656019, 1118632161, 2078674813, 814031133, 311386966, 710243207, 1927799979, 1116121463, 2122970200, 484010006, 1085033187, 1506547279, 1857806408], [804754121, 625638780, 811805341, 583636475, 1365388908, 1706072288, 366824967, 276397255, 1731855648, 1521935115, 710240479, 913171237, 22816, 1631241073, 1498584312, 1943485353], [1025746173, 279518972, 1478316078, 42791755, 661791983, 1605184219, 1869470430, 1123081850, 1217546976, 507312325, 1521936355, 2029251284, 1521947019, 327825122], [1246738225, 1622121493, 343589981, 149277736, 1532339548, 418677405, 818695106, 1521933255, 1217546821, 101463023, 1927784014, 101466557], [1467730277, 392033477, 201309639, 148290924, 1098590838, 818695086, 15, 608773323, 913160082, 1826320309], [1688722329, 850667790, 1714451208, 1778504275, 818695083, 2, 9, 1826319834], [1909714381, 867317999, 621601822, 1333003532, 808198992, 1]],
    [[1473389047, 1632152908, 732291909, 2106641274, 72128749, 1748083022, 433879344, 1656681691, 632486245, 526154299, 1433523950, 1382173963, 239632946, 360838242, 871593777, 373008892, 585800054, 1846680949, 263183327, 1607685260, 1633874798, 23594972, 578291297, 867941100, 1589973058, 1698930970, 441900489, 1884125515], [1461580893, 1319892095, 2031141809, 605179607, 905742250, 1997674367, 700271, 1518871168, 1828562926, 60303347, 880118234, 1105237907, 1976751700, 548731196, 770716521, 1194278013, 1493520337, 1557543828, 620612552, 302084317, 1325352137, 2087737341, 1091438743, 1831223295, 568115653, 994143755], [1716111048, 1563924364, 593142586, 1481180046, 1791544186, 1127026063, 1657475539, 1242591852, 1001888641, 464157603, 1886982721, 355685020, 1466637263, 2012735139, 1997904368, 1254190518, 1285408242, 1859814077, 1780602181, 507476603, 1958046156, 1823356420, 1636599261, 492395169], [106273079, 1565234788, 1975973682, 423360149, 686561056, 2044566451, 800521880, 668435438, 1703095643, 206727001, 1398759853, 840661398, 525056309, 1062854202, 994654824, 1045819350, 582502785, 1737624029, 1818017260, 1114240261, 477973473, 1930444081], [893479852, 524808440, 551105795, 1690496758, 757837862, 1130412967, 1020593734, 680654410, 382429245, 685725787, 770900551, 1159650740, 847822065, 701005410, 261042745, 2128682858, 1272343631, 2025927238, 1695291921, 465543287], [1947024934, 1905043259, 810865209, 533097878, 202540271, 794913800, 1714523045, 661633627, 2086990657, 2104936301, 2060983933, 1998441393, 1292463450, 245618850, 1006728753, 138583011, 1568318239, 347067474], [1136201892, 645511452, 322782330, 1837083917, 978076443, 1333652946, 357315307, 3542252, 1101824059, 1366262793, 1910381009, 270463008, 122007825, 1423420399, 1573052388, 481020188], [591717159, 208610958, 383123851, 414753132, 220229164, 577117097, 1444549357, 97946904, 1984154288, 1792983634, 470090440, 841874575, 1488999139, 829863398], [313570735, 1926033283, 1755479886, 1779169302, 571307645, 1672211139, 1133737944, 1282394201, 724076509, 863830147, 44161480, 602268786], [301762620, 737350634, 409351104, 304420741, 1390981974, 1119317109, 1605401556, 1477159184, 2017742585, 1512112860], [556292814, 104960950, 304387327, 1112593569, 585225532, 1065821509, 535314227, 621343078], [1077161317, 1360555737, 375234914, 1246408750, 734719195], [1864368129, 1]],
    [[523649924, 560489592, 1778638433, 2007358217, 2098816336, 108181538, 604853037, 722981052, 2054643444, 327739968, 1237892070, 85577768, 918878044, 784533789, 1321285493, 940304111, 1829707959, 104067098, 171276466, 957255659, 1737464716, 774109, 2072758898, 277624126, 167186760, 2053957284, 721186998, 1467544036], [1806377189, 1687560147, 26847231, 1209735329, 4213389, 1118060881, 1867588687, 604943811, 1296693975, 632429556, 1163811538, 1457722236, 1041463384, 390129359, 1299581801, 1210046844, 794035656, 77418864, 1839472506, 1974616377, 1148463017, 1742034969, 592247197, 1675212902, 1918891704, 1168049003], [425721412, 1314529363, 1791455362, 1960480760, 476062730, 1354184471, 49847150, 631237980, 413613763, 2001434128, 2008880823, 1107668742, 1941070164, 1747869726, 166223610, 2084122179, 1951263939, 1988308033, 1581806959, 1462997005, 1977461536, 447787732, 1136958400, 1933205773], [643095459, 1039427067, 1865142355, 991743621, 1020204724, 1640743411, 898978505, 1574895504, 988000999, 593813129, 1790172032, 1182147393, 275708760, 2016225725, 741887977, 1616098551, 1323058005, 1201687998, 1367207389, 330001712, 1269285882, 630626974], [327792897, 329576653, 367353817, 558295984, 2063853393, 1412206770, 140321071, 488919981, 1449694624, 461430858, 1182034171, 1796897588, 48960131, 245193574, 1635968352, 1984157825, 1996560181, 1725820420, 1781577804, 1642588828], [1610520159, 783007948, 613595000, 980060374, 1650347592, 1030443355, 624718632, 1661914811, 745250871, 940943074, 930906660, 1827807191, 694079079, 1318360805, 1206234719, 1115454820, 1260778099, 665606637], [229864379, 1867044346, 592605069, 1707462993, 1320110947, 1732245638, 515427469, 91099165, 1422262900, 2085001900, 1182427283, 1304611721, 1033817054, 146910165, 1732008612, 754708257], [447238423, 918302808, 1489182834, 256080511, 1870756225, 1609226029, 370080204, 757009997, 1989486342, 1855160397, 1468910271, 953168683, 2099720265, 529884088], [131935858, 1665519594, 1292067451, 1794819022, 1780572734, 16283638, 925416948, 294436853, 2019372822, 195025502, 1435726641, 432096928], [1414663117, 1445311665, 1186057721, 1034909371, 724192170, 927627663, 1064223640, 756158510, 1656403064, 95190184], [34007334, 1855708848, 1290599224, 1857806889, 288632148, 852211133, 1064948689, 363330906], [251381375, 233328104, 1264778996, 729478641, 1910289680], [2066785240, 0, 1]],
    [[1082756545, 1931523017, 767510759, 1755174803, 1051286951, 955335163, 1504405905, 1617294015, 1787004731, 585812713, 74079770, 1175840008, 1511957283, 1387255639, 1438976346, 230784579, 1490550157, 636884478, 466170991, 247193909, 719749995, 1604475762, 1128107606, 488688124, 334092358, 1608334028, 532725342, 1404296557], [231277326, 61719779, 45392816, 1242476701, 1046656375, 1401244236, 322158834, 1078856925, 2001204975, 1475399791, 94766193, 1857289638, 186860501, 1429032805, 933107207, 246813171, 149156617, 447660956, 1660655948, 2127523123, 727863116, 1073755899, 493773277, 1039061479, 1823867007, 1131469927], [1254150, 1848022544, 1608857910, 1081592247, 1086630772, 685627976, 1615301102, 1530268009, 763896013, 472317510, 1368312284, 62482467, 147849060, 1582633286, 130367096, 517684639, 38177541, 320939972, 252476320, 469381347, 1440895099, 1010293096, 834354938, 2124967749], [392687017, 1164650317, 1039100251, 806793632, 2057575285, 62284495, 1387387201, 955031633, 1776477433, 1818748816, 2028728716, 550227373, 1400800782, 872323458, 1574817267, 1424076138, 437498164, 823949964, 253226904, 1883688403, 1338123464, 1496056568], [1405575927, 408647835, 1907463173, 1227563498, 989754303, 347031074, 1020752832, 56021594, 371022958, 317017501, 78265672, 372388740, 823305750, 983280944, 2032045701, 510061805, 191956870, 339861115, 589353434, 232506831], [909214447, 1977059835, 860494103, 344740941, 827086037, 612383133, 716845412, 1283327697, 2042721565, 1725624015, 1794550477, 1436539811, 599155020, 129882014, 1500327592, 572816606, 2097931436, 1379066015], [1034309010, 1874811755, 404183159, 2050906112, 1819554112, 393078709, 1162736919, 150854257, 1698992008, 1541297653, 52477575, 187502187, 699303565, 1033864140, 611691249, 1402551733], [1780859616, 368241899, 381137418, 1392994055, 106753371, 874697271, 929684324, 1617602909, 2020160690, 962239150, 1977960166, 254569239, 1090282599, 643574533], [1018159832, 1985101437, 101287349, 1795505040, 2015395623, 1862034586, 1844997257, 1522482367, 953155375, 462628433, 488362738, 1775125635], [876916091, 599609374, 472593246, 323118401, 131203220, 1844875346, 1598092026, 1141715190, 381462748, 231443376], [1357128393, 739516880, 1870338795, 104960971, 886045559, 213074552, 532698872, 548002671], [328090305, 540455826, 1603277867, 224791259, 1395980011], [2051214693, 0, 0, 1]],
    [[1314634772, 997107050, 666122615, 48130318, 1986448935, 765246822, 1262947745, 948049484, 865733943, 1078397835, 1394364966, 1497064940, 1651440541, 1409029963, 387518879, 1384688649, 959106325, 568050968, 1604339779, 1046042346, 993663270, 2083516489, 974123839, 394824233, 1081466750, 863550926, 1246905455, 493161836], [1338251080, 1621628676, 199129248, 920347219, 319221933, 266064132, 2129305891, 1223670530, 604287014, 2010099739, 370469965, 2050937052, 307909479, 1033244041, 589273391, 1872856840, 1274372192, 1146325210, 889481329, 1526537799, 1610708592, 85938184, 2078535380, 598966276, 994475127, 142418923], [829190770, 1133564138, 944421261, 1299052774, 678324494, 2007360740, 946461788, 1776229162, 126929151, 1202391227, 487447424, 1419336405, 1328138340, 235942588, 265604130, 1753031830, 1690596382, 541784712, 700208504, 1115753227, 345320554, 614700026, 988214344, 1145916095], [1918160275, 1130943290, 309465502, 1283986135, 757584321, 172279964, 529662673, 793835557, 855221580, 1717252431, 1463893171, 449383637, 1080593815, 4998029, 141396785, 39067733, 965700863, 786164808, 625378346, 2032932344, 1174759487, 400524704], [343746729, 1081089553, 1028494843, 880419350, 615030709, 2000586932, 89518965, 769397613, 1365847943, 759254869, 588905331, 1942111386, 435062303, 728695613, 1608620943, 4047150, 1716725604, 209558390, 870829024, 1199619859], [367362998, 451326348, 508976015, 1064510677, 1725625891, 540878833, 832366776, 807439179, 87431561, 51540264, 139445000, 264530080, 1676485966, 1639468733, 117248927, 1853540411, 1124776388, 1436571485], [1989009082, 839683529, 1485141773, 587245032, 174553547, 1594106974, 1416075819, 2123621937, 2057764748, 1528887280, 440650848, 1589780417, 1886690783, 1414572068, 1115308090, 1168666057], [947272115, 1713484517, 1364458731, 1301200169, 1690248105, 976472239, 1372314159, 1934812625, 293104290, 675445598, 1190525553, 446957283, 1283414588, 470979637], [1503564963, 409346300, 750453094, 703074262, 988091143, 916990594, 1993936978, 1696624464, 682553415, 403046139, 2042383473, 926168861], [1527181193, 656005165, 1312004225, 1521864951, 1479448923, 2022778648, 1050609754, 1307094498, 225927696, 1237187146], [1018120805, 1920784533, 1521931779, 2036225732, 960255369, 2129769848, 1060077979, 888020277], [2107090232, 1540301392, 1380236608, 1768595366, 661268043], [532676608], [1]],
    [[1607056509, 1570216841, 352068000, 123348216, 31890097, 2022524895, 1525853396, 1407725381, 76062989, 1802966465, 892814363, 2045128665, 1211828389, 1346172644, 809420941, 1190402322, 300998474, 2026639335, 1959429967, 1173450774, 393241717, 2129932324, 57947535, 1853082307, 1963519673, 76749149, 1409519435, 663162397], [324329244, 443146286, 2103859202, 920971104, 2126493044, 1012645552, 263117746, 1525762622, 834012458, 1498276877, 966894895, 672984197, 1089243049, 1740577075, 831124632, 920659589, 1336670777, 2053287569, 291233927, 156090056, 982243416, 388671464, 1538459236, 455493531, 211814729, 962657430], [1704985021, 816177070, 339251071, 170225673, 1654643703, 776521962, 2080859283, 1499468453, 1717092670, 129272305, 121825610, 1023037691, 189636270, 382836707, 1964482823, 46584254, 179442494, 142398400, 548899474, 667709428, 153244897, 1682918701, 993748033, 197500660], [1487610974, 1091279366, 265564078, 1138962812, 1110501709, 489963022, 1231727928, 555810929, 1142705434, 1536893304, 340534401, 948559041, 1854997673, 114480708, 1388818456, 514607882, 807648428, 929018435, 763499044, 1800704721, 861420551, 1500079459], [1802913536, 1801129780, 1763352616, 1572410449, 66853040, 718499663, 1990385362, 1641786452, 681011809, 1669275575, 948672263, 333808845, 2081746302, 1885512859, 494738081, 146548608, 134146252, 404886013, 349128629, 488117605], [520186274, 1347698485, 1517111433, 1150646059, 480358841, 1100263078, 1505987801, 468791622, 1385455562, 1189763360, 1199799773, 302899242, 1436627354, 812345628, 924471714, 1015251613, 869928334, 1465099796], [1900842054, 263662087, 1538101364, 423243440, 810595486, 398460795, 1615278964, 2039607268, 708443534, 45704533, 948279150, 826094712, 1096889379, 1983796268, 398697821, 1375998176], [1683468010, 1212403625, 641523599, 1874625922, 259950208, 521480404, 1760626229, 1373696437, 141220091, 275546036, 661796162, 1177537750, 30986168, 1600822345], [1998770575, 465186839, 838638982, 335887411, 350133699, 2114422795, 1205289486, 1836269580, 111333611, 1935680931, 694979792, 1698609505], [716043316, 685394768, 944648712, 1095797062, 1406514263, 1203078771, 1066482793, 1374547923, 474303369, 2035516249], [2096699099, 274997585, 840107209, 272899544, 1842074286, 1278495300, 1065757744, 1767375527], [1879325058, 1897378329, 865927437, 1401227793, 220416753], [63921193], [0, 1]]
  ]
private theorem cell_42_23 : (CJ0.blockMatrix source 42 ((23 : ℤ)-28)).rank ≤ 204 :=
  Fast.cell (z := matrix_42_23) (Fast.bands [(14, 14, 1), (15, 15, 2), (16, 16, 3), (17, 17, 4), (18, 18, 5), (19, 19, 6), (20, 20, 7), (21, 21, 8), (22, 22, 9), (23, 23, 10), (24, 24, 11), (25, 25, 12), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 13), (30, 30, 13), (31, 31, 12), (32, 32, 11), (33, 33, 10), (34, 34, 9), (35, 35, 8), (36, 36, 7), (37, 37, 6), (38, 39, 4), (39, 41, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_42_24 : CJ1.Block where
  bank := .leftLow
  cap := 195
  free := [(13, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_42_24 : (CJ0.blockMatrix source 42 ((24 : ℤ)-28)).rank ≤ 195 :=
  Fast.cell (z := matrix_42_24) (Fast.bands [(14, 14, 1), (15, 15, 2), (16, 16, 3), (17, 17, 4), (18, 18, 5), (19, 19, 6), (20, 20, 7), (21, 21, 8), (22, 22, 9), (23, 23, 10), (24, 24, 11), (25, 25, 12), (26, 26, 13), (27, 27, 13), (28, 28, 13), (29, 29, 13), (30, 30, 13), (31, 31, 12), (32, 32, 11), (33, 33, 10), (34, 34, 9), (35, 35, 8), (36, 36, 7), (37, 37, 6), (38, 38, 5), (39, 40, 3), (40, 42, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_42 (u : ℕ) : ℕ :=
  match u with
  | 23 => 204
  | 24 => 195
  | u => nominal 42 u

private theorem bound_42 (u : ℕ) :
    (CJ0.blockMatrix source 42 ((u : ℤ)-28)).rank ≤ allowance_42 u := by
  unfold allowance_42
  split
  · exact cell_42_23
  · exact cell_42_24
  · exact (block_rank_le 42 _).trans (rank_le_nominal 42 _)

theorem grade_42 : (∑ u ∈ Finset.range (93-42), (CJ0.blockMatrix source 42 ((u : ℤ)-28)).rank) ≤ 5101 := by
  refine (Finset.sum_le_sum fun u _ => bound_42 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_42)]
  decide +kernel

private def matrix_43_22 : CJ1.Block where
  bank := .rightLow
  cap := 202
  free := [(22, 0), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 1, 6, 15, 20, 15, 6, 1], [0, 0, 6, 26, 36, 0, 2130706383, 2130706379, 2130706409, 2130706429], [0, 0, 15, 24, 2130706343, 2130706139, 2130706118, 2130706313, 24, 30, 6], [0, 20, 2130706373, 2130706073, 2130706083, 336, 840, 580, 150, 0, 2130706429], [0, 15, 2130706263, 2130706208, 960, 2240, 1386, 2130706118, 2130705733, 2130706163, 2130706403, 1], [6, 2130706259, 480, 2040, 420, 2130702527, 2130701813, 2130704633, 0, 150, 24], [1, 2130706349, 876, 150, 2130700883, 2130699377, 154, 4950, 3150, 700, 24, 2130706427], [2130706417, 540, 2130704039, 2130701753, 5760, 15576, 9350, 0, 2130704633, 2130705853, 2130706379], [120, 2130704333, 3276, 14430, 4785, 2130691913, 2130691583, 2130701483, 2130706118, 120, 15], [2130705873, 5460, 546, 2130683553, 2130683333, 0, 9350, 4620, 840, 50], [1820, 2130696605, 2130694421, 18590, 32670, 14520, 154, 2130705047, 2130706118, 2130706413], [2130702065, 12012, 26598, 0, 2130683333, 2130690857, 2130702527, 2130706097], [8008, 2130697853, 2130672971, 2130687843, 4785, 7056, 2240, 294, 15], [2130694993, 0, 26598, 22880, 5760, 2130706013, 2130706083, 2130706397], [12870, 8580, 2130694421, 2130692003, 2130700883, 2130705473, 2130706343, 2130706427], [2130694993, 2130694421, 546, 4680, 2040, 360, 26], [8008, 9828, 3276, 2130706283, 2130706208, 2130706409, 1], [2130702065, 2130700973, 2130704039, 2130705953, 2130706373, 2130706427], [1820, 2100, 876, 170, 15], [2130705873, 2130705893, 2130706259, 2130706413], [120, 84, 15], [2130706417, 2130706427], [1]],
    [[0, 0, 0, 16, 97, 245, 330, 250, 101, 17], [0, 0, 96, 423, 602, 30, 2130705633, 2130705544, 2130706031, 2130706365], [0, 0, 240, 405, 2130705028, 2130701660, 2130701183, 2130704338, 345, 495, 102], [0, 320, 2130705508, 2130700617, 2130700448, 5012, 13615, 9700, 2599, 20, 2130706365], [0, 240, 2130703748, 2130702588, 14940, 36575, 23947, 2130702338, 2130695093, 2130701878, 2130705908, 17], [96, 2130703670, 7330, 33060, 9240, 2130645162, 2130630203, 2130675113, 2130705733, 2445, 414], [16, 2130705096, 13757, 3835, 2130619033, 2130588567, 2130701890, 78045, 52500, 12250, 499, 2130706330], [2130706178, 8540, 2130669560, 2130628833, 84010, 250680, 160765, 6600, 2130678083, 2130696653, 2130705478], [1904, 2130673493, 47817, 231205, 93825, 2130485729, 2130463058, 2130619808, 2130699368, 1850, 261], [2130697593, 84700, 17927, 2130351143, 2130319453, 2130682233, 143825, 76670, 14770, 940], [28560, 2130556465, 2130503594, 269555, 523930, 254100, 13629, 2130685566, 2130701183, 2130706078], [2130638365, 177996, 428571, 37180, 2130356633, 2130450617, 2130636930, 2130699461, 2130706328], [123760, 2130589173, 2130184054, 2130381108, 49885, 107660, 37065, 5173, 275], [2130531401, 2130686413, 398541, 373230, 109100, 2130705929, 2130701568, 2130705871], [194480, 150150, 2130542984, 2130483418, 2130613253, 2130688643, 2130704608, 2130706316], [2130536263, 2130511381, 2130696150, 65000, 31510, 5960, 451], [116688, 153244, 59787, 2735, 2130704008, 2130706169, 23], [2130644553, 2130624533, 2130667310, 2130697483, 2130705173, 2130706313], [24752, 29960, 13267, 2745, 250, 2130706432], [2130699293, 2130699333, 2130704090, 2130706173, 5], [1360, 924, 135, 2130706423], [2130706297, 2130706405, 10], [0, 2130706428], [1]],
    [[0, 0, 0, 136, 832, 2121, 2884, 2206, 900, 153], [0, 0, 816, 3648, 5320, 504, 2130699653, 2130698685, 2130702869, 2130705821], [0, 0, 2040, 3600, 2130694781, 2130665385, 2130660173, 2130687173, 2566, 4320, 918], [0, 2720, 2130698833, 2130656633, 2130652617, 39488, 116760, 85740, 23776, 360, 2130705821], [0, 2040, 2130683873, 2130671983, 123504, 315840, 217448, 2130679973, 2130609413, 2130665823, 2130701573, 153], [816, 2130683105, 59736, 283544, 97776, 2130197561, 2130042385, 2130419801, 2130694085, 21004, 3780], [136, 2130695121, 115020, 42744, 2129976133, 2129669873, 2130610953, 649176, 461412, 112980, 5338, 2130705497], [2130704273, 71848, 2130403385, 2130029393, 650360, 2131296, 1449624, 112992, 2130472073, 2130619493, 2130697497], [16065, 2130431277, 374058, 1959780, 923075, 2128934729, 2128606445, 2129911793, 2130627998, 14760, 2404], [2130632177, 700780, 213948, 2127779093, 2127307333, 2130308585, 1160720, 668360, 136560, 9320], [238680, 2129483085, 2128919375, 2076672, 4425938, 2314488, 211596, 2130544249, 2130660569, 2130703097], [2130140945, 1415596, 3639168, 580008, 2127915733, 2128505465, 2130062489, 2130632737, 2130704417], [1021020, 2129841309, 2126389835, 2127769213, 211585, 856128, 319928, 47656, 2670], [2129274353, 2130414141, 3172884, 3183180, 1045600, 49728, 2130673337, 2130701985], [1575288, 1341340, 2129524967, 2128898393, 2129895633, 2130537377, 2130687473, 2130705225], [2129345073, 2129052781, 2130495833, 469248, 251392, 50736, 4040], [918918, 1258244, 545454, 60252, 2130696558, 2130705545, 276], [2130229073, 2130055237, 2130377573, 2130623693, 2130693573, 2130705209], [185640, 228452, 104058, 22320, 2050, 2130706409], [2130655025, 2130655813, 2130690161, 2130704873, 100], [9180, 5684, 486, 2130706277, 1], [2130705617, 2130706405, 108, 2130706429], [0, 2130706405, 6], [0, 2130706429], [1]],
    [[0, 0, 0, 816, 5032, 12936, 17745, 13699, 5643, 969], [0, 0, 4896, 22168, 33040, 4473, 2130665973, 2130658914, 2130684203, 2130702557], [0, 0, 12240, 22440, 2130638201, 2130457821, 2130419909, 2130582413, 13015, 26505, 5814], [0, 16320, 2130662233, 2130405953, 2130367661, 218456, 704400, 532500, 152665, 3420, 2130702557], [0, 12240, 2130572473, 2130490633, 720990, 1918378, 1381094, 2130598703, 2130123683, 2130452118, 2130674798, 969], [4896, 2130567305, 344976, 1712030, 689808, 2127730019, 2126644837, 2128871351, 2130591773, 126331, 24282], [816, 2130638841, 680040, 307788, 2126400373, 2124317057, 2129813387, 3789258, 2843064, 729960, 39349, 2130700448], [2130693513, 427168, 2128941821, 2126564009, 3555560, 12738960, 9126634, 1015872, 2129355461, 2130165053, 2130647628], [95760, 2129080746, 2080971, 11697855, 6177425, 2120705123, 2118012257, 2125623509, 2130120533, 80325, 15580], [2130265538, 4105948, 1580589, 2113675043, 2109836383, 2127271793, 6540204, 4068680, 882105, 64800], [1410864, 2123626245, 2119716776, 11321817, 26240390, 14631804, 1827980, 2129846497, 2130427829, 2130684373], [2127380825, 8012956, 21719529, 4779996, 2115063553, 2117494817, 2126572961, 2130174985, 2130686021], [5969040, 2126141769, 2105541488, 2112363680, 130735, 4726050, 1913898, 304990, 18246], [2122392413, 2128409229, 17893161, 18963230, 6818650, 609840, 2130567931, 2130683301], [9069840, 8284276, 2124641660, 2120426618, 2125827033, 2129609033, 2130572051, 2130697659], [2122946681, 2120884621, 2128901006, 2363088, 1382680, 294288, 24618], [5173168, 7284914, 3386097, 531669, 2815, 4446, 2300], [2128061063, 2127031957, 2128789784, 2130194111, 2130620523, 2130698033], [1007760, 1248044, 571365, 122595, 10750, 2130706133], [2130435113, 2130442837, 2130626252, 2130700973, 1000], [46512, 27104, 837, 2130705302, 25], [2130702557, 2130706405, 459, 2130706355], [0, 2130706405, 81, 2130706432], [0, 2130706405, 3], [0, 2130706430], [1]],
    [[0, 0, 0, 3876, 24072, 62356, 86240, 67165, 27930, 4845], [0, 0, 23256, 106488, 161840, 27888, 2130515683, 2130476343, 2130596993, 2130687053], [0, 0, 58140, 110160, 2130389961, 2129516601, 2129306594, 2130078533, 49780, 128250, 29070], [0, 77520, 2130502433, 2129272993, 2129029401, 952056, 3354680, 2607300, 771970, 22800, 2130687053], [0, 58140, 2130076073, 2129643933, 3334560, 9198658, 6890884, 2130437603, 2127949133, 2129451483, 2130543983, 4845], [23256, 2130049145, 1582496, 8168000, 3714060, 2116944013, 2111127049, 2121480281, 2129961353, 596410, 123120], [3876, 2130386561, 3187840, 1669928, 2110602683, 2099698225, 2125055557, 17425980, 13782174, 3706500, 225340, 2130676223], [2130645233, 2012528, 2122546601, 2110734169, 15405880, 60109680, 45078044, 6379824, 2124616601, 2128058333, 2130401103], [452200, 2123089761, 9223821, 55202810, 31914125, 2086102313, 2070328247, 2105252081, 2127363653, 329700, 79705], [2128631633, 19096378, 8660454, 2052172393, 2029979933, 2109962413, 28909584, 19411392, 4463480, 354550], [6613425, 2098129917, 2077594697, 49038002, 122729200, 72242280, 11169312, 2127245745, 2129389754, 2130591273], [2115186929, 36152716, 102389130, 27760616, 2061400933, 2068490081, 2110059121, 2127761113, 2130561521], [27713400, 2111432349, 2014465529, 2041247635, 2126661128, 20384560, 8903678, 1517508, 98446], [2092334033, 2117827749, 80248662, 88894520, 34259000, 4230660, 2130369901, 2130622729], [41570100, 40028716, 2105872481, 2084504043, 2107807683, 2125235393, 2129977941, 2130656157], [2095434833, 2084672445, 2120243019, 9399208, 5925600, 1302160, 112732], [23279256, 33444684, 16310970, 3093934, 264875, 71304, 14950], [2118949233, 2114183017, 2121917987, 2128282521, 2130282093, 2130663533], [4408950, 5472884, 2498088, 520150, 39000, 2130703833], [2129543633, 2129590117, 2130382415, 2130694473, 6500], [193800, 108500, 1188, 2130701727, 325], [2130690929, 2130706405, 810, 2130705705], [0, 2130706405, 432, 2130706407], [0, 2130706405, 54], [0, 2130706405, 1], [0, 2130706431], [1]],
    [[0, 0, 0, 15504, 96900, 252756, 352240, 276640, 116109, 20349], [0, 0, 93024, 430236, 665448, 137088, 2129950433, 2129770512, 2130253967, 2130625037], [0, 0, 232560, 453492, 2129469581, 2125918349, 2124965369, 2128045628, 148561, 520695, 122094], [0, 310080, 2129911853, 2124953633, 2123753501, 3477264, 13422465, 10710420, 3271135, 119700, 2130625037], [0, 232560, 2128206413, 2126325533, 12998880, 37061388, 28764582, 2130591143, 2119769633, 2125514778, 2130006188, 20349], [93024, 2128090133, 6131016, 32770560, 16420320, 2077161347, 2051516861, 2091925901, 2126905013, 2349445, 524286], [15504, 2129431229, 12600468, 7396428, 2051631233, 2004522599, 2102925911, 67230702, 55947024, 15736350, 1070251, 2130578354], [2130462245, 7991088, 2098847549, 2049888449, 56290290, 238399056, 186106734, 31424976, 2107871831, 2119886813, 2129375502], [1799280, 2100612761, 34619724, 219216465, 136392585, 1963323173, 1890006347, 2024427953, 2115102593, 1055880, 342475], [2122476393, 74960368, 38465307, 1825304063, 1723415033, 2032149953, 106852944, 77279664, 18810540, 1624700], [26142480, 2004042924, 1915622822, 179549487, 482433930, 297232650, 53693640, 2119598105, 2125575209, 2130201488], [2069598386, 138138028, 406002375, 127664316, 1872034283, 1885541249, 2045172089, 2117333633, 2129896946], [108636528, 2061548229, 1677899234, 1766645450, 2098711448, 73399032, 34318368, 6224358, 446166], [1981054073, 2073059949, 304500807, 349793730, 142213920, 21440160, 2130699251, 2130521549], [161164080, 161715736, 2044424666, 1955613008, 2041042733, 2108338283, 2127503351, 2130464687], [1994910773, 1949229501, 2083250180, 31549128, 21262710, 4686480, 400542], [88884432, 129618580, 65439621, 13928859, 1809975, 472644, 80730], [2086264217, 2067742077, 2096801858, 2121213251, 2129041193, 2130537953], [16460080, 20443934, 9281439, 1864725, 99450, 2130688883], [2126433143, 2126644357, 2129568806, 2130685373, 29250], [697680, 379820, 1539, 2130695552, 2925], [2130652169, 2130706405, 1161, 2130702455], [0, 2130706405, 783, 2130706082], [0, 2130706405, 405], [0, 2130706405, 27], [0, 2130706405], [0, 2130706432], [1]],
    [[0, 0, 0, 54264, 341088, 895356, 1256640, 994840, 421344, 74613], [0, 0, 325584, 1519392, 2387616, 565488, 2128088433, 2127382497, 2129073725, 2130407981], [0, 0, 813960, 1627920, 2126473841, 2113867457, 2110160369, 2120893553, 336490, 1843380, 447678], [0, 1085280, 2127993233, 2110520225, 2105596481, 11058432, 46902240, 38369100, 12072676, 526680, 2130407981], [0, 813960, 2122024193, 2114969873, 44382240, 130427808, 104485920, 2879415, 2092900973, 2111994663, 2128073033, 74613], [325584, 2121590081, 20837376, 114925440, 62375040, 1948478177, 1851298073, 1988985161, 2114504093, 8017240, 1948716], [54264, 2126256785, 43628256, 28068768, 1858386833, 1682904449, 2016914909, 226311624, 197746164, 58050300, 4391926, 2130232421], [2129853713, 27783168, 2021618657, 1845266369, 180227040, 826320600, 668279304, 129320928, 2056677401, 2092355813, 2125644453], [6267492, 2026542401, 114245712, 761473440, 503457675, 1581068729, 1294025357, 1745775425, 2068523543, 2564100, 1284514], [2102117873, 257957728, 145867680, 1089850253, 695008253, 1738108073, 343742784, 267150576, 68551560, 6481860], [90530440, 1698502689, 1371206027, 577450692, 1657787670, 1061592840, 215837160, 2101718705, 2113666949, 2128773733], [1919823761, 464047612, 1407993300, 494957736, 1284622733, 1288872209, 1824525425, 2078999393, 2126919881], [373438065, 1911895869, 584757119, 842371385, 1972174598, 230060880, 114322488, 21762048, 1765071], [1618562801, 1911895869, 1015501032, 1202581380, 509825400, 87896592, 4384128, 68376], [548725320, 569102716, 1866580571, 1548577613, 1825020773, 2052198353, 2118920141, 2129692937], [1671090353, 1504807341, 1949848301, 92999088, 66806040, 14467320, 1066632], [298750452, 440714092, 228319182, 52435824, 8177925, 2107224, 376740], [1982565713, 1919601357, 2016103889, 2098404821, 2125146893, 2130215033], [54318264, 67450124, 30444750, 5919900, 204750, 2130608153], [2116778673, 2117574517, 2127127277, 2130673673, 81900], [2238390, 1193780, 1890, 2130686777, 20475], [2130535889, 2130706405, 1512, 2130696605], [0, 2130706405, 1134, 2130703157], [0, 2130706405, 756], [0, 2130706405, 378], [0, 2130706405], [0, 2130706405], [], [1]]
  ]
private theorem cell_43_22 : (CJ0.blockMatrix source 43 ((22 : ℤ)-28)).rank ≤ 202 :=
  Fast.cell (z := matrix_43_22) (Fast.bands [(0, 16, 28), (1, 17, 26), (2, 18, 24), (3, 19, 22), (4, 20, 20), (5, 21, 18), (6, 22, 16), (7, 23, 14), (8, 24, 12), (9, 25, 10), (10, 26, 8), (11, 27, 6), (12, 28, 4), (13, 29, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_43_23 : CJ1.Block where
  bank := .leftLow
  cap := 194
  free := [(12, 2), (13, 0)]
  vectors := [
    [[1595211430, 2017970643, 2063064961, 1984149932, 1307735407, 1319010485, 1657226269, 439718903, 2080178779, 767326756, 1952571657, 1257483147, 375534564, 1672139669, 1887713794, 1425425001, 2094057412, 1452288276, 1855701686, 1700137440, 1785144312, 1700137440, 1855701686, 1452288276, 2094057412, 1425425001, 1887713794], [1595211430, 422759213, 1640305748, 343844184, 963891223, 355119262, 1302107007, 1268318329, 811860450, 2086172739, 1997105351, 1391084229, 1650651771, 21487898, 1866225896, 1689905538, 404151874, 1048136402, 807565284, 892572156, 892572156, 807565284, 1048136402, 404151874, 1689905538], [1595211430, 958254216, 682051532, 1792499085, 1302098571, 1183727124, 118379883, 1149938446, 1792628437, 293544302, 1703561049, 223018183, 1427633588, 724560743, 1141665153, 548240385, 1986617922, 1192224913, 1746046804, 1277231785, 1746046804, 1192224913, 1986617922], [1595211430, 1493749219, 1319008746, 473490339, 828608232, 355118892, 1893967424, 1386677455, 405950982, 2018299753, 220756299, 2261884, 1425371704, 1429895472, 1842476114, 836470704, 1150147218, 42077695, 1703969109, 1703969109, 42077695], [1595211430, 2029244222, 1420470957, 1183725815, 1775588850, 710236475, 1183730949, 202946506, 203004476, 220083847, 672452, 1589432, 1423782272, 6113200, 1836362914, 1130814223, 19332995, 22744700, 1681224409], [1595211430, 434032792, 986438165, 197287650, 1578301200, 1262641708, 2051795674, 281857265, 456642214, 1894148066, 237230819, 1895065046, 1659423659, 477395974, 1358966940, 1902553716, 247485712], [1595211430, 969527795, 16910370, 180377280, 1397923920, 1995424221, 56371453, 760980815, 1826367832, 67780234, 169450585, 1725614461, 2064515631, 543586776, 815380164], [1595211430, 1505022798, 642594005, 1668489708, 1860140645, 135283576, 456582880, 304397935, 1521969897, 676516770, 1623640248, 101974213, 1962541418], [1595211430, 2040517801, 732782637, 935707071, 924433574, 1877051438, 710237875, 1724866493, 1927809837, 879413366, 744226882], [1595211430, 445306371, 287476266, 648230805, 811697772, 1065353666, 1775590642, 2079982284, 1978533986], [1595211430, 980801374, 1437381325, 1877050916, 1065353289, 377, 1775590265], [1595211430, 1516296377, 456579951, 1420470965, 1775588757], [1595211430, 456579950, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1], [0, 1], [1]]
  ]
private theorem cell_43_23 : (CJ0.blockMatrix source 43 ((23 : ℤ)-28)).rank ≤ 194 :=
  Fast.cell (z := matrix_43_23) (Fast.bands [(15, 15, 1), (16, 16, 2), (17, 17, 3), (18, 18, 4), (19, 19, 5), (20, 20, 6), (21, 21, 7), (22, 22, 8), (23, 23, 9), (24, 24, 10), (25, 25, 11), (26, 26, 12), (27, 27, 13), (28, 28, 13), (29, 29, 13), (30, 30, 13), (31, 31, 13), (32, 32, 12), (33, 33, 11), (34, 34, 10), (35, 35, 9), (36, 36, 8), (37, 37, 7), (38, 38, 6), (39, 40, 4), (40, 42, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_43 (u : ℕ) : ℕ :=
  match u with
  | 22 => 202
  | 23 => 194
  | u => nominal 43 u

private theorem bound_43 (u : ℕ) :
    (CJ0.blockMatrix source 43 ((u : ℤ)-28)).rank ≤ allowance_43 u := by
  unfold allowance_43
  split
  · exact cell_43_22
  · exact cell_43_23
  · exact (block_rank_le 43 _).trans (rank_le_nominal 43 _)

theorem grade_43 : (∑ u ∈ Finset.range (93-43), (CJ0.blockMatrix source 43 ((u : ℤ)-28)).rank) ≤ 4889 := by
  refine (Finset.sum_le_sum fun u _ => bound_43 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_43)]
  decide +kernel

private def matrix_44_21 : CJ1.Block where
  bank := .rightLow
  cap := 199
  free := [(23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 1, 5, 10, 10, 5, 1], [0, 0, 0, 7, 26, 30, 0, 2130706408, 2130706415, 2130706429], [0, 0, 21, 35, 2130706364, 2130706223, 2130706258, 2130706394, 15, 6], [0, 0, 35, 2130706377, 2130706048, 2130706069, 175, 420, 199, 20, 2130706429], [0, 35, 2130706188, 2130706013, 735, 1771, 945, 2130706293, 2130706198, 2130706388, 1], [0, 21, 2130706083, 420, 2520, 1225, 2130704123, 2130703913, 2130705733, 45, 30], [7, 2130706174, 1435, 1400, 2130701463, 2130699426, 2130705278, 2100, 1050, 115, 2130706426], [1, 2130706333, 1431, 2130703713, 2130698283, 1464, 11165, 6600, 450, 2130705933, 2130706342], [2130706417, 660, 2130701834, 325, 17265, 11616, 2130700658, 2130699008, 2130704408, 2130706363, 21], [120, 2130703773, 9191, 10790, 2130689053, 2130682233, 2130700658, 2750, 1330, 140], [2130705873, 7280, 2130695786, 2130678548, 1210, 21780, 11165, 1309, 2130706223, 2130706398], [1820, 2130692237, 3003, 37180, 19800, 2130699833, 2130699426, 2130704837, 2130706328], [2130702065, 20020, 13013, 2130678548, 2130679758, 2130701197, 1225, 469, 35], [8008, 2130686413, 2130679406, 7150, 16940, 6216, 735, 14], [2130694993, 12870, 28743, 7865, 2130702053, 2130704003, 2130706048, 2130706412], [12870, 2130703573, 2130687414, 2130696553, 2130705303, 200, 35], [2130694993, 2130702429, 7371, 5135, 1175, 120, 7], [8008, 5460, 2130705614, 2130705163, 2130706133, 2130706409], [2130702065, 2130702793, 2130705684, 25, 10, 2130706432], [1820, 1540, 441, 60, 5], [2130705873, 2130706013, 2130706328, 2130706423], [120, 68, 10], [2130706417, 2130706428], [1]],
    [[0, 0, 0, 16, 81, 164, 166, 84, 17], [0, 0, 0, 112, 424, 504, 20, 2130706029, 2130706133, 2130706365], [0, 0, 336, 588, 2130705369, 2130703013, 2130703493, 2130705735, 240, 102], [0, 0, 560, 2130705593, 2130700217, 2130700225, 2520, 6860, 3376, 360, 2130706365], [0, 560, 2130702583, 2130699377, 11200, 28952, 16380, 2130704613, 2130702543, 2130705653, 17], [0, 336, 2130700889, 6104, 40656, 22344, 2130670705, 2130664601, 2130694085, 604, 516], [112, 2130702317, 22344, 24500, 2130629489, 2130590009, 2130682409, 33012, 17780, 2074, 2130706313], [16, 2130704841, 22536, 2130665873, 2130573433, 12960, 178024, 112992, 10440, 2130698373, 2130704841], [2130706178, 10444, 2130634955, 2130703733, 272315, 203016, 2130626045, 2130584993, 2130670838, 2130704873, 364], [1904, 2130664653, 139692, 184340, 2130448933, 2130308585, 2130595553, 40040, 22320, 2520], [2130697593, 113260, 2130553007, 2130254865, 2130689251, 339768, 190652, 26312, 2130703409, 2130705817], [28560, 2130488397, 21840, 580008, 350900, 2130623801, 2130593705, 2130678433, 2130704417], [2130638365, 301756, 234234, 2130297453, 2130267258, 2130602945, 15288, 7672, 630], [123760, 2130414141, 2130261989, 71500, 262240, 106848, 14504, 448], [2130531401, 174460, 452166, 154440, 2130650433, 2130667937, 2130699713, 2130706041], [194480, 2130686413, 2130421577, 2130539201, 2130680385, 1776, 504], [2130536263, 2130628069, 99918, 80652, 20725, 2376, 140], [116688, 91364, 2130703157, 2130688973, 2130701733, 2130706025], [2130644553, 2130649285, 2130691355, 2130705633, 10, 2130706409], [24752, 22820, 7392, 1160, 100], [2130699293, 2130700693, 2130704879, 2130706277, 1], [1360, 788, 108, 2130706429], [2130706297, 2130706405, 6], [0, 2130706429], [1]],
    [[0, 0, 0, 136, 696, 1425, 1459, 747, 153], [0, 0, 0, 952, 3664, 4473, 340, 2130702978, 2130703787, 2130705821], [0, 0, 2856, 5208, 2130697725, 2130676949, 2130680333, 2130699864, 2025, 918], [0, 0, 4760, 2130699713, 2130653261, 2130650713, 18960, 59220, 30265, 3420, 2130705821], [0, 4760, 2130674233, 2130644063, 90538, 250118, 149310, 2130694883, 2130672438, 2130699278, 153], [0, 2856, 2130659729, 47390, 347088, 210882, 2130414757, 2130340151, 2130591773, 3931, 4698], [952, 2130671657, 185388, 222740, 2130074753, 2129687723, 2130456491, 272664, 158760, 19765, 2130705344], [136, 2130692961, 188892, 2130382889, 2129561833, 28944, 1497034, 1015872, 117828, 2130638333, 2130691692], [2130704273, 87913, 2130114188, 2130629408, 2272865, 1847010, 2130129857, 2129662709, 2130377573, 2130688838, 3340], [16065, 2130357021, 1135053, 1638690, 2128685983, 2127271793, 2129617037, 298760, 196665, 24000], [2130632177, 939460, 2129518568, 2126858810, 2130288103, 2783484, 1702316, 271040, 2130684869, 2130700693], [238680, 2128917597, 15561, 4779996, 3206720, 2130204833, 2129760257, 2130449161, 2130686021], [2130140945, 2436616, 2140047, 2127533120, 2126932608, 2129674787, 86058, 65086, 6006], [1021020, 2128409229, 2126895626, 293150, 2118490, 952560, 147098, 6244], [2129274353, 1282996, 3737019, 1495065, 2130355833, 2130392393, 2130645491, 2130702555], [1575288, 2130686413, 2128455470, 2129250641, 2130424473, 528, 3402], [2129345073, 2129971699, 712881, 654069, 186415, 24030, 1484], [918918, 780884, 36855, 2130585791, 2130669483, 2130702929], [2130229073, 2130240877, 2130562982, 2130690308, 2130704943, 2130706133], [185640, 177044, 61803, 10860, 1000], [2130655025, 2130664993, 2130695030, 2130705302, 25], [9180, 4868, 459, 2130706355], [2130705617, 2130706405, 81, 2130706432], [0, 2130706405, 3], [0, 2130706430], [1]],
    [[0, 0, 0, 816, 4216, 8720, 9025, 4674, 969], [0, 0, 0, 5712, 22304, 27888, 3050, 2130685647, 2130690017, 2130702557], [0, 0, 17136, 32368, 2130656145, 2130527534, 2130543653, 2130663189, 11970, 5814], [0, 0, 28560, 2130668353, 2130386001, 2130356153, 98840, 359220, 190570, 22800, 2130702557], [0, 28560, 2130516033, 2130320033, 516418, 1518748, 952110, 2130662333, 2130498003, 2130660263, 969], [0, 17136, 2130428449, 260960, 2086140, 1377236, 2129034169, 2128457081, 2129961353, 15010, 30096], [5712, 2130498897, 1088528, 1408050, 2127047281, 2124458653, 2128946213, 1572774, 993300, 132316, 2130699479], [816, 2130625921, 1119312, 2128873849, 2123786553, 2130443537, 8837444, 6379824, 886968, 2130306413, 2130610407], [2130693513, 522928, 2127232478, 2129978563, 13367465, 11675400, 2127886847, 2124438281, 2128584593, 2130571013, 21565], [95760, 2128639851, 6544158, 10148840, 2119515533, 2109962413, 2123375417, 1504272, 1207640, 160750], [2130265538, 5516812, 2124153209, 2107689595, 2126806713, 15962760, 10572408, 1911448, 2130610694, 2130668793], [1410864, 2120300637, 2130001715, 27760616, 20230100, 2128862657, 2125198777, 2129063449, 2130561521], [2127380825, 13981996, 13457808, 2113302475, 2108114468, 2123741937, 221438, 377964, 40306], [5969040, 2117827749, 2107861247, 211640, 11933240, 5858580, 1020068, 55832], [2122392413, 6772636, 21724560, 9728290, 2129319483, 2128956353, 2130326781, 2130679413], [9069840, 524524, 2118126723, 2121965961, 2128724993, 2130613233, 11956], [2122946681, 2126057789, 3613194, 3675334, 1136975, 164328, 11074], [5173168, 4639544, 490698, 2130143001, 2130514653, 2130686789], [2128061063, 2128039717, 2129809145, 2130567663, 2130687293, 2130703833], [1007760, 976724, 350406, 65560, 6500], [2130435113, 2130489349, 2130649481, 2130701727, 325], [46512, 23228, 810, 2130705705], [2130702557, 2130706405, 432, 2130706407], [0, 2130706405, 54], [0, 2130706405, 1], [0, 2130706431], [1]],
    [[0, 0, 0, 3876, 20196, 42160, 44080, 23085, 4845], [0, 0, 0, 27132, 107304, 137088, 19200, 2130607728, 2130626063, 2130687053], [0, 0, 81396, 158508, 2130476525, 2129849129, 2129906108, 2130482898, 55575, 29070], [0, 0, 135660, 2130535073, 2129179901, 2128974353, 399105, 1718100, 945535, 119700, 2130687053], [0, 135660, 2129813933, 2128821473, 2332428, 7276038, 4768470, 2130622433, 2129700858, 2130471308, 4845], [0, 81396, 2129395529, 1142400, 9908640, 7013538, 2123145341, 2119833101, 2126905013, 23845, 152190], [27132, 2129725397, 5070828, 6972000, 2113918823, 2100538295, 2121192335, 7109424, 4883550, 698155, 2130671378], [3876, 2130325361, 5257692, 2122447169, 2097693683, 2127615185, 41144334, 31424976, 5072598, 2128879133, 2130212718], [2130645233, 2464728, 2114535053, 2126200178, 62205945, 57734820, 2120240747, 2101172753, 2119986353, 2129901833, 109915], [452200, 2121014961, 30000123, 49329150, 2081557433, 2032149953, 2092596977, 5651184, 5787180, 849500], [2128631633, 25709803, 2101856870, 2022036560, 2106624683, 72114570, 51306024, 10380216, 2130458969, 2130511568], [6613425, 2082610413, 2124333416, 127664316, 99470250, 2127031553, 2105730713, 2122542977, 2129896946], [2115186929, 63866116, 65987649, 2054864810, 2024524808, 2094709241, 2130295841, 1666182, 213606], [27713400, 2073059949, 2022831848, 2125768643, 52910880, 27951840, 5419218, 373260], [2092334033, 28691416, 99952281, 48629295, 2127089933, 2123222123, 2128898711, 2130557711], [41570100, 4757116, 2074784996, 2089696841, 2120340983, 2129811473, 2130703871], [2095434833, 2107951701, 14648517, 16254459, 5298375, 844740, 65226], [23279256, 21687484, 3212001, 2128655171, 2129971433, 2130630977], [2118949233, 2118591967, 2126406368, 2129935478, 2130573323, 2130688883], [4408950, 4310084, 1560069, 289020, 29250], [2129543633, 2129783917, 2130475412, 2130695552, 2925], [193800, 92996, 1161, 2130702455], [2130690929, 2130706405, 783, 2130706082], [0, 2130706405, 405], [0, 2130706405, 27], [0, 2130706405], [0, 2130706432], [1]],
    [[0, 0, 0, 15504, 81396, 171360, 180880, 95760, 20349], [0, 0, 0, 108528, 434112, 565488, 95200, 2130312753, 2130376061, 2130625037], [0, 0, 325584, 651168, 2129821073, 2127253529, 2127405233, 2129740587, 215460, 122094], [0, 0, 542640, 2130055265, 2124588881, 2123532161, 1320480, 6895980, 3933076, 526680, 2130625037], [0, 542640, 2127179273, 2122995233, 8876448, 29276016, 19972575, 179340, 2126645943, 2129700953, 20349], [0, 325584, 2125497089, 4226880, 39584160, 29726928, 2101997753, 2086660361, 2114504093, 2130584073, 646380], [108528, 2126799425, 19929168, 28845600, 2065791233, 2008558253, 2088411257, 26814564, 20065500, 3089590, 2130558005], [15504, 2129187041, 20820240, 2099221889, 1998372833, 2111810969, 160910904, 129320928, 23646168, 2123828933, 2128574709], [2130462245, 9790368, 2067183281, 2109150353, 243804435, 238275576, 2099845757, 2014382225, 2085616703, 2126758853, 470554], [1799280, 2092382721, 116239536, 200704140, 1948506653, 1738108073, 1967080817, 16450896, 22969800, 3768660], [2122476393, 101102848, 2023025195, 1699389365, 2015689223, 273679560, 207480504, 46222176, 53676, 2129859013], [26142480, 1942934877, 2095385861, 494957736, 407414700, 3381840, 2036480609, 2097232097, 2126919881], [2069598386, 246774556, 269832654, 1851139145, 1712521358, 1977880529, 2123477561, 5808432, 951111], [108636528, 1911895869, 1702893593, 2091727493, 197264760, 110687472, 23376528, 2021880], [1981054073, 103517596, 387693306, 200900700, 2126185973, 2104291793, 2123803901, 2130018521], [161164080, 25920076, 1920220157, 1969750001, 2086813913, 2125638713, 2130362201], [1994910773, 2038113933, 50550318, 60575424, 20387325, 3409560, 322476], [88884432, 85176364, 15305472, 2124451541, 2128402733, 2130540617], [2086264217, 2084202157, 2113615919, 2127401453, 2130097223, 2130608153], [16460080, 16170644, 5862780, 1052520, 81900], [2126433143, 2127342037, 2129894363, 2130686777, 20475], [697680, 325556, 1512, 2130696605], [2130652169, 2130706405, 1134, 2130703157], [0, 2130706405, 756], [0, 2130706405, 378], [0, 2130706405], [0, 2130706405], [], [1]]
  ]
private theorem cell_44_21 : (CJ0.blockMatrix source 44 ((21 : ℤ)-28)).rank ≤ 199 :=
  Fast.cell (z := matrix_44_21) (Fast.bands [(0, 17, 28), (1, 18, 26), (2, 19, 24), (3, 20, 22), (4, 21, 20), (5, 22, 18), (6, 23, 16), (7, 24, 14), (8, 25, 12), (9, 26, 10), (10, 27, 8), (11, 28, 6), (12, 29, 4), (13, 30, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_44_22 : CJ1.Block where
  bank := .leftLow
  cap := 193
  free := [(12, 1), (12, 2), (13, 0)]
  vectors := [
    [[236745155, 2025486197, 1578297900, 1815006797, 762485137, 1181150629, 458510482, 1663195178, 880422695, 1036950913, 1247739651, 1586702845, 770697463, 452398850, 778696756, 350946132, 1063671765, 1390159443, 797962769, 1362906350, 671736719, 273520528, 1051664532, 338561622, 801252917, 134833381, 1473449256], [1630911093, 1499385861, 1893958525, 1709792747, 236447634, 708163971, 1250900619, 181056155, 1905119357, 207293078, 5418273, 208477693, 305165700, 214320102, 993353341, 72553936, 998206330, 902886128, 519550326, 187854455, 1959087128, 1069613518, 492984029, 1983372527, 1663547968], [894370598, 315660082, 1551993677, 1972848311, 1893718192, 1339907185, 1016792569, 2088638913, 228564367, 642106310, 1926318930, 1553919764, 1614550164, 64965528, 2022875343, 1931565074, 1583962575, 1573948115, 1576464200, 1717145996, 742096688, 451834959, 427763956], [157830103, 605015293, 473488304, 1657192895, 1578104845, 945684198, 2123732081, 836658449, 1062944657, 702206946, 1348822773, 1221440770, 109363410, 1704543692, 1794584040, 411908693, 1283741109, 302837908, 1761150946, 443519704, 311207886], [1551996041, 236745061, 710233787, 631301452, 473334164, 2129701121, 389303583, 923833860, 1333670542, 112477500, 617114966, 109193457, 211556316, 899836154, 833445064, 2045400543, 1144503745, 1526214752, 485286692], [815455546, 1341555819, 52608641, 1709810915, 1420348782, 1840584326, 2074172759, 62099459, 2069148018, 120400076, 2061826855, 248535156, 103945402, 61815288, 1444402418, 264455964, 992046688], [78915051, 1788741134, 552404247, 2130694465, 973192053, 315086524, 1575432620, 698214360, 2087669505, 1523771751, 742832322, 1502094170, 1007797004, 175409914, 820373516], [1473080989, 1578301006, 2130705553, 2078087263, 631250608, 1656797215, 708182472, 1412032342, 2101078989, 1488292116, 1655130936, 1573470273, 113765464], [736540494, 710235435, 447184641, 420873584, 1025845447, 473193759, 1182293789, 704433931, 216685073, 255753516, 554408811], [2130706432, 1315250854, 1815045758, 1104806116, 1183691445, 2130505057, 1419503931, 1653323045, 1407128297], [1394165937, 1262640830, 1893960986, 1183722910, 1420449302, 2130577731, 236119423], [657625442, 552405363, 1420470821, 1657214671, 1420459249], [2051791380, 1]],
    [[219834791, 358875610, 2074338758, 924436224, 1469348234, 1555933347, 1049487015, 1617207241, 815940116, 228487647, 1417651303, 1262845948, 1026408437, 846638501, 1586516620, 1664463206, 1366586924, 1516026439, 1114532282, 130764604, 480103305, 1977019203, 1695154905, 705379306, 234133241, 769391023, 705377570], [1666610764, 1848866968, 541131984, 1435504722, 980822118, 811842172, 868884709, 984687915, 776713733, 1287892680, 1376702055, 1817636120, 312845582, 1043474682, 880820517, 2056842465, 1219544123, 1877643540, 222438490, 100478390, 571777191, 260085327, 885524369, 1729654601, 1908384849], [982680304, 445306380, 832366082, 918798644, 693342076, 1854618870, 40093364, 155132409, 225798565, 1163289207, 1359161188, 1392654276, 1220791660, 162470864, 716340390, 485004681, 1369130067, 1455084072, 937040000, 1447317950, 1294144823, 2043217536, 1607603891], [298749844, 409606712, 896249672, 1995425107, 1617772302, 1183816442, 1065841006, 351678043, 346657556, 445289709, 448690785, 212617096, 1909414880, 1953016376, 1453473658, 1878003284, 1540658013, 942171861, 1136807919, 1452449811, 869440814], [1745525817, 1741767964, 811697807, 1499387336, 591873830, 1065423622, 1736500458, 272187584, 1020703440, 386152749, 766497295, 141520580, 1973733837, 1342696961, 1437511919, 1960228404, 110223800, 1329899672, 450896416], [1061595357, 180377270, 657625540, 1131116829, 1775597265, 1709879969, 1473356384, 1139811737, 765286524, 1828744317, 1695247011, 645593181, 1465367014, 1103518011, 434541066, 814170786, 537363757], [377664897, 2117553929, 512947924, 1065354058, 447191885, 1815086585, 552607193, 51576711, 3026034, 482867288, 1051311885, 1954668746, 1548950042, 873210692, 473941242], [1824440870, 1161178642, 456580012, 2081854902, 890617671, 1082293160, 355262638, 406444068, 306474625, 254355442, 557925826, 1865454554, 1253035628], [1140510410, 1572664275, 567436857, 1303977781, 191654409, 591883935, 947082124, 1116494951, 373445759, 906112810, 518285705], [456579950, 1221304395, 924433512, 721509388, 2012336311, 14384, 710304401, 169380463, 1624341468], [1903355923, 107099002, 1606485030, 946980847, 1775590265, 1065362511, 828653025], [1219425463, 360754529, 710235488, 473490428, 1775589569], [535495003, 0, 1]],
    [[1893961278, 105220236, 552408533, 315699636, 1368221296, 949555804, 1672195951, 467511255, 1250283738, 1093755520, 882966782, 544003588, 1360008970, 1678307584, 1352009677, 1779760301, 1067034668, 740546990, 1332743664, 767800083, 1458969714, 1857185905, 1079041901, 1792144811, 1329453516, 1995873052, 657257177], [499795340, 631320572, 236747908, 420913686, 1894258799, 1422542462, 879805814, 1949650278, 225587076, 1923413355, 2125288160, 1922228740, 1825540734, 1916386331, 1137353092, 2058152497, 1132500103, 1227820305, 1611156107, 1942851978, 171619305, 1061092915, 1637722404, 147333906, 467158465], [1236335835, 1815046351, 578712756, 157858122, 236988241, 790799248, 1113913864, 42067520, 1902142066, 1488600123, 204387503, 576786670, 516156269, 2065740905, 107831090, 199141359, 546743858, 556758318, 554242233, 413560437, 1388609745, 1678871474, 1702942477], [1972876330, 1525691140, 1657218129, 473513538, 552601588, 1185022235, 6974352, 1294047984, 1067761776, 1428499487, 781883661, 909265663, 2021343023, 426162741, 336122393, 1718797740, 846965324, 1827868525, 369555487, 1687186729, 1819498547], [578710392, 1893961372, 1420472646, 1499404981, 1657372269, 1005312, 1741402850, 1206872573, 797035891, 2018228934, 1513591467, 2021512976, 1919150117, 1230870279, 1297261369, 85305890, 986202688, 604491681, 1645419741], [1315250887, 789150614, 2078097792, 420895518, 710357651, 290122107, 56533674, 2068606974, 61558416, 2010306357, 68879578, 1882171277, 2026761031, 2068891145, 686304015, 1866250469, 1138659745], [2051791382, 341965299, 1578302186, 11968, 1157514380, 1815619909, 555273813, 1432492074, 43036928, 606934682, 1387874111, 628612263, 1122909429, 1955296519, 1310332917], [657625444, 552405427, 880, 52619170, 1499455825, 473909218, 1422523962, 718674091, 29627444, 642414317, 475575497, 557236160, 2016940969], [1394165939, 1420470998, 1683521792, 1709832849, 1104860986, 1657512675, 948412644, 1426272502, 1914021360, 1874952917, 1576297622], [1, 815455579, 315660675, 1025900317, 947014989, 201376, 711202502, 477383388, 723578136], [736540496, 868065603, 236745447, 946983524, 710257131, 128702, 1894587010], [1473080991, 1578301070, 710235613, 473491762, 710247184], [78915053], [1]]
  ]
private theorem cell_44_22 : (CJ0.blockMatrix source 44 ((22 : ℤ)-28)).rank ≤ 193 :=
  Fast.cell (z := matrix_44_22) (Fast.bands [(16, 16, 1), (17, 17, 2), (18, 18, 3), (19, 19, 4), (20, 20, 5), (21, 21, 6), (22, 22, 7), (23, 23, 8), (24, 24, 9), (25, 25, 10), (26, 26, 11), (27, 27, 12), (28, 28, 13), (29, 29, 13), (30, 30, 13), (31, 31, 13), (32, 32, 13), (33, 33, 12), (34, 34, 11), (35, 35, 10), (36, 36, 9), (37, 37, 8), (38, 38, 7), (39, 40, 5), (40, 42, 3), (41, 44, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_44 (u : ℕ) : ℕ :=
  match u with
  | 21 => 199
  | 22 => 193
  | u => nominal 44 u

private theorem bound_44 (u : ℕ) :
    (CJ0.blockMatrix source 44 ((u : ℤ)-28)).rank ≤ allowance_44 u := by
  unfold allowance_44
  split
  · exact cell_44_21
  · exact cell_44_22
  · exact (block_rank_le 44 _).trans (rank_le_nominal 44 _)

theorem grade_44 : (∑ u ∈ Finset.range (93-44), (CJ0.blockMatrix source 44 ((u : ℤ)-28)).rank) ≤ 4680 := by
  refine (Finset.sum_le_sum fun u _ => bound_44 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_44)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_45_20 : CJ1.Block where
  bank := .rightLow
  cap := 196
  free := [(24, 0), (25, 0), (26, 0), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 1, 4, 6, 4, 1], [0, 0, 0, 8, 24, 20, 2130706429, 2130706421, 2130706429], [0, 0, 0, 28, 40, 2130706373, 2130706293, 2130706359, 0, 6], [0, 0, 56, 2130706377, 2130706049, 2130706153, 140, 192, 40, 2130706429], [0, 0, 70, 2130706097, 2130705873, 616, 1260, 420, 2130706303, 2130706373, 1], [0, 56, 2130705817, 336, 2744, 1232, 2130704921, 2130705285, 2130706317, 36], [0, 28, 2130705817, 2100, 2576, 2130702121, 2130700889, 2130705845, 980, 234, 2130706425], [8, 2130706073, 2960, 2130703833, 2130695969, 2130705817, 7392, 3240, 2130706373, 2130706297], [1, 2130706317, 2106, 2130698533, 2130702508, 17160, 12012, 2130703793, 2130703238, 2130705993, 28], [2130706417, 780, 2130699069, 11700, 20580, 2130695785, 2130687953, 2130702473, 1040, 280], [120, 2130703213, 16926, 2130701025, 2130669891, 2130697721, 12012, 5368, 336, 2130706377], [2130705873, 9100, 2130680225, 2130691561, 34100, 22968, 2130705817, 2130703969, 2130706097], [1820, 2130687869, 26026, 37180, 2130694058, 2130686721, 2130702121, 168, 70], [2130702065, 28028, 2130694421, 2130663533, 2130697633, 7392, 2744, 224], [8008, 2130674973, 2130698711, 28600, 14080, 384, 2130705873, 2130706377], [2130694993, 25740, 19448, 2130697281, 2130698465, 2130705009, 2130706377], [12870, 2130692133, 2130688415, 2130704925, 1925, 456, 28], [2130694993, 4004, 9828, 2860, 100, 2130706409], [8008, 1092, 2130703339, 2130705233, 2130706283, 2130706425], [2130702065, 2130704613, 336, 200, 20], [1820, 980, 126, 4, 1], [2130705873, 2130706133, 2130706381, 2130706429], [120, 52, 6], [2130706417, 2130706429], [1]],
    [[0, 0, 0, 0, 16, 65, 99, 67, 17], [0, 0, 0, 128, 393, 340, 2130706378, 2130706235, 2130706365], [0, 0, 0, 448, 676, 2130705509, 2130704133, 2130705168, 2130706418, 102], [0, 0, 896, 2130705621, 2130700217, 2130701593, 2100, 3201, 700, 2130706365], [0, 0, 1120, 2130701183, 2130697011, 9262, 20790, 7490, 2130704398, 2130705398, 17], [0, 896, 2130696703, 4368, 44282, 22484, 2130682871, 2130686973, 2130704244, 618], [0, 448, 2130696661, 32340, 44240, 2130640675, 2130613571, 2130693497, 15960, 4125, 2130706296], [128, 2130700709, 46376, 2130670233, 2130536273, 2130685027, 118272, 56628, 2130706333, 2130704068], [16, 2130704586, 33219, 2130585208, 2130631258, 267234, 208824, 2130672509, 2130652973, 2130698358, 484], [2130706178, 12348, 2130591510, 171250, 343230, 2130562993, 2130402437, 2130631193, 15785, 4960], [1904, 2130655813, 260127, 2130651170, 2130123543, 2130527837, 183876, 93016, 6996, 2130705453], [2130697593, 141820, 2130313586, 2130429949, 513920, 396000, 6776, 2130666217, 2130700301], [28560, 2130420329, 370279, 619047, 2130560408, 2130386883, 2130625891, 1302, 1246], [2130638365, 425516, 2130571298, 2130027183, 2130521083, 107184, 47138, 4340], [123760, 2130239109, 2130534404, 425425, 245080, 16440, 2130697851, 2130705411], [2130531401, 368940, 335621, 2130594321, 2130578153, 2130679761, 2130705075], [194480, 2130516243, 2130416858, 2130662142, 26615, 7710, 532], [2130536263, 38324, 148239, 52078, 3850, 2130706193], [116688, 29484, 2130664846, 2130686908, 2130703583, 2130706269], [2130644553, 2130674037, 1827, 2700, 320], [24752, 15680, 2877, 229, 25], [2130699293, 2130702053, 2130705532, 2130706355], [1360, 652, 81, 2130706432], [2130706297, 2130706405, 3], [0, 2130706430], [1]],
    [[0, 0, 0, 0, 136, 560, 865, 594, 153], [0, 0, 0, 1088, 3408, 3050, 2130706047, 2130704705, 2130705821], [0, 0, 0, 3808, 6016, 2130698894, 2130686453, 2130695013, 2130706163, 918], [0, 0, 7616, 2130700161, 2130653177, 2130662473, 16500, 28186, 6480, 2130705821], [0, 0, 9520, 2130662753, 2130623091, 73612, 180990, 70140, 2130689763, 2130696983, 153], [0, 7616, 2130624673, 29820, 377636, 212696, 2130513401, 2130532553, 2130684723, 5616], [0, 3808, 2130624001, 265650, 396368, 2130176365, 2129888693, 2130565607, 136500, 38476, 2130705191], [1088, 2130658049, 386936, 2130436953, 2129248913, 2130433237, 994224, 519768, 7980, 2130684663], [136, 2130690801, 278829, 2129713363, 2129985658, 2196744, 1892814, 2130497081, 2130236993, 2130628133, 4429], [2130704273, 103978, 2129750735, 1344200, 2991180, 2129709613, 2128087817, 2129966705, 122360, 46510], [16065, 2130282765, 2134728, 2130443755, 2125819353, 2128896713, 1461768, 843304, 75621, 2130697353], [2130632177, 1178140, 2127551267, 2128128169, 4073300, 3541824, 210056, 2130365785, 2130647201], [238680, 2128352109, 2839200, 5350202, 2129881268, 2128014513, 2129928271, 2130701693, 11746], [2130140945, 3457636, 2129915279, 2125083673, 2128816633, 786324, 420308, 44408], [1021020, 2126977149, 2128976705, 3310450, 2187130, 232800, 2130640941, 2130696549], [2129274353, 2858284, 2939794, 2130028041, 2129647073, 2130450033, 2130689829], [1575288, 2129325053, 2128304891, 2130191607, 178175, 66408, 5362], [2129345073, 184184, 1159002, 472888, 53020, 2130706373], [918918, 303524, 2130420329, 2130547263, 2130679133, 2130704649], [2130229073, 2130426517, 2130696983, 16600, 2420], [185640, 125636, 28728, 3454, 325], [2130655025, 2130674173, 2130699083, 2130705705], [9180, 4052, 432, 2130706407], [2130705617, 2130706405, 54], [0, 2130706405, 1], [0, 2130706431], [1]],
    [[0, 0, 0, 0, 816, 3400, 5320, 3705, 969], [0, 0, 0, 6528, 20808, 19200, 2130704628, 2130695831, 2130702557], [0, 0, 0, 22848, 37536, 2130663089, 2130584408, 2130634062, 2130703868, 5814], [0, 0, 45696, 2130672161, 2130385217, 2130427238, 90180, 174211, 42180, 2130702557], [0, 0, 57120, 2130449393, 2130190001, 411642, 1105650, 458640, 2130611718, 2130645728, 969], [0, 45696, 2130220913, 141120, 2265438, 1392468, 2129600621, 2129618213, 2130555858, 35910], [0, 22848, 2130215201, 1545600, 2476110, 2127697427, 2125669115, 2129676257, 813750, 252415, 2130698510], [6528, 2130417569, 2283456, 2129283083, 2121940721, 2128575227, 5843376, 3328398, 110700, 2130565434], [816, 2130613001, 1654344, 2124940478, 2125993238, 12711204, 11918214, 2129952053, 2127835253, 2130173153, 28519], [2130693513, 618688, 2125082240, 7507110, 18215880, 2125949153, 2114980877, 2125698617, 632100, 306860], [95760, 2128198956, 12418209, 2130118820, 2101934723, 2118401723, 8030484, 5306532, 566496, 2130647228], [2130265538, 6927676, 2112693788, 2114261069, 22725450, 21906720, 2183412, 2128729073, 2130303926], [1410864, 2116975029, 15549261, 32240637, 2127917108, 2115003977, 2125547741, 2130554771, 77946], [2127380825, 19951036, 2127588500, 2098055243, 2117957873, 3858624, 2570358, 318996], [5969040, 2109513729, 2119250846, 18144555, 13360380, 1934370, 2130390971, 2130639107], [2122392413, 15842476, 17796207, 2127991721, 2124720863, 2129036273, 2130568211], [9069840, 2123471205, 2116784954, 2127057632, 744075, 379620, 38094], [2122946681, 524524, 6386445, 2871258, 427800, 17568], [5173168, 1994174, 2129309492, 2129838578, 2130534563, 2130692759], [2128061063, 2129047477, 2130557186, 56460, 9870], [1007760, 705404, 175959, 27879, 2925], [2130435113, 2130535861, 2130668834, 2130702455], [46512, 19352, 783, 2130706082], [2130702557, 2130706405, 405], [0, 2130706405, 27], [0, 2130706405], [0, 2130706432], [1]],
    [[0, 0, 0, 0, 3876, 16320, 25840, 18240, 4845], [0, 0, 0, 31008, 100368, 95200, 2130700353, 2130655133, 2130687053], [0, 0, 0, 108528, 184416, 2130509369, 2130118433, 2130345243, 2130689333, 29070], [0, 0, 217056, 2130557921, 2129175617, 2129313713, 384300, 847780, 216600, 2130687053], [0, 0, 271320, 2129506913, 2128187441, 1818432, 5321295, 2349900, 2130289383, 2130398633, 4845], [0, 217056, 2128421633, 514080, 10734528, 7105560, 2125730441, 2125356893, 2129886393, 181260], [0, 108528, 2128387361, 7140000, 12139680, 2117194781, 2106318377, 2124962597, 3786300, 1306630, 2130666533], [31008, 2129340449, 10686336, 2124730433, 2089113113, 2118515177, 26994528, 16669368, 874500, 2129985573], [3876, 2130264161, 7779744, 2104111553, 2106834308, 58181112, 58674924, 2129499425, 2117012303, 2127844133, 144970], [2130645233, 2916928, 2104448705, 33415980, 87259740, 2113304873, 2056616417, 2104521329, 2349480, 1598100], [452200, 2118940161, 57389850, 1011972, 1996929383, 2066708873, 34378344, 25927440, 3309516, 2130401653], [2128631633, 32323228, 2048827349, 2049225449, 100435500, 105708240, 14410704, 2121976481, 2128547801], [6613425, 2067090909, 68079102, 152761752, 2126090558, 2059059473, 2104485161, 2129243489, 408471], [2115186929, 91579516, 2121920201, 1980873893, 2065333433, 14314608, 11981088, 1804824], [27713400, 2034687549, 2072768267, 78961740, 63387060, 11260080, 2129772941, 2130344105], [2092334033, 70261516, 84384300, 2122929521, 2104333433, 2122537913, 2129819561], [41570100, 2100191949, 2066976767, 2111668817, 2170125, 1549080, 213948], [2095434833, 524524, 28003248, 13435188, 2347500, 206280], [23279256, 9930284, 2125228415, 2127013853, 2129942183, 2130623657], [2118949233, 2123000917, 2129731949, 122280, 4380], [4408950, 3147284, 815850, 135384, 20475], [2129543633, 2129977717, 2130552905, 2130696605], [193800, 77492, 1134, 2130703157], [2130690929, 2130706405, 756], [0, 2130706405, 378], [0, 2130706405], [0, 2130706405], [], [1]]
  ]
private theorem cell_45_20 : (CJ0.blockMatrix source 45 ((20 : ℤ)-28)).rank ≤ 196 :=
  Fast.cell (z := matrix_45_20) (Fast.bands [(0, 18, 28), (1, 19, 26), (2, 20, 24), (3, 21, 22), (4, 22, 20), (5, 23, 18), (6, 24, 16), (7, 25, 14), (8, 26, 12), (9, 27, 10), (10, 28, 8), (11, 29, 6), (12, 30, 4), (13, 31, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_45_21 : CJ1.Block where
  bank := .leftLow
  cap := 191
  free := [(11, 4), (12, 0), (12, 1), (12, 2), (13, 0)]
  vectors := [
    [[507265911, 1604682992, 979454564, 1953965811, 1849343518, 848016677, 1759349493, 1617218158, 955853583, 1709626896, 1235061885, 2018108122, 1119595596, 2003637918, 926599653, 573207475, 1443521717, 128515849, 705124438, 125425560, 1671226771, 1075672209, 1988054538, 1973382114, 1035204717, 1553360262, 1768067980], [997670360, 1046832695, 1051640582, 871852707, 1760973199, 40562519, 533744342, 1110898493, 757096795, 1354758697, 701070549, 456284655, 1999048734, 4206752, 312882087, 1050452219, 695458607, 1865330274, 53737320, 1589449075, 77396748, 385329863, 685961398, 1588987315, 1879312944], [1488074809, 1638879933, 582363748, 1220119771, 393705004, 747524980, 1761922131, 1662111136, 1955405456, 1202574906, 646747772, 1571540253, 1242904, 428846993, 979347568, 1896625441, 1537114351, 22207770, 1551480859, 35777742, 39428532, 1865852640, 644807038], [1978479258, 1250118273, 1042837409, 1528027673, 1629196462, 1716889718, 1552880415, 914517493, 965314555, 2116055424, 1571157821, 852626762, 812668, 1720944, 368546046, 1831974330, 8819838, 1534406395, 16007310, 18647112, 19714266], [338177274, 2011254148, 1773568479, 493925720, 1028616914, 1262781399, 1223438423, 1693732868, 1454767347, 1997199474, 1278512423, 852511026, 852807914, 1279506243, 610778878, 3351312, 1526992483, 6908418, 8537232], [828581723, 1791581125, 2115063872, 1246664722, 1068908356, 1612131907, 1257093492, 793506198, 1997175538, 20944, 852342114, 1704714964, 1278759603, 673200, 1211760, 1523895763, 2864466], [1318986172, 591099204, 1407830502, 692064827, 810569086, 1786096128, 132251033, 1997170302, 4488, 14212, 426180781, 1278520923, 212160, 414120, 1522657075], [1809390621, 540514818, 1123081716, 166447686, 480382382, 323279638, 962254723, 1217547388, 730530976, 1582819982, 365289798, 1521995299, 132600], [169088637, 1639827967, 601324428, 1175223587, 1792732314, 962254547, 852282714, 1826320378, 1521935203, 1887203353, 304403303], [659493086, 1758332218, 1313771985, 1131478589, 1388395808, 1278423879, 852282666, 1156669585, 669651917], [1149897535, 896027571, 470224868, 1388395805, 2, 852282585, 1704565204], [1640301984, 1183620459, 1182198408, 1168451915, 1]],
    [[1690822776, 197190738, 374113677, 1617166469, 236663730, 392915163, 184099116, 1725415898, 1602249874, 1747367491, 1423891653, 2059501007, 2024776880, 528023017, 1925891822, 1622847957, 1664786867, 583604122, 1960555756, 222391610, 402071950, 1398150525, 335493581, 622366477, 1510879898, 417731212, 1789811965], [307008420, 646212167, 620915502, 1654496786, 589251193, 631506954, 895431442, 2125696786, 1340536136, 2018986774, 1375550333, 1603324825, 217402756, 256989165, 1914774178, 1780283221, 1765096533, 653108498, 870152468, 1057034904, 1839154967, 1721152453, 1678841937, 442237292, 856419095], [343665087, 1732158311, 1903384910, 1656713678, 1169721210, 217116208, 1452630131, 2048434744, 959146210, 671637829, 1670010732, 1018131782, 6175529, 1451114638, 1819555661, 1390572838, 1451466036, 17656648, 377503876, 1772178275, 116057965, 1645819295, 1552286943], [1800792777, 1324322534, 70071728, 1871053737, 1255908426, 2050205856, 1506464348, 509958684, 499307210, 1049631710, 1515322664, 18078426, 2050108632, 960462283, 544692020, 1283794180, 608522408, 40831919, 1882471754, 2089043391, 394705888], [416978624, 1553411066, 1623058354, 1687905484, 89319699, 292664400, 856449504, 543707592, 1163137230, 208078672, 2034929234, 72509160, 1418851413, 350968764, 267969244, 1005860229, 228931092, 2029116417, 1753348573], [453635494, 288717271, 280188994, 351044170, 609572155, 6482538, 1699531011, 50072279, 1250168984, 1789454874, 2040994480, 989163232, 110202545, 1125265198, 1905507279, 903722437, 139543607], [1910763387, 1791653812, 412840425, 1929279443, 404593660, 350513312, 830727003, 1981130418, 3633694, 1039853595, 1762100565, 1606675402, 949122317, 1748834322, 1786053337], [526949437, 1800807620, 270531, 1111745118, 1837182204, 995094482, 1845514817, 1176593695, 1590858022, 679623498, 483986563, 151125334, 525277353], [563606510, 316178492, 1283150468, 963785442, 864501970, 1177748753, 1691811111, 1860178320, 830840289, 1877219347, 345168814], [2020734606, 1599179091, 110032499, 852951297, 679164724, 889623530, 1485014808, 114960163, 479341354], [636920859, 1388396348, 852295025, 673754977, 1779498, 1292156688, 511551466], [673578135, 1814536493, 742304664, 1030956573], [1]],
    [[1965748222, 162655607, 1470664094, 1921922654, 297371658, 438825761, 1482103030, 380735499, 1817821620, 97847334, 1145206236, 249867584, 1953805640, 2087136319, 232356089, 1846211118, 1610236346, 1520848708, 1978015244, 2044800978, 1976105649, 1730570238, 1772294043, 548449952, 1893710616, 203382881, 1814344293], [203906072, 508611205, 2096174809, 696798988, 1975757320, 1074640065, 1077165437, 103295466, 962562987, 2011359227, 458378875, 1854243665, 383961330, 294169235, 44057617, 1096976295, 2114676526, 1107866323, 1543722919, 1651739003, 1132224411, 1564144802, 175015032, 1338154489, 1697686221], [927888089, 116838063, 801751627, 1943642849, 1423700077, 868499953, 712817916, 1755759051, 114605256, 236196027, 1632628315, 370886710, 1977017764, 732539304, 1402777485, 956015413, 540372890, 143827839, 6447532, 1679766470, 1996566433, 1637740193, 1868210010], [2006987840, 52689412, 1890047554, 961167889, 2011579199, 1719386522, 885294468, 1294121562, 1248729038, 2109969792, 1440025126, 1553130005, 1465426833, 468020744, 6705069, 493008439, 1573660218, 711101949, 1963619476, 1154297436, 1777709870], [1310498892, 1381518483, 1140889835, 95455374, 2124355592, 116736370, 2129301404, 318093144, 2059349942, 510283049, 1158875677, 2014203318, 1345863781, 43847168, 1071410554, 775104349, 1871972668, 966208570, 289580220], [969127678, 907265641, 726224985, 927363978, 1267307674, 9484499, 1602423657, 1064069352, 713445040, 197067368, 2034118569, 641838062, 34435405, 857178881, 2046118706, 1728571031, 2032013886], [982874198, 1825990550, 687293057, 721352443, 845001096, 24148437, 1615187524, 655268209, 612906347, 1306852893, 1573804487, 1761855103, 781616332, 321158096, 844782702], [1351738452, 941633575, 1065334075, 1658540837, 1744198741, 842141990, 1424725462, 1895307401, 801869920, 2087702654, 433249036, 9146479, 755308658], [2075720440, 1450254380, 1901588034, 893413915, 851417434, 1472211222, 1249034007, 1998249977, 1615782317, 1237614877, 1195984095], [1024113729, 155793330, 1106588467, 1917588810, 1051212169, 849634154, 198372611, 144111929, 574703279], [327624752, 254310089, 852281744, 2116947736, 1065228067, 212095208, 420044344], [2116959942, 680451455, 811043548, 1718313938], [0, 1]],
    [[109971955, 1193654204, 439895004, 137553616, 733947936, 1022932851, 1242771862, 313037643, 1161294386, 466837947, 1855327184, 1980950520, 1190884865, 1164755736, 2024279724, 252915198, 472104026, 57314648, 927231716, 1241879592, 618999362, 649128739, 389186729, 1715335865, 1426503062, 85518111, 2095643247], [1166160841, 371155624, 378034229, 836312889, 1512713409, 1337566957, 621595321, 1040967933, 362276133, 1442874976, 590968173, 520939976, 130396200, 34396887, 546563413, 2113825485, 566471845, 929058029, 1140673518, 1306908231, 999656221, 1375857675, 474088676, 1015004712, 1166076403], [446761033, 1697692144, 1832870103, 1189122542, 818354992, 1851879012, 1349959441, 593100780, 1247889760, 1502223533, 879753158, 1807384577, 329923899, 1861502645, 957716903, 1738767474, 2029194755, 1933445346, 781772933, 1785757128, 975762922, 900060445, 2110778133], [82478964, 1977204114, 515496751, 68769647, 783863405, 1301124027, 265651157, 1014442080, 1031604300, 290199389, 852612788, 869702788, 1860949554, 350598855, 1416869786, 1655504802, 126122802, 1347247253, 153171516, 858587390, 1042519502], [73314634, 144338317, 659834031, 646111498, 217119, 1671612948, 571178977, 1285212505, 1838348836, 820859148, 98874973, 718771697, 1672868935, 1012922639, 1641928799, 1037185225, 1166446322, 1206839428, 151461977], [419268043, 1525860835, 107682503, 446778922, 928033164, 449980440, 1681973698, 1726475712, 448797964, 285206416, 2128947657, 553439338, 1956287110, 801027035, 721151810, 2000716451, 235210405], [1120339191, 795005585, 962255594, 584237487, 1328919692, 2103796631, 1707617884, 377832586, 51941494, 174175914, 89581675, 78933123, 1059821947, 327086161, 2051136995], [45821645, 1147832216, 1065353866, 77903679, 1677126790, 852628070, 792232631, 8043904, 1735450216, 955924780, 1158813884, 803706696, 1875544840], [1457128271, 1518987511, 389484315, 824793244, 852311914, 790611647, 1279425775, 4524696, 17618196, 912074924, 178173216], [1092846203, 843118253, 1037860371, 1917637365, 364295386, 852372450, 213571424, 215426786, 861785009], [1083681874, 185577658, 852282599, 1429635683, 1065357407, 213103712, 426349321], [1429635284, 611718942, 879775543, 274929780], [0, 0, 1]],
    [[164958211, 1968050826, 660042339, 208783779, 1833334775, 1691880672, 648603403, 1749970934, 312884813, 2032859099, 985500197, 1880838849, 176900793, 43570115, 1898350344, 284495315, 520470087, 609857725, 152691189, 85905455, 154600784, 400136195, 358412390, 1582256481, 236995817, 1927323552, 316362140], [1926800361, 1622095228, 34531624, 1433907445, 154949113, 1056066368, 1053540996, 2027410967, 1168143446, 119347206, 1672327558, 276462768, 1746745104, 1836537198, 2086648816, 1033730138, 16029907, 1022840110, 586983514, 478967430, 998482022, 566561631, 1955691401, 792551944, 433020212], [1202818344, 2013868370, 1328954806, 187063584, 707006356, 1262206480, 1417888517, 374947382, 2016101177, 1894510406, 498078118, 1759819724, 153688669, 1398167129, 727928948, 1174691020, 1590333543, 1986878594, 2124258901, 450939963, 134140000, 492966240, 262496423], [123718593, 2078017021, 240658879, 1169538544, 119127234, 411319911, 1245411965, 836584871, 881977395, 20736641, 690681308, 577576428, 665279600, 1662685689, 2124001364, 1637697994, 557046215, 1419604484, 167086957, 976408997, 352996563], [820207541, 749187950, 989816598, 2035251059, 6350841, 2013970063, 1405029, 1812613289, 71356491, 1620423385, 971830756, 116503115, 784842652, 2086859265, 1059295879, 1355602084, 258733765, 1164497863, 1841126213], [1161578755, 1223440792, 1404481448, 1203342455, 863398759, 2121221934, 528282776, 1066637081, 1417261394, 1933639065, 96587864, 1488868371, 2096271028, 1273527552, 84587727, 402135402, 98692547], [1147832235, 304715883, 1443413376, 1409353990, 1285705337, 2106557996, 515518909, 1475438225, 1517800086, 823853540, 556901946, 368851330, 1349090101, 1809548337, 1285923731], [778967981, 1189072858, 1065372358, 472165596, 386507692, 1288564443, 705980972, 235399032, 1328836513, 43003779, 1697457397, 2121559954, 1375397775], [54985993, 680452053, 229118399, 1237292518, 1279288999, 658495212, 881672426, 132456456, 514924116, 893091556, 934722338], [1106592704, 1974913103, 1024117966, 213117623, 1079494265, 1281072279, 1932333822, 1986594504, 1556003154], [1803081681, 1876396344, 1278424689, 13758698, 1065478366, 1918611225, 1710662089], [13746491, 1450254978, 1319662886, 412392495], [], [1]]
  ]
private theorem cell_45_21 : (CJ0.blockMatrix source 45 ((21 : ℤ)-28)).rank ≤ 191 :=
  Fast.cell (z := matrix_45_21) (Fast.bands [(17, 17, 1), (18, 18, 2), (19, 19, 3), (20, 20, 4), (21, 21, 5), (22, 22, 6), (23, 23, 7), (24, 24, 8), (25, 25, 9), (26, 26, 10), (27, 27, 11), (28, 28, 12), (29, 29, 13), (30, 30, 13), (31, 31, 13), (32, 32, 13), (33, 33, 13), (34, 34, 12), (35, 35, 11), (36, 36, 10), (37, 37, 9), (38, 38, 8), (39, 40, 6), (40, 42, 4), (41, 44, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_45 (u : ℕ) : ℕ :=
  match u with
  | 20 => 196
  | 21 => 191
  | u => nominal 45 u

private theorem bound_45 (u : ℕ) :
    (CJ0.blockMatrix source 45 ((u : ℤ)-28)).rank ≤ allowance_45 u := by
  unfold allowance_45
  split
  · exact cell_45_20
  · exact cell_45_21
  · exact (block_rank_le 45 _).trans (rank_le_nominal 45 _)

theorem grade_45 : (∑ u ∈ Finset.range (93-45), (CJ0.blockMatrix source 45 ((u : ℤ)-28)).rank) ≤ 4474 := by
  refine (Finset.sum_le_sum fun u _ => bound_45 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_45)]
  decide +kernel

private def matrix_46_19 : CJ1.Block where
  bank := .rightLow
  cap := 192
  free := [(25, 0), (26, 0), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 1, 3, 3, 1], [0, 0, 0, 0, 9, 20, 9, 2130706427, 2130706429], [0, 0, 0, 36, 36, 2130706373, 2130706352, 2130706418, 6], [0, 0, 0, 84, 2130706361, 2130706073, 2130706293, 129, 60, 2130706429], [0, 0, 126, 2130705971, 2130705839, 630, 770, 45, 2130706358, 1], [0, 0, 126, 2130705425, 378, 2772, 630, 2130705341, 2130706100, 42], [0, 84, 2130705173, 3024, 3234, 2130702275, 2130702905, 280, 381, 2130706424], [0, 36, 2130705449, 5400, 2130703697, 2130694883, 0, 4788, 860, 2130706244], [9, 2130705956, 5175, 2130694058, 2130699107, 16632, 8316, 2130704093, 2130705398, 36], [1, 2130706301, 2901, 2130690483, 13950, 26928, 2130698117, 2130694553, 2130705578, 480], [2130706417, 900, 2130695744, 31265, 1782, 2130667229, 2130698117, 7128, 1620, 2130706349], [120, 2130702653, 26481, 2130667901, 2130674753, 28512, 16632, 2130705641, 2130705677], [2130705873, 10920, 2130660296, 24167, 51975, 2130702275, 2130694883, 2130705047, 126], [1820, 2130683501, 57057, 7150, 2130661883, 2130695345, 3234, 756], [2130702065, 36036, 2130657956, 2130674258, 19800, 10296, 378, 2130706307], [8008, 2130663533, 24453, 34320, 2130705641, 2130702545, 2130705971], [2130694993, 38610, 2130705146, 2130686270, 2130702248, 414, 84], [12870, 2130680693, 2130697424, 6318, 2250, 144], [2130694993, 12012, 7917, 2130706108, 2130705983, 2130706397], [8008, 2130703157, 2130702884, 2130705933], [2130702065, 0, 861, 165, 9], [1820, 420, 2130706364, 2130706419], [2130705873, 2130706253, 2130706418, 2130706432], [120, 36, 3], [2130706417, 2130706430], [1]],
    [[0, 0, 0, 0, 16, 49, 50, 17], [0, 0, 0, 0, 144, 330, 158, 2130706337, 2130706365], [0, 0, 0, 576, 621, 2130705493, 2130705077, 2130706163, 102], [0, 0, 0, 1344, 2130705401, 2130700553, 2130703893, 2074, 1040, 2130706365], [0, 0, 2016, 2130699251, 2130696269, 9630, 13020, 1010, 2130705143, 17], [0, 0, 2016, 2130690557, 4452, 45144, 12600, 2130688681, 2130700499, 720], [0, 1344, 2130686483, 46032, 56364, 2130642677, 2130645575, 3220, 6652, 2130706279], [0, 576, 2130690809, 84120, 2130672017, 2130517013, 2130695345, 79128, 16140, 2130703159], [144, 2130698846, 81330, 2130519458, 2130569417, 259182, 149688, 2130671513, 2130687973, 621], [16, 2130704331, 45806, 2130459433, 192300, 451308, 2130601097, 2130505265, 2130687353, 8430], [2130706178, 14252, 2130539225, 472810, 82632, 2130081545, 2130534569, 113256, 29925, 2130704969], [1904, 2130646973, 409122, 2130150761, 2130142133, 418176, 293832, 2130700889, 2130692897], [2130697593, 170380, 2130006097, 293722, 857835, 2130695345, 2130514703, 2130678845, 2226], [28560, 2130352261, 842478, 211640, 2130013433, 2130487445, 47124, 13944], [2130638365, 549276, 2130026897, 2130127283, 272250, 180576, 10668, 2130704165], [123760, 2130064077, 294866, 566280, 24288, 2130643697, 2130697445], [2130531401, 563420, 48906, 2130396695, 2130622808, 4392, 1554], [194480, 2130346073, 2130528827, 83928, 39420, 3204], [2130536263, 155012, 134680, 4030, 2130699533, 2130705737], [116688, 2130674037, 2130651287, 2130695833, 2130706133], [2130644553, 2130698789, 11592, 2910, 189], [24752, 8540, 2130706155, 2130706249], [2130699293, 2130703413, 2130706049, 2130706407], [1360, 516, 54], [2130706297, 2130706405, 1], [0, 2130706431], [1]],
    [[0, 0, 0, 0, 136, 424, 441, 153], [0, 0, 0, 0, 1224, 2880, 1459, 2130705623, 2130705821], [0, 0, 0, 4896, 5616, 2130698648, 2130694446, 2130703868, 918], [0, 0, 0, 11424, 2130698561, 2130655718, 2130682373, 17539, 9540, 2130705821], [0, 0, 17136, 2130646961, 2130615419, 77490, 115920, 11365, 2130694688, 153], [0, 0, 17136, 2130573377, 26334, 387156, 127980, 2130554981, 2130650514, 6534], [0, 11424, 2130538433, 374094, 509586, 2130193019, 2130156065, 14070, 61471, 2130705038], [0, 4896, 2130574529, 698250, 2130479345, 2129077883, 2130517937, 684558, 159660, 2130676410], [1224, 2130642281, 680445, 2129196038, 2129415077, 2116422, 1399860, 2130442373, 2130532193, 5671], [136, 2130688641, 384831, 2128666343, 1422600, 3931488, 2130060557, 2128929977, 2130489893, 78380], [2130704273, 120043, 2129313026, 3825315, 1046562, 2125510715, 2128935125, 926244, 292320, 2130692924], [16065, 2130208509, 3373083, 2126396621, 2125606283, 3164832, 2686068, 33264, 2130578102], [2130632177, 1416820, 2125018478, 1901757, 7308675, 382536, 2129066333, 2130417683, 20826], [238680, 2127786621, 6683859, 2355210, 2125138673, 2128533185, 331254, 136212], [2130140945, 4478656, 2125551998, 2125513388, 1871100, 1621026, 141498, 2130684803], [1021020, 2125545069, 1926639, 4753320, 516318, 2130198257, 2130613907], [2129274353, 4433572, 781209, 2128288160, 2129879708, 7524, 15246], [1575288, 2127963693, 2129073230, 537498, 346200, 37152], [2129345073, 1103102, 1127763, 111345, 2130656963, 2130699287], [918918, 2130532597, 2130283010, 2130599693, 2130699983], [2130229073, 2130612157, 73143, 24615, 2109], [185640, 74228, 4833, 2130705719], [2130655025, 2130683353, 2130702320, 2130706082], [9180, 3236, 405], [2130705617, 2130706405, 27], [0, 2130706405], [0, 2130706432], [1]],
    [[0, 0, 0, 0, 816, 2584, 2736, 969], [0, 0, 0, 0, 7344, 17680, 9424, 2130701645, 2130702557], [0, 0, 0, 29376, 35496, 2130661073, 2130632067, 2130689333, 5814], [0, 0, 0, 68544, 2130664001, 2130398993, 2130548093, 103588, 61560, 2130702557], [0, 0, 102816, 2130358001, 2130137249, 437535, 721980, 86830, 2130631193, 969], [0, 0, 102816, 2129918177, 98784, 2330328, 884520, 2129806541, 2130336009, 41724], [0, 68544, 2129706833, 2155104, 3201660, 2127806921, 2127241685, 2130694253, 399646, 2130697541], [0, 29376, 2129919809, 4101600, 2129671577, 2120902793, 2129049569, 4111128, 1107060, 2130512709], [7344, 2130323321, 4025520, 2122047608, 2122375385, 12116412, 9025632, 2129396123, 2129549573, 36442], [816, 2130600081, 2285136, 2118773213, 7491660, 23870088, 2128244897, 2119870289, 2129024873, 512820], [2130693513, 714448, 2122491107, 21973380, 7859742, 2100476585, 2118526265, 5121072, 2007180, 2130618709], [95760, 2127758061, 19703124, 2106869321, 2098970333, 16684272, 16798320, 820512, 2129850137], [2130265538, 8338540, 2097908759, 8652072, 43349625, 4756752, 2121198473, 2128592321, 137151], [1410864, 2113649421, 37772280, 16447860, 2099442233, 2116369649, 1345344, 936600], [2127380825, 25920076, 2102698739, 2098814573, 8812980, 9771696, 1237068, 2130561161], [5969040, 2101199709, 9003852, 27696240, 4510968, 2128057337, 2130036617], [2122392413, 24912316, 6108102, 2117513825, 2125415258, 2130488057, 105420], [9069840, 2115711453, 2120616353, 2349828, 1959900, 299304], [2122946681, 5697692, 6514326, 958620, 2130523583, 2130654665], [5173168, 2130055237, 2128429613, 2130053513, 2130633293], [2128061063, 2130055237, 327474, 119880, 16599], [1007760, 434084, 48024, 5676], [2130435113, 2130582373, 2130684311, 2130703157], [46512, 15476, 756], [2130702557, 2130706405, 378], [0, 2130706405], [0, 2130706405], [], [1]]
  ]
private theorem cell_46_19 : (CJ0.blockMatrix source 46 ((19 : ℤ)-28)).rank ≤ 192 :=
  Fast.cell (z := matrix_46_19) (Fast.bands [(0, 19, 28), (1, 20, 26), (2, 21, 24), (3, 22, 22), (4, 23, 20), (5, 24, 18), (6, 25, 16), (7, 26, 14), (8, 27, 12), (9, 28, 10), (10, 29, 8), (11, 30, 6), (12, 31, 4), (13, 32, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_46_20 : CJ1.Block where
  bank := .leftLow
  cap := 189
  free := [(11, 2), (11, 3), (11, 4), (12, 0), (12, 1), (12, 2), (13, 0)]
  vectors := [
    [[2082011143, 1069221090, 292188212, 379733460, 1000291108, 2096207845, 1266217513, 766020678, 668095424, 965364218, 444009072, 1311302538, 1232499690, 56151926, 1519663220, 1582989197, 1235609968, 2124633335, 591028037, 2121249299, 1503093993, 306263894, 771139623, 1533114163, 388402131, 1776842874, 500115322], [1031839400, 657244143, 2129500194, 1192450085, 612841884, 21503951, 764821613, 1230638122, 1721146503, 1764563653, 11490183, 117636205, 816591138, 1053066913, 1311304488, 1380821046, 651818288, 2057975958, 781068683, 1117122297, 860569583, 1641165727, 1035020186, 2006522849, 1802194017], [2047924411, 1344062697, 294900371, 479804123, 82352016, 30714994, 76332556, 2126917461, 1980851348, 411237011, 1786176452, 1645992408, 744068710, 691876200, 2016916646, 1372104232, 70271820, 280435944, 1671392979, 1125703371, 1423066469, 2017487131, 1049669978], [945691651, 1674116517, 1333468372, 906785919, 1299157814, 1687566065, 864679033, 1712020943, 1359680253, 739913483, 2029789077, 164745860, 517921319, 1271834924, 1861988887, 428610646, 290694888, 16712672, 916838593, 214739074, 74048768], [2063392327, 2015198437, 1260924740, 1623587311, 7539429, 1069068702, 1578268311, 337394251, 1279313997, 1616298192, 85931754, 2049916439, 1653383118, 2037541412, 1212292917, 1037013734, 1072050393, 966929207, 1013783207], [1216451914, 297041494, 1246959373, 60596777, 1142810069, 732791739, 55258831, 706847567, 589613914, 1401417058, 1846328933, 840880479, 1029740802, 1400909908, 1154025166, 753385794, 1394402212], [612415186, 534144660, 1991495635, 709453494, 476833641, 1234768735, 260941136, 385846214, 1413807010, 571443768, 1107009085, 2116596170, 768368783, 203453489, 1677368290], [328120484, 41534244, 231660900, 1060270247, 1313212177, 833376034, 1360986515, 1291604150, 1655270374, 1787049668, 840739760, 2079670220, 301391797], [440406149, 88296057, 163702127, 1570566714, 738879123, 1156741466, 137230049, 1807973115, 546792890, 1937423761, 1053407345], [1026110522, 1636162546, 1427130672, 1313197333, 272045069, 2068388162, 1397592879, 1549342347, 1347323191], [31365511, 1078099928, 2003812131, 1623988332, 278276737, 1567903620, 1212743530], [1794422323, 891840355, 1]],
    [[1909531493, 1294793887, 109499560, 1610422093, 589918617, 1637782741, 1062424869, 268147759, 457037870, 1708364026, 1785277182, 10343520, 440663765, 481785646, 435056094, 1378336170, 87549869, 1474882955, 1942557037, 2021483230, 580022730, 1984442042, 528679686, 400630311, 1228318861, 269708133, 74416250], [23846378, 189031800, 1034455864, 1783754397, 519070919, 1185102575, 252695110, 1380629849, 662019074, 1847044463, 1753100428, 1246682333, 135337219, 2126409120, 2080088743, 243797987, 1731670806, 1186503330, 1838088236, 1328817949, 1642460620, 957322002, 570345386, 2056043173, 1712037451], [537162508, 146832648, 1605000035, 330178642, 119962795, 914603652, 1953175394, 822770047, 1140818088, 1929003941, 1325715112, 616248673, 980112067, 1820127730, 169067027, 337130216, 1508400303, 1709468097, 2026252461, 1408710810, 4127961, 1272943359, 1697469190], [24981922, 1119235136, 1584816628, 253879376, 1983521434, 999611275, 1707534525, 2107476680, 1636574021, 440751975, 2123189543, 999178919, 1269582639, 1054977093, 1348361686, 948064950, 2034406376, 1796053856, 1911293878, 1497556895, 498965623], [1454925958, 1840324782, 540619693, 2080285855, 2011634328, 403303535, 242451371, 1343978051, 1707992349, 1424129130, 1347917844, 6606869, 1995251719, 894833833, 1621896973, 157777654, 635881270, 266473962, 1657391054], [1402496655, 1957940350, 1949888959, 516882965, 682493292, 397104331, 1384742519, 1900330408, 1928338662, 134658071, 22951456, 2012834181, 1701954899, 1788762814, 1786098113, 612607577, 739058623], [704608918, 2033673850, 262954554, 597733405, 169131319, 1193087978, 501190171, 1971851574, 1845950863, 1015324844, 1604885370, 2079013076, 141311986, 953753942, 327548418], [198177652, 1412164105, 2056384653, 44050306, 1688228914, 1880749236, 437970187, 2075007477, 235967178, 937352704, 550513012, 1987405616, 1568240687], [720117762, 351803184, 310831600, 1762013276, 410615087, 2041398173, 398658176, 1768945402, 701690886, 2106267426, 695760536], [976637720, 24736402, 1956538855, 1079460613, 1792202713, 12460331, 1709122823, 1841047451, 1921785565], [1804652431, 386155887, 20480683, 1947955843, 938674156, 1106889074, 751774151], [1910370367, 174300580, 0, 1]],
    [[1013361762, 1535706997, 1823386047, 1478167603, 1482859934, 1572843735, 907398669, 2122118042, 1203174351, 1487591776, 1139331255, 1851125436, 918052394, 1306490238, 752481112, 2126592453, 322120294, 2081377051, 1989291844, 2127954783, 2019682453, 1024494610, 69730534, 1566523211, 1149387431, 2129491676, 1932858744], [2008767638, 1533980151, 925513947, 29832990, 942987924, 337706694, 394724841, 236845115, 256706320, 824185314, 1228211077, 383195657, 1119928583, 233751982, 568777291, 364242121, 1853833302, 809078666, 419327112, 1355146946, 1606770801, 131553582, 676976882, 1824643320, 576896693], [1244513098, 1644710837, 2117898451, 1900837216, 312561516, 258591547, 593111223, 1268594674, 763120989, 1249196877, 1290647163, 944973880, 67644629, 437757746, 640324330, 435510145, 1985597176, 1715072948, 906920391, 1509859970, 1957135026, 1176218589, 1080340561], [797310065, 1049654097, 598350905, 1511716156, 2093275269, 801542833, 2040478322, 90806421, 207565241, 234991278, 72764383, 5839218, 258767052, 664317919, 1990484520, 1547602864, 219060845, 1323650127, 196522763, 502880704, 1388840614], [613164029, 1277249446, 918234077, 708116285, 1628346707, 813467830, 88659634, 1723103173, 1107882017, 1130721667, 1662296149, 1383673158, 1475348503, 447436273, 572338286, 591111838, 1057752860, 43050228, 198238849], [638080480, 1941208006, 1527572026, 556329906, 2010832224, 1917378249, 1030301590, 814108280, 1715862674, 404408800, 935403916, 1786637067, 1924838891, 2059458664, 219814486, 784899715, 539446018], [818064908, 740512506, 627224301, 610839877, 1982330021, 1739461126, 966900282, 132035893, 362159319, 484780508, 846244019, 1463882080, 700162717, 712260369, 317813243], [1099122803, 1982243014, 2021060140, 1392460971, 1807803751, 1971447241, 122959612, 524015669, 328512691, 548549158, 161610680, 1046158769, 1621908421], [1427259655, 1666631906, 1791774772, 1554252137, 1798948259, 2012750275, 1953777520, 1425492420, 1926411016, 1048415487, 1795605261], [1748480954, 271302464, 545182915, 388731827, 365501312, 1126408764, 2089174094, 833663775, 1262467544], [2008792190, 620562443, 739567243, 1661369536, 764229976, 1481941606, 487612147], [23492420, 1493284772, 0, 0, 1]],
    [[448554032, 728328605, 1558847743, 1882077913, 672346569, 964991856, 1855886801, 1799066250, 1633948730, 2081873157, 1540783052, 274441807, 207198136, 1952208718, 670926806, 310571046, 871010624, 1472185909, 195050140, 123459513, 1202661396, 1493646224, 251658438, 74752159, 272919834, 542848612, 2093288768], [1850338183, 111693095, 216097876, 574903322, 367443952, 352461519, 1617084370, 743309123, 1897160321, 29174599, 1931378073, 1744541075, 747420790, 188744107, 1103653053, 1503662300, 50347341, 809403700, 338964220, 1634201764, 905403305, 1068302772, 1734901667, 1434979628, 496208034], [1401771416, 1793949439, 1564130328, 99647253, 472129384, 209123989, 666793534, 1460637922, 722527432, 1257920051, 2058990354, 829375798, 679109054, 1157314653, 1611268320, 130159635, 2071316206, 236964326, 314202540, 1259268948, 1213124983, 942435512, 121560574], [112135779, 896904930, 1173420678, 850547548, 726674414, 2065402290, 1048284297, 1723737222, 1465333477, 1683994418, 1885917641, 2000027343, 930533187, 300145506, 1913482192, 1228768838, 1070041380, 1972846, 2080408102, 849742742, 1841526587], [1121419753, 1289477267, 1567265404, 530177062, 531317381, 629296007, 687273612, 2039505164, 206440714, 1679683078, 1422337904, 350300296, 170821131, 564912439, 1182688580, 582725768, 233621031, 429317294, 317909311], [1177492520, 672749524, 1007538033, 1102298222, 572804383, 1118681881, 1750774647, 601945942, 892161813, 1632829857, 2112365043, 1284322488, 1917502247, 763629996, 1632768273, 682763195, 34261406], [1289636128, 1233502315, 1456803188, 1951195925, 806258781, 2109014583, 1838370644, 381389519, 936743097, 382171491, 151621354, 126252286, 1486446237, 105475748, 619496790], [336426192, 1121388062, 1625485604, 554553105, 287360856, 584501608, 977009804, 1674127814, 1681575980, 96997535, 408281964, 633897537, 1538994826], [1457851193, 841050294, 672571309, 669868969, 88406371, 1250026867, 758380042, 310365684, 1756099975, 554563460, 314370458], [1401780313, 1121417214, 1906308805, 335236273, 943633847, 386137916, 105577097, 1848264113, 1850429611], [1177495600, 784995266, 1569965218, 1233253087, 53448916, 766948238, 678510476], [1794279102, 1009282001], [1]],
    [[1315490671, 1827834149, 630658896, 1266365642, 1728643528, 1280434151, 327496505, 1304638342, 739792054, 1302924153, 777968332, 332408314, 1692481174, 469020636, 193057466, 1684090271, 1446728567, 2124384096, 645377753, 285678907, 675128132, 124304907, 916870298, 1351046547, 2103520547, 432930513, 268727041], [1678270518, 784025762, 477354114, 833072541, 1886815908, 1986689313, 1028895602, 290878684, 1874886226, 1575327738, 1304213390, 478696043, 485974649, 838180049, 2000500420, 1708881763, 1703027980, 183521558, 490559775, 898642544, 617827988, 1824366389, 1375714062, 247455217, 938133104], [1170979719, 53587910, 233002796, 503224915, 907042847, 61910726, 843055477, 1715313136, 471313154, 1693051573, 1645572216, 1445326410, 974508882, 524777276, 618000789, 205304370, 651919906, 1223876531, 1565881475, 1549126044, 1263882300, 509463177, 10564], [1994932909, 385998533, 778840252, 209680789, 120635063, 1268916493, 241671411, 1951597293, 647707804, 51392195, 150301487, 34998340, 795091911, 1938150608, 2113794791, 689645769, 746224483, 408460417, 929542530, 1535581117, 1879881811], [2090031857, 117596330, 1239633850, 218590581, 1418848138, 30008159, 1832115034, 469354821, 1160735975, 833460909, 1818330718, 731691734, 1124836672, 1807837872, 932241186, 2020901299, 1025509644, 971023947, 906070079], [1526884765, 1563700058, 1820471469, 464131707, 1055370620, 445894539, 1117136734, 1526805049, 265728121, 246203232, 93195798, 1900298990, 162977507, 1497173504, 1830598322, 1973225400, 163647514], [376099835, 365076367, 251430653, 601785579, 1195392350, 253522639, 959363679, 1575849522, 249152997, 301519504, 1643876934, 1825395453, 2021490854, 1793351929, 935087587], [838991702, 402884831, 1016486363, 780156996, 1199117857, 303021274, 1065226791, 257796729, 1853316003, 1126079040, 723113375, 1967865403, 1861691456], [855462135, 1014439350, 1144647966, 1000629495, 940901953, 1323921464, 2029556282, 1822697700, 2082788195, 872130651, 1064340277], [496119336, 1254621016, 1569573420, 1195563095, 615450408, 465841711, 1118575784, 875235185, 1631541672], [1962277940, 2026584546, 1443531995, 1050841708, 2060308991, 827967115, 1545151376], [1063133283, 1820345416], [0, 1]],
    [[535689341, 1224542628, 134092355, 73950559, 327325477, 1801069305, 1796103943, 1835505927, 493683015, 1868125336, 1648000725, 1918420467, 807079549, 767016373, 665826027, 1765757586, 496644700, 1166983718, 213898380, 116834048, 9603060, 656214241, 389664840, 424851690, 1860797897, 188029708, 1936270150], [1934779378, 403904131, 1743304757, 1920566273, 466111072, 1469133018, 1741458048, 1207424740, 1495536390, 625933006, 1897981660, 1996935286, 14531104, 1051171025, 1448166477, 498995979, 1042054056, 1601856378, 1405153628, 1514720971, 1127840133, 1216144578, 1702051303, 1029243337, 1742043169], [1915147807, 1111224279, 450929906, 1183570250, 2045971549, 1377224505, 780788649, 1877049941, 77871136, 2126123612, 160604488, 1614994590, 1221590477, 254480668, 587330334, 532184432, 1739205368, 966358261, 2068386547, 1308936471, 1320134953, 135982715, 410057239], [910827420, 1052718494, 857171346, 81139685, 932459345, 1046972615, 994776788, 2036874640, 1766610365, 163824752, 1252272823, 746326879, 1200664204, 193313245, 20084602, 1544680788, 930329281, 63010786, 1737524942, 2109909522, 2099214654], [1486557442, 459883896, 1417354553, 1521083360, 497380014, 518518312, 1578638892, 245561815, 204567221, 1272349119, 424620421, 1674384162, 859729817, 963569261, 1213499829, 571199182, 706199564, 1771290765, 384776343], [1945664232, 2089499303, 912961288, 244862256, 1762963828, 1314611738, 278067243, 1478053595, 826172099, 1560612250, 837228560, 1393506944, 1577908526, 1187226581, 816923973, 670313014, 121411511], [591474149, 570093066, 661251084, 1512963686, 1463782838, 1059820944, 1603294640, 551776525, 812496678, 90180503, 401963489, 390720130, 158452893, 1209938715, 2009255039], [2119432851, 1578300966, 332763434, 1279729526, 433322517, 657728830, 548182894, 1119684553, 320584075, 545587499, 1518522956, 154255364, 1567006813], [571453831, 531801884, 160939278, 301657266, 1284346344, 1341150604, 944842188, 463812890, 1912089749, 779635389, 92118041], [642982747, 1765675698, 1021036057, 1042219489, 1815018902, 1893786296, 906579518, 1032775534, 1199596147], [637345958, 1486751819, 247629901, 2051790394, 986430115, 986384087, 1341244406], [988576256, 557847789], [0, 0, 1]],
    [[863911052, 1364357627, 1207859325, 484607331, 1532478230, 884770870, 536992415, 60047413, 722818955, 1993124495, 908729029, 486995581, 1336432002, 1605533872, 417985747, 994333398, 1579074331, 12395435, 894300643, 1854484660, 2083190741, 1700137632, 442696512, 1377252156, 1769490188, 2051639479, 1361864070], [1551302948, 689436528, 1654558558, 105183807, 1761755074, 122513169, 336989218, 609189627, 665380137, 921521475, 815002860, 1534374185, 828140647, 239459471, 949607958, 1171710057, 1906566598, 2019915350, 859077975, 114941592, 652308862, 795880750, 1850678618, 2007434800, 1521085745], [1042508736, 733055826, 1602803266, 1147677395, 1141311570, 2038080713, 1211318400, 419182269, 1809248364, 26417849, 829664198, 1170094049, 412128841, 914052957, 1626495431, 553297831, 1408514707, 626393958, 1024138412, 1586583451, 1574464097, 1734462558, 1081025891], [1320788306, 70591383, 18397809, 1014239725, 710913556, 1304930308, 1024355989, 597794630, 123318376, 1339400755, 2081322303, 1930962233, 817693203, 1051427334, 285629188, 1012450018, 1093787062, 1705533344, 284325310, 380386242, 176775854], [107988682, 2128618099, 1760854276, 288528541, 704318866, 1031629572, 851029521, 1323957361, 1821362894, 1811653766, 226443961, 1479804693, 1483193076, 416033582, 2116878763, 1203497833, 33146396, 192753279, 210853147], [1518076187, 269964881, 1193982024, 1605977949, 2063232177, 952020155, 958310868, 2027760250, 1275364399, 483086143, 191181702, 1520233397, 937988124, 1363329454, 1276789378, 1534801672, 572656707], [1142191412, 1231485406, 2018486578, 819467360, 458480442, 642415059, 910401618, 169010698, 467746426, 1257743161, 1510526847, 319421243, 1471553229, 133901015, 1648956989], [963594247, 1686287358, 882559170, 290279190, 1749082832, 994309125, 1835199561, 581305554, 752826489, 1348284158, 566853298, 213877243, 2098329613], [834838149, 1027971026, 822356340, 1690216657, 450925357, 1780749937, 2094626535, 630742051, 1631831781, 1451858454, 12958811], [608476575, 1370629304, 1264708774, 1752652438, 1243210957, 1727182993, 1745244203, 1836835334, 1282548003], [137062982, 1156728392, 814068740, 1586582827, 1922827138, 1865542131, 1503517960], [1403857260, 1549227095], [], [1]]
  ]
private theorem cell_46_20 : (CJ0.blockMatrix source 46 ((20 : ℤ)-28)).rank ≤ 189 :=
  Fast.cell (z := matrix_46_20) (Fast.bands [(18, 18, 1), (19, 19, 2), (20, 20, 3), (21, 21, 4), (22, 22, 5), (23, 23, 6), (24, 24, 7), (25, 25, 8), (26, 26, 9), (27, 27, 10), (28, 28, 11), (29, 29, 12), (30, 30, 13), (31, 31, 13), (32, 32, 13), (33, 33, 13), (34, 34, 13), (35, 35, 12), (36, 36, 11), (37, 37, 10), (38, 38, 9), (39, 40, 7), (40, 42, 5), (41, 44, 3), (42, 46, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_46_21 : CJ1.Block where
  bank := .leftLow
  cap := 181
  free := [(12, 1)]
  vectors := [
    [[923306121, 426141288, 213070672, 1420471338, 3731, 1704593502, 1988834197, 1705464424, 1069287556, 725098538, 688260029, 1421109239, 1362933565, 850624376, 1762007636, 1016327392, 1715052474, 1244329033, 1136371870, 2108271762, 80735450, 896277684, 80735450, 2108271762, 1136371870, 1244329033], [923306121, 1633541600, 710235505, 710235833, 1420474331, 284119171, 1704715026, 749398, 1068538158, 1787266813, 1031699649, 389409590, 973523975, 2007806834, 1884907235, 1262126590, 452925884, 791403149, 344968721, 1763303041, 448138842, 448138842, 1763303041, 344968721], [923306121, 710235479, 26, 710235807, 710238524, 1704587080, 127946, 621452, 1067916706, 719350107, 312349542, 77060048, 896463927, 1111342907, 773564328, 488562262, 2095070055, 827039527, 1648635627, 114667414, 333471428, 114667414], [923306121, 1917635791, 213070668, 497165139, 213073385, 1491513695, 639320684, 1492007201, 1706615938, 1143440602, 1299615373, 908151108, 2119019252, 1123030088, 1781240673, 838028022, 1257042033, 1700703927, 2078638133, 166735714], [923306121, 994329670, 1349447431, 1278424141, 1065355677, 426158018, 213162666, 1278844535, 427771403, 715669199, 583946174, 324204934, 1794814318, 1458922203, 322318470, 515709552, 741332481, 959371446], [923306121, 71023549, 1278423882, 259, 1065355418, 1491509033, 852360066, 426484469, 1286934, 714382265, 2000270342, 454641025, 1340173293, 118748910, 203569560, 312139992], [923306121, 1278423861, 21, 238, 1065355180, 426153853, 426206213, 278256, 1008678, 713373587, 1286896755, 1298450703, 41722590, 77026320], [923306121, 355117740, 1775588714, 355117957, 710237223, 1846623063, 710289583, 1420695106, 711020005, 2353582, 1284543173, 13907530], [923306121, 1562518052, 213070662, 142047295, 568189928, 1278433135, 1562562881, 1988838658, 852887780, 1280172235], [923306121, 639211931, 1704565164, 568188564, 1364, 1278431771, 284131110, 1704707548], [923306121, 1846612243, 1988659354, 710235643, 1420472154, 1988666050], [923306121, 923306122, 1065353232, 1775588844], [923306121, 1]]
  ]
private theorem cell_46_21 : (CJ0.blockMatrix source 46 ((21 : ℤ)-28)).rank ≤ 181 :=
  Fast.cell (z := matrix_46_21) (Fast.bands [(18, 18, 1), (19, 19, 2), (20, 20, 3), (21, 21, 4), (22, 22, 5), (23, 23, 6), (24, 24, 7), (25, 25, 8), (26, 26, 9), (27, 27, 10), (28, 28, 11), (29, 29, 12), (30, 30, 13), (31, 31, 13), (32, 32, 13), (33, 33, 13), (34, 34, 13), (35, 35, 12), (36, 36, 11), (37, 37, 10), (38, 38, 9), (39, 39, 8), (40, 41, 6), (41, 43, 4), (42, 45, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_46 (u : ℕ) : ℕ :=
  match u with
  | 19 => 192
  | 20 => 189
  | 21 => 181
  | u => nominal 46 u

private theorem bound_46 (u : ℕ) :
    (CJ0.blockMatrix source 46 ((u : ℤ)-28)).rank ≤ allowance_46 u := by
  unfold allowance_46
  split
  · exact cell_46_19
  · exact cell_46_20
  · exact cell_46_21
  · exact (block_rank_le 46 _).trans (rank_le_nominal 46 _)

theorem grade_46 : (∑ u ∈ Finset.range (93-46), (CJ0.blockMatrix source 46 ((u : ℤ)-28)).rank) ≤ 4271 := by
  refine (Finset.sum_le_sum fun u _ => bound_46 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_46)]
  decide +kernel

private def matrix_47_18 : CJ1.Block where
  bank := .rightLow
  cap := 188
  free := [(26, 0), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 10, 14, 0, 2130706429], [0, 0, 0, 0, 45, 20, 2130706373, 2130706403, 6], [0, 0, 0, 120, 2130706313, 2130706133, 10, 80, 2130706429], [0, 0, 0, 210, 2130705773, 2130705983, 700, 290, 2130706343, 1], [0, 0, 252, 2130704837, 792, 2520, 2130706153, 2130705827, 48], [0, 0, 210, 2130704081, 4620, 2772, 2130702023, 2130705173, 556, 2130706423], [0, 120, 2130704153, 9360, 2130701813, 2130695345, 2520, 2380, 2130706183], [0, 45, 2130704963, 11025, 2130686633, 2130699503, 16632, 2520, 2130704533, 45], [10, 2130705823, 8200, 2130675533, 20460, 27720, 2130695345, 2130701033, 750], [1, 2130706285, 3816, 2130679003, 54120, 2376, 2130667625, 2130705641, 4005, 2130706313], [2130706417, 1020, 2130691859, 60840, 2130649013, 2130668417, 27720, 7128, 2130704993], [120, 2130702093, 37856, 2130613483, 26235, 55440, 2130699503, 2130701021, 210], [2130705873, 12740, 2130635999, 97240, 19800, 2130664853, 2130701813, 1848], [1820, 2130679133, 96096, 2130642083, 2130661883, 15840, 4620, 2130706181], [2130702065, 44044, 2130610051, 17160, 36960, 2130705905, 2130704837], [8008, 2130652093, 69498, 12870, 2130689768, 2130704201, 210], [2130694993, 51480, 2130672971, 2130689273, 3420, 900], [12870, 2130669253, 8008, 9230, 300, 2130706313], [2130694993, 20020, 1638, 2130703833, 2130706133], [8008, 2130698789, 2130704249, 270, 45], [2130702065, 1820, 826, 40], [1820, 2130706293, 2130706289, 2130706423], [2130705873, 2130706373, 6], [120, 20, 1], [2130706417, 2130706431], [1]],
    [[0, 0, 0, 0, 0, 16, 33, 17], [0, 0, 0, 0, 160, 235, 6, 2130706365], [0, 0, 0, 0, 720, 375, 2130705462, 2130705908, 102], [0, 0, 0, 1920, 2130704678, 2130701413, 2130706428, 1380, 2130706365], [0, 0, 0, 3360, 2130696203, 2130698243, 11200, 5245, 2130704888, 17], [0, 0, 4032, 2130681359, 10164, 42300, 2130703493, 2130695802, 822], [0, 0, 3360, 2130669263, 69762, 52074, 2130635873, 2130682423, 9655, 2130706262], [0, 1920, 2130670283, 145008, 2130648683, 2130517937, 33390, 42700, 2130702114], [0, 720, 2130683078, 172605, 2130411413, 2130560903, 268884, 54180, 2130672953, 775], [160, 2130696728, 129110, 2130231833, 269280, 485100, 2130545657, 2130606173, 13100], [16, 2130704076, 60297, 2130279708, 804210, 136026, 2130066101, 2130663269, 72000, 2130704348], [2130706178, 16156, 2130478100, 930540, 2129914763, 2129993633, 424116, 140976, 2130680918], [1904, 2130638133, 586677, 2129321478, 240075, 948024, 2130637133, 2130606179, 3690], [2130697593, 198940, 2129630540, 1382810, 491040, 2130041153, 2130597863, 33396], [28560, 2130284193, 1438437, 2129889188, 2129884733, 220770, 90090, 2130701939], [2130638365, 673036, 2129307464, 85800, 624030, 20592, 2130676739], [123760, 2129889045, 956241, 323895, 2130448868, 2130657653, 3822], [2130531401, 757900, 2130298454, 2130384683, 40200, 17568], [194480, 2130175903, 51051, 155545, 11730, 2130704183], [2130536263, 271700, 59241, 2130667693, 2130699983], [116688, 2130612157, 2130662480, 2175, 885], [2130644553, 17108, 14217, 1190], [24752, 1400, 2130704360, 2130706218], [2130699293, 2130704773, 2130706430], [1360, 380, 27], [2130706297, 2130706405], [0, 2130706432], [1]],
    [[0, 0, 0, 0, 0, 136, 288, 153], [0, 0, 0, 0, 1360, 2080, 108, 2130705821], [0, 0, 0, 0, 6120, 3600, 2130698163, 2130701573, 918], [0, 0, 0, 16320, 2130692753, 2130662333, 2130704757, 12600, 2130705821], [0, 0, 0, 28560, 2130621953, 2130629888, 93660, 50110, 2130692393, 153], [0, 0, 34272, 2130496769, 68376, 370440, 2130697613, 2130607737, 7452], [0, 0, 28560, 2130393953, 562716, 493416, 2130120533, 2130465773, 88750, 2130704885], [0, 16320, 2130401633, 1197720, 2130327593, 2129049569, 204120, 405300, 2130666933], [0, 6120, 2130509153, 1439175, 2128353401, 2129251133, 2239776, 599130, 2130394133, 7066], [1360, 2130624353, 1081980, 2126814893, 1896840, 4324320, 2129564369, 2129722553, 121140], [136, 2130686481, 506898, 2127167573, 6405630, 1760616, 2125312121, 2130011057, 685260, 2130687253], [2130704273, 136108, 2128801061, 7605000, 2124821213, 2124124913, 3226608, 1466784, 2130467033], [16065, 2130134253, 4850118, 2119638233, 938025, 8149680, 2130623273, 2129723297, 34335], [2130632177, 1655500, 2121920201, 10613460, 5088600, 2125417457, 2129412833, 319704], [238680, 2127221133, 11549538, 2125069373, 2123362613, 1370160, 928620, 2130663977], [2130140945, 5499676, 2119756637, 2130397553, 5157240, 523512, 2130413609], [1021020, 2124112989, 7158294, 3260400, 2128830218, 2130150233, 36876], [2129274353, 6008860, 2127967697, 2127900773, 123900, 181800], [1575288, 2126602333, 54054, 1223820, 184350, 2130684041], [2129345073, 2022020, 619164, 2130461513, 2130633293], [918918, 2130055237, 2130331331, 2130691673, 9255], [2130229073, 91364, 104328, 17100], [185640, 22820, 2130696551, 2130703973], [2130655025, 2130692533, 2130704741], [9180, 2420, 378], [2130705617, 2130706405], [0, 2130706405], [], [1]]
  ]
private theorem cell_47_18 : (CJ0.blockMatrix source 47 ((18 : ℤ)-28)).rank ≤ 188 :=
  Fast.cell (z := matrix_47_18) (Fast.bands [(0, 20, 28), (1, 21, 26), (2, 22, 24), (3, 23, 22), (4, 24, 20), (5, 25, 18), (6, 26, 16), (7, 27, 14), (8, 28, 12), (9, 29, 10), (10, 30, 8), (11, 31, 6), (12, 32, 4), (13, 33, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_47_19 : CJ1.Block where
  bank := .leftLow
  cap := 186
  free := [(10, 6), (11, 0), (11, 1), (11, 2), (11, 3), (11, 4), (12, 0), (12, 1), (12, 2), (13, 0)]
  vectors := [
    [[402112807, 747430709, 1252634293, 138074880, 892040754, 177056158, 624137380, 1548126001, 1645090702, 727346702, 814689674, 647667017, 1297801216, 1452495165, 2594070, 5274609, 106675005, 1705986118, 1462094928, 1790134005, 1609234142, 547058365, 458531231, 512828714, 93878818, 1535284256, 1930558416], [2110682700, 2128223864, 539542884, 563657232, 798582407, 1785355286, 864713626, 2111451807, 1877771103, 391717315, 793586016, 816311345, 1451630475, 720575, 1744877427, 971634150, 2087990206, 747319118, 1689607713, 1886505380, 625089210, 106170571, 536562076, 1624946418, 1944104416], [758419285, 969065344, 327573950, 527432637, 688037585, 539774207, 121783817, 1043718772, 950886233, 1420738994, 335095644, 1451402000, 1162390443, 1162643523, 1550546379, 582940419, 1988714276, 2070561115, 688857994, 1036562985, 1968098131, 1457569156, 1481339819], [606735428, 60335774, 320492212, 1534192789, 1653774353, 524227648, 927373465, 615059581, 398337267, 919301702, 1741896797, 193745449, 968617577, 290816068, 1647012418, 1744373376, 970372265, 1170892630, 47110575, 2022639543, 884553673], [1655631129, 61709346, 1033420440, 1894862378, 1302863937, 1442521521, 1768536577, 922421152, 438170361, 1741884143, 9842, 1452781899, 1065422462, 1259211497, 1162529637, 97464299, 1260107822, 32984986, 1643118396], [1774399955, 1632860252, 1662133020, 1766354974, 1845252190, 1468855444, 1927633270, 2087748783, 1741881553, 1065355159, 5994, 290567428, 1259094947, 871745130, 1162392108, 484600885, 145864281], [963041906, 1172049818, 83055954, 1799309612, 2100321500, 1283266378, 1606621402, 676527864, 1065353554, 1065354379, 1065356774, 968512670, 290574906, 1646508478, 96958139], [1352263415, 1469658669, 1376092592, 1785827377, 1120026769, 1125494126, 676527789, 50, 195, 670, 1065355264, 1355909695, 1162217283], [811358049, 1054654564, 778972168, 1437914422, 644366865, 676527779, 6, 27, 106, 1065353584, 1134], [1471032241, 586711695, 732901264, 1165924986, 927199123, 2005370761, 752014038, 13, 1065353269], [1200579558, 725504254, 229031645, 1656424854, 467160234, 1378692398, 1]],
    [[239358939, 652282470, 1708875282, 1626972930, 510065119, 479358072, 796330669, 2035068696, 1844586394, 589357955, 2113166747, 982463062, 839614635, 1083331638, 173988900, 1038399637, 1487353927, 714140693, 1335297629, 163159925, 70384606, 1752433989, 1092494231, 1345342847, 1117855713, 1964960831, 2106247593], [1974817886, 1597022500, 152487550, 695325148, 1079353125, 2109727001, 1729354943, 288905411, 839185097, 1209637543, 160236287, 1087983538, 451712554, 1655247900, 829269757, 1880492663, 287314106, 542989314, 430347323, 946818141, 300529587, 26023997, 393910328, 1142731767, 415328118], [1131328755, 148285094, 155803405, 1542127016, 1444205882, 1508750898, 1244498885, 1483551290, 1837039359, 621169341, 586132717, 1081077324, 1797305296, 905237801, 1330999520, 768269382, 1062437401, 1504358560, 510790331, 210415705, 115600109, 585018694, 1626388936], [904930069, 846144641, 1271156184, 1932983712, 601408250, 1352879740, 1240859315, 1486996421, 1873305251, 1602029027, 1633763977, 311932507, 942190668, 2096406304, 104556139, 1400679099, 1022037220, 1042907642, 886279497, 484164055, 43271943], [230249312, 1838699201, 365091822, 326675806, 1094745373, 77907439, 822772496, 239321863, 340502989, 211289745, 967573547, 252723415, 2005302302, 1746669061, 1910518056, 132207153, 24655588, 1793071477, 479424358], [172622228, 1274180669, 140700134, 346648510, 1849537721, 1530683279, 1929020039, 1655231420, 156534497, 540104469, 1302387996, 1065517228, 2067821448, 732653451, 1520848708, 1959353909, 2128785761], [1797386388, 1562358506, 614322038, 338800577, 1354060416, 39168870, 209648541, 171304155, 263237167, 1004966958, 1686138657, 1722372938, 317196563, 960860893, 245647555], [1908468324, 851704872, 1245816348, 2106811832, 1597074061, 337655537, 1518701530, 1277526074, 1223647625, 242012044, 601006340, 885856639, 1795037470], [1571209261, 1552211223, 938147539, 472229596, 1040115748, 1198648989, 976642006, 420710113, 777528849, 1738690778, 536292857], [1850952251, 1812553444, 167707350, 534791584, 508356508, 144272341, 130063290, 488582559, 801291614], [1682335740, 1912202013, 983957359, 225455111, 1813548709, 1809837879], [1]],
    [[28377877, 1722858630, 1508330414, 2020941937, 980556837, 1836756787, 958648570, 958353983, 203288335, 1149814646, 1789656583, 1306622640, 1563355154, 1035348902, 1681747425, 1965521014, 137888922, 1281088374, 893450825, 283993362, 1621749515, 838287895, 1551540681, 1974003974, 1766491514, 1177761997, 827790410], [1325780731, 1393204305, 1184791000, 789882282, 681166478, 1402891052, 1637915466, 2024715391, 1748651013, 1363312886, 162418636, 1818591826, 1801999247, 468446668, 1543294090, 788951651, 513417488, 1195897986, 1315825356, 1558622536, 1814193571, 1460334571, 1234039645, 225256546, 1889043907], [1084755579, 733668958, 356336523, 243085300, 316380816, 169770171, 2016972493, 1349551317, 878448339, 950155515, 968980092, 1077681271, 614725517, 1333297613, 338794866, 1341114141, 635132879, 1616737540, 736033025, 1392721388, 1504539733, 773165801, 2079225870], [15540978, 98227187, 739873654, 789520495, 1949744989, 1748430137, 1566229753, 1737618595, 197607332, 202251121, 1902117107, 541514701, 426173300, 1372389509, 503414689, 641210284, 354624249, 1085263960, 41523023, 386074746, 886625077], [1669317125, 551068089, 503089132, 1282090095, 1804968623, 2034522077, 403995411, 1790600472, 1033469892, 1062742296, 1724945877, 1800081221, 1613038870, 1587887049, 1966984414, 531201584, 361449575, 1124695271, 1797347305], [1784673692, 315419225, 2077112765, 198801732, 1836399186, 1805370893, 1270390174, 39825401, 1897603310, 2130421237, 1163097815, 930362397, 1465483822, 2116892629, 141001605, 681319136, 200777247], [1071848424, 1875902750, 792818474, 1795406079, 350131425, 2112645328, 710615788, 2036662137, 335964267, 832705363, 773548029, 929181104, 489310139, 1098070228, 328122511], [951314273, 2035240079, 1216304906, 240560766, 739086661, 1290189184, 1896512780, 209405233, 1846530490, 384121803, 1318212583, 1936486062, 1340436571], [1423072965, 1147314450, 1523775492, 2103545650, 1400180660, 439795414, 1261752023, 21757702, 150855368, 998461708, 1838109715], [1066655000, 1696701322, 1314185208, 545810637, 332930205, 585996162, 1967997792, 1976183397, 1430126821], [1302532518, 486079474, 899057544, 1477505945, 99783504, 9872702], [0, 1]],
    [[738901043, 2088761823, 2030725990, 546137398, 1279186754, 1916172613, 364893296, 1556289922, 1670015046, 503304555, 694899138, 382803713, 758330, 394694272, 952190450, 706272107, 441041947, 2080491643, 505412301, 1135578283, 599193867, 1525217722, 59556405, 1298440931, 364812716, 179168918, 452104764], [970865033, 1368313136, 1318447347, 801535210, 451637511, 1521321127, 1862560428, 1451997613, 1703418332, 1707881098, 1539871354, 895353979, 1681544727, 982483653, 865946038, 508745099, 300358621, 652323904, 790516343, 1732143151, 369357230, 677766289, 1358364517, 1523829676, 1195618427], [697491118, 1222801324, 216613182, 475384003, 248007472, 1301396652, 317208616, 1118220630, 1666154093, 931389569, 869052954, 2063723058, 425452263, 399731067, 138395236, 1921723336, 1271235418, 1985306109, 776421827, 1180980108, 135292332, 415828854, 183642813], [984132189, 2102875957, 115094298, 1462732056, 235148142, 1727963009, 1193839724, 1124695630, 2124999490, 375256115, 573727127, 1492370138, 1053853382, 1870689676, 480127435, 1333893, 1795215358, 370946836, 1201459848, 2001069377, 134466265], [765434733, 197775969, 1502497297, 2113887953, 240405990, 243895882, 1111669864, 1697488338, 153741939, 18537725, 2001787025, 1024348267, 548195278, 389114201, 1898069594, 1632850695, 381130575, 688451054, 377664200], [1106751699, 219568111, 1835450397, 156923000, 1528901230, 1207642583, 1033953366, 713935641, 290151422, 700949371, 851030047, 878947445, 1835080533, 584726719, 1650973824, 493365656, 1052044622], [942729632, 488201775, 1930715416, 2012312501, 401126292, 40361553, 1985889897, 439405634, 888547977, 1133062047, 250699808, 2116239517, 799293796, 817612636, 1523753636], [1338721539, 1454334581, 1703768026, 146999084, 844653568, 128183329, 34174078, 1021826564, 1425207575, 1514350222, 1092269718, 718036752, 1694192452], [1229374023, 1437919366, 168791308, 1565427949, 429725326, 1152336201, 377919010, 1955059737, 321835374, 277280680, 1091888639], [1680040149, 889616905, 1830789041, 902231373, 1090983307, 12553723, 88590621, 521938462, 1579924254], [1625366578, 260089333, 1770635096, 1961163348, 774501807, 2129692245], [0, 0, 1]],
    [[1265282015, 896991785, 504423186, 791395159, 145383113, 1856619544, 797546103, 631579690, 1184159395, 1684073101, 1252991418, 718403638, 1683162671, 1842550907, 1178774549, 1569958473, 1935942491, 735469166, 500121137, 974543388, 824576822, 393910393, 2006848240, 1203438226, 957529078, 1896924086, 19722647], [1409519660, 575679854, 853869452, 1445467324, 1263308151, 1831066595, 1598178738, 636625187, 2042636396, 1699364646, 1311356299, 333090575, 1186045800, 219799563, 1970635633, 1906152329, 1222524011, 1368159825, 1998831090, 2031904668, 1701168338, 462159062, 509845128, 1716101078, 2111155935], [1346944126, 2121312466, 1432872337, 2049795935, 796011005, 585752279, 976673606, 1583824668, 1106470046, 113968015, 737339126, 1173309166, 1822296323, 281136366, 1960042641, 861631789, 345982846, 486909119, 976994672, 1963701327, 199253095, 1358003162, 1010020178], [225272862, 1892917037, 1979577234, 178368006, 508459807, 1651844624, 405336855, 1128034011, 1842570268, 135661562, 333186436, 1622402598, 1573604446, 1005350164, 1938462304, 543481829, 299509236, 739074394, 1687631590, 1850731922, 1289801611], [1453636181, 1789357556, 1843529152, 998039436, 1600852364, 1282150095, 808769354, 717534704, 154923471, 2013807408, 1986793960, 1119804263, 1584274031, 2038586853, 1379733276, 1664539905, 1291228633, 1743369794, 972575083], [2049045095, 726508863, 2116379681, 160320558, 1109134112, 796529987, 45215425, 72049233, 1915914986, 949559174, 1867061441, 695475205, 1668153640, 2009384154, 2125325607, 680932506, 207631635], [1159217047, 1029375958, 1370474628, 784463272, 118236798, 1011168962, 356345554, 624058177, 1937504807, 1219965592, 1559411279, 662091006, 1661469672, 271785440, 672678688], [62575911, 2039974712, 2050973788, 610656842, 350269934, 140475340, 1359040228, 1780356535, 621234770, 1903196196, 1802271847, 1130025246, 2114923732], [37545559, 117331877, 1953025654, 460286819, 1911906288, 1426114318, 1679606222, 1575191257, 1118225758, 1269362209, 516797319], [231843428, 1421723694, 613887128, 2042660665, 1129353124, 1428004380, 1648600512, 1243954860, 464061555], [1923893386, 607611573, 1443630336, 428708632, 233600149, 902484606], [0, 0, 0, 1]],
    [[220819951, 1314847542, 1949739608, 1663655346, 2063606385, 809310874, 1928814535, 423669228, 1292182276, 865368960, 1701662248, 895960428, 287657105, 1872470507, 1539767208, 1782804585, 1626745527, 2043992003, 1126049665, 792329357, 1583422315, 292831876, 1375449305, 100101540, 1494337543, 446214323, 290617497], [1367742414, 987816297, 654198631, 1845090335, 2083870569, 956044755, 930498993, 76110810, 600828809, 324916560, 615225141, 1308091332, 185493887, 1649247831, 1871433712, 850297278, 1934392805, 398014870, 960131711, 899562425, 1731800781, 736980618, 1907596666, 598712557, 1458277375], [150559045, 1003577689, 933985748, 1606228543, 1778803134, 1475421286, 55772916, 1563080025, 702070344, 1847266651, 831690239, 135964652, 1889813397, 533824579, 1172347337, 696998759, 702880996, 1592181568, 712390055, 1300159894, 381941932, 1330522533, 153333401], [1825012378, 357764744, 2023217021, 2040288687, 1896251611, 1183310316, 1901607567, 1661249002, 1568655768, 131086665, 1358306205, 1984802499, 170704972, 1823827018, 1804479504, 1933567106, 2056535014, 1080528321, 1520713973, 1988735224, 1228027977], [709218591, 2023329168, 1613565151, 1938003657, 1120132737, 1453452509, 56577322, 1410143842, 1916083323, 860239357, 18399755, 1030158530, 369571009, 402776074, 2095482295, 1103465997, 1964535496, 539700413, 1928144683], [1490731836, 1586773704, 825907804, 1542085075, 1107514089, 1919514910, 2086877742, 1588656945, 901298297, 477087326, 1892333856, 1605325421, 1728429904, 570623482, 2004796306, 1992545920, 589994098], [50186342, 1452861685, 659150206, 1330039555, 1632586317, 1655492136, 174380403, 1482879202, 1885178544, 763894253, 1719723290, 489698069, 86661955, 1442382343, 302678091], [506947879, 1611555824, 569754172, 1507220483, 42235436, 792542178, 748895030, 1431768876, 48741229, 186463214, 1845647886, 456075549, 1992941933], [304168727, 1058489169, 1312680002, 1499879837, 2125569865, 1456969859, 568990094, 430305502, 729142685, 4967943, 698862727], [862319841, 1346142491, 1390209079, 868691000, 312107726, 217274681, 969449179, 1421578562, 786902525], [1187071552, 1612195940, 2023592200, 1592047776, 1230567769, 25064924], [0, 0, 0, 0, 1]],
    [[290828167, 1284486191, 980159772, 430633203, 1929341801, 1295168655, 621252530, 919113520, 2040172661, 20116084, 1094686440, 2021810121, 160720856, 172308225, 301046694, 2056332648, 1094783208, 425232613, 244952393, 1787982485, 1094520013, 1234198608, 746846236, 1983939503, 1950695032, 606890313, 889062740], [597376433, 1106031209, 57591790, 101818163, 108293177, 215040657, 1066989099, 812115843, 514743725, 1584820884, 981836924, 1704293255, 725044357, 772957949, 679384214, 2124186850, 465458823, 998244110, 1913119141, 338204624, 178116167, 348958455, 2080724747, 1804447865, 1221032252], [779239230, 1968388869, 579090835, 575695932, 923710493, 895058420, 1914137150, 420053243, 1980940115, 776310053, 1774462197, 1965799322, 1585066106, 1534383551, 1375775060, 87776148, 1753348164, 574269970, 1049459236, 472792637, 431306855, 1044245784, 20509574], [1901760769, 1049253728, 1319630837, 1982388983, 919612956, 638773178, 1144633265, 1288031589, 1387383250, 1585728629, 2095466361, 1681708249, 1682461670, 132903237, 987726658, 1415452933, 1582055550, 1888139173, 155762755, 1480514973, 1461581315], [768873207, 1918501648, 307648444, 1883909893, 2055537643, 378166131, 624469500, 4533308, 1691827117, 1060027084, 569141768, 1287237535, 1205486352, 538857295, 1062414542, 1332872158, 1518756871, 1480052628, 305034342], [576628812, 1753947138, 1216946406, 777699104, 1420509013, 823734437, 1745033253, 1231696938, 849622429, 904627416, 1925554175, 1394118053, 1688306442, 1099640403, 1908132867, 1877659907, 1796902741], [259667798, 1994871459, 582251242, 1208588895, 394592694, 1497200929, 419572634, 1104100623, 255616747, 632228076, 732789990, 811557908, 2065361195, 1299566534, 614946966], [883337624, 1949899265, 583260283, 489165145, 230944461, 2048327989, 1695376458, 1242598932, 836373267, 1571997438, 966929307, 915238265, 123440328], [1382280128, 927700976, 521636565, 466269230, 37570120, 57385624, 1606427262, 1202826681, 121602919, 725204482, 603306542], [691137960, 367695151, 1082254500, 242308706, 1543923339, 1966669128, 1114031042, 1121929301, 1129823697], [2005967448, 1709337995, 71631995, 740625071, 601835604, 1227169785], [], [1]],
    [[1154250043, 522678739, 1387106768, 313005922, 1945786418, 822680454, 94843726, 642567633, 404088183, 1192949766, 1725001295, 476743383, 746814962, 705809898, 519031741, 315156925, 1421474424, 736790306, 1036660712, 1692649128, 2044865453, 663046459, 523732667, 1062447691, 1967682328, 628299000, 2069664501], [251646424, 955161544, 1500695422, 204052823, 490196075, 477409138, 1972598601, 2109216540, 1323192487, 2111283284, 1382415603, 693217244, 1792254421, 1644977366, 537128375, 1182276770, 742922960, 1833319031, 800715103, 810247680, 1439883709, 1491541208, 115241388, 549450351, 1705199337], [2046053267, 209292152, 1721294167, 365949362, 999752327, 225545151, 141156047, 1256381577, 453082740, 1515866197, 2051346522, 426970396, 600798230, 1202212212, 297366731, 1106810074, 985049732, 394833719, 1832063376, 1851332121, 1683071602, 1307374168, 1367288443], [1210705125, 1912945873, 402852306, 1229677788, 256330426, 1105002189, 1140923909, 1890353656, 18019792, 1902355881, 1321733871, 584522202, 783532636, 589340862, 1518585991, 917902379, 1100420039, 543750843, 2075858640, 1663617269, 1147306451], [941662225, 1171167887, 1427738265, 1314387935, 1711511195, 382435236, 982403988, 199806784, 423181297, 598953799, 1989136483, 584356678, 271242531, 789379087, 1316053498, 1977179751, 89501357, 732053544, 408414640], [173571870, 1611824998, 1422516340, 87517949, 273587952, 643976518, 1819600711, 172552177, 1400185691, 1377408753, 1541350594, 1083555222, 1412969139, 1060925242, 900203237, 238605205, 165958316], [2102494171, 470660893, 411493337, 824876205, 1156844455, 959023244, 685746132, 387327015, 1806974280, 1006217710, 401788932, 2119511449, 1869860197, 1271246587, 1808056947], [1401663449, 1375535030, 1816732177, 686447846, 1414519475, 1905655619, 1619147384, 952970105, 832626030, 169731999, 1685139178, 696874424, 2118678751], [1267139699, 1562184330, 1804532466, 2099230902, 1272787689, 1346792475, 1441121117, 691439032, 876732436, 1178289872, 1801539922], [633569992, 397049199, 2069680958, 702268926, 2085393396, 729228336, 1719482173, 1184669477, 1592254740], [566307774, 1507980251, 1312636818, 1489881956, 1265280094, 252464659], [], [0, 1]],
    [[1241431339, 1296378800, 965353220, 1839799723, 1977524136, 605275482, 1489796577, 1808847399, 1575929380, 2056785492, 1255737349, 742589300, 834822327, 1205960316, 1657034668, 1510827015, 130308904, 1225976484, 139415432, 1585030713, 136571889, 1297544857, 192013081, 1339490782, 1103773683, 1235034352, 2091489037], [1034525883, 643491764, 650110033, 137734013, 1978793539, 1071686797, 10020752, 867678264, 337100064, 1172201580, 1281559981, 1088845625, 1674178040, 1565985822, 1834390598, 917954324, 804607752, 359233357, 1758133609, 1785624001, 722159641, 221621344, 788645367, 1476561856, 1252223971], [749579800, 1274143003, 1586545034, 1954860576, 146311439, 188344822, 256329234, 926285265, 1633101048, 1946690843, 2076946067, 125633615, 1186389048, 713726998, 1213695111, 1692647477, 580467392, 988100844, 1216602287, 1427854923, 514525200, 1812807536, 1772566289], [173522425, 226394021, 1375979204, 1769785988, 1825231776, 1079783489, 487977576, 284726176, 226260654, 352320673, 918871760, 1679138605, 565425952, 303072627, 1962944331, 176177580, 134100604, 1850484246, 1316748862, 1942434386, 1696335370], [1223989528, 1782708345, 560623870, 1895927611, 1417353485, 1176327070, 1526063336, 611026401, 1062944714, 271982893, 2121424467, 1785914243, 195631617, 147475891, 2010550737, 1772062498, 2041418005, 217141356, 758012450], [1557204015, 424300051, 492873745, 477669774, 137840812, 30682893, 1479119944, 1938969800, 1071119570, 1511618344, 799422975, 574062920, 81974599, 1897102140, 1966049056, 129381884, 1782735499], [960095227, 7491651, 1204599998, 793585618, 1294296193, 536156367, 1761673799, 665643684, 2072128291, 2115117674, 1790420100, 1978580204, 1313334877, 2101604409, 1415013710], [1350298940, 979475485, 1407149787, 1383302308, 1199187587, 1989230989, 2116185490, 322600930, 1391289123, 1913254822, 964709945, 2112691030, 1721843233], [384038066, 378313711, 622052255, 1089312470, 218751593, 2054447864, 448983531, 544619296, 963682955, 668690322, 937339694], [2109654818, 355764027, 1311724556, 1968080319, 1223531529, 201286057, 1358925536, 883615861, 1650871024], [2052665679, 1785160362, 356645746, 1838728075, 860240826, 350879893], [], [0, 0, 1]],
    [[237555347, 1649972304, 843580108, 1271563113, 1036439694, 1522559799, 1670969411, 2062555311, 56603204, 434452112, 1841512433, 1271159337, 1383133141, 1030202264, 659484242, 1109277401, 268190062, 1444130917, 588633420, 1433185455, 1617353546, 2073148685, 1547417361, 1900524244, 1928917822, 1323238515, 1739643601], [908194976, 1937938186, 1442270097, 1125118400, 1188872847, 131976168, 426253837, 700198713, 1234802047, 442248484, 1339125909, 542135210, 787613719, 1633951847, 727632020, 439684564, 1087424852, 1775769931, 539474987, 1719022035, 321465494, 2092105369, 657100528, 57426406, 1360595102], [1517868481, 698612957, 192799084, 1289373068, 882946634, 603764630, 1672341770, 1886810659, 11469600, 1814157100, 1341013390, 1770719413, 1104455940, 528763154, 1694944466, 1232879456, 2005127716, 1881273038, 1652927663, 1229100637, 312342499, 407503411, 579775177], [2066575552, 245591036, 1612759829, 1569003022, 1639227865, 1428447668, 1926649233, 1246363580, 2118393584, 1983800870, 235245436, 53814093, 293320415, 1801382328, 131993007, 1211470161, 1365777469, 1216008754, 984094378, 596726220, 848933717], [423609475, 761762577, 1331177304, 833136978, 178789248, 1504375315, 36632581, 233411311, 1553783197, 1513214910, 270489358, 522001488, 1311268624, 952213145, 1047289774, 651382420, 1660074501, 710201835, 1344627593], [850382864, 299313324, 1003446129, 1886265484, 328217251, 279087332, 1407858789, 1244218615, 440369321, 52348309, 1869032225, 168203766, 1013363194, 485054472, 1710235805, 1398735572, 912703495], [1216189063, 1171843765, 1919204113, 1424224160, 572735686, 1131321636, 1589776837, 1303973785, 1565890609, 2122133109, 1478217693, 25661900, 1592258873, 41847210, 929602283], [1521027878, 1431543255, 740912663, 1297259503, 2002239823, 96867485, 477384972, 155909764, 2003579261, 446624212, 1484003970, 715795257, 448541663], [1764899144, 1261309170, 157382659, 596754015, 428193418, 1762284191, 311666306, 1614914097, 932138623, 675135881, 1367984305], [1947802725, 844040329, 360942867, 526206134, 1085036164, 1388924374, 322633639, 424098494, 1089233872], [2069738514, 362636849, 1178140952, 810367563, 90924532, 1879255962], [], [], [1]]
  ]
private theorem cell_47_19 : (CJ0.blockMatrix source 47 ((19 : ℤ)-28)).rank ≤ 186 :=
  Fast.cell (z := matrix_47_19) (Fast.bands [(19, 19, 1), (20, 20, 2), (21, 21, 3), (22, 22, 4), (23, 23, 5), (24, 24, 6), (25, 25, 7), (26, 26, 8), (27, 27, 9), (28, 28, 10), (29, 29, 11), (30, 30, 12), (31, 31, 13), (32, 32, 13), (33, 33, 13), (34, 34, 13), (35, 35, 13), (36, 36, 12), (37, 37, 11), (38, 38, 10), (39, 40, 8), (40, 42, 6), (41, 44, 4), (42, 46, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_47_20 : CJ1.Block where
  bank := .leftLow
  cap := 180
  free := [(12, 0), (12, 1)]
  vectors := [
    [[2130706341, 2130702632, 1065276325, 1064337954, 2120865203, 2056026737, 1668722820, 1865962159, 30815515, 1710112325, 1178748128, 1405537951, 1770220147, 961908314, 1008913075, 1503910058, 900159112, 335187305, 20776162, 140437745, 1134243943, 918094338, 1342763242, 1834270412, 1941304787, 368698760], [532676524, 2130703034, 1065286079, 2129840923, 1057162339, 2070025449, 1764250811, 275946383, 1028044639, 1799200490, 1675948751, 777648689, 416660531, 735627861, 654045370, 256809109, 1544002816, 617016610, 1838202380, 239910478, 681999013, 23760873, 1125971049, 1012035758], [1065353140, 1065350204, 2130648353, 2129975573, 2123954688, 2081876756, 1842827933, 708312473, 1448420083, 339225294, 1513973250, 134485135, 966161206, 1406567356, 121843902, 798250173, 983120490, 1222360394, 1461820540, 2000492930, 1638887938, 1607275927], [1598029756, 1065350575, 1597980129, 2130096096, 1592525862, 1026489619, 308947034, 1051244309, 873984821, 1107582746, 1072004457, 1398382854, 46568419, 387603138, 1581002451, 164477434, 108781191, 1281198909, 858980479, 1554850162], [2130706372, 2130704147, 1065311255, 1064850220, 2126277533, 2100161786, 893563567, 255487726, 997499158, 1373423798, 1231560835, 969744019, 883398900, 986646805, 958674766, 1919419693, 1158001907, 1583589165], [532676555, 2130704487, 2130671579, 2130298508, 529167482, 2107049114, 935237962, 1530746105, 1896671641, 440880212, 1359532744, 1974987587, 480915934, 415668817, 997387123, 1050561988], [1065353171, 1065351595, 2130678083, 2130382193, 1062624844, 1047345958, 2033693825, 1692453233, 438736043, 731754589, 467019856, 1902795909, 1886502901, 1522840285], [1598029787, 1065351904, 532654182, 2130455343, 1063281724, 2117286565, 2059693183, 1815581513, 936263568, 342698836, 1547061339, 1458528862], [2130706403, 2130705414, 1065336157, 1065165562, 2129182009, 2120967473, 2079855149, 1908124821, 1299555761, 1580346742], [532676586, 2130705692, 1065340990, 2130573289, 2129632283, 2123880977, 2095264257, 1976675369], [1065353202, 1065352738, 2130698529, 2130619633, 2129997773, 2126150301], [1598029818, 1065352985, 1598025756, 2130658538], [1]],
    [[3, 124, 1065355726, 1065386365, 321440, 2440074, 15099357, 78312091, 347345973, 1337675430, 1329742222, 1858520233, 162762335, 255346975, 846228803, 303294260, 1033386739, 1822118110, 1959571573, 111218973, 88564060, 572218307, 902181638, 65982561, 671718678, 1192291142], [532676611, 111, 1065355410, 28290, 1065621049, 1984892, 11990368, 60701238, 795434282, 987331865, 62135505, 1006519236, 1442992235, 799454949, 1890267839, 1731315594, 166539881, 1046820694, 1521545121, 1345199292, 1774442752, 1828853539, 1828853539, 976629697], [1065353219, 1065353315, 1900, 23920, 221065, 1599325, 9431448, 46608900, 1262275819, 1787402759, 193524047, 235044829, 1941940469, 110621626, 239326619, 2089184876, 475334273, 1826162484, 1180207249, 1435692871, 2099127037, 1000427330], [1598029827, 1065353303, 1598031453, 20007, 1598210320, 1066628107, 540017510, 35422764, 1211472118, 522951858, 1642342273, 304394978, 659846132, 1681581999, 1178737820, 1017356190, 1749048217, 1171426629, 399292870, 1916588579], [2, 75, 1065354594, 1065369737, 145521, 1003884, 1071000064, 1091974069, 107272176, 374926772, 1149232062, 985038777, 1128645001, 1329905857, 1692856304, 1848797545, 1797729580, 701236936], [532676610, 64, 1147, 13431, 532792187, 779331, 1069639537, 19760664, 77859507, 265966360, 796183168, 2105814004, 690416681, 1879578784, 417212253, 1221241785], [1065353218, 1065353270, 936, 10710, 1065443359, 1065948157, 3204432, 14469312, 55825110, 186605430, 546031024, 1409581656, 1098622033, 203259351], [1598029826, 1065353260, 532677352, 8330, 1065421939, 445060, 2353582, 10434600, 39506555, 129447010, 370689165, 934586016], [1, 34, 1065353786, 1065359481, 50864, 324632, 1692724, 7396972, 27570532, 88763664], [532676609, 25, 1065353629, 4488, 36146, 229152, 1186680, 5142280], [1065353217, 1065353233, 272, 2976, 24180, 154628], [1598029825, 1065353225, 1598029972, 1705], [0, 1]]
  ]
private theorem cell_47_20 : (CJ0.blockMatrix source 47 ((20 : ℤ)-28)).rank ≤ 180 :=
  Fast.cell (z := matrix_47_20) (Fast.bands [(19, 19, 1), (20, 20, 2), (21, 21, 3), (22, 22, 4), (23, 23, 5), (24, 24, 6), (25, 25, 7), (26, 26, 8), (27, 27, 9), (28, 28, 10), (29, 29, 11), (30, 30, 12), (31, 31, 13), (32, 32, 13), (33, 33, 13), (34, 34, 13), (35, 35, 13), (36, 36, 12), (37, 37, 11), (38, 38, 10), (39, 39, 9), (40, 41, 7), (41, 43, 5), (42, 45, 3), (43, 47, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_47 (u : ℕ) : ℕ :=
  match u with
  | 18 => 188
  | 19 => 186
  | 20 => 180
  | u => nominal 47 u

private theorem bound_47 (u : ℕ) :
    (CJ0.blockMatrix source 47 ((u : ℤ)-28)).rank ≤ allowance_47 u := by
  unfold allowance_47
  split
  · exact cell_47_18
  · exact cell_47_19
  · exact cell_47_20
  · exact (block_rank_le 47 _).trans (rank_le_nominal 47 _)

theorem grade_47 : (∑ u ∈ Finset.range (93-47), (CJ0.blockMatrix source 47 ((u : ℤ)-28)).rank) ≤ 4072 := by
  refine (Finset.sum_le_sum fun u _ => bound_47 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_47)]
  decide +kernel

private def matrix_48_17 : CJ1.Block where
  bank := .rightLow
  cap := 183
  free := [(27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 11, 6, 2130706429], [0, 0, 0, 0, 55, 2130706422, 2130706388, 6], [0, 0, 0, 0, 165, 2130706213, 2130706268, 100, 2130706429], [0, 0, 0, 330, 2130705443, 0, 605, 2130706328, 1], [0, 0, 0, 462, 2130703925, 1980, 1540, 2130705498, 54], [0, 0, 462, 2130702275, 7722, 0, 2130702583, 759, 2130706422], [0, 0, 330, 2130701681, 16170, 2130695345, 2130699503, 4620, 2130706114], [0, 165, 2130702638, 21780, 2130671783, 2772, 13860, 2130703353, 55], [0, 55, 2130704343, 19800, 2130648353, 41580, 16632, 2130692573, 1100], [11, 2130705674, 12155, 2130644723, 98010, 2130687029, 2130675941, 7920, 2130706268], [1, 2130706269, 4851, 2130663533, 127050, 2130601889, 2130687029, 26928, 2130703958], [2130706417, 1140, 2130687414, 102245, 2130526748, 60984, 41580, 2130692771, 330], [120, 2130701533, 51051, 2130533403, 174240, 0, 2130671783, 3828], [2130705873, 14560, 2130607334, 212355, 2130597533, 2130673763, 16170, 2130705971], [1820, 2130674765, 143143, 2130517673, 32670, 29040, 2130702275], [2130702065, 52052, 2130550706, 117975, 9075, 2130693365, 462], [8008, 2130640653, 127413, 2130659243, 2130691913, 3168], [2130694993, 64350, 2130629356, 7865, 6930, 2130706103], [12870, 2130657813, 33033, 2860, 2130704783], [2130694993, 28028, 2130697424, 2130704288, 165], [8008, 2130694421, 1001, 550], [2130702065, 3640, 231, 2130706378], [1820, 2130705733, 2130706334], [2130705873, 60, 11], [120, 4], [2130706417, 2130706432], [1]],
    [[0, 0, 0, 0, 0, 16, 17], [0, 0, 0, 0, 0, 176, 108, 2130706365], [0, 0, 0, 0, 880, 2130706323, 2130705653, 102], [0, 0, 0, 0, 2640, 2130703133, 2130703397, 1720, 2130706365], [0, 0, 0, 5280, 2130691088, 2130704893, 10670, 2130704633, 17], [0, 0, 0, 7392, 2130667097, 27720, 29260, 2130690153, 924], [0, 0, 7392, 2130640829, 116424, 13860, 2130637133, 13134, 2130706245], [0, 0, 5280, 2130631193, 249480, 2130557537, 2130567833, 81620, 2130700933], [0, 2640, 2130646208, 339768, 2130193613, 2130684257, 256410, 2130652533, 946], [0, 880, 2130673213, 310860, 2129820713, 554400, 365904, 2130456953, 19140], [176, 2130694355, 191620, 2129751743, 1437480, 2130590009, 2130118769, 140580, 2130703573], [16, 2130703821, 76692, 2130037193, 1923900, 2129295089, 2130163121, 497376, 2130662873], [2130706178, 18060, 2130408135, 1573000, 2128076498, 609840, 859320, 2130459329, 5775], [1904, 2130629293, 792792, 2128095253, 2395800, 365904, 2130041153, 68376], [2130697593, 227500, 2129186915, 3114540, 2129421413, 2129922353, 300300, 2130698249], [28560, 2130216125, 2158156, 2128063793, 130680, 595320, 2130630665], [2130638365, 796796, 2128412999, 1510080, 390225, 2130453785, 8316], [123760, 2129714013, 1812096, 2130234533, 2130365213, 59400], [2130531401, 952380, 2129671399, 2130674973, 143550, 2130700361], [194480, 2130005733, 396396, 108680, 2130674093], [2130536263, 388388, 2130628355, 2130654953, 3135], [116688, 2130550277, 2130698425, 11660], [2130644553, 41860, 9702, 2130705333], [24752, 2130700693, 2130703925], [2130699293, 2130706133, 242], [1360, 244], [2130706297, 2130706405], [], [1]]
  ]
private theorem cell_48_17 : (CJ0.blockMatrix source 48 ((17 : ℤ)-28)).rank ≤ 183 :=
  Fast.cell (z := matrix_48_17) (Fast.bands [(0, 21, 28), (1, 22, 26), (2, 23, 24), (3, 24, 22), (4, 25, 20), (5, 26, 18), (6, 27, 16), (7, 28, 14), (8, 29, 12), (9, 30, 10), (10, 31, 8), (11, 32, 6), (12, 33, 4), (13, 34, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_48_18 : CJ1.Block where
  bank := .rightLow
  cap := 183
  free := [(23, 1), (24, 1), (25, 0), (25, 1), (26, 0), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 2130706432, 2130706430, 2130706430, 2130706432], [0, 0, 0, 2130706425, 2130706416, 2130706427, 7, 4], [0, 0, 0, 2130706405, 2130706413, 63, 71, 10, 2130706427], [0, 0, 2130706377, 84, 280, 63, 2130706301, 2130706383, 4], [0, 0, 2130706363, 350, 294, 2130705803, 2130705866, 15, 65, 2130706432], [0, 2130706377, 602, 2130705845, 2130704571, 0, 945, 218, 2130706396], [0, 2130706405, 588, 2130704347, 2130705355, 3528, 2016, 2130705950, 2130706154, 8], [2130706425, 340, 2130703721, 3226, 6160, 2130704417, 2130703073, 2130706070, 144], [2130706432, 109, 2130704558, 7063, 88, 2130695345, 2130703493, 2220, 612, 2130706405], [15, 2130705747, 6175, 2130695621, 2130696753, 9240, 6300, 2130706313, 2130706125], [0, 2130706328, 2639, 2130693043, 7986, 18876, 2130705509, 2130701645, 2130705733, 56], [0, 455, 2130699517, 19734, 3124, 2130688085, 2130700889, 1372, 392], [0, 2130705068, 13013, 2130687128, 2130691682, 8778, 5390, 294, 2130706363], [0, 3003, 2130688415, 10725, 17424, 154, 2130704277, 2130706139], [0, 2130701428, 18447, 0, 2130695257, 2130703683, 210, 56], [0, 6435, 2130692705, 2130700713, 3696, 1522, 112], [0, 2130699998, 7007, 5291, 2130706346, 2130706117, 2130706405], [0, 5005, 2130704431, 2130703898, 2130706021, 2130706429], [0, 2130703430, 2130706342, 650, 138, 8], [0, 1365, 364, 2130706383, 2130706421], [0, 2130705978, 2130706272, 2130706418, 2130706432], [0, 105, 34, 3], [0, 2130706418, 2130706430], [0, 1]],
    [[0, 0, 0, 0, 2130706418, 2130706387, 2130706386, 2130706417], [0, 0, 0, 2130706313, 2130706169, 2130706331, 106, 64], [0, 0, 0, 2130706013, 2130706097, 936, 1122, 175, 2130706337], [0, 0, 2130705593, 1176, 4320, 1176, 2130704419, 2130705613, 64], [0, 0, 2130705383, 5124, 4914, 2130697193, 2130697319, 30, 1055, 2130706417], [0, 2130705593, 8904, 2130698621, 2130677621, 2130704753, 14616, 3726, 2130705835], [0, 2130706013, 8736, 2130676361, 2130687029, 52038, 33600, 2130699797, 2130701815, 129], [2130706313, 5064, 2130666689, 43272, 97020, 2130682241, 2130653345, 2130699497, 2358], [2130706418, 1626, 2130678758, 101256, 13266, 2130540113, 2130651749, 32880, 10449, 2130705977], [224, 2130696267, 90050, 2130558089, 2130545393, 127512, 103320, 840, 2130701297], [0, 2130704873, 38794, 2130514488, 93456, 291852, 5544, 2130632345, 2130693713, 924], [0, 6720, 2130605787, 275340, 79728, 2130438737, 2130606641, 18312, 6720], [0, 2130686413, 186914, 2130450606, 2130460121, 112266, 87780, 6762, 2130705257], [0, 43680, 2130452179, 121550, 268488, 20328, 2130674093, 2130701141], [0, 2130634361, 253682, 32175, 2130545921, 2130656273, 1764, 966], [0, 91520, 2130525395, 2130603473, 45408, 24744, 2268], [0, 2130616343, 84942, 83655, 4536, 2130701951, 2130705929], [0, 68640, 2130688415, 2130669695, 2130698489, 2130706145], [0, 2130666393, 2130700063, 8125, 2256, 156], [0, 17472, 6734, 2130706333, 2130706289], [0, 2130700973, 2130703927, 2130706088, 2130706409], [0, 1120, 454, 50], [0, 2130706313, 2130706407, 1], [0, 0, 2130706431], [0, 1]],
    [[0, 0, 0, 0, 2130706421, 2130706394, 2130706391, 2130706418], [0, 0, 0, 2130706337, 2130706201, 2130706322, 84, 59], [0, 0, 0, 2130706097, 2130706076, 708, 1011, 198, 2130706346], [0, 0, 2130705761, 720, 3675, 1488, 2130704816, 2130705641, 57], [0, 0, 2130705593, 3738, 5076, 2130699818, 2130697981, 2130705968, 978, 2130706419], [0, 2130705761, 6720, 2130702779, 2130682073, 2130701078, 12072, 3879, 2130705893], [0, 2130706097, 6678, 2130685937, 2130683795, 37548, 33327, 2130702965, 2130702014, 114], [2130706337, 3888, 2130677831, 21216, 84546, 2130702401, 2130660632, 2130697825, 2169], [2130706421, 1245, 2130686183, 66423, 37488, 2130581693, 2130641417, 23175, 10512, 2130706025], [168, 2130699014, 62100, 2130626306, 2130550673, 69300, 95760, 6615, 2130701585], [2130706432, 2130705341, 26835, 2130584143, 10989, 233640, 47124, 2130647753, 2130692363, 840], [15, 4368, 2130640952, 155208, 128469, 2130529025, 2130598325, 8112, 6594], [2130706328, 2130694421, 113061, 2130594959, 2130478337, 38808, 77154, 9828, 2130705341], [455, 24024, 2130566150, 5500, 202554, 51744, 2130683795, 2130700889], [2130705068, 2130670397, 123123, 84150, 2130610337, 2130653633, 2130704795, 924], [3003, 41184, 2130635648, 2130606113, 11088, 20640, 2730], [2130701428, 2130670397, 18447, 61842, 14103, 2130703937, 2130705929], [6435, 24024, 8151, 2130685517, 2130698006, 2130705809], [2130699998, 2130694421, 2130695474, 2250, 1773, 168], [5005, 4368, 5421, 1000, 2130706406], [2130703430, 2130705341, 2130705008, 2130706043, 2130706403], [1365, 168, 159, 36], [2130705978, 2130706421, 9, 2], [105, 0, 2130706430], [2130706418], [1]],
    [[0, 0, 0, 0, 2130706313, 2130706058, 2130706042, 2130706297], [0, 0, 0, 2130705473, 2130704258, 2130705523, 850, 544], [0, 0, 0, 2130703073, 2130703493, 7380, 9390, 1615, 2130705617], [0, 0, 2130699713, 8820, 35280, 11220, 2130690203, 2130699293, 544], [0, 0, 2130698033, 40110, 42630, 2130634733, 2130629153, 2130704833, 9095, 2130706297], [0, 2130699713, 70350, 2130650741, 2130471401, 2130679553, 119070, 33750, 2130701299], [0, 2130703073, 69300, 2130474173, 2130530873, 404838, 293160, 2130660233, 2130665843, 1105], [2130705473, 40260, 2130394913, 312540, 799260, 2130563801, 2130266273, 2130637253, 20510], [2130706313, 12945, 2130488138, 778620, 179520, 2129396663, 2130189581, 252120, 94680, 2130702488], [1785, 2130625963, 702950, 2129609153, 2129335283, 914760, 883008, 33600, 2130660938], [0, 2130694057, 304954, 2129229828, 586740, 2346300, 199584, 2130111965, 2130584213, 8100], [0, 53040, 2129922027, 2070120, 818400, 2128674953, 2129791673, 117012, 61200], [0, 2130549353, 1440894, 2128866738, 2128633373, 720720, 736890, 77742, 2130695933], [0, 340340, 2128774867, 747890, 2122560, 302610, 2130461573, 2130655865], [0, 2130149513, 1887314, 418275, 2129525693, 2130247733, 2130703913, 8862], [0, 700128, 2129404275, 2129822693, 269280, 203100, 24108], [0, 2130025753, 569712, 658515, 81300, 2130676673, 2130701603], [0, 510510, 2130619775, 2130440843, 2130632513, 2130701423], [0, 2130414713, 2130637455, 47905, 17820, 1620], [0, 123760, 54782, 4400, 2130705953], [0, 2130669305, 2130688387, 2130703028, 2130706133], [0, 7140, 2694, 350], [0, 2130705753, 2130706407, 25], [0, 0, 2130706407], [0, 0, 2130706432], [0, 1]],
    [[0, 0, 0, 0, 2130706241, 2130705800, 2130705741, 2130706182], [0, 0, 0, 2130704897, 2130702641, 2130704531, 1344, 988], [0, 0, 0, 2130701057, 2130700406, 11168, 16716, 3468, 2130704975], [0, 0, 2130695681, 10800, 59640, 26208, 2130680471, 2130692961, 956], [0, 0, 2130692993, 58758, 85176, 2130603743, 2130565601, 2130696383, 16548, 2130706198], [0, 2130695681, 106512, 2130655949, 2130311921, 2130603113, 195392, 67518, 2130697313], [0, 2130701057, 106218, 2130387905, 2130321125, 584136, 564102, 2130661025, 2130630725, 1924], [2130704897, 61968, 2130255641, 302016, 1375836, 2016, 2129955977, 2130549665, 36954], [2130706241, 19875, 2130385373, 1029693, 679008, 2128745243, 2129566385, 353160, 183392, 2130699500], [2688, 2130588339, 977200, 2129517101, 2128132433, 970200, 1598688, 143640, 2130622865], [2130706418, 2130688961, 425544, 2128804653, 13464, 3728736, 948024, 2129772305, 2130453278, 14400], [224, 69888, 2129673311, 2361648, 2227764, 2128019969, 2128838105, 87024, 115584], [2130704873, 2130514241, 1771120, 2129108749, 2126978192, 399168, 1269114, 189720, 2130687491], [6720, 384384, 2128532339, 2130599953, 3181464, 994224, 2130367325, 2130606641], [2130686413, 2130129857, 1873872, 1475100, 2129302547, 2129798273, 2130657125, 16296], [43680, 658944, 2129670255, 2129066993, 66528, 332352, 51660], [2130634361, 2130129857, 225654, 963732, 275643, 2130675425, 2130697319], [91520, 384384, 163878, 2130406097, 2130561341, 2130692849], [2130616343, 2130514241, 2130523081, 17540, 27468, 3168], [68640, 69888, 85098, 21200, 468], [2130666393, 2130688961, 2130685817, 2130699653, 2130705818], [17472, 2688, 1718, 496], [2130700973, 2130706241, 288, 52], [1120, 0, 2130706379], [2130706313, 0, 2130706432], [], [1]],
    [[0, 0, 0, 0, 2130705753, 2130704273, 2130704138, 2130705617], [0, 0, 0, 2130700993, 2130693793, 2130700763, 4794, 3264], [0, 0, 0, 2130687393, 2130688513, 41085, 55290, 10455, 2130701537], [0, 0, 2130668353, 47040, 203000, 73320, 2130614723, 2130662573, 3264], [0, 0, 2130658833, 222880, 257250, 2130314153, 2130247373, 2130685283, 55335, 2130705617], [0, 2130668353, 394240, 2130423773, 2129358541, 2130482273, 677880, 215310, 2130675323], [0, 2130687393, 389760, 2129430963, 2129619501, 2217978, 1777440, 2130496223, 2130454703, 6681], [2130700993, 226880, 2128972793, 1612040, 4609220, 2130173201, 2128167953, 2130226073, 125910], [2130705753, 73040, 2129484758, 4260920, 1343540, 2123457653, 2127396581, 1316400, 604980, 2130682343], [10080, 2130254683, 3898570, 2124905873, 2122625833, 4592280, 5204808, 379680, 2130421993], [0, 2130636818, 1701674, 2122619848, 2610960, 13193070, 1894200, 2127448325, 2129880993, 50125], [0, 297024, 2126361547, 11115780, 5362280, 2119885073, 2125057097, 417872, 393400], [0, 2129831273, 7907354, 2121204798, 2118679913, 3169320, 4191880, 606522, 2130640233], [0, 1884960, 2120235427, 3296150, 11705760, 2322320, 2129503693, 2130365645], [0, 2127643373, 10055474, 2966535, 2124611553, 2127950383, 2130558173, 57442], [0, 3818880, 2123958835, 2125564153, 1083720, 1086440, 179060], [0, 2127030761, 2781922, 3595735, 621960, 2130605013, 2130673701], [0, 2722720, 2130425295, 2129355863, 2130280593, 2130656073], [0, 2129174903, 2130266175, 200525, 82320, 11890], [0, 636480, 302302, 38020, 4440], [0, 2130520793, 2130614607, 2130689048, 2130703833], [0, 34272, 12214, 650], [0, 2130703373, 2130706407, 325], [0, 0, 2130706407], [0, 0, 2130706407], [], [0, 1]],
    [[0, 0, 0, 0, 2130704801, 2130700985, 2130700391, 2130704206], [0, 0, 0, 2130693377, 2130673601, 2130689222, 11364, 8772], [0, 0, 0, 2130660737, 2130652841, 93288, 146235, 32178, 2130693479], [0, 0, 2130615041, 86400, 512085, 242528, 2130486566, 2130584921, 8500], [0, 0, 2130592193, 491568, 751716, 2129864123, 2129467361, 2130595988, 148458, 2130704342], [0, 2130615041, 897792, 2130334859, 2127332489, 2129682053, 1665312, 623223, 2130624773], [0, 2130660737, 898128, 2128067657, 2127278855, 4794084, 5026392, 2130426865, 2130018554, 17214], [2130693377, 524928, 2126925011, 2305344, 11787006, 582624, 2124243767, 2129194145, 333855], [2130704801, 168600, 2127999143, 8515713, 6278448, 2114469443, 2120250953, 2772540, 1697472, 2130643970], [22848, 2129707154, 8187380, 2121232961, 2108445953, 6999300, 13988016, 1601460, 2129942305], [2130706313, 2130557921, 3589263, 2114928443, 2129788307, 31230936, 9610524, 2122984937, 2128288913, 130920], [1785, 594048, 2122029350, 19247208, 19846794, 2109430145, 2113883165, 257376, 1075389], [2130694057, 2129072801, 14789619, 2118315879, 2098965152, 1485792, 10839444, 1938132, 2130532091], [53040, 3267264, 2112703838, 2128688813, 26074224, 9698304, 2128170515, 2129752073], [2130549353, 2125805537, 15306291, 13078890, 2120102477, 2122642553, 2130033215, 152628], [340340, 5601024, 2122478642, 2116891313, 2130342311, 2724672, 519750], [2130149513, 2125805537, 1552551, 7762722, 2690703, 2130562097, 2130618779], [700128, 3267264, 1516515, 2128505357, 2129439761, 2130551297], [2130025753, 2129072801, 2129164958, 2130701343, 205938, 31848], [510510, 594048, 678015, 213480, 15678], [2130414713, 2130557921, 2130556586, 2130649043, 2130699698], [123760, 22848, 7407, 2516], [2130669305, 2130704801, 3297, 702], [7140, 0, 2130706028], [2130705753, 0, 2130706406], [], [], [1]],
    [[0, 0, 0, 0, 2130696641, 2130673385, 2130669281, 2130692510], [0, 0, 0, 2130628097, 2130506241, 2130597137, 67464, 54876], [0, 0, 0, 2130432257, 2130372281, 548928, 899406, 210168, 2130625343], [0, 0, 2130158081, 489600, 3094560, 1567008, 2129402045, 2129934161, 53244], [0, 0, 2130020993, 2907408, 4648896, 2125844408, 2123060321, 2129876003, 938448, 2130693326], [0, 2130158081, 5346432, 2128773089, 2110418417, 2123743673, 9921312, 4053528, 2130191273], [0, 2130432257, 5363568, 2115231617, 2109420245, 27678672, 31296132, 2129801825, 2126301779, 108504], [2130628097, 3139968, 2108281601, 12521376, 70883736, 6651072, 2091903977, 2120439905, 2125404], [2130696641, 1009800, 2114576993, 49883643, 40002336, 2036195093, 2064214721, 14716890, 11076192, 2130309911], [137088, 2124734609, 48509640, 2076997421, 1996018913, 34927200, 84992544, 12285000, 2125781345], [2130705753, 2129815361, 21390462, 2037995513, 2120456567, 183607776, 65424744, 2086995809, 2114428493, 838880], [10080, 3564288, 2079179309, 111439728, 122486364, 2012267585, 2026357265, 2128525121, 7056504], [2130636818, 2120904641, 87407658, 2061880049, 1941766022, 2129775041, 63373464, 13918464, 2129575016], [297024, 19603584, 2025021737, 2113967513, 150018264, 63379008, 2118701825, 2124264305], [2129831273, 2101301057, 88918830, 79940520, 2074323557, 2082140993, 2124726725, 1008720], [1884960, 33606144, 2083895669, 2049463073, 2124282521, 14748192, 3691800], [2127643373, 2101301057, 7894458, 43942272, 17136693, 188064, 2130110789], [3818880, 19603584, 9389952, 2119250297, 2123458301, 2129470049], [2127030761, 2120904641, 2121709835, 2130094793, 893718, 226656], [2722720, 3564288, 3804372, 1305840, 197388], [2129174903, 2129815361, 2129918735, 2130417713, 2130654188], [636480, 137088, 25416, 2130701609], [2130520793, 2130696641, 17226, 6552], [34272, 0, 2130705677], [2130703373, 0, 2130706055], [], [], [], [1]]
  ]
private theorem cell_48_18 : (CJ0.blockMatrix source 48 ((18 : ℤ)-28)).rank ≤ 183 :=
  Fast.cell (z := matrix_48_18) (Fast.bands [(0, 22, 27), (1, 23, 25), (2, 24, 23), (3, 25, 21), (4, 26, 19), (5, 27, 17), (6, 28, 15), (7, 29, 13), (8, 30, 11), (9, 31, 9), (10, 32, 7), (11, 33, 5), (12, 34, 3), (13, 35, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_48_19 : CJ1.Block where
  bank := .leftLow
  cap := 178
  free := [(11, 2), (11, 3), (12, 0), (12, 1)]
  vectors := [
    [[931534458, 1790313055, 1775046693, 1627253400, 332839142, 1384323516, 342285892, 778290717, 1904124706, 1763044463, 2037319920, 642355827, 1536937521, 2017534813, 1955890265, 380930473, 2127000725, 1156493499, 1420408968, 1377946685, 375938575, 1649434108, 2045770835, 1995929905, 1264879257, 239903215], [1897173212, 813631012, 1294338674, 1930946004, 133105855, 771910422, 662976315, 1716449202, 1865723378, 1146307298, 112042329, 1443642080, 833313688, 974053095, 377169262, 1036815862, 1846991502, 2056911590, 1317305487, 611480442, 1123135754, 1571907925, 858453282, 2032318109], [542420692, 1351179668, 391386981, 1494087853, 545621787, 480366023, 85650166, 2663092, 1569397322, 2051323163, 1957216983, 1669088850, 972614510, 887598126, 1013411987, 1206865340, 1630960944, 1927645151, 1646799982, 694119538, 1535074780, 1281417199], [1128689764, 1841307113, 1711060897, 1703262186, 224079924, 373279808, 1579709162, 173487838, 1159389339, 596248006, 794708028, 763344498, 1847572913, 1473722191, 589368064, 465993743, 1879375421, 1008605804, 1436267570, 1992980881], [1525273995, 722361437, 368001360, 1724700230, 907799874, 1263963712, 506689299, 2088895565, 1618459229, 705174326, 1250644396, 448660598, 1742730544, 1103822044, 1838976638, 1683039209, 388661710, 1157771510], [1732173385, 694103596, 992272427, 401129610, 1934184399, 841450577, 1587311375, 752021895, 97308646, 88541012, 790309111, 965030539, 1588097156, 1849264674, 915079003, 1161976020], [1749387934, 194881680, 683709810, 279329192, 428729064, 2121538561, 1820102413, 829486225, 186544080, 385520342, 1967791013, 582933556, 161107473, 313499603], [1576917642, 1924456645, 1796159474, 984151761, 1433997869, 53547362, 857222487, 24745010, 975755283, 1053186167, 1278651998, 1923479642], [1214762509, 59763715, 1283945472, 1115372431, 1755555503, 1403122310, 1280872854, 1158165622, 368502662, 1599795269], [662922535, 1561976712, 1355402110, 144537055, 792517045, 927623534, 657320840, 1613215188], [2052104153, 608030860, 950048215, 311810635, 2130705751, 925032752], [1120894497, 2028393548, 1]],
    [[697927896, 2102291429, 1902558715, 1649265663, 646522618, 1158201769, 1131879834, 715047518, 1963360945, 996812320, 86205916, 954078221, 704081449, 478137112, 98133797, 1102186556, 1829106330, 1596711653, 892711475, 899989293, 1822240317, 1247992141, 37744972, 2019323294, 821974359, 752386561], [1610278034, 962097358, 1415144937, 1591586787, 38667975, 499213890, 1636962336, 1260053749, 1460269349, 1804340767, 225761150, 2044145575, 1205592602, 61775847, 2115495442, 424296611, 1668679068, 1907574375, 1333436318, 1177894973, 281383742, 1257150143, 1992797140, 444391712], [1958770494, 8382010, 2123634152, 992011126, 818926620, 728009760, 2112773949, 1008913373, 61344524, 1023189730, 1409985310, 628857792, 120337171, 2085205957, 1241203620, 1194585868, 1115714583, 990747627, 1746905043, 681679717, 1532107382, 1257451722], [1743405276, 932718419, 1170673176, 318474750, 873932341, 608871237, 988919506, 2113401353, 723806360, 951054378, 1672457346, 1096777373, 713754743, 566898777, 962027246, 1207461914, 582376420, 2048109925, 864515953, 1675160089], [964182380, 1165266753, 838588489, 307934276, 176391173, 1592471921, 1003283480, 162375646, 325099910, 1098407478, 1388455606, 58753570, 865153913, 689231749, 104507650, 965801586, 584894307, 1961860020], [1751808239, 266893613, 26560503, 1212824349, 279908253, 665112779, 2103956894, 791196404, 2073497789, 1687049040, 1720550395, 349900053, 295809715, 2020445133, 661549003, 459297902], [1975576420, 2059878466, 642742861, 2047515123, 1748068804, 1239580380, 1856288475, 312004653, 273636669, 158804241, 1322740905, 2078908088, 2118881021, 1527059572], [1635486923, 1843675047, 1212143138, 1965476175, 1648479681, 660978153, 2052778901, 1741063724, 734553251, 437035325, 174611749, 1666077304], [731539748, 1309856390, 1138035707, 1636440419, 1765303644, 259844834, 174109140, 88418326, 1031873927, 1404237765], [1394441328, 19289096, 701961739, 362155154, 1961809162, 787323381, 1005597618, 725000403], [1493485230, 1794252632, 1063729203, 1714958844, 78, 1465510894], [1028671454, 1934200733, 0, 1]],
    [[1455116981, 1818911687, 1923151009, 575815603, 40114305, 303931656, 1885907296, 1333529452, 1666930955, 1075164187, 799941810, 779465000, 439876586, 83815591, 1399744057, 1078317209, 1157163374, 556180890, 1094493520, 2025331460, 396358542, 233386965, 126946528, 1078720904, 1964351550, 462039363], [1091337768, 1351192655, 571905828, 3232575, 30472470, 225973930, 1373151546, 639518691, 1136926013, 1900861150, 1966606188, 1079992296, 977054922, 1766927117, 2073779718, 1654852528, 1856618629, 2085148634, 132250216, 411894838, 1981203035, 1923245004, 1274513909, 2043761929], [1611022204, 1091347783, 1143502981, 574116443, 750282792, 1516208486, 567031486, 1401553156, 1995170289, 379024524, 1669723902, 1911136841, 898737732, 1154377579, 1573933753, 1606987483, 743448435, 1003959613, 1197244014, 518137476, 1606253983, 175664408], [883463856, 519692557, 363929275, 781362307, 848074978, 793609999, 169894514, 1581697633, 2123721798, 119111098, 548292491, 141151624, 599965272, 1538489514, 1926800365, 885696132, 1502255226, 456582292, 1656629742, 39347455], [1039369157, 1247248896, 259953411, 1768257766, 1310991805, 134284057, 1096327614, 6934360, 1743014000, 2015448132, 1791575341, 420226657, 972498708, 407251227, 1879190389, 982917959, 1413078169, 816112345], [2078738107, 623625853, 1767006685, 624552861, 1255342257, 627331382, 1562313201, 1716240943, 1759787782, 316064369, 1635933956, 1760672420, 1113792069, 1319937430, 1637603584, 759439206], [1870864273, 259845347, 467770122, 728181482, 576990098, 1231497389, 410663791, 650208522, 2069978832, 1189554343, 1435497618, 1737131451, 266147356, 1617074768], [415747655, 1766929297, 1507119507, 779918445, 938752149, 1425521918, 1268012086, 2045256844, 1946310283, 484339799, 2121422251, 2121267052], [1974801119, 363780323, 415767488, 883688033, 833393403, 1883691108, 643605875, 1746629155, 67218394, 1588261516], [155905366, 1922833210, 155915040, 104046805, 1767870442, 1669506248, 1908442252, 1484107561], [1351179695, 1662990578, 467719300, 415785704, 345960, 1093916605], [1299211240, 1195274346], [1]],
    [[1153699569, 1548659318, 961406737, 1351054352, 1064144817, 1269265477, 795446867, 1833676089, 796531240, 1161641124, 1277578302, 332336726, 1526295078, 1266925151, 2019427964, 1044307306, 815283387, 842582107, 1116276038, 681211143, 1800054033, 1135556373, 522588446, 1510316107, 1021956012, 1993333846], [1397951284, 1740942670, 285818839, 1065255581, 2129785716, 419312410, 2089211668, 1918270378, 130200472, 1732593871, 2071860697, 339788414, 1806871204, 384552128, 1817608535, 994581410, 265262034, 422114623, 702795207, 1317199392, 668913649, 1877771800, 1768935401, 353550449], [1870864177, 1611021624, 1637000190, 1351105010, 363090123, 670586215, 1893043284, 214256191, 341728186, 111131426, 1159589363, 147591419, 1838231018, 2063750984, 243001424, 703672552, 1177231935, 1691742678, 1607002011, 1590658227, 252220513, 738929278], [441731815, 472912646, 1673379507, 602778128, 415242807, 1399556066, 145323830, 904840811, 221626690, 1467183028, 1847924434, 1317677195, 393457265, 1113327792, 1808997540, 1730409094, 179060049, 1231271601, 1760474678, 694730375], [1371967064, 1902045068, 556059008, 883422919, 649245178, 662679521, 1788868895, 1769734437, 45773549, 1584453839, 218913970, 1881670633, 462698079, 1733876732, 1843993845, 2082032704, 1718632391, 1312842631], [400157058, 951022490, 1948814412, 1377135216, 1688725315, 1136397711, 827025080, 1123104525, 1836460245, 2068308303, 1461880997, 589147788, 1818292925, 351316813, 1701384590, 359334028], [1787714663, 1195274244, 233856341, 363759787, 1351014200, 1235728606, 1163034261, 1945210934, 1074428099, 555430159, 1254376678, 994316165, 1564957368, 1453263868], [1273227013, 1948816796, 1818894650, 1455104287, 1532965354, 700876548, 567781115, 709312166, 757162666, 982140890, 412237820, 833078089], [987400541, 394960179, 1699367664, 654795313, 1481040679, 935028282, 496645844, 51678014, 558954062, 206113755], [930235247, 109133725, 504093642, 1117318088, 883433269, 1683570046, 81962500, 4600569], [1101731131, 405353900, 233857911, 207872516, 2130695025, 2037079580], [1501888193, 597637170], [0, 1]]
  ]
private theorem cell_48_19 : (CJ0.blockMatrix source 48 ((19 : ℤ)-28)).rank ≤ 178 :=
  Fast.cell (z := matrix_48_19) (Fast.bands [(20, 20, 1), (21, 21, 2), (22, 22, 3), (23, 23, 4), (24, 24, 5), (25, 25, 6), (26, 26, 7), (27, 27, 8), (28, 28, 9), (29, 29, 10), (30, 30, 11), (31, 31, 12), (32, 32, 13), (33, 33, 13), (34, 34, 13), (35, 35, 13), (36, 36, 13), (37, 37, 12), (38, 38, 11), (39, 39, 10), (40, 41, 8), (41, 43, 6), (42, 45, 4), (43, 47, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_48 (u : ℕ) : ℕ :=
  match u with
  | 17 => 183
  | 18 => 183
  | 19 => 178
  | u => nominal 48 u

private theorem bound_48 (u : ℕ) :
    (CJ0.blockMatrix source 48 ((u : ℤ)-28)).rank ≤ allowance_48 u := by
  unfold allowance_48
  split
  · exact cell_48_17
  · exact cell_48_18
  · exact cell_48_19
  · exact (block_rank_le 48 _).trans (rank_le_nominal 48 _)

theorem grade_48 : (∑ u ∈ Finset.range (93-48), (CJ0.blockMatrix source 48 ((u : ℤ)-28)).rank) ≤ 3877 := by
  refine (Finset.sum_le_sum fun u _ => bound_48 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_48)]
  decide +kernel

private def matrix_49_16 : CJ1.Block where
  bank := .rightLow
  cap := 178
  free := [(28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 12, 2130706429], [0, 0, 0, 0, 0, 66, 2130706373, 6], [0, 0, 0, 0, 220, 2130706037, 120, 2130706429], [0, 0, 0, 0, 495, 2130704893, 990, 2130706313, 1], [0, 0, 0, 792, 2130702473, 4620, 2130705113, 60], [0, 0, 0, 924, 2130699305, 13860, 2130698733, 990, 2130706421], [0, 0, 792, 2130697193, 28512, 2130678713, 7700, 2130706037], [0, 0, 495, 2130697721, 41580, 2130639905, 34650, 2130701813, 66], [0, 220, 2130700493, 43560, 2130595553, 99792, 2130678713, 1540], [0, 66, 2130703573, 32670, 2130575753, 194040, 2130606641, 13860, 2130706213], [12, 2130705509, 17160, 2130597533, 261360, 2130473585, 66528, 2130702473], [1, 2130706253, 6006, 2130643513, 245025, 2130340529, 194040, 2130677921, 495], [2130706417, 1260, 2130682409, 157300, 2130314393, 365904, 2130595553, 7128], [120, 2130700973, 66066, 2130423293, 457380, 2130445073, 41580, 2130705641], [2130705873, 16380, 2130574301, 377520, 2130314393, 130680, 2130697193], [1820, 2130670397, 198198, 2130328913, 245025, 2130662873, 924], [2130702065, 60060, 2130479921, 283140, 2130597533, 8712], [8008, 2130629213, 198198, 2130549133, 32670, 2130705641], [2130694993, 77220, 2130574301, 62920, 2130700493], [12870, 2130646373, 66066, 2130689273, 495], [2130694993, 36036, 2130682409, 2860], [8008, 2130690053, 6006, 2130706213], [2130702065, 5460, 2130705509], [1820, 2130705173, 66], [2130705873, 180], [120, 2130706421], [2130706417], [1]]
  ]
private theorem cell_49_16 : (CJ0.blockMatrix source 49 ((16 : ℤ)-28)).rank ≤ 178 :=
  Fast.cell (z := matrix_49_16) (Fast.bands [(0, 22, 28), (1, 23, 26), (2, 24, 24), (3, 25, 22), (4, 26, 20), (5, 27, 18), (6, 28, 16), (7, 29, 14), (8, 30, 12), (9, 31, 10), (10, 32, 8), (11, 33, 6), (12, 34, 4), (13, 35, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_49_17 : CJ1.Block where
  bank := .rightLow
  cap := 179
  free := [(24, 1), (25, 1), (26, 0), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 2130706432, 2130706431, 2130706432], [0, 0, 0, 0, 2130706424, 2130706421, 1, 4], [0, 0, 0, 2130706397, 2130706424, 57, 25, 2130706427], [0, 0, 0, 2130706349, 120, 231, 2130706399, 2130706363, 4], [0, 0, 2130706307, 504, 210, 2130705824, 2130706238, 80, 2130706432], [0, 0, 2130706307, 1008, 2130705551, 2130704753, 441, 456, 2130706390], [0, 2130706349, 1218, 2130703199, 2130705551, 3360, 609, 2130706000, 9], [0, 2130706397, 936, 2130701315, 4620, 6048, 2130703745, 2130704942, 198], [2130706424, 450, 2130701744, 11946, 0, 2130695849, 2130706013, 1269, 2130706397], [2130706432, 124, 2130703858, 13836, 2130690593, 2130695345, 8820, 2640, 2130705917], [15, 2130705642, 8905, 2130680099, 8712, 19404, 2130704165, 2130704213, 84], [0, 2130706328, 3094, 2130685763, 32868, 7524, 2130689801, 2130704165, 840], [0, 455, 2130698152, 33748, 2130681386, 2130687029, 6930, 2352, 2130706307], [0, 2130705068, 16016, 2130667108, 7128, 18018, 0, 2130705551], [0, 3003, 2130683410, 32175, 7128, 2130697523, 2130705047, 126], [0, 2130701428, 24882, 2130689273, 2130696401, 1914, 588], [0, 6435, 2130686270, 4290, 5841, 258, 2130706349], [0, 2130699998, 12012, 1287, 2130704669, 2130706205], [0, 5005, 2130701428, 2130704808, 186, 36], [0, 2130703430, 1274, 650, 36], [0, 1365, 2130706342, 2130706313, 2130706424], [0, 2130705978, 2130706377, 5], [0, 105, 19, 1], [0, 2130706418, 2130706431], [0, 1]],
    [[0, 0, 0, 0, 2130706418, 2130706402, 2130706417], [0, 0, 0, 0, 2130706298, 2130706243, 10, 64], [0, 0, 0, 2130705893, 2130706253, 870, 415, 2130706337], [0, 0, 0, 2130705173, 1680, 3660, 2130706043, 2130705293, 64], [0, 0, 2130704543, 7350, 3900, 2130697193, 2130703033, 1295, 2130706417], [0, 0, 2130704543, 14868, 2130694841, 2130679553, 5670, 7590, 2130705739], [0, 2130705173, 18060, 2130660233, 2130687911, 51240, 11760, 2130699323, 145], [0, 2130705893, 13920, 2130631853, 60060, 99288, 2130669473, 2130680813, 3230], [2130706298, 6705, 2130637493, 168960, 20790, 2130542381, 2130692153, 21240, 2130705848], [2130706418, 1850, 2130668383, 200160, 2130496883, 2130512393, 127008, 48000, 2130697898], [224, 2130694707, 130195, 2130334853, 81180, 310464, 2130686525, 2130668213, 1380], [0, 2130704873, 45514, 2130408473, 443520, 170280, 2130456953, 2130658805, 14160], [0, 6720, 2130585767, 476905, 2130403493, 2130373793, 90090, 42462, 2130704333], [0, 2130686413, 230594, 2130167323, 31680, 284130, 13860, 2130691145], [0, 43680, 2130380107, 418275, 160380, 2130577733, 2130678713, 2142], [0, 2130634361, 345202, 2130509093, 2130532193, 20460, 10668], [0, 91520, 2130435305, 23595, 91740, 8160, 2130704963], [0, 2130616343, 153582, 38610, 2130681953, 2130701903], [0, 68640, 2130648375, 2130676338, 1260, 660], [0, 2130666393, 11102, 10400, 960], [0, 17472, 1274, 2130704828, 2130706253], [0, 2130700973, 2130705047, 2130706423], [0, 1120, 334, 25], [0, 2130706313, 2130706407], [0, 0, 2130706432], [0, 1]],
    [[0, 0, 0, 0, 2130706421, 2130706407, 2130706419], [0, 0, 0, 0, 2130706325, 2130706268, 0, 55], [0, 0, 0, 2130706001, 2130706225, 699, 378, 2130706352], [0, 0, 0, 2130705425, 1155, 3132, 2130706310, 2130705441, 53], [0, 0, 2130704921, 5508, 4095, 2130699185, 2130703178, 1098, 2130706420], [0, 0, 2130704921, 11382, 2130699665, 2130683438, 2972, 6717, 2130705857], [0, 2130705425, 13944, 2130673631, 2130685013, 40005, 12408, 2130700358, 118], [0, 2130706001, 10782, 2130651497, 33726, 86688, 2130683312, 2130683141, 2691], [2130706325, 5190, 2130655025, 115632, 42966, 2130576905, 2130685328, 18368, 2130705956], [2130706421, 1423, 2130678033, 142317, 2130584993, 2130526253, 86688, 45855, 2130699281], [168, 2130697784, 93250, 2130459230, 2130704057, 252252, 3528, 2130672728, 1128], [2130706432, 2130705341, 32085, 2130503153, 263241, 194832, 2130526253, 2130655313, 11970], [15, 4368, 2130625482, 306086, 2130576644, 2130418145, 47124, 38772, 2130704711], [2130706328, 2130694421, 146367, 2130388753, 2130640499, 216216, 26334, 2130693329], [455, 24024, 2130512096, 212850, 171666, 2130623273, 2130679175, 1764], [2130705068, 2130670397, 190333, 2130640433, 2130562289, 4488, 9366], [3003, 41184, 2130571298, 2130679043, 65142, 10224, 2130705215], [2130701428, 2130670397, 65637, 43824, 2130692690, 2130702257], [6435, 24024, 2130688558, 2130682423, 2130705650, 552], [2130699998, 2130694421, 2130705848, 6800, 1017], [5005, 4368, 2691, 2130705683, 2130706280], [2130703430, 2130705341, 2130705358, 2130706353], [1365, 168, 189, 22], [2130705978, 2130706421, 2130706424], [105, 0, 2130706432], [2130706418], [1]],
    [[0, 0, 0, 0, 2130706313, 2130706178, 2130706297], [0, 0, 0, 0, 2130705353, 2130704843, 34, 544], [0, 0, 0, 2130702113, 2130704678, 7010, 3655, 2130705617], [0, 0, 0, 2130696353, 12600, 30480, 2130704483, 2130696573, 544], [0, 0, 2130691313, 57330, 36120, 2130632933, 2130675083, 11135, 2130706297], [0, 0, 2130691313, 117180, 2130624701, 2130482273, 35280, 67070, 2130700483], [0, 2130696353, 143010, 2130352541, 2130525371, 406560, 118230, 2130644423, 1241], [0, 2130702113, 110520, 2130124793, 420420, 837648, 2130452753, 2130472913, 27990], [2130705353, 53325, 2130164513, 1283700, 291060, 2129395781, 2130513233, 188820, 2130701383], [2130706313, 14730, 2130406003, 1551600, 2129208233, 2129015513, 920808, 461280, 2130631433], [1785, 2130613587, 1018615, 2127886913, 357390, 2522520, 2130704165, 2130356993, 12045], [0, 2130694057, 357994, 2128403093, 3237960, 1655280, 2128827017, 2130191345, 126840], [0, 53040, 2129764947, 3625765, 2128710593, 2127906713, 526680, 406602, 2130687833], [0, 2130549353, 1781234, 2126709583, 2130563873, 2217600, 263340, 2130565565], [0, 340340, 2128217947, 2966535, 1504800, 2129820383, 2130415373, 19362], [0, 2130149513, 2587442, 2129453753, 2129276873, 51480, 102900], [0, 700128, 2128723595, 2130704288, 681120, 113460, 2130692741], [0, 2130025753, 1080222, 373230, 2130560753, 2130658793], [0, 510510, 2130328055, 2130464958, 2130694913, 6450], [0, 2130414713, 54782, 72020, 12600], [0, 123760, 17654, 2130699248, 2130704513], [0, 2130669305, 2130695527, 2130705043], [0, 7140, 2014, 325], [0, 2130705753, 2130706407], [0, 0, 2130706407], [], [0, 1]],
    [[0, 0, 0, 0, 2130706241, 2130706007, 2130706198], [0, 0, 0, 0, 2130704705, 2130703694, 2130706373, 924], [0, 0, 0, 2130699521, 2130702665, 11283, 6498, 2130705071], [0, 0, 0, 2130690305, 17325, 51872, 2130705950, 2130689561, 892], [0, 0, 2130682241, 86148, 72450, 2130590465, 2130648908, 18618, 2130706214], [0, 0, 2130682241, 179802, 2130613193, 2130324653, 35232, 115887, 2130696677], [0, 2130690305, 221256, 2130202391, 2130317381, 640080, 229328, 2130602402, 1998], [0, 2130699521, 171522, 2129846465, 458766, 1453536, 2130385007, 2130296801, 45927], [2130704705, 82710, 2129895290, 1762992, 860706, 2128617353, 2130271733, 318528, 2130698306], [2130706241, 22713, 2130256213, 2217672, 2128995713, 2127615653, 1287216, 830700, 2130583201], [2688, 2130568808, 1467690, 2126936315, 2130276377, 4133052, 239400, 2130111713, 19368], [2130706418, 2130688961, 508509, 2127539753, 3830706, 3535488, 2127920573, 2129726945, 208845], [224, 69888, 2129430236, 4692886, 2129168864, 2125849889, 546084, 702324, 2130676571], [2130704873, 2130514241, 2290821, 2125969613, 2129128769, 3459456, 594594, 2130473801], [6720, 384384, 2127696140, 2980890, 3073356, 2129506553, 2130189455, 30996], [2130686413, 2130129857, 2902185, 2130027953, 2128302119, 2130662081, 170646], [43680, 658944, 2128700000, 2130032243, 1015047, 215856, 2130684635], [2130634361, 2130129857, 922779, 795564, 2130530105, 2130626945], [91520, 384384, 2130497510, 2130306543, 2130673115, 10152], [2130616343, 2130514241, 2130664040, 103080, 21222], [68640, 69888, 52065, 2130698723, 2130703490], [2130666393, 2130688961, 2130688232, 2130704053], [17472, 2688, 2793, 462], [2130700973, 2130706241, 2130706388], [1120, 0, 2130706406], [2130706313], [], [1]],
    [[0, 0, 0, 0, 2130704801, 2130702737, 2130704342], [0, 0, 0, 0, 2130691745, 2130682409, 2130705353, 8228], [0, 0, 0, 2130647681, 2130671105, 96054, 59208, 2130694295], [0, 0, 0, 2130569345, 138600, 452352, 10596, 2130554321, 7956], [0, 0, 2130500801, 717408, 664335, 2129733025, 2130167723, 167328, 2130704478], [0, 0, 2130500801, 1510992, 2130022001, 2127385073, 170112, 1060032, 2130618857], [0, 2130569345, 1866816, 2126573381, 2127094769, 5343660, 2241888, 2129762027, 17928], [0, 2130647681, 1450512, 2123536097, 3339336, 12682944, 2128532177, 2126885761, 415476], [2130691745, 700560, 2123895620, 14366880, 8407476, 2113223681, 2126041283, 2929248, 2130633047], [2130704801, 192648, 2126910473, 18422532, 2117733473, 2103429953, 9594144, 7982640, 2129580641], [22848, 2129542247, 12298760, 2099950895, 2124633377, 34888392, 4005792, 2125138493, 176288], [2130706313, 2130557921, 4286868, 2104398833, 30029076, 32142528, 2108918513, 2120769857, 1932840], [1785, 594048, 2119995395, 38481696, 2120944934, 2089059905, 2112264, 6755616, 2130431816], [2130694057, 2129072801, 19113120, 2092724313, 2114552009, 27941760, 6907824, 2128514033], [53040, 3267264, 2105796119, 22718520, 27201636, 2122532993, 2125497845, 289008], [2130549353, 2125805537, 23727132, 2127015713, 2110710809, 2128935521, 1652616], [340340, 5601024, 2114621507, 2123961233, 7688637, 2401056, 2130499205], [2130149513, 2125805537, 7114536, 6903864, 2129861045, 2129900897], [700128, 3267264, 2129310467, 2127503993, 2130169295, 99360], [2130025753, 2129072801, 2130230477, 707440, 235332], [510510, 594048, 444054, 960, 2130676220], [2130414713, 2130557921, 2130568241, 2130672233], [123760, 22848, 16002, 5192], [2130669305, 2130704801, 1284], [7140, 0, 2130706055], [2130705753], [], [], [1]]
  ]
private theorem cell_49_17 : (CJ0.blockMatrix source 49 ((17 : ℤ)-28)).rank ≤ 179 :=
  Fast.cell (z := matrix_49_17) (Fast.bands [(0, 23, 27), (1, 24, 25), (2, 25, 23), (3, 26, 21), (4, 27, 19), (5, 28, 17), (6, 29, 15), (7, 30, 13), (8, 31, 11), (9, 32, 9), (10, 33, 7), (11, 34, 5), (12, 35, 3), (13, 36, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_49_18 : CJ1.Block where
  bank := .leftLow
  cap := 176
  free := [(11, 0), (11, 1), (11, 2), (11, 3), (12, 0), (12, 1)]
  vectors := [
    [[426066041, 423099505, 365562289, 1764115674, 1278979401, 697349815, 666354043, 955040240, 1330057378, 898726045, 185310919, 248026379, 979198772, 1065916954, 446024191, 1409030378, 1370916925, 446286466, 41251999, 1919110469, 410504765, 1917734645, 852622297, 1977058911, 624598439, 811008315], [2130648276, 2128407103, 2085887192, 1556221193, 1369312222, 1813399320, 179809316, 1836627759, 1985444917, 1518625294, 1512921353, 1289647879, 229469205, 999976765, 1070483055, 1318800525, 293027884, 1840132238, 1432535517, 807926698, 345984947, 639899835, 943465894, 1155010171], [2130662571, 2129010395, 1672200988, 19617109, 478891038, 2016849898, 2104071160, 1095550199, 431940569, 461778034, 1316808174, 463184139, 562927795, 129851054, 500342107, 1154249787, 815276850, 1880671756, 519874149, 1401947162, 648226193, 549433593], [426109174, 1277209263, 403441609, 1851083641, 1706503288, 1982786376, 296185555, 1484877396, 1323557841, 1000182768, 1297600519, 865410320, 2018694955, 1951091708, 1911035776, 756156716, 308015623, 1911390329, 629482934, 676758214], [1278401199, 425302597, 2115343225, 1518755164, 1739419808, 40006900, 1680150960, 647798428, 1360733098, 79596679, 860651465, 1014189726, 477552503, 1925819900, 541073722, 1149413150, 1957378419, 2121406286], [426126028, 425588295, 416200126, 307883929, 1509369735, 301927284, 600680517, 1971354142, 180716000, 2063869737, 409816430, 177174821, 1630125086, 1845665247, 1068290179, 1496470238], [2130696775, 2130363263, 2124639965, 2059534493, 1933364796, 2043140217, 424961484, 1918924219, 1507925361, 1204119960, 1693758915, 463739412, 644070049, 1227435378], [2130700822, 2130510549, 1701149042, 386447457, 1785033126, 1856420962, 1005762359, 794460967, 142988776, 2017291900, 1646211239, 222550936], [426138417, 1278325075, 424432681, 2110907605, 1957884161, 1772241499, 1870245681, 1637128907, 975091961, 129808935], [1278422674, 426100771, 2130004844, 1696359124, 1205568255, 1607896145, 1963468148, 715527016], [426140975, 426130575, 425952013, 423850957, 404791165, 688869322], [1]],
    [[7337, 1278720324, 218972778, 290284491, 2025364716, 586393652, 1229618016, 1558308450, 1024488526, 341007665, 900393697, 164941602, 164123759, 1396780802, 1718053062, 1250663297, 2066237666, 1701183872, 1641214887, 1500689864, 683836984, 92383633, 776588779, 549061113, 22927376, 1760453195], [1065358876, 223663, 4358317, 55852433, 1808128452, 1835688097, 989664009, 1542845435, 210271117, 1582718956, 608332760, 1894186563, 801771528, 1366277702, 531937996, 856646360, 384953971, 822110945, 1757518216, 1442423123, 355227108, 1732340784, 2092999823, 1945041040], [1065357475, 1065517820, 855422783, 1317863163, 366970221, 568033858, 1424947239, 1091707406, 889518564, 2084842928, 991317233, 2058574399, 1105307842, 1724849074, 1591413769, 1577354146, 1377497317, 624610928, 411374389, 1346897818, 1418864779, 759571963], [1278426969, 426258850, 2196826, 27061652, 247304070, 1362437781, 435588550, 1892998330, 1089358490, 2008906134, 1717894376, 666000334, 1729417773, 1542431717, 1906750622, 1005761348, 181059416, 1407435549, 1892874119, 384784062], [852284760, 1704646066, 1066835526, 1935567199, 1865761078, 1148697079, 1857161864, 716237603, 543863512, 1221344931, 1789930757, 1060262784, 748631467, 1752451600, 1016911785, 1217955172, 2055064895, 842886374], [1065354683, 1278477008, 1279379547, 1289797904, 313886619, 1988239800, 298151016, 1710770077, 862587174, 1416077350, 1017679532, 595427517, 1722599052, 138660898, 700402844, 1496859700], [1065354140, 1065386041, 580621, 6817864, 272862821, 1482958912, 287116408, 1268624411, 2024545943, 898671749, 280469606, 2118145479, 920608405, 1663215292], [533, 18623, 852607733, 1282207669, 33007394, 230075433, 1333263624, 1907836513, 1094873964, 942055434, 1894886683, 1916253353], [1278424130, 426150604, 1065514708, 1067228961, 16415217, 541450573, 675999764, 410282625, 2054806062, 1802417218], [1917635900, 1704568927, 65695, 853053819, 1711438888, 1327940879, 1151777690, 1558078104], [1065353245, 213071628, 1278441352, 1278636743, 1280420235, 1293793635], [0, 1]],
    [[852282109, 426122536, 1491121306, 1486613120, 378925588, 491978583, 1149436539, 2083040484, 1883306676, 1153258957, 160316856, 465762936, 244647355, 1267331332, 1725355073, 2034265571, 299094015, 899026539, 1165838809, 322122920, 1078760474, 1372338968, 1044079271, 1667605326, 2057176075, 518959136], [1065352859, 2130692309, 2130431273, 2127180687, 392704409, 1880319597, 588450679, 486605644, 1134716912, 1451094762, 1857500513, 1266084496, 4329185, 17851822, 843057231, 1079156657, 1820982192, 954450801, 1192048445, 1449668656, 1531917219, 1418664029, 484254507, 264028481], [1065352948, 1065342841, 1704367241, 423655834, 2107578720, 1960594218, 1100462023, 1961156939, 240591945, 1686088512, 1404246977, 1655854237, 1980123539, 425395656, 72932473, 1909659041, 1888333466, 610315089, 866083357, 1088294645, 921971438, 37953782], [426141091, 1704557752, 852144409, 2129004345, 2115148787, 1165870307, 1885547958, 867407602, 74013263, 558083043, 982227263, 1567085495, 1362517978, 1669199209, 1724640680, 431093752, 1482264486, 403466528, 194623313, 1023961925], [852282436, 1704560070, 1065260219, 638086682, 1268304437, 353991553, 214482318, 1073782440, 619776722, 1749383023, 1906217095, 1937790503, 1697394409, 1849850707, 209440451, 959712062, 900337028, 371179486], [1917635698, 426137963, 426081506, 425429469, 1485181034, 2086219409, 592985552, 1698139009, 1725393716, 1313418380, 2043500849, 964879712, 1436042795, 808387757, 261363408, 550265053], [1065353159, 1065351172, 2130670246, 2130281150, 1487760917, 1039245775, 1979355926, 1383392162, 1058234140, 1553326254, 2095811656, 1921874254, 1473292081, 640888603], [2130706400, 2130705279, 1704544974, 425906213, 2128652521, 2116365029, 2047450106, 865825863, 1205178959, 1775720620, 676615467, 1626375201], [426141270, 1704564573, 1917625831, 1065237279, 2129689340, 845119987, 810187078, 1066610755, 1202328477, 675226350], [1917635783, 1704564916, 2130702415, 1704517798, 1278000252, 1701502148, 2112115113, 2033676929], [1917635788, 1491494444, 426140230, 426128342, 426019097, 1277477467], [0, 0, 1]],
    [[1917635804, 1065353794, 1598041317, 1598180127, 1066806973, 1502588402, 1134935936, 1434294484, 622478429, 1438986411, 505130977, 1413534342, 1182012452, 1691624183, 1552889502, 265343229, 1444860472, 533125760, 1002082235, 2082035485, 561767781, 1006104987, 892144433, 821316548, 1044341806, 326188064], [11, 1065353651, 532685072, 108444, 1066381681, 7702219, 1112802742, 247301340, 1112856030, 1194475883, 984605941, 1280773954, 808616507, 1660561729, 1363227548, 1048530751, 866787881, 30230939, 2080593893, 518393407, 516435542, 766910511, 2020682597, 154592397], [1598029833, 532676927, 1065359296, 1065429569, 1066063769, 1070580562, 31666635, 162445725, 187410334, 1202308284, 77341689, 1112933277, 198457207, 1787730168, 1252220609, 1724746270, 163084470, 549263247, 367673920, 715078941, 1228233272, 1392041796], [6, 852282800, 852286811, 52213, 1598507175, 3454542, 1725177247, 1808826514, 2054173308, 1752028551, 648727942, 2062032190, 9531759, 2020977430, 2061281443, 1828883755, 43027442, 741299829, 1845818572, 752483185], [1278423864, 426141442, 1598032672, 1598064285, 310023, 428352784, 332632098, 1663160490, 1347319135, 7171352, 641154134, 743070205, 107938586, 1560301990, 88996899, 1682677014, 1306142746, 1759509143], [852282576, 1065353318, 1598031651, 21756, 1065546301, 640573467, 540618908, 39389238, 1234699201, 640215070, 872514730, 80924733, 505437434, 444226106, 2114911991, 188933101], [532676610, 1598029887, 1065354319, 1065366184, 1598143776, 533474267, 1069982614, 1088237809, 98201367, 370851481, 1244882562, 1610847061, 1598111773, 1290566444], [1, 35, 1065353829, 7147, 1598092361, 437325, 1067895949, 12620256, 54457018, 206952900, 699013854, 2111804940], [1065353217, 1917635807, 319606266, 1598033337, 1065384097, 1065571165, 853566216, 858754344, 28416894, 109945902], [1278423860, 1491494510, 532676729, 1428, 1065366037, 1278516867, 426707483, 2962608], [319605965, 532676610, 1065353248, 1065353605, 3690, 852311304], [0, 0, 0, 1]],
    [[2130692837, 1704016759, 628311602, 496800563, 328409350, 1864735809, 1131011928, 1720007631, 536190804, 2025908406, 1789119901, 2093515833, 343527845, 61922277, 919958421, 2027230369, 1641533455, 1882698731, 1256996379, 219825587, 2091274091, 934341325, 70439395, 2081058819, 1494835907, 1662798871], [1065342795, 2130295319, 2122707704, 2028328157, 734499923, 1263309972, 47777025, 1511271906, 1683601585, 1052596208, 409300180, 1640631353, 2031130677, 1825331764, 1999843959, 133170557, 1015012458, 1305990691, 2120256505, 1148319345, 40238504, 1183099698, 860098786, 1319702585], [1065345433, 1065052897, 420420181, 1632787576, 1463290746, 1485271080, 117721602, 173183782, 1868387764, 830613514, 312042314, 1104614106, 730770123, 2061296740, 2043435975, 1544201499, 1629469417, 1946953419, 1335023759, 894150655, 564750943, 131752353], [1704559514, 1278211251, 2126738527, 2081866249, 1684521863, 1886305112, 1202882394, 205908289, 1597300, 957397281, 730331017, 1148552399, 668268041, 1050436231, 1586777110, 2124997023, 1752035014, 1320298291, 1569965516, 1726935448], [426137368, 852137788, 1062703475, 1459452365, 564180238, 76162922, 895616903, 199261854, 751013633, 794026864, 1801506669, 430170937, 1031574511, 1816758001, 371285414, 1143013297, 905444221, 618148913], [1065350624, 1704471296, 1702878256, 1684482834, 461038737, 448144558, 338771625, 1114079464, 228180830, 852325469, 989656711, 1005962978, 1488738558, 1211400626, 485734997, 1298185052], [1065351612, 1065296212, 2129697631, 2118845225, 534975378, 335353453, 21043978, 319744658, 1417885625, 895440997, 240878803, 683391496, 2117057975, 1135456850], [2130705528, 2130674787, 425587686, 1698104444, 2074138915, 1734682049, 1955227138, 36881535, 677270978, 586998289, 820674649, 1504251984], [1704564702, 1278408488, 1065085627, 1062228420, 2103191729, 1083839439, 981764221, 155626362, 2095457789, 680154579], [1491494330, 852276596, 2130601678, 424899933, 841108958, 1623246740, 2059884686, 1648900018], [1065353175, 639210474, 1704538876, 1704240316, 1701471272, 1680387800], [], [1]],
    [[1278424291, 1704582533, 1704910652, 1709078299, 1748172156, 1610923577, 805817897, 1245729515, 246084894, 1008766748, 539348131, 1262202293, 1756969304, 898165421, 49194909, 224239528, 549794527, 1581436191, 2082334930, 1182765547, 2059116830, 1894277042, 2054193036, 1919019724, 1942887912, 1726012907], [330, 13014, 253146, 3239656, 1735260600, 229722836, 1414618244, 979607557, 1216002363, 1818954747, 468991667, 41780061, 1868434187, 1673509322, 95824827, 1786158144, 2003502130, 1699876315, 1701730707, 1981884950, 1738435780, 2112490050, 1146975018, 948820481], [246, 9489, 426322021, 1706832520, 21084068, 155036310, 939040648, 1834879769, 911297310, 53083134, 1767682730, 614251263, 1371579658, 1668751580, 1690700683, 193981510, 8280153, 621755765, 1708082164, 665305656, 801928581, 505667828], [1704565324, 426147989, 1278548935, 1539608, 14067976, 954073842, 181331699, 943726279, 678166410, 632483016, 825634775, 2046929507, 440430128, 686737158, 1848697317, 391331168, 140823798, 1640325940, 1783046289, 742286097], [1278423983, 426145838, 83300, 427148826, 861345330, 1769230039, 807291577, 1907807727, 600657894, 1260639129, 1883183506, 1601126000, 1485022017, 1062341091, 1859248633, 1023127956, 641846909, 721221563], [1278423941, 1704568086, 1704617998, 1705194656, 1710154174, 39446514, 1508844453, 292525606, 1949571629, 796240838, 1616831960, 45753514, 1037631689, 359434982, 744376213, 76835836], [50, 1777, 31468, 370338, 1707823486, 22849869, 132923952, 658910208, 705696103, 1373536054, 2124364736, 609255877, 627054493, 1608976415], [28, 980, 426158453, 1704765816, 1760332, 12349344, 72068304, 1211455418, 704522646, 1683155566, 1002581719, 1617224980], [1704565160, 426141758, 1278432087, 96355, 851088, 1284462015, 1314189031, 1033696210, 801655536, 991488203], [1278423865, 426141467, 3178, 426179149, 852625210, 428647773, 15391376, 81261664], [1278423861, 1704565189, 1704565924, 1704574868, 1704658692, 853020274], [], [0, 1]]
  ]
private theorem cell_49_18 : (CJ0.blockMatrix source 49 ((18 : ℤ)-28)).rank ≤ 176 :=
  Fast.cell (z := matrix_49_18) (Fast.bands [(21, 21, 1), (22, 22, 2), (23, 23, 3), (24, 24, 4), (25, 25, 5), (26, 26, 6), (27, 27, 7), (28, 28, 8), (29, 29, 9), (30, 30, 10), (31, 31, 11), (32, 32, 12), (33, 33, 13), (34, 34, 13), (35, 35, 13), (36, 36, 13), (37, 37, 13), (38, 38, 12), (39, 39, 11), (40, 41, 9), (41, 43, 7), (42, 45, 5), (43, 47, 3), (44, 49, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_49_19 : CJ1.Block where
  bank := .leftLow
  cap := 168
  free := [(12, 0)]
  vectors := [
    [[1, 44, 946, 13244, 135751, 1086008, 7059052, 38320568, 177232627, 708930508, 350550345, 1277219833, 1914324716, 778572040, 2028367579, 1926028725, 1227051479, 266326550, 399489825, 434527843, 1075836412, 1229527328, 1091714349, 1229527328, 1075836412], [1, 43, 903, 12341, 123410, 962598, 6096454, 32224114, 145008513, 563921995, 1917334783, 1490591483, 423733233, 354838807, 1673528772, 252499953, 974551526, 1422481457, 1107714801, 1457519475, 1749023370, 1611210391, 1611210391], [1, 42, 861, 11480, 111930, 850668, 5245786, 26978328, 118030185, 445891810, 1471442973, 19148510, 404584723, 2080960517, 1723274688, 659931698, 314619828, 1107861629, 2130559605, 1457666303, 291357067], [1, 41, 820, 10660, 101270, 749398, 4496388, 22481940, 95548245, 350343565, 1121099408, 1028755535, 1506535621, 574424896, 1148849792, 1641788339, 803537922, 304323707, 1826235898], [1, 40, 780, 9880, 91390, 658008, 3838380, 18643560, 76904685, 273438880, 847660528, 181095007, 1325440614, 1379690715, 1899865510, 1872629262, 1061615093], [1, 39, 741, 9139, 82251, 575757, 3262623, 15380937, 61523748, 211915132, 635745396, 1676056044, 1780091003, 1730306145, 169559365], [1, 38, 703, 8436, 73815, 501942, 2760681, 12620256, 48903492, 163011640, 472733756, 1203322288, 576768715], [1, 37, 666, 7770, 66045, 435897, 2324784, 10295472, 38608020, 124403620, 348330136], [1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340], [1, 35, 595, 6545, 52360, 324632, 1623160], [1, 34, 561, 5984, 46376], [1, 33, 528], [1]]
  ]
private theorem cell_49_19 : (CJ0.blockMatrix source 49 ((19 : ℤ)-28)).rank ≤ 168 :=
  Fast.cell (z := matrix_49_19) (Fast.bands [(21, 21, 1), (22, 22, 2), (23, 23, 3), (24, 24, 4), (25, 25, 5), (26, 26, 6), (27, 27, 7), (28, 28, 8), (29, 29, 9), (30, 30, 10), (31, 31, 11), (32, 32, 12), (33, 33, 13), (34, 34, 13), (35, 35, 13), (36, 36, 13), (37, 37, 13), (38, 38, 12), (39, 39, 11), (40, 40, 10), (41, 42, 8), (42, 44, 6), (43, 46, 4), (44, 48, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_49 (u : ℕ) : ℕ :=
  match u with
  | 16 => 178
  | 17 => 179
  | 18 => 176
  | 19 => 168
  | u => nominal 49 u

private theorem bound_49 (u : ℕ) :
    (CJ0.blockMatrix source 49 ((u : ℤ)-28)).rank ≤ allowance_49 u := by
  unfold allowance_49
  split
  · exact cell_49_16
  · exact cell_49_17
  · exact cell_49_18
  · exact cell_49_19
  · exact (block_rank_le 49 _).trans (rank_le_nominal 49 _)

theorem grade_49 : (∑ u ∈ Finset.range (93-49), (CJ0.blockMatrix source 49 ((u : ℤ)-28)).rank) ≤ 3686 := by
  refine (Finset.sum_le_sum fun u _ => bound_49 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_49)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_50_16 : CJ1.Block where
  bank := .rightLow
  cap := 175
  free := [(25, 1), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 2130706432, 2130706432], [0, 0, 0, 0, 2130706423, 2130706428, 4], [0, 0, 0, 0, 2130706388, 15, 40, 2130706427], [0, 0, 0, 2130706313, 195, 120, 2130706343, 4], [0, 0, 0, 2130706223, 750, 2130706328, 2130705958, 95, 2130706432], [0, 0, 2130706181, 1638, 2130704753, 2130705488, 750, 2130706384], [0, 0, 2130706223, 2310, 2130701141, 840, 2625, 2130705818, 10], [0, 2130706313, 2190, 2130697193, 8568, 3360, 2130703178, 260], [0, 2130706388, 1395, 2130696203, 20790, 2130701141, 2130698453, 2205, 2130706388], [2130706423, 575, 2130699053, 28050, 2130678713, 2130701141, 8400, 2130705638], [2130706432, 139, 2130703053, 23430, 2130656933, 19404, 14112, 2130701513, 120], [15, 2130705537, 12090, 2130656933, 57420, 0, 2130692825, 1560], [0, 2130706328, 3549, 2130677118, 72765, 2130664853, 2130692573, 7182, 2130706223], [0, 455, 2130696787, 50765, 2130631193, 13860, 13860, 2130704375], [0, 2130705068, 19019, 2130642083, 53460, 4950, 2130699503, 252], [0, 3003, 2130678405, 60060, 2130682673, 2130698183, 1848], [0, 2130701428, 31317, 2130665678, 4125, 4290, 2130706223], [0, 6435, 2130679835, 19305, 1980, 2130705323], [0, 2130699998, 17017, 2130700713, 2130704903, 120], [0, 5005, 2130698425, 650, 420], [0, 2130703430, 2639, 195, 2130706388], [0, 1365, 2130705887, 2130706348], [0, 2130705978, 49, 10], [0, 105, 4], [0, 2130706418, 2130706432], [0, 1]],
    [[0, 0, 0, 0, 0, 2130706418, 2130706417], [0, 0, 0, 0, 2130706283, 2130706347, 64], [0, 0, 0, 0, 2130705758, 170, 655, 2130706337], [0, 0, 0, 2130704633, 2760, 2130, 2130704973, 64], [0, 0, 0, 2130703283, 10920, 2130706013, 2130698483, 1535, 2130706417], [0, 0, 2130702653, 24108, 2130683873, 2130688793, 12350, 2130705643], [0, 0, 2130703283, 34188, 2130631211, 3360, 45150, 2130696383, 161], [0, 2130704633, 32520, 2130572453, 111888, 68880, 2130651833, 4230], [0, 2130705758, 20760, 2130556613, 291060, 2130665861, 2130563633, 36540, 2130705703], [2130706283, 8570, 2130597713, 402600, 2130346073, 2130568841, 144480, 2130693353], [2130706418, 2074, 2130656448, 340560, 2130018383, 194040, 269892, 2130623393, 1965], [224, 2130693147, 177060, 2130000233, 752400, 116424, 2130463505, 26040], [0, 2130704873, 52234, 2130282438, 1009800, 2130235193, 2130401513, 124362, 2130702953], [0, 6720, 2130565747, 722150, 2129708513, 55440, 263340, 2130671405], [0, 2130686413, 274274, 2129811968, 649440, 183150, 2130581693, 4242], [0, 43680, 2130308035, 806520, 2130480713, 2130528233, 32340], [0, 2130634361, 436722, 2130189488, 2130686633, 82500, 2130702821], [0, 91520, 2130345215, 218790, 66000, 2130686153], [0, 2130616343, 222222, 2130659958, 2130672593, 2130], [0, 68640, 2130608335, 2130700453, 8280], [0, 2130666393, 28574, 7215, 2130705593], [0, 17472, 2130702247, 2130704443], [0, 2130700973, 2130706167, 205], [0, 1120, 214], [0, 2130706313, 2130706407], [], [0, 1]],
    [[0, 0, 0, 0, 0, 2130706421, 2130706420], [0, 0, 0, 0, 2130706313, 2130706361, 51], [0, 0, 0, 0, 2130705893, 114, 528, 2130706358], [0, 0, 0, 2130704993, 2120, 1770, 2130705281, 49], [0, 0, 0, 2130703913, 8505, 60, 2130700073, 1188, 2130706421], [0, 0, 2130703409, 18864, 2130689738, 2130691793, 9660, 2130705833], [0, 0, 2130703913, 26796, 2130649265, 2130706118, 35900, 2130698723, 120], [0, 2130704993, 25488, 2130603869, 80640, 57645, 2130664073, 3186], [0, 2130705893, 16245, 2130591593, 216216, 2130687281, 2130593348, 27780, 2130705893], [2130706313, 6680, 2130623318, 300960, 2130451409, 2130587489, 111195, 2130696673], [2130706421, 1602, 2130668513, 253935, 2130207473, 116424, 213696, 2130643928, 1440], [168, 2130696539, 130560, 2130194108, 522720, 116424, 2130520961, 19215], [2130706432, 2130705341, 37440, 2130403053, 709830, 2130407057, 2130462497, 92520, 2130703913], [15, 4368, 2130609557, 500280, 2130032243, 0, 199584, 2130680945], [2130706328, 2130694421, 181038, 2130108473, 412830, 154440, 2130614957, 3024], [455, 24024, 2130455039, 517440, 2130584663, 2130571793, 23100], [2130705068, 2130670397, 262548, 2130391613, 2130674258, 59400, 2130703913], [3003, 41184, 2130500513, 122760, 50985, 2130692321], [2130701428, 2130670397, 119262, 2130686193, 2130682628, 1440], [6435, 24024, 2130657527, 2130699713, 5535], [2130699998, 2130694421, 12792, 4980, 2130705893], [5005, 4368, 2130705029, 2130705193], [2130703430, 2130705341, 2130706163, 120], [1365, 168, 114], [2130705978, 2130706421, 2130706421], [105], [2130706418], [1]],
    [[0, 0, 0, 0, 0, 2130706241, 2130706214], [0, 0, 0, 0, 2130704513, 2130705161, 860], [0, 0, 0, 0, 2130697793, 1230, 9048, 2130705167], [0, 0, 0, 2130683393, 32160, 31884, 2130686801, 828], [0, 0, 0, 2130666113, 132615, 13280, 2130595763, 20208, 2130706230], [0, 0, 2130658049, 297072, 2130467033, 2130435233, 166440, 2130696233], [0, 0, 2130666113, 424116, 2129834513, 2130604373, 636000, 2130574163, 2040], [0, 2130683393, 404640, 2129111609, 1119168, 1116360, 2129967073, 54540], [0, 2130697793, 258435, 2128903841, 3251556, 92736, 2128654523, 481440, 2130697199], [2130704513, 106440, 2129394413, 4641120, 2127180449, 2128204577, 1973160, 2130537953], [2130706241, 25566, 2130105433, 3964950, 2123245793, 892584, 4017888, 2129609333, 24800], [2688, 2130549053, 2054640, 2122835933, 7318080, 3027024, 2127339713, 335160], [2130706418, 2130688961, 593034, 2125978193, 10622205, 2127380033, 2125833257, 1651392, 2130662648], [224, 69888, 2129180441, 7689880, 2121095513, 2129242817, 3747744, 2130255857], [2130704873, 2130514241, 2830542, 2121705353, 5233140, 3516480, 2129034917, 53136], [6720, 384384, 2126816261, 7524000, 2129934233, 2128029473, 415800], [2130686413, 2130129857, 4002570, 2126424353, 2129456558, 1124640, 2130661493], [43680, 658944, 2127638225, 1397880, 1142460, 2130445793], [2130634361, 2130129857, 1709994, 2130697193, 2130227543, 26208], [91520, 384384, 2130056069, 2130473073, 106380], [2130616343, 2130514241, 138606, 114000, 2130696308], [68640, 69888, 1560, 2130680873], [2130666393, 2130688961, 2130696107, 2360], [17472, 2688, 2748], [2130700973, 2130706241, 2130706175], [1120], [2130706313], [], [1]]
  ]
private theorem cell_50_16 : (CJ0.blockMatrix source 50 ((16 : ℤ)-28)).rank ≤ 175 :=
  Fast.cell (z := matrix_50_16) (Fast.bands [(0, 24, 27), (1, 25, 25), (2, 26, 23), (3, 27, 21), (4, 28, 19), (5, 29, 17), (6, 30, 15), (7, 31, 13), (8, 32, 11), (9, 33, 9), (10, 34, 7), (11, 35, 5), (12, 36, 3), (13, 37, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_50_17 : CJ1.Block where
  bank := .leftLow
  cap := 173
  free := [(10, 3), (10, 4), (10, 5), (11, 0), (11, 1), (11, 2), (11, 3), (12, 0), (12, 1)]
  vectors := [
    [[645029357, 1073077624, 1380139166, 1786881833, 1630728753, 796327452, 1865503800, 205395373, 1086577580, 713921531, 789683531, 1128801894, 1527578089, 243632010, 1464297750, 897619530, 1595710449, 1362342091, 2120033066, 1409672171, 99763156, 1573155157, 1315027799, 636495654, 119243208, 1136271598], [565483103, 1268158510, 1198391697, 646681854, 1999009064, 1290571820, 391148033, 1717265867, 1278269820, 735538899, 1774670289, 1274818559, 1562738622, 902894457, 698024598, 611097180, 166221861, 1403530504, 185872959, 1403070645, 1532829393, 460410638, 667716756, 29492164], [393422849, 112146374, 1061066636, 100305604, 1684413436, 1876551266, 2071757612, 425080254, 376714915, 2081380194, 1169606053, 1172726894, 1990083256, 1592593458, 1334847075, 1813184113, 840429015, 748906358, 1625348695, 2052511423, 321574213, 101532034], [456826667, 1258421217, 1728319243, 1815551131, 53107764, 1856867866, 1709108191, 1381916598, 249623546, 298895044, 824908364, 892218917, 1850667850, 111567683, 902488729, 2074483586, 2019952757, 1703018526, 220041912, 1698329386], [1523357941, 690687030, 1368827031, 1252469797, 682953710, 723172229, 2023853349, 1632950151, 1175545042, 645019300, 908415184, 906797841, 1168385278, 1033634995, 1603103403, 1698557800, 364820630, 351435095], [538952501, 1570196698, 866219161, 1338162122, 386395046, 1337609919, 1826653827, 1897565815, 1467280411, 1074866595, 1662098095, 1926332004, 1677776666, 390922179, 1607127928, 137901507], [1281350788, 1383793275, 805840486, 514667184, 2075923644, 894096717, 1113674020, 1499911481, 1842209325, 799627062, 1372091810, 1299935754, 1828637781, 224612763], [1575859256, 399015589, 795382409, 1561446212, 1380548548, 259237232, 971463234, 2070686775, 1767875514, 1229754482, 640816948, 2088592583], [1818176104, 1596378115, 1119380555, 234997256, 143682125, 2055070389, 1142984297, 1103170126, 100460044, 531764584], [712978410, 2078825116, 335459958, 127101571, 737736719, 1357295339, 1559727715, 841332833], [1666041430, 1526836248, 1596566361, 1]],
    [[194411044, 980163711, 1796089930, 1627147989, 772496731, 1470010859, 1248838308, 439050488, 1716576746, 1528636658, 721861220, 1843199460, 2092950480, 820791233, 931499319, 850668764, 1853414557, 1598568502, 1052485590, 886811904, 350907439, 115024466, 1051754567, 1502623532, 1453532136, 457497566], [284499959, 1222824657, 459683340, 1305041412, 1387277619, 261263455, 1375565995, 879344460, 1331328216, 1790072773, 368528235, 896101112, 1276287846, 1155914496, 101997784, 1400137884, 1424347005, 1692353147, 1740657080, 1596368553, 1119441308, 36554185, 1817436165, 272571746], [1044278969, 1654343590, 812610172, 1317734527, 1842206906, 907980772, 1281794779, 1164228333, 954152431, 759552253, 2077019696, 2054412899, 2004565741, 572506357, 1813866337, 1941834520, 1748256079, 1061053949, 1883967121, 922567965, 576995255, 1879931202], [232871951, 396788646, 2065636022, 1702196525, 522834201, 1759143686, 1738306368, 1606851900, 995163444, 1816747243, 1196234492, 489211225, 1329234835, 1517676288, 1670929163, 662708070, 706957786, 1788431581, 1895345284, 879727498], [1541085280, 1665119817, 1731454778, 612250894, 1602681863, 276420971, 441432680, 1953391666, 70050544, 988773536, 2042428320, 1662868484, 1018634520, 1186455066, 995579991, 1472061250, 1722536391, 1372391576], [1807169231, 1023721492, 181751596, 709766041, 160924752, 2004493735, 2048551510, 1729630205, 624766273, 751734239, 1602511173, 441068551, 1423644604, 1583307348, 413825164, 1181344255], [1670350144, 472825060, 428420294, 1297392802, 599212904, 274593757, 922364496, 353222941, 1058250169, 1159263690, 448492220, 1763554171, 342162360, 372508295], [1309417558, 97160750, 998228731, 830962607, 1569128753, 688382335, 517071933, 343265240, 1653349581, 1260560116, 1127597453, 1146970522], [442724211, 368141636, 1077290068, 358357139, 1802057629, 565722737, 719914609, 952284143, 310256459, 564748024], [458892473, 184634776, 879688447, 562366759, 2127132665, 421786179, 1711828112, 1509092657], [155401480, 1305851650, 1501671954, 0, 1]],
    [[1659392099, 1848971069, 1718215555, 1878837274, 1223383934, 756035420, 112517406, 1858574428, 336849621, 530713881, 276644813, 2080811506, 460448898, 1709087511, 80402005, 1504275054, 770910364, 552998972, 729571585, 1374997096, 2011619355, 31330955, 2849072, 798728687, 1626709213, 327799320], [252104429, 990464503, 779222684, 1589064398, 2075481510, 710694484, 1836846034, 392401976, 951581971, 1712031312, 1727729296, 2321055, 163743133, 1791701885, 303317646, 902123725, 2042559244, 2056362495, 533612392, 1726476244, 1703846117, 2047351469, 1262999929, 72365922], [2114677569, 1847294911, 1268542986, 180002030, 1671916534, 1342390897, 82781747, 1712677302, 2099190676, 14026475, 1496566241, 1183904892, 1402443454, 50216037, 1320842794, 428987575, 1856685548, 756871218, 1361620979, 1181390180, 876973013, 1388048329], [1727516359, 2004009163, 1023468000, 482958922, 1490320713, 944899969, 1045859660, 280719366, 765743755, 320400464, 1038416127, 1776051865, 660858291, 344618834, 1702511538, 610901237, 1545517873, 1760191052, 1386064373, 283093286], [1077013394, 1465988582, 520078160, 1851442502, 196671400, 1556433466, 1275242799, 833420522, 1893430334, 359763305, 615138046, 71541417, 1271759754, 92256346, 1663281746, 2122104275, 1557119007, 1891307184], [1132723292, 1351519530, 397410018, 277743931, 1677649062, 1519965954, 228158987, 137989960, 663589528, 9599232, 1797243407, 965955870, 172215554, 938055698, 1952641963, 1759670373], [1847362694, 453157561, 774705276, 738474639, 891534704, 788169558, 778318461, 628913935, 1620508160, 29230900, 1869103427, 433209253, 1550505834, 836045200], [26103831, 321917306, 231035194, 652951947, 1077035628, 1559979410, 1155676550, 2117804433, 909123274, 118248722, 814034053, 163477126], [2110813122, 1828636626, 839419673, 1350827300, 2066640856, 1503747432, 177800735, 1279153981, 851564449, 268242400], [742280411, 1725340765, 79083116, 40735419, 859670229, 291902326, 1039586905, 1476541426], [328696163, 1990845101, 1586443562, 0, 0, 1]],
    [[1119233851, 2024818971, 499198297, 1478554602, 639534595, 1661212111, 2055120003, 703691001, 1711882402, 123948464, 1387815112, 2091239854, 1294930333, 1093690698, 1154553605, 1114660652, 1834408610, 14589075, 1729148658, 2121151916, 1652073789, 476888451, 1394187834, 1145095022, 1964072167, 1722868034], [2040696654, 1718741835, 649212809, 916361577, 1572706187, 267554714, 452485907, 995824660, 1344227950, 187886077, 1338518016, 419237416, 39991793, 1793779893, 301636617, 1927711969, 911913956, 981338076, 999313538, 1786482666, 882184215, 334491046, 1068421096, 1707039504], [930655224, 716673568, 264389410, 1306562717, 1174035104, 1967510733, 1513312686, 337372398, 885442141, 396997016, 1949872294, 597401732, 967356501, 1080467928, 1652975648, 552915759, 2076861378, 1213633262, 810017267, 1096090963, 557663644, 1527722518], [76561315, 1384319428, 559240903, 1428885403, 1340323069, 172703592, 50575948, 962602917, 1157068123, 1447477360, 443510360, 1563011983, 1921890010, 994184526, 153555708, 1225439162, 917245295, 362440257, 1686092271, 262396622], [1998427701, 583239471, 202986249, 1753797591, 196870310, 1072779737, 369815116, 1912694061, 671868010, 1541513638, 1304204060, 1523353302, 835868078, 1528193229, 601899274, 966411557, 1203955646, 1658341658], [926002444, 1292282049, 1128564137, 1062580680, 1304812452, 2007409072, 1449595760, 126877954, 887246760, 819079915, 1316105465, 1441468216, 1893239397, 782536325, 1866014214, 979517151], [1975126791, 791246545, 784410390, 1418583209, 1922402043, 659637002, 315195804, 149050459, 1331692095, 1044655381, 787004313, 1147755160, 2002166783, 1898133095], [1971377277, 151610438, 658889269, 565781085, 1122982704, 1189027697, 662975085, 1696765657, 1262463063, 1849630527, 1327123559, 1771915809], [103597890, 943017770, 1247488613, 1967724436, 1754124406, 660146254, 1949027500, 2085621603, 1266655302, 1781162949], [54606504, 1939767613, 508430279, 255932461, 763072643, 1631072132, 1250728645, 422402188], [1478369147, 88715402, 68108748], [1]],
    [[1756627072, 2127172496, 1474581011, 1589331444, 1026226100, 1342864527, 1656920568, 1703595646, 745972924, 2061256152, 604286155, 851034580, 438011228, 1188232422, 99699477, 1912436319, 1623353356, 732907639, 1634388990, 1339982839, 382134694, 789384709, 365707572, 711829188, 1659472248, 757075786], [1578101340, 624070953, 414950280, 2031496363, 44463529, 1681537661, 1667400594, 527482944, 202706317, 1980113703, 1875585556, 40711862, 1355992498, 478266156, 849743348, 1574491305, 1571454264, 870907420, 1475935632, 180725614, 1733597312, 1242735367, 925537583, 1348270231], [1510777830, 1019102791, 2050618993, 558554517, 1063969043, 961024792, 1601313298, 1790748839, 441291584, 613675813, 476584693, 503710522, 415554895, 910711600, 1111714665, 861313547, 1082234006, 1908118291, 1516006399, 2091337956, 1913001180, 1890286457], [1872611006, 1806780268, 1283968588, 1455164474, 2000457643, 1969606472, 543168949, 3239412, 558097732, 1883198773, 1146034169, 59891476, 1292940673, 21198636, 621391891, 852179013, 1158875191, 1448792704, 250709977, 642760246], [1448768048, 1362690955, 555668603, 470267543, 774644587, 1031936048, 305825926, 821196476, 718480108, 2103471126, 1065784317, 708682609, 1833389736, 554549521, 14437259, 930546650, 1774891068, 2015321462], [1753041718, 1346021290, 1726525484, 65381935, 1266924580, 293162017, 1229080581, 731586972, 1736729615, 2035903107, 2003713892, 685726439, 769673868, 1436478352, 625545285, 1008114370], [635731061, 1579254400, 535999329, 613979245, 1267923553, 846622437, 933236556, 2003542425, 1335839783, 1417340106, 1785796351, 264561513, 1999499975, 1705334265], [806467137, 1319987222, 683040032, 2023140298, 244991867, 1569972597, 63186851, 645788392, 1216869444, 1686436824, 2115248632, 1720136438], [1311387289, 532747624, 653701301, 1242439443, 63726558, 719748863, 1858483891, 616067912, 1454911506, 1076229124], [1794548009, 1160811526, 171074076, 954896441, 873712071, 717022207, 1070513146, 2098334945], [367218505, 2005900722, 699062151], [0, 1]],
    [[2040944271, 1634796430, 938641550, 1575508838, 598753557, 689486674, 1502370576, 851790128, 1450592915, 1275582329, 705348352, 112311652, 1925071444, 40104176, 1087374698, 1063908290, 1357863203, 758568782, 17404813, 1762952794, 1783547863, 624224242, 1872754878, 1017778055, 700798953, 1594731960], [1247512681, 794078097, 1615436394, 792590659, 545493444, 2111812935, 1384010135, 200809537, 1188071942, 261898378, 1333458467, 1204555624, 1416688718, 814890489, 1208988336, 1018031009, 1143374378, 373308201, 2073223944, 1557847634, 817160387, 19095301, 1334604928, 1497734897], [1723968798, 1436416447, 1693400832, 1593118686, 773883442, 586134373, 1081825674, 1306661359, 1078171238, 178085820, 2013685504, 1912009309, 1535045708, 569920247, 123971797, 915897002, 1883858538, 823530184, 1529741819, 647637493, 18226990, 1168800548], [1019060800, 744258052, 1108345684, 176028966, 1274595851, 1317580105, 370257150, 1678561554, 445224984, 1328042646, 613537846, 710037464, 372517892, 1733888273, 724566217, 1083044360, 1830409453, 1747771182, 1830123416, 1038044057], [1860970380, 695749477, 1543414987, 1520225930, 740996893, 150760912, 1935417575, 1249748687, 318248293, 1440275917, 157864465, 918554033, 2091550686, 1612103860, 1300028867, 1315131823, 1431551668, 855342906], [1503780581, 1343927602, 899675330, 749346664, 1994119418, 692832169, 1468877457, 1281093899, 858260430, 880992888, 1721981098, 2100004676, 2124374714, 846298376, 1839886879, 1584248441], [250301528, 488029243, 1537014924, 331002911, 671251243, 1859554306, 676137486, 794924373, 1924946165, 41106090, 206350498, 74709780, 289028460, 955974991], [1452070428, 1867626505, 324755912, 1149888027, 344917813, 2112229090, 1867056625, 947804656, 236196306, 1211032734, 1725653811, 1051104140], [855819405, 2049697805, 985402146, 1375925599, 1697500828, 1060421950, 227676131, 80739247, 1093106677, 1334917245], [1518420531, 753469658, 1855980905, 826627072, 1075950673, 258921860, 487356919, 92775956], [1022647228, 521726298, 1681107214], [0, 0, 1]],
    [[918712564, 405562614, 1685320976, 432238524, 1968100576, 1332136775, 1208437945, 1226491524, 1549163799, 843251989, 1236111072, 2072204291, 1786863708, 1270902899, 1869805306, 2122564326, 1794387035, 118963560, 1075340200, 1206755535, 2054395699, 1261061112, 821343320, 717749829, 1809876673, 815502782], [481631154, 2050115654, 301732295, 1541832689, 1141668692, 559822550, 983140837, 770526656, 67160469, 624563874, 828852128, 1091255141, 1058558420, 364510076, 1406443181, 433510857, 1106259574, 1662863562, 1458403879, 1065253816, 694424907, 1084899280, 1674797451, 1457904006], [1483622651, 1350010078, 1334540628, 2012762827, 723827900, 1269824390, 739701172, 1103338265, 114555866, 150999838, 34757233, 628794381, 950566341, 1392172721, 2048145271, 874784799, 1858652350, 966151409, 2092151493, 2109602919, 774745053, 792043084], [1566457180, 446945844, 1334354028, 90396891, 219031808, 960049755, 814626821, 755413242, 1758220336, 997537202, 664088226, 375816723, 313076629, 1836777550, 296325991, 95654323, 1794187418, 2031949181, 921498384, 1347731703], [2021854537, 779325945, 60397154, 800655064, 2094289206, 2029428266, 1943754902, 91397644, 1745260825, 924778115, 330568745, 1322631371, 509347065, 1895112437, 777673681, 613488458, 1857131212, 508224484], [1399364890, 1878159518, 1084208108, 1703689049, 317713229, 1924120389, 453149343, 980175680, 1163823328, 1198139105, 922364974, 219407977, 1939138142, 179980894, 287718295, 701692229], [1898488078, 162964953, 1090680914, 778835817, 836310856, 130434794, 593026249, 1899119291, 1933272139, 962506911, 1010323007, 278715183, 276770700, 158516872], [845847879, 521911600, 1967756567, 966516112, 765658764, 1581162841, 116948547, 1121431052, 1493428205, 956873621, 1414886740, 2009911530], [1348724175, 192777847, 939927559, 807693043, 2025266876, 1003795264, 694740657, 1496570082, 491567771, 442296273], [1641520787, 343092827, 1359684542, 1104928320, 730630673, 1960966715, 1971472189, 1252142498], [1477884774, 604626661, 1542776468], [0, 0, 0, 1]],
    [[1524462073, 2038647987, 15158065, 1554913121, 968088645, 1524306825, 1101403826, 1322043624, 2083472463, 1166280057, 1519109678, 1314085176, 1591481925, 1419945692, 1846325396, 981471825, 572238641, 881236313, 2047550478, 1919266805, 712015469, 1378794491, 1595153500, 1511687786, 2061349534, 1941543408], [1138243855, 1873568429, 834872871, 151955629, 222526533, 1383739172, 1704533238, 1242940137, 877131318, 1756852798, 1882103524, 776663341, 394254504, 1687954448, 2014590686, 1992285574, 1182296656, 1335267510, 692656592, 1721736565, 2115610328, 223521942, 1814563470, 761213940], [1179043744, 1822272733, 1372453698, 957457682, 1619675485, 185443786, 773937520, 1541726156, 2126391876, 1705804539, 61611809, 643683253, 1007738152, 1005866570, 1389289174, 1776506248, 180279397, 473690216, 1686391472, 1216797568, 1498138661, 1332880363], [1736053664, 1882114842, 544792414, 528511165, 469280063, 1374661311, 565497662, 1251523243, 1815701126, 1712016634, 915308188, 819693655, 652738044, 356616216, 1667120449, 359225574, 269270338, 1873834902, 24153571, 766664751], [14579202, 1654041463, 812091058, 527822944, 1613618950, 1526123363, 1233228382, 1006359372, 1348604693, 1217782642, 1587681999, 285367400, 2091745792, 177667649, 812498953, 1693036297, 2040805756, 937799456], [989571773, 1977785154, 1240666394, 2115383929, 1708425638, 540867206, 1898673938, 1987173528, 1068449594, 1533237603, 962201226, 720402691, 485138859, 2077535331, 1930601962, 1318548952], [359977156, 174938112, 575120235, 1380745780, 405992571, 618562303, 1963955252, 1723412250, 1950892799, 626920752, 1067855827, 950095392, 501033983, 274063119], [1594386958, 206970992, 1797049805, 1523669731, 2087679424, 298565462, 990918820, 1116442117, 2085596486, 2045446631, 2029451801, 1828504758], [1016093583, 1526187396, 1124646675, 2092544749, 168003806, 1220199903, 1887611053, 1229214485, 230076361, 909031991], [587328830, 710916960, 1936606500, 164697400, 458753210, 230543339, 1209551333, 1039549135], [1517144594, 1623534173, 352688732], [], [1]],
    [[1051264098, 52426289, 1291437116, 1198492674, 63238206, 1963842922, 20671787, 105426251, 1215839955, 74037253, 528610204, 1617416411, 1483152807, 526591568, 1108016891, 1734658182, 1678352492, 997544821, 72985798, 1946238402, 1132658815, 1686574166, 1724775218, 303941218, 1373794027, 1271820926], [1068753107, 477997560, 583940051, 880818045, 391860528, 1221784365, 2093754465, 241274899, 1345301778, 730433, 220297401, 2074994530, 2102619002, 1243456916, 856652493, 1079635154, 263886260, 1906473692, 1269133068, 1857769003, 1054862153, 1025324743, 1576651474, 628624040], [892453126, 1408617718, 29930719, 501611535, 1504986367, 1737467934, 117944656, 1148400544, 1691131042, 241205153, 902828163, 376607400, 1737262326, 1682260821, 1062740068, 708157997, 157127228, 540000323, 539526670, 433833279, 1239799106, 1698491450], [1120283339, 1721089100, 1959876032, 1604687358, 107584669, 241826914, 1008419220, 364284824, 1540555689, 1596482830, 198507915, 1661368009, 450064312, 331813079, 1851899123, 1437362202, 1959318936, 945799264, 2002586345, 2100980663], [1104773277, 302124198, 2044613890, 1946878000, 1365789623, 1966197199, 500485271, 1686415741, 972250289, 793740164, 413238875, 203374957, 1363603068, 1079634073, 894728643, 1812575996, 826515772, 396712034], [1083769251, 144587491, 477433064, 541148405, 314795274, 1508680211, 337596580, 611142241, 323235288, 792830889, 1544150704, 1294207759, 1353905338, 1224776737, 84751126, 1974810717], [49727919, 1790205112, 867427583, 205626446, 1239727721, 2003901107, 2046302895, 1174756434, 310014909, 1492530785, 1659996331, 1498374728, 1138691880, 182182389], [11129152, 1033687381, 1105538491, 70233144, 454771838, 786194451, 387719819, 1487253379, 628112951, 1251658003, 617944053, 1513198036], [1731063168, 1541796369, 1771760170, 322486160, 844848510, 1506398989, 1535394859, 436580686, 33817257, 1504388715], [465817666, 1903936266, 122914734, 990627858, 1004146872, 778879500, 2053171283, 1732240209], [879822857, 1859101646, 1621590989], [], [0, 1]]
  ]
private theorem cell_50_17 : (CJ0.blockMatrix source 50 ((17 : ℤ)-28)).rank ≤ 173 :=
  Fast.cell (z := matrix_50_17) (Fast.bands [(22, 22, 1), (23, 23, 2), (24, 24, 3), (25, 25, 4), (26, 26, 5), (27, 27, 6), (28, 28, 7), (29, 29, 8), (30, 30, 9), (31, 31, 10), (32, 32, 11), (33, 33, 12), (34, 34, 13), (35, 35, 13), (36, 36, 13), (37, 37, 13), (38, 38, 13), (39, 39, 12), (40, 41, 10), (41, 43, 8), (42, 45, 6), (43, 47, 4), (44, 49, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_50_18 : CJ1.Block where
  bank := .leftLow
  cap := 167
  free := [(11, 2), (12, 0)]
  vectors := [
    [[1179812653, 1250249230, 710235493, 1097636861, 1162205698, 258285023, 1420586138, 1937639246, 1488020065, 141339827, 1787247237, 146306487, 1851244993, 1032411037, 721920534, 1451178440, 1989968652, 749148249, 1976992810, 13785416, 1454838749, 11720349, 1117606111, 1910951858, 1660744545], [1969289279, 1267858374, 683821775, 1755044876, 35220124, 434373302, 904028433, 599207540, 2130057446, 2128110485, 445972421, 2060841073, 1823676406, 1107098575, 334491730, 1371671503, 1597197145, 456003282, 1510659178, 59527886, 706145121, 1290254353, 1812030883], [628059472, 1837220699, 1021330368, 2030921439, 1596563922, 1848971845, 223122586, 904322116, 1938743089, 1462481308, 627919303, 18294154, 991869488, 696399362, 1907298297, 1711564936, 748046908, 149593853, 909097496, 1158799867, 1111222901], [1417536098, 827629772, 1960484717, 1731565965, 1796133951, 1132864365, 1309004181, 35515570, 45331210, 286747453, 985296252, 1235658750, 1001449992, 1161586824, 1548279948, 1607908243, 688636542, 484803346, 1079186719], [76306291, 369792026, 1608301834, 1766784231, 316965614, 1608309328, 1127030236, 53054019, 1251225063, 907584739, 980479999, 1555071113, 1522432204, 1160445182, 1799819112, 1971434473, 233061037], [865782917, 463707461, 202505164, 2019181943, 261203122, 176097332, 1417570728, 1444120585, 388121489, 1810508588, 912400992, 200132902, 1710183413, 583668220, 1494728787], [1655259543, 1109376077, 111524585, 1344164736, 1443950459, 1426345225, 2025077841, 193827700, 525844, 1164089594, 5927696, 1624758122, 1173462919], [314029736, 176091441, 1573083542, 1831351040, 79241646, 1443953271, 387420783, 774895660, 194079929, 1486373203, 391513686], [1103506362, 1925266419, 563492614, 281746348, 1250249603, 968505488, 581116121, 67456, 1356174301], [1892982988, 2095488145, 1581888112, 991981814, 1549604949, 1033071632, 1226780655], [551753181, 686756619, 604580615, 839369222, 1549604864], [1341229807, 1960484707, 1]],
    [[774802331, 1743304905, 2130698821, 2130600739, 2129627348, 2122067733, 2074234017, 1820749877, 673218466, 430658209, 1976510839, 516675425, 166429914, 931748342, 513035882, 1642442437, 1140130891, 970377641, 1670901558, 1623225024, 1406389905, 2122367250, 1771904708, 2022585138, 1746385216], [1065353209, 387400852, 2033849544, 1936916287, 1548710517, 1348903381, 2085945626, 534507042, 541314334, 34550903, 1583381258, 2118970999, 1570948790, 1862549901, 1880673153, 1603337855, 96154994, 133257308, 940851301, 1130686725, 1239820069, 1837022515, 889357527], [1355904087, 581101476, 193694932, 581026717, 1355171461, 381790424, 546005255, 1946354525, 1301122847, 433884912, 1221167245, 1881103254, 99329478, 1724780397, 1293813521, 1013172140, 1069403439, 597880811, 342857032, 1236256153, 519254345], [1646454965, 193700344, 1743300485, 193638563, 193108228, 1545165370, 747619630, 1409807888, 255698571, 1514259585, 573211748, 1424886918, 1097637523, 296214318, 335742091, 2042934967, 1778090572, 1863607947, 1827437218], [1937005843, 1355903889, 1162199538, 1743254847, 1161732188, 1158743982, 560344593, 89067343, 1291410792, 434142473, 794079683, 92792239, 1835348810, 1560846292, 1405177202, 1503687713, 29388578], [96850288, 1937005678, 1452751158, 774762213, 483883825, 1353257107, 1630865914, 1666146348, 1803511955, 925089553, 360247936, 833977934, 730440771, 2070609977, 724644172], [387401166, 1937005711, 1355901546, 193669525, 1743025725, 966523340, 1731829044, 2074775753, 1897231697, 1284527829, 1571720806, 2129102926, 1855681241], [677952044, 1355903988, 1743303336, 1743282135, 290345502, 1741867884, 2122464017, 2090973761, 1966797839, 1544566493, 296318509], [968502922, 193700509, 1355902729, 1743289017, 1743161652, 2129703977, 2124971585, 2103159089, 2017728173], [1259053800, 581101707, 1065352359, 1743294932, 2130613613, 2130047649, 2126884629], [1549604678, 387401149, 1743304860, 2130701129, 2130654753], [1840155556, 1743305268], [1]]
  ]
private theorem cell_50_18 : (CJ0.blockMatrix source 50 ((18 : ℤ)-28)).rank ≤ 167 :=
  Fast.cell (z := matrix_50_18) (Fast.bands [(22, 22, 1), (23, 23, 2), (24, 24, 3), (25, 25, 4), (26, 26, 5), (27, 27, 6), (28, 28, 7), (29, 29, 8), (30, 30, 9), (31, 31, 10), (32, 32, 11), (33, 33, 12), (34, 34, 13), (35, 35, 13), (36, 36, 13), (37, 37, 13), (38, 38, 13), (39, 39, 12), (40, 40, 11), (41, 42, 9), (42, 44, 7), (43, 46, 5), (44, 48, 3), (45, 50, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_50 (u : ℕ) : ℕ :=
  match u with
  | 16 => 175
  | 17 => 173
  | 18 => 167
  | u => nominal 50 u

private theorem bound_50 (u : ℕ) :
    (CJ0.blockMatrix source 50 ((u : ℤ)-28)).rank ≤ allowance_50 u := by
  unfold allowance_50
  split
  · exact cell_50_16
  · exact cell_50_17
  · exact cell_50_18
  · exact (block_rank_le 50 _).trans (rank_le_nominal 50 _)

theorem grade_50 : (∑ u ∈ Finset.range (93-50), (CJ0.blockMatrix source 50 ((u : ℤ)-28)).rank) ≤ 3500 := by
  refine (Finset.sum_le_sum fun u _ => bound_50 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_50)]
  decide +kernel

private def matrix_51_15 : CJ1.Block where
  bank := .rightLow
  cap := 170
  free := [(26, 1), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 2130706432], [0, 0, 0, 0, 0, 2130706422, 4], [0, 0, 0, 0, 2130706378, 55, 2130706427], [0, 0, 0, 0, 2130706268, 330, 2130706323, 4], [0, 0, 0, 2130706103, 1155, 2130705608, 110, 2130706432], [0, 0, 0, 2130705971, 2640, 2130702968, 1100, 2130706378], [0, 0, 2130705971, 4158, 2130697193, 5775, 2130705608, 11], [0, 0, 2130706103, 4620, 2130689801, 18480, 2130700658, 330], [0, 2130706268, 3630, 2130685643, 38808, 2130683333, 3465, 2130706378], [0, 2130706378, 1980, 2130688283, 55440, 2130648221, 18480, 2130705278], [2130706422, 715, 2130695543, 54450, 2130609413, 58212, 2130697193, 165], [2130706432, 154, 2130702143, 36300, 2130597533, 116424, 2130667625, 2640], [15, 2130705432, 15730, 2130624758, 152460, 2130609413, 16632, 2130706103], [0, 2130706328, 4004, 2130667108, 130680, 2130553973, 55440, 2130702275], [0, 455, 2130695422, 70785, 2130553973, 108900, 2130685643, 462], [0, 2130705068, 22022, 2130612053, 130680, 2130651983, 4620], [0, 3003, 2130673400, 94380, 2130624758, 18150, 2130705971], [0, 2130701428, 37752, 2130635648, 36300, 2130702803], [0, 6435, 2130673400, 39325, 2130695543, 330], [0, 2130699998, 22022, 2130690703, 1980], [0, 5005, 2130695422, 4290, 2130706268], [0, 2130703430, 4004, 2130705718], [0, 1365, 2130705432, 55], [0, 2130705978, 154], [0, 105, 2130706422], [0, 2130706418], [0, 1]],
    [[0, 0, 0, 0, 0, 2130706421], [0, 0, 0, 0, 0, 2130706301, 47], [0, 0, 0, 0, 2130705773, 648, 2130706364], [0, 0, 0, 0, 2130704453, 3894, 2130705161, 45], [0, 0, 0, 2130702473, 13640, 2130696863, 1248, 2130706422], [0, 0, 0, 2130700889, 31185, 2130666173, 12540, 2130705821], [0, 0, 2130700889, 49104, 2130599018, 66000, 2130697193, 120], [0, 0, 2130702473, 54516, 2130513185, 211365, 2130641533, 3630], [0, 2130704453, 42768, 2130465269, 443520, 2130446558, 38280, 2130705839], [0, 2130705773, 23265, 2130496553, 632016, 2130052241, 204435, 2130693893], [2130706301, 8360, 2130581198, 617760, 2129619809, 643104, 2130605948, 1760], [2130706421, 1782, 2130657593, 408375, 2129494673, 1280664, 2130285089, 28215], [168, 2130695279, 174240, 2129808008, 1663200, 2129658617, 177408, 2130702968], [2130706432, 2130705341, 42900, 2130282933, 1404810, 2129076497, 587664, 2130662873], [15, 4368, 2130593177, 740520, 2129105603, 1140480, 2130490217, 4752], [2130706328, 2130694421, 217074, 2129748113, 1339470, 2130148073, 47124], [455, 24024, 2130394979, 929280, 2129889683, 182160, 2130701813], [2130705068, 2130670397, 339768, 2130031253, 353925, 2130670793], [3003, 41184, 2130423293, 363000, 2130602978, 3168], [2130701428, 2130670397, 179322, 2130566073, 18315], [6435, 24024, 2130621491, 36960, 2130704948], [2130699998, 2130694421, 29172, 2130700493], [5005, 4368, 2130699569, 440], [2130703430, 2130705341, 990], [1365, 168, 2130706367], [2130705978, 2130706421], [105], [2130706418], [1]]
  ]
private theorem cell_51_15 : (CJ0.blockMatrix source 51 ((15 : ℤ)-28)).rank ≤ 170 :=
  Fast.cell (z := matrix_51_15) (Fast.bands [(0, 25, 27), (1, 26, 25), (2, 27, 23), (3, 28, 21), (4, 29, 19), (5, 30, 17), (6, 31, 15), (7, 32, 13), (8, 33, 11), (9, 34, 9), (10, 35, 7), (11, 36, 5), (12, 37, 3), (13, 38, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_51_16 : CJ1.Block where
  bank := .rightLow
  cap := 170
  free := [(22, 2), (23, 2), (24, 1), (24, 2), (25, 1), (26, 0), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 8, 10, 2130706431, 2130706429], [0, 0, 0, 28, 0, 2130706380, 2130706413, 6], [0, 0, 56, 2130706321, 2130706265, 52, 60, 2130706429], [0, 0, 70, 2130706069, 2130706391, 504, 115, 2130706363, 1], [0, 56, 2130705845, 812, 1008, 2130705929, 2130706107, 38], [0, 28, 2130705873, 2058, 2130706265, 2130704081, 2130706265, 325, 2130706425], [8, 2130706113, 2472, 2130702793, 2130703745, 2352, 840, 2130706281], [1, 2130706331, 1657, 2130700185, 2520, 5880, 2130705845, 2130705641, 28], [2130706419, 598, 2130701317, 9680, 2520, 2130700553, 2130705425, 336], [0, 91, 2130704301, 10406, 2130697721, 2130698789, 2688, 1092, 2130706377], [0, 2130706069, 5148, 2130691957, 2640, 8064, 168, 2130705985], [0, 0, 1001, 2130697567, 13695, 3696, 2130702023, 2130705621, 70], [0, 0, 2130704431, 11154, 2130698249, 2130700889, 980, 364], [0, 0, 3003, 2130696137, 2112, 3520, 210, 2130706377], [0, 0, 2130703001, 6864, 968, 2130705289, 2130706265], [0, 0, 3003, 2130703287, 2130705256, 120, 28], [0, 0, 2130704431, 858, 500, 32], [0, 0, 1001, 2130706381, 2130706335, 2130706425], [0, 0, 2130706069, 2130706381, 4], [0, 0, 91, 18, 1], [0, 0, 2130706419, 2130706431], [0, 0, 1]],
    [[0, 0, 0, 0, 14, 29, 15], [0, 0, 0, 112, 149, 2130706409, 2130706373], [0, 0, 0, 392, 36, 2130705673, 2130706118, 90], [0, 0, 784, 2130704949, 2130703913, 647, 920, 2130706373], [0, 0, 980, 2130701463, 2130705299, 7224, 1970, 2130705368, 15], [0, 784, 2130698327, 10360, 15456, 2130699881, 2130701284, 576], [0, 392, 2130698677, 27636, 1050, 2130672329, 2130702401, 5036, 2130706312], [112, 2130701989, 33720, 2130660303, 2130662753, 31752, 13944, 2130704098], [14, 2130705014, 22775, 2130623185, 23940, 87612, 2130702317, 2130693833, 428], [2130706238, 8256, 2130637077, 123640, 51660, 2130624113, 2130687617, 5256], [0, 1260, 2130677274, 138358, 2130606245, 2130585305, 32340, 18144, 2130705565], [0, 2130701428, 69576, 2130519609, 10032, 118188, 8400, 2130699237], [0, 0, 13650, 2130588458, 167673, 73920, 2130647213, 2130691663, 1106], [0, 0, 2130679406, 145288, 2130617993, 2130617729, 9310, 6104], [0, 0, 40040, 2130576446, 9372, 51260, 5460, 2130705523], [0, 0, 2130661388, 82368, 24244, 2130691737, 2130703367], [0, 0, 38610, 2130672256, 2130686490, 624, 476], [0, 0, 2130681408, 6864, 7396, 760], [0, 0, 12012, 1131, 2130705223, 2130706285], [0, 0, 2130702338, 2130705289, 2130706417], [0, 0, 910, 291, 23], [0, 0, 2130706328, 2130706409], [0, 0, 0, 2130706432], [0, 0, 1]],
    [[0, 0, 0, 0, 11, 24, 13], [0, 0, 0, 88, 129, 2130706421, 2130706382], [0, 0, 0, 308, 81, 2130705827, 2130706144, 75], [0, 0, 616, 2130705405, 2130704267, 366, 796, 2130706384], [0, 0, 770, 2130702765, 2130704795, 5667, 1975, 2130705539, 12], [0, 616, 2130700343, 6496, 13482, 2130702293, 2130701862, 472], [0, 308, 2130700567, 19404, 5418, 2130679595, 2130701180, 4276, 2130706336], [88, 2130703069, 24324, 2130678405, 2130666113, 21546, 12954, 2130704509], [11, 2130705365, 16529, 2130650179, 2772, 70560, 2478, 2130695534, 344], [2130706290, 5932, 2130658530, 74800, 58212, 2130647633, 2130687071, 4368], [1, 858, 2130686520, 89815, 2130662081, 2130602945, 16044, 16218, 2130705733], [2130706419, 2130703287, 44892, 2130595212, 2130680825, 88704, 13272, 2130700371], [0, 91, 7865, 2130635131, 85998, 76692, 2130669011, 2130692293, 896], [0, 2130706069, 2130692276, 81136, 2130677195, 2130634361, 1078, 5264], [0, 1001, 18876, 2130640994, 2130690659, 35750, 6468, 2130705691], [0, 2130704431, 2130687557, 35376, 26290, 2130698469, 2130703661], [0, 3003, 14157, 2130696049, 2130690846, 2130705707, 392], [0, 2130703001, 2130698568, 2130705773, 4741, 784], [0, 3003, 3146, 2057, 2130705892, 2130706309], [0, 2130704431, 2130705575, 2130705565, 2130706360], [0, 1001, 143, 162, 20], [0, 2130706069, 2130706422, 2130706425], [0, 91, 0, 2130706432], [0, 2130706419], [0, 1]],
    [[0, 0, 0, 0, 105, 224, 120], [0, 0, 0, 840, 1176, 2130706289, 2130705953], [0, 0, 0, 2940, 504, 2130700661, 2130703793, 720], [0, 0, 5880, 2130695849, 2130686561, 4056, 7520, 2130705953], [0, 0, 7350, 2130669977, 2130694589, 54432, 17790, 2130697793, 120], [0, 5880, 2130646457, 71400, 122976, 2130663089, 2130663113, 4656], [0, 2940, 2130648809, 199836, 27720, 2130448889, 2130661073, 41604, 2130705457], [840, 2130673337, 247248, 2130389753, 2130348593, 218736, 122976, 2130687305], [105, 2130695849, 168108, 2130108209, 115290, 670320, 10584, 2130599585, 3489], [2130704977, 61176, 2130200465, 856680, 468720, 2130120785, 2130522977, 43848], [0, 9360, 2130492089, 993036, 2130076793, 2129750345, 176400, 160524, 2130699257], [0, 2130669473, 506376, 2129398313, 2130646241, 867888, 123480, 2130644777], [0, 0, 100100, 2129858729, 1123452, 643104, 2130322763, 2130564473, 9324], [0, 0, 2130509873, 1026168, 2130177377, 2130024521, 15960, 54600], [0, 0, 288288, 2129810681, 2130687029, 357720, 66780, 2130698537], [0, 0, 2130386113, 545688, 215688, 2130624593, 2130676697], [0, 0, 270270, 2130497081, 2130556613, 2130697649, 4326], [0, 0, 2130534833, 30888, 48144, 9048], [0, 0, 80080, 13416, 2130701381, 2130704969], [0, 0, 2130680225, 2130698009, 2130705305], [0, 0, 5460, 1656, 276], [0, 0, 2130705873, 2130706409], [0, 0, 0, 2130706409], [], [0, 0, 1]],
    [[0, 0, 0, 0, 165, 369, 205], [0, 0, 0, 1320, 2015, 2130706298, 2130705628], [0, 0, 0, 4620, 1530, 2130697223, 2130701738, 1185], [0, 0, 9240, 2130691733, 2130672578, 4530, 12750, 2130705658], [0, 0, 11550, 2130652463, 2130677363, 85740, 33425, 2130692168, 190], [0, 9240, 2130616091, 89250, 212310, 2130650948, 2130631868, 7521], [0, 4620, 2130619073, 281820, 107730, 2130298823, 2130609263, 69060, 2130704888], [1320, 2130656213, 358290, 2130322973, 2130058793, 303030, 217095, 2130675493], [165, 2130690458, 245145, 2129893313, 2130664853, 1084860, 85050, 2130527513, 5520], [2130704288, 88405, 2130002648, 1037850, 984060, 2129850893, 2130365603, 71085], [14, 12870, 2130411118, 1300365, 2130189653, 2129076497, 170100, 272790, 2130695093], [2130706238, 2130659243, 661290, 2129137118, 2130150053, 1330560, 267120, 2130606143], [0, 1260, 117975, 2129666218, 1144440, 1275120, 2130200543, 2130458423, 14700], [0, 2130701428, 2130494078, 1166275, 2130418343, 2129583773, 2130667163, 89250], [0, 13650, 283140, 2129789198, 2130362903, 521400, 124740, 2130694043], [0, 2130679406, 2130423293, 470580, 441870, 2130611723, 2130657461], [0, 40040, 212355, 2130591428, 2130464378, 2130682673, 6720], [0, 2130661388, 2130588458, 2130677228, 67155, 15090], [0, 38610, 47190, 36575, 2130701378, 2130704213], [0, 2130681408, 2130693563, 2130692763, 2130704498], [0, 12012, 2145, 2235, 390], [0, 2130702338, 2130706268, 2130706398], [0, 910, 0, 2130706408], [0, 2130706328], [], [0, 1]],
    [[0, 0, 0, 0, 66, 156, 91], [0, 0, 0, 528, 888, 0, 2130706083], [0, 0, 0, 1848, 972, 2130702725, 2130704249, 505], [0, 0, 3696, 2130701489, 2130691749, 696, 5628, 2130706109], [0, 0, 4620, 2130686441, 2130690044, 33640, 16506, 2130700313, 78], [0, 3696, 2130672161, 25152, 92286, 2130692217, 2130672833, 3156], [0, 1848, 2130673001, 97944, 70560, 2130547034, 2130652285, 29928, 2130705797], [528, 2130687185, 129528, 2130602945, 2130416633, 93420, 101108, 2130693377], [66, 2130700349, 89481, 2130436625, 2130599249, 430920, 75969, 2130627697, 2280], [2130705641, 31936, 2130464303, 287232, 480480, 2130416633, 2130537647, 30240], [12, 4356, 2130605769, 413259, 2130682673, 2130033761, 2130704921, 123039, 2130701729], [2130706277, 2130691913, 211036, 2130267797, 2130324689, 480480, 153720, 2130663257], [1, 936, 32670, 2130399665, 232056, 576576, 2130574301, 2130589553, 6132], [2130706419, 2130703001, 2130654161, 310068, 64548, 2130274001, 2130647297, 39144], [91, 8580, 60984, 2130499061, 2130481703, 168168, 64680, 2130701225], [2130706069, 2130690989, 2130654161, 73128, 192192, 2130693497, 2130684257], [1001, 20592, 32670, 10428, 2130619346, 2130689009, 2856], [2130704431, 2130685841, 2130691913, 2130678185, 18942, 7296], [3003, 15444, 4356, 16016, 471, 2130705473], [2130703001, 2130697853, 2130705641, 2130701869, 2130705293], [3003, 3432, 66, 536, 174], [2130704431, 2130705497, 0, 36], [1001, 156, 0, 2130706421], [2130706069, 2130706421], [91], [2130706419], [1]],
    [[0, 0, 0, 0, 1320, 3015, 1720], [0, 0, 0, 10560, 16680, 2130705767, 2130699673], [0, 0, 0, 36960, 14445, 2130632353, 2130665858, 9960], [0, 0, 73920, 2130593873, 2130427193, 26880, 108660, 2130699913], [0, 0, 92400, 2130282023, 2130444353, 682980, 300600, 2130585338, 1600], [0, 73920, 2129990753, 658980, 1753200, 2130333113, 2130059113, 63750], [0, 36960, 2130011963, 2191728, 1026270, 2127465713, 2129760023, 593520, 2130693344], [10560, 2130306353, 2821320, 2127878993, 2125308593, 2172240, 1936680, 2130441713], [1320, 2130578948, 1941960, 2124405413, 2129874833, 8670060, 1154160, 2129142773, 47120], [2130689273, 703270, 2125175513, 7768200, 8426880, 2124338393, 2127516113, 615720], [105, 102960, 2128366858, 10096680, 2127448343, 2117511713, 575820, 2444400, 2130608678], [2130704977, 2130328913, 5209980, 2118772313, 2125376273, 10178784, 2807280, 2129822753], [0, 9360, 943800, 2122574188, 8300160, 10616760, 2127435473, 2128387823, 128400], [0, 2130669473, 2129007593, 9014170, 2129193713, 2121891473, 2129782433, 806820], [0, 100100, 2265120, 2123748218, 2127514673, 3740550, 1275120, 2130596183], [0, 2130509873, 2128441313, 3438600, 3606240, 2130285353, 2130244433], [0, 288288, 1698840, 2129977298, 2128875593, 2130371813, 61488], [0, 2130386113, 2129762633, 2130408443, 436920, 154920], [0, 270270, 377520, 293315, 2760, 2130685163], [0, 2130534833, 2130603473, 2130608253, 2130681113], [0, 80080, 17160, 12225, 4080], [0, 2130680225, 2130705113, 1030], [0, 5460, 0, 2130706108], [0, 2130705873], [], [], [0, 1]],
    [[0, 0, 0, 0, 1056, 2538, 1508], [0, 0, 0, 8448, 14574, 252, 2130700622], [0, 0, 0, 29568, 16956, 2130646721, 2130669563, 8400], [0, 0, 59136, 2130630425, 2130465757, 5556, 94380, 2130701034], [0, 0, 73920, 2130390845, 2130425255, 538392, 284880, 2130603923, 1302], [0, 59136, 2130161861, 369096, 1515267, 2130519593, 2130136367, 52872], [0, 29568, 2130173537, 1531992, 1233828, 2128155365, 2129737045, 505416, 2130695771], [8448, 2130398969, 2050632, 2129191073, 2125915913, 1357641, 1742604, 2130486305], [1056, 2130609035, 1425144, 2126494049, 2128682873, 6935040, 1493658, 2129362769, 38424], [2130693695, 511292, 2126870180, 4305840, 8066520, 2126303993, 2127724886, 513968], [180, 70488, 2129095955, 6483840, 125928, 2119762577, 2130245777, 2130408, 2130626633], [2130704093, 2130469757, 3369612, 2123971892, 2124042545, 7506576, 2849112, 2129964776], [14, 14040, 537240, 2125828791, 3286998, 9557856, 2128987793, 2128637093, 104916], [2130706238, 2130654953, 2129837411, 4887696, 1466982, 2123787521, 2129426693, 682464], [1260, 128700, 1028016, 2127502199, 2126828009, 2505360, 1191960, 2130616301], [2130701428, 2130474773, 2129809097, 1050456, 3162390, 2130666569, 2130310961], [13650, 308880, 574992, 251526, 2129338781, 2130351617, 50232], [2130679406, 2130397553, 2130441443, 2130217373, 261591, 135312], [40040, 231660, 84216, 262702, 27624, 2130689129], [2130661388, 2130577733, 2130689405, 2130636125, 2130683360], [38610, 51480, 1848, 6522, 3270], [2130681408, 2130692393, 2130706367, 1112], [12012, 2340, 0, 2130706187], [2130702338, 2130706253], [910], [2130706328], [], [1]],
    [[0, 0, 0, 0, 8976, 21888, 13263], [0, 0, 0, 71808, 126624, 4572, 2130655237], [0, 0, 0, 251328, 154656, 2130198377, 2130375893, 74130], [0, 0, 502656, 2130083585, 2128623857, 2130697553, 840120, 2130658709], [0, 0, 628320, 2128056065, 2128184660, 4534352, 2613000, 2129795273, 11527], [0, 502656, 2126105921, 2899176, 13086792, 2129552273, 2125569857, 469932], [0, 251328, 2126191937, 12767832, 11167128, 2109308285, 2121478385, 4530936, 2130611621], [71808, 2128096769, 17271504, 2118786833, 2089261793, 9929736, 15964304, 2128736849], [8976, 2129878145, 12066069, 2095632977, 2111607353, 58252320, 15509898, 2118526769, 343560], [2130597665, 4348572, 2098364165, 34686960, 70297920, 2096540273, 2102673881, 4637808], [1440, 605088, 2117015605, 54248370, 4081968, 2038265777, 2122020497, 19612908, 2129987953], [2130687713, 2128662017, 28606632, 2075263397, 2071461665, 60119136, 28137312, 2123937881], [105, 112320, 4675440, 2089413401, 25480323, 81541152, 2121004433, 2111194913, 953211], [2130704977, 2130294593, 2123074721, 41152276, 14549832, 2074091105, 2116218113, 6329064], [9360, 1029600, 9130176, 2104040189, 2096991389, 18337440, 11725560, 2129877401], [2130669473, 2128853153, 2122621697, 8409456, 26359080, 1698576, 2126947601], [100100, 2471040, 5279472, 2395536, 2120009516, 2126858897, 470232], [2130509873, 2128235393, 2128208993, 2126554373, 1585716, 1341744], [288288, 1853280, 824736, 2124012, 483474, 2130540017], [2130386113, 2129676833, 2130529025, 2130192105, 2130456245], [270270, 411840, 21648, 22872, 32925], [2130534833, 2130594113, 2130705377, 16332], [80080, 18720, 0, 2130703717], [2130680225, 2130704993], [5460], [2130705873], [], [], [1]]
  ]
private theorem cell_51_16 : (CJ0.blockMatrix source 51 ((16 : ℤ)-28)).rank ≤ 170 :=
  Fast.cell (z := matrix_51_16) (Fast.bands [(0, 26, 26), (1, 27, 24), (2, 28, 22), (3, 29, 20), (4, 30, 18), (5, 31, 16), (6, 32, 14), (7, 33, 12), (8, 34, 10), (9, 35, 8), (10, 36, 6), (11, 37, 4), (12, 38, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_51_17 : CJ1.Block where
  bank := .leftLow
  cap := 165
  free := [(11, 0), (11, 1), (11, 2), (12, 0)]
  vectors := [
    [[426143767, 1278530496, 428396346, 31278918, 320146266, 1726761941, 2116782682, 214022526, 267840713, 1383318288, 170746936, 23054311, 1051303076, 1939903772, 301138039, 1896782891, 1838358306, 1216208221, 392924090, 854990670, 1098239876, 1426832982, 960246926, 543116108, 1433448519], [2068, 87021, 1802031, 1302911732, 1950240022, 236321201, 1922168973, 535752710, 983041104, 1142676722, 2095886227, 1594836611, 1803669974, 1111377125, 240373995, 1157793527, 116490684, 2063382833, 1120317394, 1885921400, 533454337, 89010879, 1917407538], [1693, 1704634873, 853696673, 1297256174, 611427970, 1436487234, 1468835344, 484369812, 485088000, 1044273782, 383354324, 2002150343, 722296120, 287515731, 782034387, 1570066250, 1310422924, 1607794559, 164549095, 1486664070, 1698139077], [426142642, 852337214, 853368226, 440318980, 136909578, 190409550, 555923410, 778519355, 285710330, 884717560, 1428344027, 1688214757, 212655665, 1527994990, 1965923163, 1534235332, 1684804631, 449664589, 1237276694], [1278424915, 426182938, 426952588, 10399636, 98695272, 313394201, 1572608747, 1553879600, 1969945075, 1768013494, 1887834332, 2051108036, 1489896904, 757068517, 1812719333, 1623048240, 568247300], [426142079, 1278454506, 426727168, 7383571, 69003402, 1362194906, 1823135232, 1893521586, 469759785, 1882534767, 283064207, 2078168567, 2101174390, 1739088204, 1805115557], [567, 21513, 404453, 1283448216, 1750951336, 765413164, 2045664621, 1920830491, 1681271671, 1619130680, 715269315, 1159530540, 1967837793], [379, 1704579286, 852544874, 1281649764, 455714950, 215333118, 442738354, 1914579172, 1775781356, 1774117006, 1861876623], [426141515, 852290987, 852437507, 428042095, 17459442, 980104067, 348647174, 1428609378, 1494613738], [1278423975, 426145510, 426219372, 969969, 9087078, 494367152, 1277648930], [426141326, 1278425316, 426169000, 362219, 3636963], [1]],
    [[426141137, 1278417428, 1136240739, 2128819471, 2111390059, 412549971, 1102664110, 1945931246, 985338232, 292836293, 745969311, 188233436, 918386224, 521794880, 2076143414, 165129809, 1658126614, 689825970, 1937684880, 1293242867, 1003662779, 1134921322, 517519511, 1709334022, 170336665], [710235353, 1420465709, 2130597779, 566711636, 269275640, 309042474, 2082003320, 1533483704, 1366870527, 193910463, 1055120607, 1351530228, 147950759, 461258926, 201509229, 1620415943, 1224300594, 1134285679, 1062017780, 1882383517, 1623249541, 1422910383, 966612999], [2130706331, 1704560945, 852197351, 1277288646, 414969008, 2044061707, 300821372, 1725904901, 795203970, 1342666654, 476121538, 1576519737, 1653721803, 1891396569, 1838744687, 1243590658, 270666040, 725600481, 165199464, 803705080, 875689546], [426141205, 852279283, 1562452661, 425287068, 2122454281, 1925784028, 32678981, 477867788, 339650203, 710079555, 980382621, 1302239034, 449234322, 1204274, 83705114, 1648583012, 1715684480, 1622661383, 2130591898], [1988659274, 1846609736, 426092456, 709609247, 1414524634, 1659982338, 1003621441, 1977823980, 2098364624, 1064799616, 874840865, 1326278262, 1283473474, 511782191, 950735620, 676801275, 184685179], [426141239, 1278422018, 426106055, 2130262119, 2126550905, 821549944, 665199932, 2019785929, 2116218813, 446202455, 1006099440, 677809098, 1072573389, 1105736784, 2013890901], [2130706399, 2130705142, 710211184, 1278121756, 1701772971, 405696500, 2007302516, 1500088016, 1907600970, 1216201824, 595547135, 1026077971, 1103187913], [710235455, 994328822, 852266842, 1278230076, 424361853, 2117729756, 1200272371, 1305666807, 800041662, 1193200508, 1908490689], [426141273, 852282071, 852273301, 426027223, 2129656055, 844575443, 1657762375, 1463475172, 1911926011], [1278423853, 426141036, 1136372106, 2130648277, 2130159271, 1842490550, 826525642], [1136376762, 568188297, 426139642, 1420449201, 710015254], [0, 1]],
    [[426141291, 1278424049, 1846616244, 55528, 568546, 1993241320, 30272473, 1447034359, 97689831, 1251083693, 1006808728, 965642468, 271535579, 767868248, 1396832202, 2083071049, 819551379, 323119999, 1302956713, 1485574350, 1436370672, 199045948, 1995286578, 1208686173, 1692625655], [1420470959, 710235632, 3197, 1988702799, 994765898, 429589362, 1442824620, 832454865, 148928510, 375516493, 2057856535, 158562924, 910563504, 1672100972, 580982962, 2017369338, 333978244, 504071096, 979282697, 1460413550, 1594401340, 929809486, 1574428681], [3, 1704565270, 852285081, 1278457275, 426470246, 2552004, 868530332, 513427925, 2108265849, 779456632, 1569278273, 260695317, 371209067, 834183139, 332362727, 1516673309, 1816832955, 822003961, 475653736, 1575637369, 1207801534], [426141289, 852282670, 142049020, 426166436, 243048, 570040948, 437738727, 487442043, 1557499675, 1110607836, 924297226, 1321001148, 864700125, 1703895710, 1249431695, 2196814, 1723647863, 776210061, 1160608587], [568188384, 1136376838, 426142724, 1420489398, 710410683, 1705879384, 1286528325, 1320653351, 189615972, 34160443, 736587644, 745979363, 1433868530, 781271489, 1994302798, 1455244014, 920205683], [426141288, 1278423914, 426142324, 13091, 122512, 853189162, 857804357, 880724969, 126310119, 490480991, 2109157593, 882345338, 1728479463, 633140240, 608025416], [1, 38, 1420471671, 1278432767, 1704647538, 426745023, 3646461, 18643560, 508356996, 1595402623, 1931419630, 427194484, 330188244], [1420470956, 284094216, 852283037, 1278429580, 426193871, 383838, 1280737196, 1716378647, 478183237, 342351223, 1390022615], [426141287, 852282588, 852282847, 426144661, 31122, 852511196, 1705954519, 1711724404, 884087234], [1278423860, 426141294, 1846612380, 1729, 16303, 1136499723, 853051218], [1846612242, 1988659340, 426141336, 710236135, 1420477625], [0, 0, 1]],
    [[1704565285, 852288522, 994455299, 1740772, 17805139, 1705909073, 946998976, 1865176160, 1131887589, 1475114167, 911762876, 1070907776, 1824403276, 1816937299, 576633382, 1859586001, 801050189, 100584957, 317096314, 452609566, 2112683936, 1906585725, 76089908, 681545153, 73958140], [1420471070, 710240295, 99634, 1563870871, 1860179235, 1811754136, 2115335074, 249312309, 1275498341, 1771308070, 1118649825, 1141766818, 2015866411, 492228123, 1395441664, 733377699, 108134046, 720723591, 1867950402, 1629441443, 1187815059, 37059392, 1389447427], [93, 426145111, 1278501342, 853313942, 1714713122, 78721804, 1779829965, 139170322, 127098188, 264171716, 2008145307, 2053808380, 1564913349, 459707001, 1211337841, 443326842, 349402626, 1931821580, 1215061458, 654672000, 95314911], [1704565220, 1278426823, 568247220, 1705333552, 7425592, 198676711, 2059463836, 1452749379, 900771406, 102229016, 32312193, 1334542779, 537203740, 1313715318, 1244026077, 1501241428, 330592440, 96345387, 1791928292], [142047152, 284096418, 1704608524, 1421027486, 715526209, 465883389, 1097858470, 4501649, 1516692467, 744208295, 1580651879, 2014472775, 2130162038, 94633218, 919429954, 113939497, 1874388891], [1704565188, 852284182, 1704595938, 388934, 3646708, 1305482611, 1443792237, 2897524, 1683765943, 2097672446, 1883885364, 2084758575, 903935064, 1034567320, 1746542512], [29, 1102, 1420491739, 852541946, 428549624, 1722295650, 107666559, 553713732, 2030812219, 1862587886, 1982099788, 834898823, 792434749], [1420470974, 1136377464, 1278436931, 852444722, 1706066192, 11042724, 919391338, 771797921, 1109810291, 138748889, 1940647026], [1704565157, 1278424255, 1278431245, 1704657232, 860013, 1284823299, 465533809, 631695277, 72069946], [852282578, 1704565328, 994333139, 44506, 429352, 287402994, 1299531223], [994329670, 1562518103, 1704566231, 710250687, 1420632274], [], [1]]
  ]
private theorem cell_51_17 : (CJ0.blockMatrix source 51 ((17 : ℤ)-28)).rank ≤ 165 :=
  Fast.cell (z := matrix_51_17) (Fast.bands [(23, 23, 1), (24, 24, 2), (25, 25, 3), (26, 26, 4), (27, 27, 5), (28, 28, 6), (29, 29, 7), (30, 30, 8), (31, 31, 9), (32, 32, 10), (33, 33, 11), (34, 34, 12), (35, 35, 13), (36, 36, 13), (37, 37, 13), (38, 38, 13), (39, 39, 13), (40, 40, 12), (41, 42, 10), (42, 44, 8), (43, 46, 6), (44, 48, 4), (45, 50, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_51 (u : ℕ) : ℕ :=
  match u with
  | 15 => 170
  | 16 => 170
  | 17 => 165
  | u => nominal 51 u

private theorem bound_51 (u : ℕ) :
    (CJ0.blockMatrix source 51 ((u : ℤ)-28)).rank ≤ allowance_51 u := by
  unfold allowance_51
  split
  · exact cell_51_15
  · exact cell_51_16
  · exact cell_51_17
  · exact (block_rank_le 51 _).trans (rank_le_nominal 51 _)

theorem grade_51 : (∑ u ∈ Finset.range (93-51), (CJ0.blockMatrix source 51 ((u : ℤ)-28)).rank) ≤ 3318 := by
  refine (Finset.sum_le_sum fun u _ => bound_51 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_51)]
  decide +kernel

private def matrix_52_15 : CJ1.Block where
  bank := .rightLow
  cap := 166
  free := [(23, 2), (24, 2), (25, 1), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 9, 4, 2130706429], [0, 0, 0, 36, 2130706415, 2130706398, 6], [0, 0, 0, 84, 2130706265, 2130706352, 80, 2130706429], [0, 0, 126, 2130705887, 168, 360, 2130706348, 1], [0, 0, 126, 2130705425, 1344, 504, 2130705848, 44], [0, 84, 2130705257, 3402, 2130705257, 2130704753, 486, 2130706424], [0, 36, 2130705545, 4830, 2130700385, 2130705257, 2184, 2130706226], [9, 2130706010, 4224, 2130695093, 5292, 4116, 2130704921, 36], [1, 2130706317, 2268, 2130694553, 16380, 0, 2130701729, 552], [2130706419, 689, 2130699107, 21780, 2130692321, 2130701141, 2856, 2130706349], [0, 91, 2130703937, 15840, 2130679505, 5292, 6048, 2130705509], [0, 2130706069, 6149, 2130682376, 22176, 2520, 2130703031, 126], [0, 0, 1001, 2130695565, 26136, 2130695345, 2130702023, 1008], [0, 0, 2130704431, 14157, 2130686237, 1980, 2520, 2130706307], [0, 0, 3003, 2130692705, 10692, 1320, 2130705719], [0, 0, 2130703001, 9867, 2130702968, 2130705377, 84], [0, 0, 3003, 2130701285, 396, 312], [0, 0, 2130704431, 1859, 162, 2130706397], [0, 0, 1001, 2130706017, 2130706361], [0, 0, 2130706069, 39, 9], [0, 0, 91, 4], [0, 0, 2130706419, 2130706432], [0, 0, 1]],
    [[0, 0, 0, 0, 14, 15], [0, 0, 0, 0, 126, 66, 2130706373], [0, 0, 0, 504, 2130706226, 2130705893, 90], [0, 0, 0, 1176, 2130704201, 2130705029, 1220, 2130706373], [0, 0, 1764, 2130698999, 1512, 5715, 2130705143, 15], [0, 0, 1764, 2130692573, 17136, 9576, 2130697343, 666], [0, 1176, 2130690179, 45360, 2130695849, 2130678713, 7479, 2130706297], [0, 504, 2130694121, 65520, 2130630833, 2130678209, 34776, 2130703265], [126, 2130700556, 57816, 2130557123, 52920, 72324, 2130682745, 549], [14, 2130704819, 31212, 2130546713, 204120, 31752, 2130628817, 8568], [2130706238, 9516, 2130606839, 285120, 2130552965, 2130600593, 45864, 2130705137], [0, 1260, 2130672269, 211860, 2130369041, 21168, 105840, 2130691817], [0, 2130701428, 83226, 2130391910, 255024, 79380, 2130649733, 1974], [0, 0, 13650, 2130561431, 330264, 2130606641, 2130619493, 16380], [0, 0, 2130679406, 185328, 2130465269, 2130694553, 44730, 2130704417], [0, 0, 40040, 2130531401, 114048, 38280, 2130694337], [0, 0, 2130661388, 120978, 2130680198, 2130685049, 1386], [0, 0, 38610, 2130647231, 2130702077, 5688], [0, 0, 2130681408, 18876, 5238, 2130705809], [0, 0, 12012, 2130703469, 2130704885], [0, 0, 2130702338, 2130706199, 171], [0, 0, 910, 186], [0, 0, 2130706328, 2130706409], [], [0, 0, 1]],
    [[0, 0, 0, 0, 11, 12], [0, 0, 0, 0, 99, 55, 2130706386], [0, 0, 0, 396, 2130706290, 2130706004, 69], [0, 0, 0, 924, 2130704750, 2130705267, 946, 2130706388], [0, 0, 1386, 2130700757, 858, 4510, 2130705454, 11], [0, 0, 1386, 2130695807, 12474, 8019, 2130699448, 495], [0, 924, 2130693959, 33726, 2130700427, 2130684653, 5621, 2130706334], [0, 396, 2130696995, 48972, 2130652841, 2130681947, 26499, 2130704101], [99, 2130701945, 43164, 2130598325, 32340, 56826, 2130688811, 396], [11, 2130705212, 23133, 2130590603, 141372, 32340, 2130647759, 6237], [2130706290, 6919, 2130634922, 199980, 2130609413, 2130622349, 33726, 2130705509], [1, 858, 2130682607, 147015, 2130479525, 0, 79464, 2130695939], [2130706419, 2130703287, 55539, 2130496256, 160776, 66528, 2130665315, 1386], [0, 91, 7865, 2130614110, 211266, 2130653765, 2130641291, 11550], [0, 2130706069, 2130692276, 112167, 2130560507, 2130688613, 31878, 2130705047], [0, 1001, 18876, 2130606245, 63162, 29370, 2130698117], [0, 2130704431, 2130687557, 64977, 2130695543, 2130691517, 924], [0, 3003, 14157, 2130677030, 2130701714, 3762], [0, 2130703001, 2130698568, 8349, 3597, 2130706037], [0, 3003, 3146, 2130705487, 2130705476], [0, 2130704431, 2130705575, 2130706202, 99], [0, 1001, 143, 99], [0, 2130706069, 2130706422, 2130706422], [0, 91], [0, 2130706419], [0, 1]],
    [[0, 0, 0, 0, 165, 190], [0, 0, 0, 0, 1485, 924, 2130705688], [0, 0, 0, 5940, 2130704728, 2130699503, 1095], [0, 0, 0, 13860, 2130682343, 2130686303, 15180, 2130705718], [0, 0, 20790, 2130623273, 4785, 74250, 2130690758, 175], [0, 0, 20790, 2130549353, 171270, 144540, 2130592858, 7920], [0, 13860, 2130521171, 485100, 2130671783, 2130339308, 90915, 2130704849], [0, 5940, 2130565853, 716100, 2129985713, 2130228263, 437910, 2130668813], [1485, 2130639443, 636570, 2129167973, 291060, 990990, 2130417848, 6380], [165, 2130688173, 343035, 2129023433, 1898820, 776160, 2129715443, 101640], [2130704288, 103070, 2129655548, 2836350, 2129639213, 2129154113, 561330, 2130691418], [14, 12870, 2130353333, 2132625, 2127629513, 2130240737, 1386000, 2130533183], [2130706238, 2130659243, 817355, 2127717128, 1954260, 1386000, 2130006503, 22770], [0, 1260, 117975, 2129360913, 2907630, 2130373793, 2129507543, 194040], [0, 2130701428, 2130494078, 1611720, 2128822463, 2130112433, 561330, 2130683333], [0, 13650, 283140, 2129297993, 686070, 603900, 2130563213], [0, 2130679406, 2130423293, 880275, 0, 2130428243, 15708], [0, 40040, 212355, 2130336173, 2130563048, 67320], [0, 2130661388, 2130588458, 85910, 75735, 2130699503], [0, 38610, 47190, 1540, 2130688118], [0, 2130681408, 2130693563, 2130698678, 1815], [0, 12012, 2145, 2200], [0, 2130702338, 2130706268, 2130706213], [0, 910], [0, 2130706328], [], [0, 1]],
    [[0, 0, 0, 0, 66, 78], [0, 0, 0, 0, 594, 396, 2130706134], [0, 0, 0, 2376, 2130705905, 2130703607, 430], [0, 0, 0, 5544, 2130697325, 2130697853, 6036, 2130706158], [0, 0, 8316, 2130674357, 2130705861, 30096, 2130700331, 66], [0, 0, 8316, 2130645449, 61479, 61864, 2130661619, 3024], [0, 5544, 2130634361, 180972, 2574, 2130558153, 35112, 2130705839], [0, 2376, 2130651785, 269808, 2130456953, 2130497642, 171644, 2130692177], [594, 2130680495, 239976, 2130150185, 55440, 400356, 2130595861, 2376], [66, 2130699437, 128403, 2130093425, 641256, 360360, 2130320234, 38192], [2130705641, 37774, 2130326867, 990792, 2130421841, 2130074417, 213246, 2130700889], [12, 4356, 2130582837, 741015, 2129694257, 2130421841, 537768, 2130641984], [2130706277, 2130691913, 272734, 2129712671, 565488, 580272, 2130443093, 8316], [1, 936, 32670, 2130279545, 914166, 0, 2130241661, 71280], [2130706419, 2130703001, 2130654161, 484242, 2130163517, 2130428441, 208824, 2130698117], [91, 8580, 60984, 2130308585, 156222, 236808, 2130654689], [2130706069, 2130690989, 2130654161, 230142, 38610, 2130604265, 5544], [1001, 20592, 32670, 2130620765, 2130645944, 23760], [2130704431, 2130685841, 2130691913, 13794, 27522, 2130704057], [3003, 15444, 4356, 4004, 2130700196], [2130703001, 2130697853, 2130705641, 2130703507, 594], [3003, 3432, 66, 704], [2130704431, 2130705497, 0, 2130706367], [1001, 156], [2130706069, 2130706421], [91], [2130706419], [1]],
    [[0, 0, 0, 0, 1056, 1302], [0, 0, 0, 0, 9504, 6864, 2130701431], [0, 0, 0, 38016, 2130700295, 2130658553, 7209], [0, 0, 0, 88704, 2130566645, 2130555161, 101940, 2130701813], [0, 0, 133056, 2130203117, 2130655261, 516780, 2130603413, 1111], [0, 0, 133056, 2129741777, 903474, 1116984, 2129942153, 51084], [0, 88704, 2129561597, 2794176, 324819, 2128120553, 597366, 2130696389], [0, 38016, 2129836025, 4231920, 2127125801, 2126793557, 2960804, 2130464081], [9504, 2130292415, 3794472, 2122196393, 2130623273, 7125921, 2128808141, 40392], [1056, 2130594497, 2041578, 2121131153, 9203040, 7234920, 2123948099, 654192], [2130693695, 603944, 2124709112, 15135120, 2128028681, 2119113929, 3702501, 2130611569], [180, 70488, 2128733957, 11588940, 2115979985, 2123876225, 9596664, 2129592089], [2130704093, 2130469757, 4337124, 2115437366, 6952176, 11198880, 2126066105, 143451], [14, 14040, 537240, 2123960925, 13575276, 2128896, 2122168673, 1247400], [2130706238, 2130654953, 2129837411, 7566372, 2123287967, 2124718913, 3756060, 2130561497], [1260, 128700, 1028016, 2124616745, 1382832, 4565880, 2129786129], [2130701428, 2130474773, 2129809097, 3377352, 1330560, 2128811177, 97944], [13650, 308880, 574992, 2129582585, 2129416859, 432432], [2130679406, 2130397553, 2130441443, 75504, 537867, 2130663665], [40040, 231660, 84216, 124564, 2130588821], [2130661388, 2130577733, 2130689405, 2130642677, 10989], [38610, 51480, 1848, 14124], [2130681408, 2130692393, 2130706367, 2130705157], [12012, 2340], [2130702338, 2130706253], [910], [2130706328], [], [1]]
  ]
private theorem cell_52_15 : (CJ0.blockMatrix source 52 ((15 : ℤ)-28)).rank ≤ 166 :=
  Fast.cell (z := matrix_52_15) (Fast.bands [(0, 27, 26), (1, 28, 24), (2, 29, 22), (3, 30, 20), (4, 31, 18), (5, 32, 16), (6, 33, 14), (7, 34, 12), (8, 35, 10), (9, 36, 8), (10, 37, 6), (11, 38, 4), (12, 39, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_52_16 : CJ1.Block where
  bank := .leftLow
  cap := 163
  free := [(10, 3), (10, 4), (11, 0), (11, 1), (11, 2), (12, 0)]
  vectors := [
    [[166750938, 1408119024, 1204312122, 1111670019, 2130676643, 73869689, 1795586993, 546669474, 788836134, 1566917707, 1169985244, 1731819917, 1900881507, 794073855, 187416677, 1410399876, 312000772, 1432072719, 1836505736, 1597990778, 2117051703, 1952766463, 1398242838, 28093210, 1744750262], [833754691, 1726461727, 837965424, 441298430, 1834239795, 1185620334, 740033029, 145539390, 772464910, 1150569763, 9012917, 193058856, 2069744372, 2116608028, 1174674707, 1571092780, 1986419194, 1998875700, 796338291, 1495637726, 2032315143, 2107385818, 1327368668], [863230867, 1872158256, 397507184, 1315478244, 764682493, 505197561, 945900716, 1416007191, 394820326, 1950143987, 1145839365, 1315292900, 1116545134, 292087363, 1400805145, 571034537, 92897048, 1980738363, 920909726, 572502132, 279822353], [835439044, 239178110, 1706249431, 545729442, 1953840520, 527133329, 1323455208, 1907608942, 690742019, 1879959113, 1635042806, 1496732160, 1835218174, 610639356, 839103538, 2019661313, 1311787090, 888987418, 710238671], [1330638800, 1423278208, 2112178508, 1583291176, 370552178, 1456922925, 1810407549, 852482189, 1020421786, 897086123, 910468549, 574426517, 819583247, 780902744, 505847980, 1316315987, 155573838], [798383280, 1307057858, 290550852, 1802257288, 1734880321, 33662450, 797383035, 125461695, 1941322215, 909250132, 2122675010, 1572383979, 917362012, 1801571517, 1673205059], [1949638495, 1974903788, 2046488774, 138116764, 592048341, 69887313, 1077899386, 1018555502, 998212908, 601752891, 1038439506, 1420168883, 1438556564], [1103251157, 1059457981, 549099043, 1643928360, 1876368327, 1381162852, 2093607211, 1148482588, 128487527, 698859842, 258097073], [970187277, 264443407, 1310426563, 1918477936, 1869631410, 1426644184, 1741601738, 1593283828, 981392851], [0, 1103251157, 288866524, 412666457, 2130706349, 833753853, 1667502708], [903655337, 637527577, 345292347, 1]],
    [[1598577247, 217473211, 118569523, 787219970, 470488142, 1612421883, 228072104, 972405873, 1883647056, 102913915, 1804128452, 1181980260, 2113276675, 124974449, 712162527, 644733668, 1174734816, 2036134984, 2127915470, 1755886840, 580607719, 444198813, 1117109322, 690831588, 1635975159], [573128709, 1206926347, 433201024, 1124595646, 1658683253, 411596229, 1191036377, 599544670, 616333117, 1076320584, 232911329, 54973228, 1421099230, 1109448303, 46089410, 1216910944, 1879914350, 878860414, 1590834618, 1192671502, 824907372, 971397092, 1663822603], [719560578, 926465400, 1482451620, 1652118767, 1002004891, 1458742404, 994838905, 1356331944, 1395821359, 1470818266, 1032886067, 885541329, 138044454, 958754048, 1657509901, 943814164, 767597703, 1495993754, 1793859887, 88518294, 1780438333], [195056379, 408148254, 853341136, 931630660, 1752887426, 1318172771, 1152992927, 129635787, 530517443, 563538583, 152999059, 2063897802, 1698259639, 1826487389, 1051775224, 218953696, 798576910, 696408973, 1945350736], [1418212503, 1663179394, 1039880282, 1846105662, 1345284501, 991389788, 1426134320, 2057486220, 747813780, 1932817974, 1948429166, 2064817358, 1882784931, 1515808650, 300801543, 1807848505, 495051494], [415506042, 1289790607, 1668438068, 1247323146, 1839850234, 643509231, 489528771, 1693611284, 1409747768, 862924836, 236243099, 297192874, 1445546466, 757725118, 594487521], [1736239820, 1126773147, 245934951, 1544924016, 488751266, 2093093585, 1512548235, 1688117219, 932276714, 1292373836, 1863077941, 492505291, 1883064242], [1406890929, 1861358436, 1430861714, 1622723011, 326148247, 393340662, 1533088567, 371936644, 1980420655, 1757510130, 1323895316], [1846055760, 898511631, 735821149, 1173579746, 1854247331, 24047146, 416288241, 523073655, 423447492], [1210917838, 883757356, 190666235, 1407177026, 816015241, 517203962, 1388015122], [1920073554, 1180353970, 567867553, 0, 1]],
    [[1984842175, 405105031, 99367780, 1290455535, 1772013623, 1705279266, 1207771845, 1285444011, 421679084, 1338113915, 61378893, 1598036210, 501456084, 2007265620, 413771789, 1921583388, 20812713, 1280543500, 548546233, 116080127, 1027693763, 1288205238, 170414405, 978397294, 1443965823], [1794308827, 1514222455, 1634450079, 960848212, 1684390941, 1765760425, 1976640022, 369215661, 1735646360, 1089853362, 360106641, 1629891699, 620566073, 122649539, 305692486, 1054787471, 1600862413, 1090315015, 1559876055, 83563479, 1380410446, 411512096, 1449856364], [130085848, 258063595, 1536485717, 452805452, 481689906, 2038923197, 616354629, 1097032298, 1047001158, 1540483599, 104352861, 1271911571, 167720946, 1834185250, 159904276, 1148296082, 1819433070, 919052146, 1827948428, 1287243609, 193700355], [350844647, 844824906, 1244401027, 1545292333, 1379440399, 1789406705, 1715881083, 1926034581, 1807254457, 286239792, 1970630693, 1872757572, 518155207, 133925837, 1376439198, 154119942, 17703159, 835492353, 1891603115], [1553843767, 440136506, 1249040645, 929184309, 2068583006, 134604283, 946705201, 2066316414, 821905122, 1991544994, 1074250769, 2045516493, 481925338, 1197608504, 383436699, 350288219, 1337422302], [705635318, 1951300774, 588578672, 1693910383, 37604488, 774211184, 377601302, 31367207, 1307443254, 224213908, 150484169, 1932369499, 2095857874, 1847832998, 981179481], [1164890709, 1243053752, 605342702, 254796760, 457015281, 769515660, 19553755, 485526378, 1033375016, 247712309, 647838118, 662183538, 1227219644], [2028868483, 2052510176, 179812118, 1988771805, 1422337330, 325743366, 1455703073, 675678345, 499945988, 838226238, 1857810177], [264120750, 1074218445, 1618148553, 1657239316, 1665082850, 1764726384, 1025302018, 697649643, 1471676493], [1360025352, 744399219, 1624781320, 1060138834, 1266479452, 1513744724, 1185958830], [152427966, 718119687, 1451350739], [1]],
    [[1411273141, 1394865341, 58196039, 225983566, 1368139981, 1356489914, 1231843190, 1176315461, 1500480069, 902554568, 684106791, 1373753204, 60219704, 611818352, 1798224718, 1012909596, 1324380847, 1280771957, 795149734, 1857638618, 1848932200, 484538116, 1275412804, 993692273, 613937504], [241125592, 300270078, 49220527, 989221322, 102180628, 4829075, 1703704883, 1828405854, 616524243, 612127015, 1134829854, 1267178348, 412035201, 77614203, 2130558312, 147227710, 2049944094, 475191992, 1915854193, 1864716909, 1046369749, 1445741548, 1627671678], [497690680, 1100841596, 1805673692, 698976326, 712980538, 935509531, 378784480, 1446298813, 1599210643, 651662238, 1648341497, 890052000, 1660587762, 567888659, 15057982, 1252715711, 914725645, 1656551991, 397167584, 1780724906, 796971648], [406036726, 251644038, 1857515851, 119945145, 592576868, 1422737217, 1995407669, 723198335, 2037450349, 1872597469, 2106800807, 1777474832, 590161921, 1659990644, 512542039, 1976308048, 988691785, 88970334, 1546754759], [321938484, 1307468263, 1646567510, 201456056, 1020733448, 1978973895, 1847374003, 1934028846, 2024130573, 287221659, 1577633314, 714191137, 43547061, 832386159, 1256948906, 1112628271, 1295116453], [601170708, 7886815, 430724739, 831106734, 1569106474, 4582911, 1956403524, 772469573, 225729196, 382017779, 974775137, 2084250118, 79511212, 1934185855, 103766471], [1599508152, 1322905387, 972413145, 995732592, 1241479586, 446695826, 965011535, 1223541561, 6889197, 1942926479, 475264205, 418692217, 847108138], [1542019137, 276604924, 312096814, 349705773, 1756533257, 83473039, 1226879552, 279633546, 416670734, 883637657, 463457116], [784478417, 1123499520, 1848851583, 59858361, 1987494120, 1446105544, 247432894, 2095425155, 940930831], [1813367179, 302884954, 1852461116, 796323378, 272193489, 847142120, 115498080], [723047311, 1353783721, 1543990176], [0, 1]],
    [[620881140, 2084714684, 1068955222, 13637326, 1811729910, 444045002, 75461229, 2026096260, 729116799, 1371769016, 1559798260, 571786268, 827562099, 1728679323, 672420988, 704975930, 1629230155, 1474041739, 1835348171, 406296035, 746132519, 972500982, 750605169, 1851948084, 1452170634], [414577776, 1459413744, 2103491596, 884709574, 935110872, 1837164472, 1657452568, 1219869009, 121699339, 1087614645, 896858287, 1436959430, 1369148311, 661574061, 1552033595, 1573239996, 241120696, 680224362, 697306036, 521629194, 1931434990, 777572894, 1118592964], [1417275456, 994932640, 1517166077, 576126125, 538581547, 1335541406, 26517646, 156714356, 312247991, 1001524639, 1068926625, 206699919, 310272275, 1368673104, 1269611623, 1388003968, 1874185206, 917024060, 1486646222, 636250604, 660021719], [679116754, 27833434, 370314779, 346315801, 1040331466, 16600815, 1586977749, 2022250981, 1951606322, 1638256846, 434175168, 1180581587, 1395388638, 18655189, 689288884, 1277037186, 898397465, 298024939, 917294088], [1642363543, 1171282160, 369241064, 1549989991, 1394532123, 1896013082, 904656111, 1059069129, 1304169679, 48562697, 248134031, 1479641941, 940082686, 1608855479, 1268255579, 546685153, 1508793121], [1357158397, 1792223092, 2066824911, 1214088217, 545435860, 952391495, 1820422189, 1658900475, 537820963, 448017086, 574116515, 227507043, 2080480944, 1885914661, 1422391947], [1135056756, 403498043, 932425852, 1866037127, 216503571, 1653857752, 687104776, 1727794322, 292020313, 2036565513, 589685361, 481221773, 1594330389], [156907627, 925259231, 467437372, 1523019987, 1671340800, 1795776632, 1400913361, 908941706, 2095930014, 703678577, 1229343045], [1864972883, 2031437114, 1883070546, 64266033, 1867460406, 1821086820, 544902237, 1710692021, 634119005], [1178688665, 1411153256, 170256975, 679295353, 816009267, 1517660172, 405688488], [1540316846, 30133193, 1476616052], [0, 0, 1]],
    [[1786757519, 1958876706, 1907892267, 791579556, 1845633388, 1601275609, 1894279974, 1110964742, 904499522, 255478862, 2019207142, 425713187, 2009318635, 169495966, 1633467237, 775238091, 1397439633, 1144079946, 422836877, 2088848527, 647594512, 1531968421, 1457080121, 1139926910, 963216886], [1990104429, 91968010, 1766587708, 321220037, 641740147, 336794842, 614180195, 1265820686, 1376393749, 1855488091, 55531986, 416503306, 39090729, 1892708032, 548739732, 963961527, 1207632128, 918427803, 49427990, 1835992707, 78821340, 296212735, 1383543673], [1069787833, 1098358188, 851289744, 369150127, 50932633, 1630829459, 626746459, 240463165, 1151712042, 862172768, 1941254672, 1383458258, 22256388, 1500050326, 1850724119, 402984460, 446088072, 130526636, 146385225, 137990703, 1607446368], [1028888596, 1368559741, 1244911418, 463386330, 1870231828, 1791808612, 2108893450, 506728880, 1128904589, 1467142327, 678207195, 787252805, 215332593, 1576760632, 581836159, 2003921324, 563456487, 1782934885, 763695560], [1739781150, 2065000308, 131317337, 1734069556, 1501726887, 196966546, 726428416, 187506567, 1950290099, 1354314526, 409972875, 1655028312, 605477358, 2086300971, 1782102297, 1882051100, 1090707169], [944133494, 599196934, 1303306590, 2034785763, 530862430, 1067939359, 1935077087, 989280627, 1308584528, 1200350317, 1948451517, 1329274163, 276885697, 70147060, 424152549], [645026493, 1285288235, 1102118470, 8517258, 167294225, 223461130, 1444916853, 1556091220, 808870282, 539248069, 1274735842, 1798757825, 1205974502], [714834579, 425089367, 2056121825, 1706105358, 911308444, 1118888194, 1874640356, 504091142, 1840712327, 221828107, 1156310945], [1025932184, 1223037057, 951027213, 2058040782, 1848203179, 832577635, 1229221299, 1452931527, 1324378376], [1450693740, 1001951005, 337869820, 859361898, 1495856637, 341499526, 1536633605], [1861493679, 1856566049, 864634481], [], [1]]
  ]
private theorem cell_52_16 : (CJ0.blockMatrix source 52 ((16 : ℤ)-28)).rank ≤ 163 :=
  Fast.cell (z := matrix_52_16) (Fast.bands [(24, 24, 1), (25, 25, 2), (26, 26, 3), (27, 27, 4), (28, 28, 5), (29, 29, 6), (30, 30, 7), (31, 31, 8), (32, 32, 9), (33, 33, 10), (34, 34, 11), (35, 35, 12), (36, 36, 13), (37, 37, 13), (38, 38, 13), (39, 39, 13), (40, 40, 13), (41, 42, 11), (42, 44, 9), (43, 46, 7), (44, 48, 5), (45, 50, 3), (46, 52, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_52_17 : CJ1.Block where
  bank := .leftLow
  cap := 155
  free := [(11, 1)]
  vectors := [
    [[182631980, 2008951781, 1521933196, 304387067, 608777929, 426180451, 426408910, 1523462443, 1833775023, 640250876, 1516645668, 1476957114, 1111731933, 776900161, 1070298082, 436690333, 446580064, 1289425156, 183445922, 1503908241, 6105014, 1326567333, 1410612586, 1471943568], [182631980, 1826319801, 1826319828, 608773672, 4257, 426176194, 232716, 1523229727, 310545296, 329705580, 1186940088, 290017026, 821714907, 2085891687, 1115112828, 1452283938, 1125002559, 164422597, 19023325, 1484884916, 651926531, 674640802], [182631980, 1643687821, 182632007, 426141665, 1704569025, 852313602, 1278625547, 244604180, 65941116, 263764464, 923175624, 1497547835, 1454873505, 631018182, 484094646, 968189292, 156813267, 7609330, 11413995, 1473470921], [182631980, 1461055841, 852282599, 1704565499, 3526, 852310076, 426315471, 1948995142, 247652407, 16112057, 907063567, 590484268, 864389237, 1897335378, 717465701, 250723591, 2036796109, 101519654], [182631980, 1278423861, 1704565171, 328, 3198, 852306878, 1704715026, 244280116, 3372291, 12739766, 894323801, 1826866900, 1168228770, 729106608, 2119065526, 262364498], [182631980, 1095791881, 608773290, 1521933471, 608776160, 243530718, 1461184308, 913802241, 1220276483, 923169716, 2101860518, 1855712815, 1443222388, 1416590653], [182631980, 913159901, 1826319822, 1826320082, 913162511, 1461074640, 109668, 913692573, 306583910, 616585806, 1485274712, 370438103], [182631980, 730527921, 1095791901, 730528181, 182634330, 1278440310, 852375791, 61316782, 245267128, 371318678], [182631980, 547895941, 547895960, 182632221, 2109, 1278438201, 1704644023, 487379192], [182631980, 365263961, 182631999, 222, 1887, 1278436314], [182631980, 182631981, 18, 204], [182631980, 1]]
  ]
private theorem cell_52_17 : (CJ0.blockMatrix source 52 ((17 : ℤ)-28)).rank ≤ 155 :=
  Fast.cell (z := matrix_52_17) (Fast.bands [(24, 24, 1), (25, 25, 2), (26, 26, 3), (27, 27, 4), (28, 28, 5), (29, 29, 6), (30, 30, 7), (31, 31, 8), (32, 32, 9), (33, 33, 10), (34, 34, 11), (35, 35, 12), (36, 36, 13), (37, 37, 13), (38, 38, 13), (39, 39, 13), (40, 40, 13), (41, 41, 12), (42, 43, 10), (43, 45, 8), (44, 47, 6), (45, 49, 4), (46, 51, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_52 (u : ℕ) : ℕ :=
  match u with
  | 15 => 166
  | 16 => 163
  | 17 => 155
  | u => nominal 52 u

private theorem bound_52 (u : ℕ) :
    (CJ0.blockMatrix source 52 ((u : ℤ)-28)).rank ≤ allowance_52 u := by
  unfold allowance_52
  split
  · exact cell_52_15
  · exact cell_52_16
  · exact cell_52_17
  · exact (block_rank_le 52 _).trans (rank_le_nominal 52 _)

theorem grade_52 : (∑ u ∈ Finset.range (93-52), (CJ0.blockMatrix source 52 ((u : ℤ)-28)).rank) ≤ 3141 := by
  refine (Finset.sum_le_sum fun u _ => bound_52 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_52)]
  decide +kernel

private def matrix_53_14 : CJ1.Block where
  bank := .rightLow
  cap := 162
  free := [(24, 2), (26, 1), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 10, 2130706429], [0, 0, 0, 0, 45, 2130706383, 6], [0, 0, 0, 120, 2130706163, 100, 2130706429], [0, 0, 0, 210, 2130705593, 675, 2130706333, 1], [0, 0, 252, 2130704753, 2520, 2130705533, 50], [0, 0, 210, 2130704165, 5880, 2130702233, 675, 2130706423], [0, 120, 2130704333, 9072, 2130694673, 4200, 2130706163], [0, 45, 2130705113, 9450, 2130685265, 14700, 2130703913, 45], [10, 2130705893, 6600, 2130681233, 31752, 2130694673, 840], [1, 2130706303, 2970, 2130686633, 44100, 2130674681, 5880, 2130706313], [2130706419, 780, 2130696533, 39600, 2130653513, 21168, 2130704753], [0, 91, 2130703573, 22275, 2130650993, 44100, 2130697361, 210], [0, 2130706069, 7150, 2130670793, 55440, 2130681233, 2268], [0, 0, 1001, 2130693563, 41580, 2130666833, 9450, 2130706181], [0, 0, 2130704431, 17160, 2130670793, 19800, 2130704333], [0, 0, 3003, 2130689273, 22275, 2130699833, 210], [0, 0, 2130703001, 12870, 2130696533, 1320], [0, 0, 3003, 2130699283, 2970, 2130706313], [0, 0, 2130704431, 2860, 2130705893], [0, 0, 1001, 2130705653, 45], [0, 0, 2130706069, 130], [0, 0, 91, 2130706423], [0, 0, 2130706419], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 110, 2130706390], [0, 0, 0, 0, 495, 2130705894, 63], [0, 0, 0, 1320, 2130703518, 1056, 2130706392], [0, 0, 0, 2310, 2130697358, 7150, 2130705399, 10], [0, 0, 2772, 2130688283, 26730, 2130697083, 506], [0, 0, 2310, 2130681947, 62370, 2130662708, 6875, 2130706334], [0, 1320, 2130683795, 96096, 2130584003, 42900, 2130703738], [0, 495, 2130692243, 99792, 2130486521, 150150, 2130681188, 440], [110, 2130700658, 69300, 2130445865, 323400, 2130588623, 8250], [11, 2130705058, 30855, 2130503483, 446292, 2130389501, 57750, 2130705278], [2130706290, 7920, 2130606608, 396000, 2130182525, 206976, 2130690263], [1, 858, 2130678603, 217800, 2130165893, 426888, 2130619577, 1980], [2130706419, 2130703287, 66550, 2130368843, 526680, 2130468041, 21252], [0, 91, 7865, 2130592088, 381150, 2130340133, 87318, 2130704123], [0, 2130706069, 2130692276, 145200, 2130390623, 178200, 2130687491], [0, 1001, 18876, 2130568493, 190575, 2130648683, 1848], [0, 2130704431, 2130687557, 98010, 2130624758, 11220], [0, 3003, 14157, 2130655008, 23595, 2130705443], [0, 2130703001, 2130698568, 19360, 2130702308], [0, 3003, 3146, 2130701483, 330], [0, 2130704431, 2130705575, 770], [0, 1001, 143, 2130706378], [0, 2130706069, 2130706422], [0, 91], [0, 2130706419], [0, 1]],
    [[0, 0, 0, 0, 0, 66], [0, 0, 0, 0, 660, 2130706181], [0, 0, 0, 0, 2970, 2130703265, 361], [0, 0, 0, 7920, 2130689273, 6084, 2130706203], [0, 0, 0, 13860, 2130652973, 41316, 2130700589, 55], [0, 0, 16632, 2130599513, 154660, 2130653369, 2808], [0, 0, 13860, 2130562289, 360855, 2130457833, 38346, 2130705893], [0, 7920, 2130573377, 555192, 2130010463, 239800, 2130691649], [0, 2970, 2130623273, 574728, 2129459033, 839025, 2130567613, 2376], [660, 2130672773, 396792, 2129235425, 1801800, 2130058973, 44660], [66, 2130698513, 174735, 2129570705, 2470776, 2128971161, 312345, 2130700273], [2130705641, 43780, 2130156983, 2166912, 2127860513, 1114344, 2130620303], [12, 4356, 2130558813, 1165725, 2127812465, 2276736, 2130246281, 10395], [2130706277, 2130691913, 338800, 2128948193, 2760912, 2129457185, 110880], [1, 936, 32670, 2130147413, 1933470, 2128824641, 449988, 2130694553], [2130706419, 2130703001, 2130654161, 682440, 2129144213, 898128, 2130610337], [91, 8580, 60984, 2130082073, 920700, 2130420521, 9240], [2130706069, 2130690989, 2130654161, 428340, 2130320333, 54648], [1001, 20592, 32670, 2130488633, 109395, 2130701681], [2130704431, 2130685841, 2130691913, 79860, 2130687623], [3003, 15444, 4356, 2130686413, 1485], [2130703001, 2130697853, 2130705641, 3080], [3003, 3432, 66, 2130706213], [2130704431, 2130705497], [1001, 156], [2130706069, 2130706421], [91], [2130706419], [1]]
  ]
private theorem cell_53_14 : (CJ0.blockMatrix source 53 ((14 : ℤ)-28)).rank ≤ 162 :=
  Fast.cell (z := matrix_53_14) (Fast.bands [(0, 28, 26), (1, 29, 24), (2, 30, 22), (3, 31, 20), (4, 32, 18), (5, 33, 16), (6, 34, 14), (7, 35, 12), (8, 36, 10), (9, 37, 8), (10, 38, 6), (11, 39, 4), (12, 40, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_53_15 : CJ1.Block where
  bank := .leftLow
  cap := 160
  free := [(10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (11, 0), (11, 1), (11, 2), (12, 0)]
  vectors := [
    [[643346, 1447838442, 1996506232, 899311970, 1580270346, 1413801108, 802731032, 1750659125, 1362856277, 2109729834, 437906689, 1496651508, 719661487, 858345675, 626737633, 1067781795, 628255095, 649240539, 790171385, 954390573, 247407351, 83239365, 2127583424, 1776010395, 1962453987], [451660, 18846780, 389550180, 1058413994, 747473755, 1784918230, 1491194726, 1307695641, 1076502899, 903697281, 1204803127, 1025797386, 110241258, 1719327033, 1986348742, 1848699746, 186919115, 1848793349, 833404423, 1957366381, 2039906305, 926562955, 1259698494], [306045, 12531672, 254525124, 1999853410, 1550078924, 1349038689, 1753406831, 839594781, 671528053, 1858090252, 1448938893, 977683268, 931677459, 1576876971, 1259436917, 838628903, 1167272355, 367963588, 341595899, 651322173, 1782597529], [198528, 1428452934, 1579929966, 1401101069, 252632461, 446268154, 1671777727, 678718486, 727360296, 1689954770, 1356060150, 1048236941, 1876309126, 937186085, 175875372, 1160545913, 1082822744, 569736841, 549089676], [121884, 4816336, 94774400, 1238742960, 1447364395, 1903074162, 1933314303, 702479799, 1498649927, 547979952, 1818436352, 644266026, 136639547, 2079303670, 778686295, 633580929, 1335335124], [69636, 2708460, 52606880, 1390814651, 1626319823, 2111435021, 2093546849, 278788113, 929986139, 1182974327, 756064895, 1791885182, 949317473, 199204618, 523678364], [36055, 1421854362, 1447076612, 1762502402, 465220711, 1471996306, 884793068, 2078567090, 1207931109, 888371193, 51349368, 171083061, 107405052], [16160, 613832, 11745364, 150946172, 1465199060, 85688724, 365426789, 47786034, 28601323, 621209140, 2080403275], [5718, 216252, 4149094, 764063371, 1951310802, 2109456823, 833812415, 1974653347, 427009413], [1244, 1420518258, 1421393602, 1432770682, 125975780, 1056821388, 1168096833], [1]],
    [[1065277344, 1417245253, 1352603687, 477957937, 931029815, 1490227905, 610119545, 1606141654, 535688702, 1120681267, 984801806, 1997447550, 1356331962, 1573384238, 319547968, 339196886, 1392976743, 520293228, 287033485, 1062793259, 1559406845, 400946487, 1634247470, 850829563, 1829542314], [1065300169, 1063140704, 2084987903, 1506408968, 52575759, 1484731624, 879173195, 2011529912, 766856941, 1207600965, 1538545212, 1173118812, 323952408, 695780881, 1776621682, 1249107355, 1634581814, 1163038692, 1441203613, 1916878612, 536364791, 1477756176, 1401005400], [2130670658, 2129242016, 2100966008, 310528507, 1681359347, 151544150, 939501870, 818017041, 871571410, 112057892, 1290331773, 1668413163, 177503815, 1986420960, 460560404, 1321216920, 1371238995, 635326306, 1685488768, 857503020, 941631951], [2130683354, 1419543139, 1401932566, 1174908685, 414429139, 806529346, 2081875644, 1293512446, 414520738, 1285658437, 741174462, 1257775280, 1187683237, 789687127, 774959126, 450926129, 1168178182, 1690587447, 1126688645], [2130692356, 2130150052, 2119752490, 1987419618, 729513093, 1148552681, 1711539424, 1187550178, 292850318, 2022788271, 1102331058, 228608884, 1947421185, 359360190, 2097894598, 1305243719, 1507749789], [2130698453, 2130395849, 1059314649, 1697365510, 1726292151, 1562489389, 988092038, 2037487634, 1022672128, 1034405751, 1592722701, 1957849015, 1172834055, 1407293620, 1782794549], [1065349124, 1420313722, 352088753, 1381454252, 1042481352, 614917135, 1561495154, 731565020, 1699952606, 1824765262, 458750924, 1009786051, 1175035027], [1065351404, 1065284212, 2129382588, 2113643439, 1964562377, 117911547, 2098908241, 674922664, 1475298621, 554241965, 1452074758], [1065352585, 2130682460, 2130244632, 704219294, 1360885587, 1652676650, 1030435655, 291639110, 847616249], [1065353082, 355112592, 1420369949, 1419116452, 2116752493, 2012967119, 1283589701], [0, 1]],
    [[1065359778, 1420749776, 1426335158, 1501894724, 839893885, 474361619, 1603827575, 1461970802, 1990681731, 1197631846, 1912227584, 1493369743, 2128982541, 194050582, 255018597, 427144194, 87829522, 272913385, 179301816, 681922031, 1584614623, 2003219881, 986809180, 13433568, 1134675751], [1065357787, 1065543766, 3936550, 1332175863, 1824328947, 1558295496, 1603633222, 1851444746, 254914383, 497734637, 731200117, 840844262, 1429112284, 274003527, 1782042254, 1806201940, 1115012608, 464452290, 1552212879, 549097593, 800913500, 961763879, 127313409], [3069, 1278549453, 854833070, 1170660300, 1763723009, 600030303, 1928474294, 1745567169, 1512776521, 1313064460, 1955258753, 1525555606, 1863027328, 1367329369, 421980814, 1958149997, 935170533, 1070045414, 411091885, 529949157, 1240494115], [852284543, 142126280, 995912121, 1441441196, 917584888, 637463610, 1127667673, 1794343214, 1989926716, 1039232329, 668964669, 1730594280, 1821882208, 708569912, 639477740, 621204641, 896865126, 1708601792, 914669900], [1278425054, 852329784, 929964, 12174274, 119173337, 1924698197, 65817222, 1422616381, 360550306, 1022233529, 1446142831, 286539572, 836664511, 1049709990, 727541127, 888181037, 772561907], [672, 26172, 1065862575, 1782195341, 419365028, 1564863520, 1811941063, 136115208, 1147356160, 303445111, 543796613, 601355536, 23337544, 681726655, 1226060966], [1065353558, 1420484093, 355371248, 571460260, 599955716, 1667832728, 897439522, 436647752, 1449181747, 1251757891, 225447120, 2002723265, 408614319], [1065353366, 213076348, 852392305, 427559714, 13854230, 1529440642, 1144203661, 1513809060, 1898891851, 1847177403, 1063124183], [1917635841, 852284528, 1704602954, 710730093, 1425390934, 1744210282, 1973713682, 727794252, 1772719581], [213070654, 1207400724, 1420479089, 1420580681, 1137164, 435794281, 1774433188], [0, 0, 1]],
    [[1674126113, 2130690714, 1825989289, 2126117997, 561443428, 1743715422, 1648550933, 1454289666, 1170522029, 479583563, 2113075772, 1688442172, 1690636407, 1174532758, 243589236, 1407329401, 1973581305, 158542521, 1765051536, 1237486013, 1697950550, 85883921, 289179074, 762884829, 532838650], [456579693, 1674115775, 304165454, 544875856, 821606057, 1883422033, 482844437, 1926579707, 1870240685, 638064449, 367806131, 1997380899, 1758254636, 1881569472, 40975006, 1256549616, 1221908586, 587050374, 1711755525, 1499647093, 1323576195, 2102408162, 1639103196], [913159728, 1156662175, 60734536, 1702645433, 2111479162, 1977664421, 1548505216, 1528558248, 702498704, 105546679, 611304411, 1420419128, 1607140981, 753645166, 152209921, 635366635, 595607137, 372956098, 920139560, 1247115354, 653817354], [1278423750, 1278419446, 426053061, 2129536792, 2119134019, 1613419342, 1109411098, 96641040, 1013537002, 1826578467, 477453474, 1802761952, 1844712605, 471118559, 144515268, 1745967223, 970583305, 1098082751, 823392500], [852282507, 1278421242, 2130654840, 2130030501, 1210923320, 1896307054, 759722648, 1485533941, 1663004359, 9392425, 1343974699, 553786808, 1728131288, 589400994, 1928964864, 2109731753, 717641093], [2130706396, 2130704991, 1369711758, 1673761662, 1670573482, 1646456543, 125004824, 1135880588, 1579860042, 102705942, 929364441, 1758089182, 738691534, 428528089, 2084814541], [152193298, 1217545815, 1978499236, 1765262984, 241762874, 1508302789, 2041902770, 1330177851, 1108258810, 49632581, 193534727, 101384354, 116082626], [1674126475, 1917635481, 974031273, 1704487968, 608017129, 2124740072, 1665121030, 1114960447, 160279368, 2052950598, 1687963070], [1735003807, 1887197022, 730525893, 1826293170, 2130440384, 423987952, 411457744, 1983253354, 463921278], [700089256, 517457255, 913159471, 2130700611, 2130645710, 1704046388, 422363006], [0, 0, 0, 1]],
    [[1369739860, 304387067, 608782384, 1522059731, 1827625356, 984713648, 72103174, 109216189, 686983380, 2002712167, 1205387509, 2008213954, 1740068757, 44059936, 1204734388, 1337553552, 417369338, 1941159046, 1656220351, 1571467384, 1856218497, 1682146536, 253140369, 122743624, 808079977], [456579957, 1978513411, 1826325885, 1582893587, 974881397, 6806943, 45379620, 866003026, 991221102, 33878576, 1697838996, 1469451177, 1752317523, 592478784, 411720609, 412478778, 1472423980, 1389298917, 225297662, 1138762809, 273853572, 777553352, 999681115], [304386638, 1217546726, 1339305103, 974089892, 527670, 4202172, 27704274, 1129524352, 1245018350, 214683990, 16573799, 524217812, 2040399361, 1140231497, 308727918, 1740592656, 861272426, 2113555755, 448503727, 1866037299, 1718656187], [3, 1704565267, 1278426271, 31980, 316602, 2495506, 868592160, 1491046211, 1962211725, 1578636427, 797605113, 6145638, 2075991835, 1686570969, 1202335403, 864199910, 75521147, 1477221651, 117089718], [852282575, 1278423931, 1404, 18408, 180544, 1645100529, 1104974490, 50964992, 2072657628, 1052154792, 179853025, 594430553, 118877868, 2013526179, 23994635, 966501829, 385622701], [1, 39, 1065353977, 152203205, 1978609555, 518209498, 613658115, 1853458713, 131519349, 563921995, 153181824, 1384006925, 1493593402, 1641519244, 2001123421], [1065353217, 1826319819, 152193690, 1582815330, 1582857653, 1217915410, 1828728579, 13489164, 1100935352, 408071248, 502541687, 1149307409, 1373805916], [1369739850, 1369739858, 1034914712, 669652658, 1826340089, 1826480385, 1064934, 249584806, 1978446365, 1047946962, 1753452736], [456579950, 487018616, 974037280, 304387339, 1826326881, 57564, 1278818067, 1646021673, 316543904], [91315990, 1430617177, 913159911, 1826319952, 1599, 1704578897, 426242066], [0, 0, 0, 0, 1]],
    [[1065552994, 8477920, 178110625, 340159007, 2033051087, 1472343451, 653140178, 874094453, 163607013, 1482883869, 1340899023, 1711403219, 1163554112, 292815845, 1068054718, 1278660536, 216432244, 604949624, 1634217097, 150338757, 1150456115, 762406664, 1805142184, 1320388300, 1388739095], [1065491470, 1071109864, 118807335, 1621091979, 1541528068, 490175898, 1170423378, 155529956, 156220848, 2073006356, 1609716738, 1362425143, 469976073, 1194588590, 1722732330, 294634844, 1356509251, 73347451, 1093613812, 1817085915, 1478823743, 772199781, 1126593377], [92125, 3765726, 76410027, 1026588244, 1753772075, 800121386, 1672592642, 1160950815, 210656567, 1536356710, 2052816537, 72680494, 416093690, 1591212476, 295941776, 1124342196, 629276861, 1099416015, 137309979, 1951653015, 1586032312], [58590, 2353057, 46998532, 622709353, 1897073314, 1617324504, 1272957642, 273132525, 436042347, 625509334, 357801798, 152799326, 1096485809, 1704550623, 77584438, 129864629, 1073044527, 875558076, 1857970285], [35127, 1387848, 27334209, 357945420, 1375739107, 1836145060, 1080762875, 2115784386, 1588123795, 921107887, 706998173, 1646055250, 1224263624, 648746270, 510907136, 1876710863, 2017391608], [19495, 759210, 1080136054, 1257283249, 803784396, 709397585, 670042903, 1931650080, 978604745, 2065117203, 1652561029, 789247734, 835954499, 1998592512, 1885214290], [1065362950, 374755, 1072594934, 93647824, 911457274, 725208919, 1659762562, 1693555027, 890802193, 1839373151, 887521332, 149980976, 888747205], [1065357379, 1065512410, 3070977, 39831324, 390530712, 953786912, 1239710265, 1224674397, 991606787, 142490795, 2100845700], [1065354599, 52932, 1029087, 13537268, 135430585, 1097775000, 1106057730, 1680836264, 252134307], [1065353491, 1065363887, 212584, 2892550, 30225405, 258607944, 1886117751], [], [1]],
    [[2130694894, 1419981548, 1410193142, 1277922710, 661339773, 775113536, 2027755619, 1707077407, 150846836, 626457880, 1221489583, 526786856, 2109067809, 1895040126, 1483105030, 950054697, 626133135, 818289654, 1691975974, 830521751, 55589190, 1812323197, 2022727256, 1224057612, 45076143], [2130698480, 2130375437, 2123877083, 759104846, 2036983735, 188047046, 321077280, 1761210416, 1367023262, 612574331, 1052749366, 686373980, 1210653429, 1313960003, 792437855, 1225312695, 634254170, 435363849, 402216577, 1558612797, 1100957454, 1205339416, 1378276121], [2130701159, 852067062, 1274051337, 225339982, 832102480, 1708024079, 798188529, 1683707840, 1564718343, 601333709, 1331041621, 666926881, 292949704, 327333142, 1895094463, 1269186990, 1103136725, 846077330, 1137335065, 1778372215, 1151979296], [1278420525, 568054467, 1843937051, 1385010353, 359294575, 1779606970, 1381200339, 2078121894, 838983223, 671808232, 1656318032, 583346660, 756757313, 834758621, 1767270372, 189260733, 235770774, 1097063424, 1097860964], [852280588, 1278345409, 2129160469, 2110444485, 1931994541, 291437919, 114109664, 1358811595, 264992009, 1282477196, 21290817, 1066350609, 785909818, 1057417924, 556529134, 1415811201, 1248132949], [2130705341, 2130663876, 2129876878, 699449530, 1315247137, 1309466468, 1764557160, 1560461254, 801283984, 1194447218, 640783394, 495102758, 1293177013, 763898663, 1621213817], [2130705894, 1420450172, 1420068567, 136831587, 91153711, 1021931186, 944886905, 294043827, 311657537, 1092640798, 837629365, 2032313044, 412520032], [2130706206, 852273868, 1278255397, 1702372439, 2109126043, 1249342243, 567196276, 313069999, 625948280, 1822186591, 211382760], [1278423786, 1278421021, 426085817, 709501899, 1413091276, 365982931, 12885893, 527851767, 2075556821], [852282559, 568187826, 1420459790, 1420317824, 2129093269, 1690649215, 323818375], [], [0, 1]],
    [[456580276, 710249301, 1014912315, 714259771, 1563414045, 339065122, 158824052, 959746020, 358603636, 436785589, 251474938, 1079745134, 1814733437, 634867337, 1736028641, 639283476, 1679894048, 876185344, 1542724127, 652501386, 1579025145, 2005691826, 1925208249, 1283866247, 1503841707], [1674126707, 456589266, 1826511975, 307008530, 26623080, 924876571, 1431203400, 1115866751, 434862482, 2109363465, 1134339279, 1686682076, 287467, 1411863370, 496603235, 480298419, 1678243963, 1994514700, 457252500, 852144164, 1281878527, 1094859375, 794411199], [1217546681, 1826325840, 1217669079, 1422117890, 726734026, 131420580, 1577212649, 812102464, 641919660, 301286542, 1995531069, 1318222674, 1785315927, 180072928, 1800603108, 125433661, 1686916479, 365197356, 478139508, 131512388, 835518316], [93, 710239212, 710310092, 711224956, 1430270092, 1497770196, 1926277350, 1402085266, 1628604283, 1917728030, 1819573675, 375457792, 116592030, 1550204508, 2034011402, 1814910676, 1354892943, 2096118876, 1055844503], [55, 2174, 42865, 562280, 918680377, 1362271229, 890537900, 350031204, 1915762902, 589505635, 1045787781, 2043175298, 2024913399, 437608364, 345945762, 303049095, 642342361], [30, 1170, 760989415, 1877348193, 1169720652, 479298658, 1264064198, 1535197776, 1882319857, 840153244, 1693881482, 2044245247, 881743962, 1201165425, 472329440], [1978513131, 1623395943, 862439764, 1927924523, 1320403019, 1329958019, 782052786, 708507991, 161787098, 1972117772, 150322399, 1389517720, 90569257], [456579956, 1065353450, 304391167, 59228, 1522518380, 714895196, 31099647, 1396167527, 899192611, 1279821764, 1183630649], [1674126485, 1521933241, 1826321265, 1724877081, 710432756, 1618026, 11182277, 979984549, 1568978171], [152193317, 1471202075, 1927782297, 710239441, 42160, 367200, 2725083], [], [0, 0, 1]],
    [[1065358249, 1420683952, 1424936497, 1482329362, 637128325, 944114428, 1053621117, 1372292318, 1151218811, 1992701098, 2077496874, 1504891253, 1519685683, 1949216117, 1638609304, 576378955, 154792260, 1909632291, 532923859, 1104423595, 640431156, 931291359, 1702384583, 2093518637, 2073044375], [1065356644, 1065495589, 2933355, 39986109, 405818919, 430353681, 509677540, 211932856, 133621111, 1258777067, 758521995, 1282788669, 353114414, 1297547554, 683561397, 966900633, 1040346440, 572821158, 404354436, 64426821, 1999320106, 384340181, 1264375369], [2241, 91422, 1852959, 735123975, 1669759237, 1986216848, 1747471860, 1996648721, 294833955, 1709981894, 1708594176, 1173302841, 272039820, 711272527, 1381777623, 1454386602, 964452631, 1709451871, 247913784, 1614338083, 1038431363], [1393, 1420526827, 1421586606, 1435263822, 856783091, 1867160795, 1897526922, 1168973004, 798480191, 311701224, 223136831, 1707009673, 110910053, 455266075, 1531576240, 198822544, 72249877, 589669181, 1715382605], [812, 32074, 632345, 8298640, 81557600, 2060569258, 2046300609, 1986132350, 1696467388, 666897986, 147623150, 106784551, 979174788, 281012963, 1236158576, 402254726, 309615440], [435, 16965, 1065684504, 1779908010, 397408318, 1396868758, 745170293, 749626529, 1615289964, 2104295938, 54537111, 241800051, 1707685380, 1854033172, 948592467], [1065353424, 1420478977, 355273633, 1422501306, 1440397026, 1577527552, 324223164, 1586450454, 1213488239, 1023871151, 271977245, 194876891, 1094006446], [1065353300, 1065356436, 62719, 822679, 8167055, 1485846909, 438882234, 405900865, 70557035, 332689774, 1190676639], [1065353242, 990, 19549, 710497051, 1423135932, 22019046, 153392785, 924465848, 643850519], [1065353221, 355117917, 1420474582, 1420521502, 542045, 4764879, 35717493], [], [], [1]]
  ]
private theorem cell_53_15 : (CJ0.blockMatrix source 53 ((15 : ℤ)-28)).rank ≤ 160 :=
  Fast.cell (z := matrix_53_15) (Fast.bands [(25, 25, 1), (26, 26, 2), (27, 27, 3), (28, 28, 4), (29, 29, 5), (30, 30, 6), (31, 31, 7), (32, 32, 8), (33, 33, 9), (34, 34, 10), (35, 35, 11), (36, 36, 12), (37, 37, 13), (38, 38, 13), (39, 39, 13), (40, 40, 13), (41, 42, 12), (42, 44, 10), (43, 46, 8), (44, 48, 6), (45, 50, 4), (46, 52, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_53_16 : CJ1.Block where
  bank := .leftLow
  cap := 154
  free := [(11, 0), (11, 1)]
  vectors := [
    [[2130706368, 2130703474, 2130640308, 2129739398, 2120296748, 2042749718, 1523233952, 735474571, 1626953442, 658012283, 1604528366, 1152008530, 1786391796, 1602267577, 892411324, 1984850082, 2031312888, 917851282, 639950890, 460415789, 120785726, 1429572273, 1556895466, 136457186], [2130706374, 2130703803, 2130648878, 2129882093, 2122015058, 2058771647, 1644039098, 1494419626, 1425852986, 287725241, 1281568944, 1114234922, 645066271, 68930378, 619467196, 1653989947, 119446268, 1235847456, 1268295251, 2065520113, 725331844, 1752184271], [2130706380, 2130704120, 2130656867, 2130011123, 2123524874, 2072469254, 1744630589, 2110418878, 378829870, 2031771986, 1353099028, 1032335593, 445146809, 33802943, 2102337562, 454292570, 635343273, 67757050, 1466770718, 1075210020], [2130706386, 2130704425, 2130664293, 2130127309, 2124844458, 2084106817, 1827808929, 475954633, 772926315, 380964775, 1822610786, 1761154406, 1226391801, 936443984, 553534045, 1415758243, 805481320, 1405045173], [2130706392, 2130704718, 2130671174, 2130231448, 2125991023, 2093926235, 1896063843, 872467191, 608640234, 316968968, 1811473924, 64571542, 1458622164, 1310052757, 1060303684, 53631881], [2130706398, 2130704999, 2130677528, 2130324313, 2126980763, 2102148293, 1951600311, 1186464953, 2126171184, 292859174, 1853091899, 122599987, 1852410171, 773485529], [2130706404, 2130705268, 2130683373, 2130406653, 2127828883, 2108973891, 1996363133, 1432669613, 1154929681, 778562773, 1899079428, 1440797034], [2130706410, 2130705525, 2130688727, 2130479193, 2128549629, 2114585237, 2032060067, 1623601601, 2031177001, 18876564], [2130706416, 2130705770, 2130693608, 2130542634, 2129156318, 2119147004, 2060183582, 1769845988], [2130706422, 2130706003, 2130698034, 2130597653, 2129661368, 2122807451], [2130706428, 2130706224, 2130702023, 2130644903], [1]],
    [[1775588696, 1065353300, 1775590561, 1065380529, 1065647329, 1067839068, 1082525718, 1165042933, 1561571604, 374690985, 750314143, 510995320, 514011460, 785495732, 1238421369, 1469179191, 861496040, 1307169245, 467200942, 2101184205, 340173777, 1492688489, 546379904, 1378223717], [1420470957, 710235552, 1065354844, 23320, 245960, 2036265, 1079131943, 78347720, 381945135, 200169733, 18446529, 931489239, 115951346, 220728260, 904987578, 615361040, 1141092588, 1692769013, 1149286705, 1523130033, 1051140540, 57320659], [1065353218, 1065353282, 710236882, 710255186, 1065556843, 356769376, 1431421536, 61010378, 2066984680, 855971879, 169402809, 194098719, 1023269463, 1908638701, 433876308, 925833161, 365868586, 572277191, 1575781093, 1650516327], [710235479, 57, 1775589891, 1420487410, 1065519820, 1421795556, 718845382, 47029788, 930433590, 1607139984, 18295722, 282488822, 1735511652, 1889575942, 396085337, 1553017715, 70896572, 619418115], [355117740, 1775588743, 1065354221, 1775602231, 1420605367, 1048411, 1427158151, 746081682, 1230033427, 1013026733, 1956088143, 1874386649, 1569282910, 328584018, 1910995304, 952504750], [1, 41, 1775589521, 710246411, 106600, 711052389, 715356364, 26978328, 121777175, 477741225, 581261539, 1476783593, 1616998741, 1456789705], [1775588695, 1065353250, 710236141, 710244101, 82745, 710859976, 3856658, 20014410, 1154298534, 2118811455, 1162115240, 2060074546], [1420470956, 710235504, 1065353730, 1420477542, 1775651144, 466089, 1068200015, 14604122, 1129440454, 1664287290], [1065353217, 1065353236, 1775589071, 1775593498, 1065398560, 1065690305, 1067402813, 1075804366], [710235478, 13, 1775588947, 3256, 31080, 233359], [355117739, 1775588701, 141, 1925], [0, 1]]
  ]
private theorem cell_53_16 : (CJ0.blockMatrix source 53 ((16 : ℤ)-28)).rank ≤ 154 :=
  Fast.cell (z := matrix_53_16) (Fast.bands [(25, 25, 1), (26, 26, 2), (27, 27, 3), (28, 28, 4), (29, 29, 5), (30, 30, 6), (31, 31, 7), (32, 32, 8), (33, 33, 9), (34, 34, 10), (35, 35, 11), (36, 36, 12), (37, 37, 13), (38, 38, 13), (39, 39, 13), (40, 40, 13), (41, 41, 13), (42, 43, 11), (43, 45, 9), (44, 47, 7), (45, 49, 5), (46, 51, 3), (47, 53, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_53 (u : ℕ) : ℕ :=
  match u with
  | 14 => 162
  | 15 => 160
  | 16 => 154
  | u => nominal 53 u

private theorem bound_53 (u : ℕ) :
    (CJ0.blockMatrix source 53 ((u : ℤ)-28)).rank ≤ allowance_53 u := by
  unfold allowance_53
  split
  · exact cell_53_14
  · exact cell_53_15
  · exact cell_53_16
  · exact (block_rank_le 53 _).trans (rank_le_nominal 53 _)

theorem grade_53 : (∑ u ∈ Finset.range (93-53), (CJ0.blockMatrix source 53 ((u : ℤ)-28)).rank) ≤ 2968 := by
  refine (Finset.sum_le_sum fun u _ => bound_53 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_53)]
  decide +kernel

private def matrix_54_14 : CJ1.Block where
  bank := .rightLow
  cap := 157
  free := [(21, 3), (22, 3), (23, 2), (24, 2), (25, 1), (26, 1), (27, 0), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 2130706432, 2130706432], [0, 0, 0, 2130706425, 2130706430, 4], [0, 0, 0, 2130706405, 20, 30, 2130706427], [0, 0, 2130706377, 140, 48, 2130706363, 4], [0, 0, 2130706363, 378, 2130706237, 2130706173, 75, 2130706432], [0, 2130706377, 574, 2130705425, 2130706237, 440, 2130706394], [0, 2130706405, 532, 2130704417, 1176, 980, 2130706061, 8], [2130706425, 300, 2130704193, 3864, 0, 2130705061, 160], [2130706432, 95, 2130704981, 5460, 2130702317, 2130704669, 980, 2130706405], [13, 2130705917, 4180, 2130698033, 1764, 2352, 2130706069], [0, 2130706355, 1694, 2130698513, 8232, 1176, 2130704921, 56], [0, 286, 2130702693, 10296, 2130701729, 2130704249, 504], [0, 0, 2130705718, 5841, 2130697193, 840, 1386, 2130706363], [0, 0, 1287, 2130699833, 5544, 840, 2130705999], [0, 0, 0, 2130704717, 5412, 2130704453, 2130705733, 56], [0, 0, 0, 1716, 2130703265, 220, 224], [0, 0, 0, 2130705146, 1265, 132, 2130706405], [0, 0, 0, 715, 2130706125, 2130706373], [0, 0, 0, 2130706147, 30, 8], [0, 0, 0, 78, 4], [0, 0, 0, 2130706420, 2130706432], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 2130706420, 2130706419], [0, 0, 0, 2130706329, 2130706385, 56], [0, 0, 0, 2130706069, 224, 435, 2130706349], [0, 0, 2130705705, 1736, 840, 2130705433, 56], [0, 0, 2130705523, 4788, 2130704473, 2130702513, 1065, 2130706419], [0, 2130705705, 7336, 2130694337, 2130702121, 6440, 2130705881], [0, 2130706069, 6832, 2130681359, 11760, 15680, 2130701057, 113], [2130706329, 3864, 2130678153, 45696, 7056, 2130685657, 2296], [2130706420, 1226, 2130687953, 67200, 2130663509, 2130674681, 14504, 2130706033], [168, 2130699833, 52360, 2130607313, 7056, 37632, 2130701113], [0, 2130705432, 21428, 2130609413, 89376, 31164, 2130683249, 812], [0, 3640, 2130659793, 121968, 2130666449, 2130667457, 7560], [0, 0, 2130697424, 71478, 2130602945, 2130699713, 22554, 2130705397], [0, 0, 16016, 2130627761, 55440, 21000, 2130699657], [0, 0, 0, 2130685412, 62040, 2130692573, 2130693553, 854], [0, 0, 0, 20592, 2130672377, 2130703353, 3752], [0, 0, 0, 2130691418, 11990, 3696, 2130705985], [0, 0, 0, 8008, 2130704409, 2130705257], [0, 0, 0, 2130703430, 2130706229, 140], [0, 0, 0, 728, 160], [0, 0, 0, 2130706342, 2130706411], [], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 2130706423, 2130706422], [0, 0, 0, 2130706353, 2130706393, 43], [0, 0, 0, 2130706153, 155, 340, 2130706370], [0, 0, 2130705873, 1280, 705, 2130705673, 41], [0, 0, 2130705733, 3570, 2130705193, 2130703383, 790, 2130706423], [0, 2130705873, 5488, 2130697823, 2130702673, 4850, 2130706033], [0, 2130706153, 5110, 2130688289, 7350, 12200, 2130702488, 80], [2130706353, 2880, 2130685923, 31584, 7350, 2130690913, 1645], [2130706423, 905, 2130693113, 47040, 2130679385, 2130681443, 10520, 2130706153], [120, 2130701768, 36400, 2130640073, 0, 27930, 2130702673], [2130706432, 2130705773, 14465, 2130641633, 55860, 25872, 2130689843, 560], [13, 2200, 2130676458, 77760, 2130685853, 2130677537, 5250], [0, 2130706355, 2130701483, 43560, 2130644273, 2130697193, 15876, 2130705733], [0, 286, 7920, 2130661223, 30240, 15960, 2130701841], [0, 0, 2130705718, 2130697193, 33330, 2130701033, 2130697543, 560], [0, 0, 1287, 7920, 2130689603, 2130703233, 2450], [0, 0, 2130704717, 2130701483, 5225, 2520, 2130706153], [0, 0, 1716, 2200, 2130705828, 2130705713], [0, 0, 2130705146, 2130705773, 2130706238, 80], [0, 0, 715, 120, 85], [0, 0, 2130706147, 2130706423, 2130706423], [0, 0, 78], [0, 0, 2130706420], [0, 0, 1]],
    [[0, 0, 0, 0, 2130706293, 2130706270], [0, 0, 0, 2130705313, 2130705793, 638], [0, 0, 0, 2130702513, 1855, 5160, 2130705497], [0, 0, 2130698593, 17200, 11760, 2130694993, 610], [0, 0, 2130696633, 48930, 2130694113, 2130659008, 11860, 2130706284], [0, 2130698593, 75824, 2130594293, 2130638673, 74200, 2130700433], [0, 2130702513, 70910, 2130461489, 73500, 196000, 2130646478, 1200], [2130705313, 40080, 2130425593, 405888, 161700, 2130463953, 24920], [2130706293, 12625, 2130522593, 630210, 2130412433, 2130283073, 162400, 2130702198], [1680, 2130641663, 496400, 2129852993, 2130579425, 449820, 2130648753], [2130706420, 2130697193, 199540, 2129838833, 649740, 489216, 2130444773, 8560], [168, 30800, 2130296683, 1009440, 2130577073, 2130217217, 81900], [0, 2130705432, 2130637133, 587565, 2129947073, 2130444773, 258552, 2130695583], [0, 3640, 110880, 2130109133, 312480, 299040, 2130633073], [0, 0, 2130697424, 2130577073, 425040, 3600, 2130553623, 8848], [0, 0, 16016, 110880, 2130506453, 2130622033, 40600], [0, 0, 2130685412, 2130637133, 50875, 48480, 2130701883], [0, 0, 20592, 30800, 1430, 2130693713], [0, 0, 2130691418, 2130697193, 2130700733, 1360], [0, 0, 8008, 1680, 1730], [0, 0, 2130703430, 2130706293, 2130706248], [0, 0, 728], [0, 0, 2130706342], [], [0, 0, 1]],
    [[0, 0, 0, 0, 2130706378, 2130706367], [0, 0, 0, 2130705993, 2130706158, 252], [0, 0, 0, 2130704893, 605, 2079, 2130706072], [0, 0, 2130703353, 6380, 5060, 2130701956, 230], [0, 0, 2130702583, 18480, 2130703408, 2130687403, 4532, 2130706378], [0, 2130703353, 28798, 2130666833, 2130676678, 28820, 2130704189], [0, 2130704893, 26950, 2130617267, 18150, 78650, 2130683718, 440], [2130705993, 15180, 2130603561, 138138, 75900, 2130612823, 9240], [2130706378, 4730, 2130639443, 220836, 2130625583, 2130535163, 60995, 2130704893], [605, 2130683333, 173470, 2130425537, 2130625583, 172920, 2130685258], [2130706422, 2130703408, 67595, 2130417353, 187572, 203742, 2130609083, 3080], [132, 9075, 2130574983, 316800, 0, 2130518399, 29700], [2130706432, 2130705707, 2130688283, 177705, 2130489293, 2130584465, 95172, 2130702583], [13, 2420, 25410, 2130537473, 69300, 116424, 2130680253], [0, 2130706355, 2130700988, 2130681023, 110550, 21780, 2130650839, 3080], [0, 286, 8712, 18150, 2130660893, 2130671013, 14168], [0, 2130705718, 2130696269, 2130697358, 7700, 17490, 2130704893], [0, 1287, 8712, 3025, 2860, 2130702143], [0, 2130704717, 2130700988, 2130705828, 2130704288, 440], [0, 1716, 2420, 55, 550], [0, 2130705146, 2130705707, 0, 2130706378], [0, 715, 132], [0, 2130706147, 2130706422], [0, 78], [0, 2130706420], [0, 1]],
    [[0, 0, 0, 0, 2130705608, 2130705399], [0, 0, 0, 2130699833, 2130701923, 3958], [0, 0, 0, 2130683333, 7590, 33132, 2130700749], [0, 0, 2130660233, 92400, 84920, 2130635351, 3630], [0, 0, 2130648683, 272580, 2130684488, 2130398213, 71929, 2130705563], [0, 2130660233, 427812, 2130150053, 2130188993, 462880, 2130670793], [0, 2130683333, 401940, 2129407289, 138600, 1299375, 2130342663, 6996], [2130699833, 227040, 2129187377, 1915452, 1409100, 2129181833, 147840], [2130705608, 70950, 2129709503, 3200736, 2129865593, 2127795833, 987525, 2130681793], [9130, 2130360263, 2559480, 2126799761, 2128927733, 2869020, 2130364553], [2130706279, 2130660453, 1010460, 2126505863, 2263800, 3628548, 2129107913, 49665], [1848, 139150, 2128751183, 4466880, 672672, 2127501077, 485100], [2130706420, 2130696269, 2130425108, 2618550, 2127865133, 2128307729, 1593438, 2130643733], [168, 33880, 399300, 2128261133, 609840, 2075304, 2130272153], [0, 2130705432, 2130630203, 2130299873, 1540440, 641520, 2129748245, 50820], [0, 3640, 121968, 297660, 2130134213, 2130014753, 240240], [0, 2130697424, 2130564137, 2130552158, 41250, 316470, 2130680561], [0, 16016, 121968, 54450, 77550, 2130631193], [0, 2130685412, 2130630203, 2130694333, 2130663533, 7590], [0, 20592, 33880, 1430, 10230], [0, 2130691418, 2130696269, 2130706378, 2130705443], [0, 8008, 1848], [0, 2130703430, 2130706279], [0, 728], [0, 2130706342], [], [0, 1]],
    [[0, 0, 0, 0, 2130706213, 2130706147], [0, 0, 0, 2130704673, 2130705113, 1066], [0, 0, 0, 2130700273, 1430, 9108, 2130704938], [0, 0, 2130694113, 22880, 24750, 2130687457, 935], [0, 0, 2130691033, 69300, 2420, 2130622107, 18768, 2130706213], [0, 2130694113, 109648, 2130577733, 2130554193, 122738, 2130697313], [0, 2130700273, 103180, 2130390425, 2130697358, 355080, 2130612185, 1760], [2130704673, 58080, 2130332829, 422400, 428175, 2130304273, 37576], [2130706213, 17930, 2130462233, 745668, 2130620633, 2129907503, 254100, 2130700273], [2200, 2130623603, 598048, 2129873909, 2130112433, 754050, 2130620193], [2130706367, 2130696533, 228635, 2129778209, 355740, 1011912, 2130298058, 12320], [726, 26400, 2130289038, 912384, 355740, 2129864801, 121275], [2130706421, 2130702803, 2130660233, 524700, 2130214865, 2130005117, 403920, 2130691033], [144, 10890, 55440, 2130252353, 0, 547932, 2130599073], [2130706432, 2130705641, 2130684653, 2130660233, 255090, 226512, 2130465577, 12320], [13, 2640, 30492, 26400, 2130636143, 2130518817, 58520], [2130706355, 2130700493, 2130675941, 2130696533, 2130690703, 78936, 2130700273], [286, 9504, 21780, 2200, 24310, 2130688481], [2130705718, 2130695345, 2130695543, 2130706213, 2130695708, 1760], [1287, 9504, 3630, 0, 2365], [2130704717, 2130700493, 2130705707, 0, 2130706213], [1716, 2640, 66], [2130705146, 2130705641], [715, 144], [2130706147, 2130706421], [78], [2130706420], [1]],
    [[0, 0, 0, 0, 2130702913, 2130701703], [0, 0, 0, 2130678273, 2130683993, 17696], [0, 0, 0, 2130607873, 17930, 152592, 2130681532], [0, 0, 2130509313, 355520, 427020, 2130388729, 15620], [0, 0, 2130460033, 1094940, 116600, 2129277225, 314592, 2130702748], [0, 2130509313, 1743280, 2128766033, 2128027713, 2072708, 2130553313], [0, 2130607873, 1646260, 2125761185, 2130123158, 6097520, 2129115767, 29600], [2130678273, 929280, 2124786057, 6278448, 7761600, 2123847713, 634480], [2130702913, 287870, 2126807153, 11631312, 2130521633, 2116752878, 4323000, 2130602329], [35640, 2129373233, 9495904, 2118274937, 2119341233, 13019160, 2129240353], [2130705443, 2130543633, 3683405, 2116155809, 4010160, 18110400, 2123689808, 209440], [10956, 442200, 2123994453, 13863168, 7826280, 2115933521, 2079000], [2130706265, 2130651257, 2129914433, 8378865, 2124016673, 2117635529, 7029792, 2130442708], [2016, 166980, 979440, 2123583713, 2129420225, 9851688, 2128846113], [2130706420, 2130695345, 2130368843, 2129856353, 3811170, 4599936, 2126439709, 212960], [168, 36960, 479160, 514800, 2129878793, 2127197697, 1028720], [2130705432, 2130623273, 2130218561, 2130495233, 2130240913, 1435632, 2130598633], [3640, 133056, 357192, 55000, 491920, 2130384353], [2130697424, 2130551201, 2130521303, 2130698513, 2130502658, 31328], [16016, 133056, 65340, 440, 43780], [2130685412, 2130623273, 2130691913, 0, 2130702418], [20592, 36960, 1716], [2130691418, 2130695345, 2130706367], [8008, 2016], [2130703430, 2130706265], [728], [2130706342], [], [1]]
  ]
private theorem cell_54_14 : (CJ0.blockMatrix source 54 ((14 : ℤ)-28)).rank ≤ 157 :=
  Fast.cell (z := matrix_54_14) (Fast.bands [(0, 30, 25), (1, 31, 23), (2, 32, 21), (3, 33, 19), (4, 34, 17), (5, 35, 15), (6, 36, 13), (7, 37, 11), (8, 38, 9), (9, 39, 7), (10, 40, 5), (11, 41, 3), (12, 42, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_54_15 : CJ1.Block where
  bank := .leftLow
  cap := 152
  free := [(10, 2), (10, 3), (11, 0), (11, 1)]
  vectors := [
    [[1631029723, 1494050238, 538681720, 57252414, 866047350, 845815531, 1086648853, 394444421, 202382515, 1451729245, 307496414, 804942285, 741548531, 379304343, 830523985, 710966573, 1106381023, 520180908, 2094766335, 1635788430, 1344849600, 492701390, 1185918929, 1531946621], [2036922443, 1429136364, 92467448, 1617029469, 1027303969, 2005966112, 73576272, 418165503, 791218221, 965084190, 332286589, 831284873, 131656440, 1839086811, 66527919, 491369227, 31159484, 1530198903, 638977344, 700859013, 1424561903, 938451232], [1402218726, 1592221789, 30712677, 1458091293, 1043900110, 350946327, 178851525, 954800124, 1901021481, 134972909, 1501743576, 1697586277, 606404163, 1940809991, 585978710, 1478655068, 787530906, 1393503531, 370721792, 1461828037], [1857625005, 843682958, 1722071338, 1101208377, 1984030351, 981557018, 1277516249, 1540436746, 1237941535, 1245618905, 573105069, 866840590, 274403857, 762437096, 2096912045, 1828384859, 2123632771, 1616921344], [1272434847, 174602749, 291618740, 2123794546, 1695336049, 2094188134, 665797529, 142289871, 232884034, 328772207, 109612483, 1591972542, 1921847455, 734160240, 1006855770, 1114391244], [1777354685, 576064040, 1666503034, 1650926298, 2094169966, 1378356728, 981654882, 423074831, 45950418, 1628877130, 2120962704, 1025014257, 1762077875, 465411809], [1241678086, 908443276, 1268880883, 630600741, 845914340, 1306014351, 1278080925, 1812198347, 1548951838, 1022796392, 1743097242, 210783861], [1796111483, 32116902, 1061568926, 1455461365, 1527655329, 1073846092, 664575405, 1946891690, 749023549, 89250820], [1309948443, 1068874229, 1025218046, 1323110948, 1789791601, 1312499307, 2011273435, 963618696], [1913895399, 748385269, 1289019803, 511369493, 2130705730, 801138554], [1477245918, 61732900, 1]],
    [[1077270913, 2092063043, 270410533, 1877654623, 1382660355, 2103334774, 1686530087, 1464673024, 104880000, 200245385, 934100684, 57052436, 1551547755, 720394538, 217016044, 1774351079, 995590794, 1732810863, 1984837273, 605656690, 452414341, 1286616107, 484892322, 1500686369], [573672826, 137220786, 938333520, 2074271835, 112873355, 1725325732, 839816282, 1359733858, 1262318866, 1628911193, 1759108496, 566969798, 766237854, 321094440, 932071082, 401204568, 579019775, 135258846, 631097266, 1767020639, 1491458978, 1796192891], [1778292525, 621409426, 1888842477, 1674620330, 983697918, 334484711, 1433131954, 1443135867, 735912325, 200910043, 1398767760, 1839680189, 966461677, 1785243222, 1512092094, 1471516808, 816895442, 425862453, 1501683819, 1344802120], [429717144, 550682038, 309585899, 1658342434, 639981614, 1313682101, 2121287647, 2114198070, 1907356347, 1603161021, 648736987, 1060850872, 430943914, 484990874, 142452722, 1519843483, 2006982433, 1591261398], [789359549, 1192504563, 1506812564, 1634693459, 711772421, 1980530930, 1991263164, 984435654, 65841576, 1357619559, 469676424, 1449766893, 1228129980, 1439333587, 1132987723, 28035520], [726513307, 1683636509, 1859720069, 1936721740, 1741092413, 958051597, 1086361275, 1704826423, 2071094692, 1722099878, 1964467122, 1212458119, 1160928721, 1727479670], [241178418, 1160837384, 1604693428, 1454035806, 1424913908, 2126103967, 852312312, 1595153447, 466524120, 218541060, 1171546163, 602679690], [1464061315, 891573129, 573892206, 1857690850, 1435750942, 588077652, 1125031079, 182735106, 2015544868, 1151925254], [133749132, 12603252, 325956952, 1171543034, 1512801739, 8524292, 1887816152, 484643689], [511654735, 1922100127, 2015302766, 127842392, 74, 2011387567], [467071691, 1495410396, 0, 1]],
    [[980125198, 170467270, 213309282, 429619894, 250550084, 403590443, 558638478, 720795322, 114866141, 317479929, 478805219, 481971809, 2119764869, 49536902, 1495088780, 475754787, 1199235124, 896561802, 1912661994, 1307955303, 800683887, 1820652183, 1329291596, 1421418057], [195, 852291180, 1704752422, 428820178, 1306766682, 1514992161, 1196247389, 1303680566, 1358676166, 316483817, 1736890213, 1185133449, 2047156350, 861921745, 467283712, 789821818, 1746998508, 343396182, 670838690, 263677032, 2062303429, 487062764], [1832407688, 170463247, 143706, 1706583532, 489741659, 1621171438, 396043962, 1524575004, 1784511901, 149381856, 1822686900, 2039252221, 806790599, 885091574, 1796778940, 1849961492, 160997106, 164055323, 1400434821, 1144791688], [85228378, 340918148, 2045585428, 938991293, 1719711346, 1230454732, 1411935091, 1779753039, 1272807302, 451325852, 1215124600, 815059363, 1743550688, 306535709, 1532705483, 2036877472, 1677293095, 1742432227], [1150581564, 1448884127, 1832484796, 427191022, 1289011175, 766354768, 1067567175, 1991867657, 219501600, 1143208085, 2043144484, 1564192189, 1702311127, 2031123004, 1978692520, 867140996], [767054380, 1448882995, 1704618262, 1279135874, 433241683, 1505039557, 1304171423, 2030119182, 1192744639, 1118575633, 1506442308, 869850297, 1243614099, 1495689929], [1065353259, 426142996, 1704599357, 852736834, 430641832, 461597939, 231070476, 480489, 369673377, 970684837, 312819968, 776793190], [2045478201, 596598807, 1704585124, 852547118, 1536733975, 1128763688, 1329857284, 764002122, 1991334188, 398449460], [1576722773, 2045478672, 1406276118, 511501543, 1492827602, 181273660, 541891022, 677053608], [1789793408, 596597969, 340916406, 426188062, 501165, 1879412084], [553983673, 596597808], [1]],
    [[2028026669, 286528997, 261766131, 219065449, 1660949819, 1849473643, 2062907287, 722551357, 1560796465, 739215124, 694036884, 1319472820, 695185310, 1621315916, 1636785057, 817711211, 741196368, 1805090062, 1566550844, 1016008282, 2027497153, 186868371, 1562916703, 610751717], [669650588, 620948501, 206977885, 1193123713, 1874261279, 1868678504, 467903190, 1550379269, 1533016844, 449547005, 1913630949, 551146922, 1001802340, 2046748403, 568433260, 1370181844, 1377716372, 1034350239, 1749748980, 1110093561, 1656222887, 774832774], [1715523061, 245944218, 142043217, 511315086, 843193890, 756731433, 1997141686, 722663694, 2096474685, 2042091502, 259401142, 2099174695, 307746361, 1657090933, 958850588, 1459127980, 1792712454, 359259407, 1871510379, 1235036204], [904231222, 471596218, 698868795, 1119290907, 1079147088, 712600143, 1620024931, 881010734, 711732265, 743557615, 1285679842, 1105900014, 283824587, 136085092, 906534596, 299823216, 1490387332, 241748008], [366481504, 477278138, 2019907580, 340884291, 170167258, 1224983120, 53065323, 1756926326, 832686065, 9576750, 1179020257, 208687831, 952251529, 1180713890, 1154144875, 1429176548], [102273907, 1573070048, 1627452393, 2057633950, 888613253, 1287433684, 825207465, 1649259574, 1806223007, 1041605138, 725056393, 1939262111, 1142073551, 310012854], [111608431, 807639152, 815755214, 1189124385, 1964182965, 1618354165, 845914518, 1986077770, 618412923, 2075195452, 1496454954, 1033058147], [394485076, 1621771953, 389614316, 133922573, 1482897443, 1141475653, 1717811021, 161550657, 2126833011, 908133927], [950903842, 1064135655, 664374265, 1772743891, 127803960, 1158796678, 2120128488, 1666061174], [1780864729, 444810328, 1465925920, 340911607, 2130691596, 818064114], [753661304, 1073876042], [0, 1]]
  ]
private theorem cell_54_15 : (CJ0.blockMatrix source 54 ((15 : ℤ)-28)).rank ≤ 152 :=
  Fast.cell (z := matrix_54_15) (Fast.bands [(26, 26, 1), (27, 27, 2), (28, 28, 3), (29, 29, 4), (30, 30, 5), (31, 31, 6), (32, 32, 7), (33, 33, 8), (34, 34, 9), (35, 35, 10), (36, 36, 11), (37, 37, 12), (38, 38, 13), (39, 39, 13), (40, 40, 13), (41, 41, 13), (42, 43, 12), (43, 45, 10), (44, 47, 8), (45, 49, 6), (46, 51, 4), (47, 53, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_54 (u : ℕ) : ℕ :=
  match u with
  | 14 => 157
  | 15 => 152
  | u => nominal 54 u

private theorem bound_54 (u : ℕ) :
    (CJ0.blockMatrix source 54 ((u : ℤ)-28)).rank ≤ allowance_54 u := by
  unfold allowance_54
  split
  · exact cell_54_14
  · exact cell_54_15
  · exact (block_rank_le 54 _).trans (rank_le_nominal 54 _)

theorem grade_54 : (∑ u ∈ Finset.range (93-54), (CJ0.blockMatrix source 54 ((u : ℤ)-28)).rank) ≤ 2801 := by
  refine (Finset.sum_le_sum fun u _ => bound_54 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_54)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_55_13 : CJ1.Block where
  bank := .rightLow
  cap := 153
  free := [(22, 3), (24, 2), (26, 1), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 2130706432], [0, 0, 0, 0, 2130706424, 4], [0, 0, 0, 2130706397, 45, 2130706427], [0, 0, 0, 2130706349, 216, 2130706343, 4], [0, 0, 2130706307, 588, 2130705893, 90, 2130706432], [0, 0, 2130706307, 1008, 2130704669, 720, 2130706388], [0, 2130706349, 1134, 2130702905, 2940, 2130705893, 9], [0, 2130706397, 840, 2130701897, 7056, 2130703493, 216], [2130706424, 396, 2130702653, 10584, 2130697613, 1764, 2130706397], [2130706432, 108, 2130704453, 10080, 2130690557, 7056, 2130705845], [13, 2130705839, 5940, 2130688793, 15876, 2130702905, 84], [0, 2130706355, 1980, 2130694553, 21168, 2130695849, 1008], [0, 286, 2130701978, 16632, 2130688793, 4536, 2130706307], [0, 0, 2130705718, 7128, 2130689801, 10080, 2130705299], [0, 0, 1287, 2130698117, 11880, 2130702653, 126], [0, 0, 0, 2130704717, 7128, 2130700493, 840], [0, 0, 0, 1716, 2130701978, 1980, 2130706349], [0, 0, 0, 2130705146, 1980, 2130706037], [0, 0, 0, 715, 2130705839, 36], [0, 0, 0, 2130706147, 108], [0, 0, 0, 78, 2130706424], [0, 0, 0, 2130706420], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 2130706423], [0, 0, 0, 0, 2130706343, 39], [0, 0, 0, 2130706073, 440, 2130706376], [0, 0, 0, 2130705593, 2115, 2130705573, 37], [0, 0, 2130705173, 5760, 2130701258, 840, 2130706424], [0, 0, 2130705173, 9870, 2130689513, 6750, 2130706023], [0, 2130705593, 11088, 2130672623, 27600, 2130701483, 80], [0, 2130706073, 8190, 2130663089, 66150, 2130679433, 1935], [2130706343, 3840, 2130670523, 98784, 2130625583, 15840, 2130706118], [2130706423, 1035, 2130687833, 93240, 2130561785, 63210, 2130701273], [120, 2130700988, 54000, 2130547673, 141120, 2130675563, 720], [2130706432, 2130705773, 17325, 2130602033, 185220, 2130614705, 8610], [13, 2200, 2130669308, 141120, 2130556493, 38304, 2130705383], [0, 2130706355, 2130701483, 56430, 2130570353, 83160, 2130697109], [0, 286, 7920, 2130644063, 93600, 2130676193, 1008], [0, 0, 2130705718, 2130697193, 50490, 2130661433, 6510], [0, 0, 1287, 7920, 2130676733, 14400, 2130705803], [0, 0, 2130704717, 2130701483, 12375, 2130703673], [0, 0, 1716, 2200, 2130702968, 240], [0, 0, 2130705146, 2130705773, 585], [0, 0, 715, 120, 2130706388], [0, 0, 2130706147, 2130706423], [0, 0, 78], [0, 0, 2130706420], [0, 0, 1]],
    [[0, 0, 0, 0, 2130706378], [0, 0, 0, 0, 2130705938, 209], [0, 0, 0, 2130704453, 2365, 2130706135], [0, 0, 0, 2130701813, 11385, 2130701912, 189], [0, 0, 2130699503, 31020, 2130679153, 4323, 2130706388], [0, 0, 2130699503, 53130, 2130617168, 34870, 2130704365], [0, 2130701813, 59598, 2130528233, 142725, 2130681353, 396], [0, 2130704453, 43890, 2130478667, 341550, 2130569483, 9625], [2130705938, 20460, 2130518861, 507738, 2130297233, 78870, 2130704893], [2130706378, 5445, 2130610403, 474936, 2129978783, 313830, 2130681188], [605, 2130679043, 270270, 2129917337, 695310, 2130555953, 3465], [2130706422, 2130703408, 83325, 2130199553, 899052, 2130263375, 41250], [132, 9075, 2130535658, 665280, 2129994953, 181566, 2130701483], [2130706432, 2130705707, 2130688283, 248490, 2130082733, 386232, 2130663005], [13, 2420, 25410, 2130443093, 417780, 2130568757, 4620], [0, 2130706355, 2130700988, 2130681023, 204930, 2130510413, 29106], [0, 286, 8712, 18150, 2130590108, 61380, 2130703661], [0, 2130705718, 2130696269, 2130697358, 47025, 2130694883], [0, 1287, 8712, 3025, 2130693563, 990], [0, 2130704717, 2130700988, 2130705828, 2145], [0, 1716, 2420, 55, 2130706268], [0, 2130705146, 2130705707], [0, 715, 132], [0, 2130706147, 2130706422], [0, 78], [0, 2130706420], [0, 1]],
    [[0, 0, 0, 0, 2130706213], [0, 0, 0, 0, 2130704453, 814], [0, 0, 0, 2130698513, 9240, 2130705299], [0, 0, 0, 2130687953, 44550, 2130689141, 705], [0, 0, 2130678713, 121440, 2130601823, 16224, 2130706268], [0, 0, 2130678713, 207900, 2130363893, 131274, 2130698801], [0, 2130687953, 232848, 2130023333, 537680, 2130613571, 1440], [0, 2130698513, 170940, 2129836025, 1284525, 2130199113, 35112], [2130704453, 79200, 2129994029, 1900800, 2129194208, 287760, 2130700889], [2130706213, 20790, 2130346073, 1762068, 2128033433, 1141470, 2130615573], [2200, 2130606443, 985248, 2127841109, 2510640, 2130166883, 12320], [2130706367, 2130696533, 291555, 2128907009, 3201660, 2129131145, 146025], [726, 26400, 2130131738, 2306304, 2128216253, 636768, 2130689108], [2130706421, 2130702803, 2130660233, 807840, 2128588625, 1331484, 2130555953], [144, 10890, 55440, 2129874833, 1393920, 2130237965, 15840], [2130706432, 2130705641, 2130684653, 2130660233, 632610, 2130061745, 97944], [13, 2640, 30492, 26400, 2130353003, 199584, 2130697193], [2130706355, 2130700493, 2130675941, 2130696533, 141570, 2130669209], [286, 9504, 21780, 2200, 2130667823, 3168], [2130705718, 2130695345, 2130695543, 2130706213, 6435], [1287, 9504, 3630, 0, 2130705938], [2130704717, 2130700493, 2130705707], [1716, 2640, 66], [2130705146, 2130705641], [715, 144], [2130706147, 2130706421], [78], [2130706420], [1]]
  ]
private theorem cell_55_13 : (CJ0.blockMatrix source 55 ((13 : ℤ)-28)).rank ≤ 153 :=
  Fast.cell (z := matrix_55_13) (Fast.bands [(0, 31, 25), (1, 32, 23), (2, 33, 21), (3, 34, 19), (4, 35, 17), (5, 36, 15), (6, 37, 13), (7, 38, 11), (8, 39, 9), (9, 40, 7), (10, 41, 5), (11, 42, 3), (12, 43, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_55_14 : CJ1.Block where
  bank := .leftLow
  cap := 150
  free := [(10, 0), (10, 1), (10, 2), (10, 3), (11, 0), (11, 1)]
  vectors := [
    [[1724824652, 911677367, 1032384214, 277899405, 231906366, 2111350324, 910174727, 952736727, 82867231, 26869574, 183371826, 770708863, 1332378160, 351299193, 1373916952, 744284678, 1223693713, 1240189071, 1805659260, 592833524, 1458452652, 1905599470, 1109946925, 1158720594], [684845059, 1368641238, 1117448241, 567358206, 184278231, 1140689826, 486194668, 307821136, 1417793322, 901350175, 2015101255, 1124252664, 2072481337, 1213700792, 256893031, 480923668, 1024001284, 751676223, 621243968, 483591554, 1792908824, 851681952], [1826301573, 1825529076, 1809337908, 1585533744, 1420972202, 1970257580, 1291795950, 1220598850, 877361277, 1731351882, 1867561157, 728569000, 1869084013, 2105485843, 2103591703, 1789563634, 1922010390, 450230495, 843996458, 734571494], [1420458075, 2130157409, 2119104474, 548134737, 1739611862, 1023397023, 540620266, 83874579, 924337671, 368857669, 991243073, 280091588, 675840145, 1783930179, 1024552449, 297042329, 909319566, 744417909], [2130697745, 2130342210, 1362155597, 656354649, 1055434812, 1870479570, 301633695, 1899760840, 2064616529, 1711261561, 1013371849, 1105979921, 1619916791, 489441029, 727021198, 1194298964], [228284464, 1673898897, 223609938, 2066801943, 413607848, 1098835332, 1652156510, 528304217, 1192753998, 1609560779, 1972398835, 1088417012, 1369583095, 750855610], [507307845, 608642333, 1823651765, 1384253291, 1762384573, 1574771775, 212851293, 1604882421, 649578259, 1614157147, 1867415389, 1781845211], [1369738202, 913093259, 2129353392, 1807936174, 1562314393, 895577599, 292103033, 1585167900, 473522538, 2094772077], [1217545849, 304358995, 1673561948, 1970744377, 1136601908, 841897264, 235484382, 1652271444], [583407533, 760959172, 228134682, 1824102173, 1269348451, 543302933], [1]],
    [[1420473687, 122936, 154927077, 1714185132, 130816219, 999808074, 1658313333, 555979607, 93385052, 882824474, 2123451261, 909745033, 1828406784, 1234436290, 1959268798, 1773720147, 203219803, 546131074, 1987326325, 459610670, 1718914932, 69831379, 1287301537, 1684516054], [1750225198, 1065444074, 382468432, 332993822, 1599568507, 611136014, 37881153, 1304785985, 1277523182, 1485737100, 1203258567, 1924751762, 582283605, 231146463, 147136045, 39738923, 1907346581, 787112715, 914284223, 607625505, 746327468, 92558727], [1521934669, 608838457, 610173676, 628638088, 818119732, 226316390, 1395010946, 753064126, 257787181, 1083593447, 926396233, 2097379169, 743673016, 1584424594, 451892404, 961752185, 99080965, 2070667495, 550756230, 454048594], [1420472013, 45096, 953445, 723566181, 1280119529, 1144583804, 703724986, 475709417, 57680303, 1825410334, 1284158991, 744197120, 549935795, 273094337, 237324604, 467205509, 136168403, 1528977575], [710, 29783, 457200656, 1682697340, 88209333, 721544363, 622530053, 415668266, 1872322439, 1509785470, 733297637, 2025185993, 1355377928, 577279878, 1985696305, 1575037013], [76097106, 760985091, 685251039, 613985708, 2031770204, 433388655, 1858297559, 1275108441, 1699359701, 920679048, 1224293180, 1225327556, 734651470, 510442627], [202924681, 1826330374, 913375834, 2032182483, 29958290, 1765870515, 1346012321, 1613966042, 33005236, 141258121, 2111040322, 276657184], [1065353348, 5334, 1217655189, 610254778, 1308842141, 1646919436, 1617647957, 1369915881, 603035606, 14513117], [1217546587, 2186, 1978557991, 1370360613, 1832822148, 1272461579, 2062621607, 989724237], [1344374311, 1674127060, 76108831, 608948451, 1143384918, 1691602775], [0, 1]],
    [[1572664124, 456573291, 1293495113, 226119878, 1193965103, 101709434, 1380490557, 1055545346, 705283186, 139624898, 997017074, 912591280, 1006435633, 876242483, 336499844, 1082932384, 560009229, 1295322007, 1118723430, 716359260, 243308377, 743730481, 2124764038, 90509344], [38048218, 684865014, 1940357476, 1976966308, 401984018, 849115358, 581399693, 294219397, 1335840713, 662942653, 2045368103, 1668980870, 1975229340, 366492094, 1695155925, 526028426, 1783387609, 1830997502, 2019636492, 1709308815, 225178192, 1683255760], [2130706352, 1826316285, 1826244276, 1825248039, 1815018681, 1731880417, 413992248, 1514461053, 163058631, 1636304363, 639946334, 1119400819, 852811499, 411627920, 2118523790, 280343158, 841101859, 352717752, 1500917660, 945724734], [355117682, 2130704009, 1065301941, 709518080, 487159573, 2069001089, 999199167, 1818259807, 2104944016, 434190944, 1990499452, 825505322, 390055570, 783633045, 1533515791, 1537135274, 1613613485, 2076755695], [2130706395, 2130704838, 1902383189, 227830117, 1060614851, 1026543047, 802290349, 1679520879, 940143339, 425751415, 1308015770, 276982347, 1755973687, 410390198, 461664517, 1659696], [2092658080, 380482305, 1940444444, 912881242, 834211283, 1042103039, 1440891431, 1530510365, 1985085933, 1486603942, 1504766266, 756880069, 137016340, 507024308], [1268277625, 1978512556, 152181850, 1268121252, 2129108048, 291339174, 1129051726, 705412640, 619697868, 1416728127, 1096536576, 1849255894], [684869918, 1521932886, 760960852, 1826241384, 417724295, 1363077607, 639051222, 187104132, 1702337733, 776629086], [1369739847, 152193203, 76094313, 1445803888, 1217203005, 1519017022, 207562497, 862846337], [88779434, 1293643162, 1027304260, 760957469, 1559879885, 227364564], [0, 0, 1]],
    [[1674126487, 760966760, 1750227073, 1598087452, 626359, 5385105, 570821102, 1218175973, 1492228898, 2063028462, 60216413, 1172325156, 609727219, 725313039, 613737027, 608675037, 725176320, 1658159345, 1772480618, 753845645, 648891384, 396310503, 843848645, 1477241384], [722918257, 1141450005, 1864370974, 1065394238, 1864807132, 536396162, 1357677845, 762708211, 979158236, 888081290, 624821889, 906729442, 371776303, 284151418, 1081213832, 193380352, 35403988, 226868767, 290972078, 1566492835, 1741448881, 509788090], [913159902, 93, 1999, 28380, 299409, 2503589, 1082632616, 253401228, 513235745, 156678524, 539988600, 247405448, 1117160985, 1020782472, 462666392, 1153465263, 1015326884, 1896031007, 2055959627, 1482377652], [1065353218, 64, 1065354571, 18963, 266535873, 1633656, 11163316, 64802591, 858636356, 1441811371, 1410031198, 834816897, 1171950101, 1181569351, 1435071661, 1965486439, 1134398224, 519526286], [1, 42, 532677485, 1598041955, 1065478339, 1066379221, 1072315980, 1105541683, 201182982, 886163135, 1874024784, 1015021089, 1412861589, 1599228815, 1763670202, 133016447], [799014913, 1445836534, 342435497, 608780599, 380558449, 1065966884, 536830677, 23950355, 157931936, 1974148716, 1652650557, 1192133620, 702483621, 193903795], [152193317, 1978513131, 1369740150, 1674130586, 42025, 343785, 2336620, 1839869020, 1438025805, 759717316, 1044712138, 1037193693], [1141449875, 1826319807, 152193466, 2050, 1864389301, 1065528463, 533885241, 1985639578, 1977029763, 1991603837], [456579950, 1674126486, 532676669, 1598030674, 8987, 76627, 1598576583, 1753568392], [1179498204, 532676609, 1864368145, 1065353453, 1331694180, 1598054217], [0, 0, 0, 1]],
    [[710230701, 2130491823, 1821553229, 843364742, 1981398543, 1094618015, 1339550279, 908599472, 155113335, 1358101510, 1083675092, 394170449, 433294832, 1713028088, 2073785044, 580448304, 697734903, 77563704, 625082486, 1130601671, 1974353436, 1705781551, 1010889280, 428584813], [760963031, 2130549728, 1366318986, 1472650477, 1146946097, 1621398019, 595744193, 664051022, 128897472, 152899410, 1929320583, 1249837546, 218020238, 1529448809, 1921986927, 986567017, 1385944791, 827206300, 1670039643, 230739545, 1280305311, 36950159], [1217543976, 913049073, 910779969, 879388737, 556895709, 63766862, 722803424, 1657743156, 1816741760, 1909336677, 1438718905, 403514855, 1233272873, 30652320, 965892491, 339014399, 740730658, 520790039, 718186091, 2091623976], [710233710, 2130631097, 2129112933, 1398162718, 1745977787, 206026949, 323479533, 105514528, 1621572654, 1258410451, 716823057, 395964430, 229925264, 1125796470, 56919141, 225994634, 1546117249, 767626837], [2130705273, 2130657745, 1216530147, 899088214, 1985371435, 936757815, 401278658, 1998049657, 434554899, 1441224963, 798786865, 1636322822, 1248277882, 351955591, 7765159, 227682792], [1978512406, 608743833, 760358330, 904801837, 218506036, 1427329703, 1613622394, 1254308845, 1698712180, 1467740703, 1857038565, 601574734, 1973951296, 1930787384], [1014621716, 608757048, 304053257, 1618823530, 2083681893, 831003664, 98152031, 423134972, 415258488, 530061155, 239324560, 1827919317], [2130706243, 2130698649, 1826159396, 910944837, 1651093214, 1025478698, 1404361884, 1498474295, 472557501, 799447166], [1826319728, 2130703467, 304324514, 1521055796, 599387614, 1745387226, 328911162, 1252324679], [862428778, 913159204, 1978497912, 912933259, 1975923193, 889009614], [], [1]],
    [[1978513246, 1674132307, 837192591, 1904310665, 933738312, 2003231364, 568699761, 2125974464, 149316323, 1282969782, 301712682, 1221197188, 1332355503, 389351966, 278921972, 843389325, 1601764000, 1740493901, 709677255, 2124270375, 1431287969, 994978200, 1661506997, 109086391], [2092658200, 1445840750, 190334255, 153527812, 1726455420, 1262498430, 1417192164, 1064001883, 1161019999, 1311921209, 947277916, 1272954227, 23359033, 268796870, 2107934780, 297108557, 793643898, 1347107605, 139809979, 1234835142, 1665684614, 1156078390], [69, 304389624, 304450874, 305298614, 314013332, 384973738, 1622479814, 74133458, 1406993695, 1570698708, 1079595875, 717059919, 233132437, 815257876, 246980709, 1190234569, 280717115, 1068789306, 1738541974, 1793571660], [1065353264, 2025, 1065396072, 600409, 1642342602, 51908095, 355658805, 2071195319, 335233434, 1690113181, 195015707, 2105374909, 1873136322, 1171833248, 679810911, 418469356, 1562950065, 667345225], [31, 1302, 228317181, 1902793584, 1069253899, 1097449882, 1284062530, 202835270, 2118961706, 858845815, 745140445, 811103252, 1044948366, 1412302024, 636973986, 630782929], [38048348, 1750223923, 190257825, 1217769296, 1295937222, 1084186464, 660937062, 439926166, 1506320488, 1656500328, 1239955245, 1058147976, 288638852, 2004275059], [152193327, 152193743, 1978521906, 152314252, 1248245, 1836616979, 983770425, 1326373257, 1036639631, 134805598, 2072383064, 790808013], [1445836513, 608773468, 1369744023, 304444589, 1712780898, 766048520, 1481346419, 1886245937, 151182830, 175648992], [760966585, 1978513191, 2054611355, 684892483, 913403640, 610894318, 1917852455, 1237701396], [1331691521, 837063258, 1103401915, 1369745487, 570790695, 1903040282], [], [0, 1]]
  ]
private theorem cell_55_14 : (CJ0.blockMatrix source 55 ((14 : ℤ)-28)).rank ≤ 150 :=
  Fast.cell (z := matrix_55_14) (Fast.bands [(27, 27, 1), (28, 28, 2), (29, 29, 3), (30, 30, 4), (31, 31, 5), (32, 32, 6), (33, 33, 7), (34, 34, 8), (35, 35, 9), (36, 36, 10), (37, 37, 11), (38, 38, 12), (39, 39, 13), (40, 40, 13), (41, 41, 13), (42, 43, 12), (43, 45, 11), (44, 47, 9), (45, 49, 7), (46, 51, 5), (47, 53, 3), (48, 55, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_55_15 : CJ1.Block where
  bank := .leftLow
  cap := 143
  free := [(11, 0)]
  vectors := [
    [[1, 48, 1128, 17296, 194580, 1712304, 12271512, 73629072, 377348994, 1677106640, 148596597, 1288136038, 1485928612, 1164670326, 780969382, 207679215, 561507533, 54269976, 1513935914, 1941855352, 1111125114, 1481500152, 1818204732], [1, 47, 1081, 16215, 178365, 1533939, 10737573, 62891499, 314457495, 1362649145, 916653885, 371482153, 1114446459, 50223867, 730745515, 1607640133, 1084573833, 1100402576, 413533338, 1528322014, 1713509533], [1, 46, 1035, 15180, 163185, 1370754, 9366819, 53524680, 260932815, 1101716330, 1945643988, 556544598, 557901861, 1623028439, 1238423509, 369216624, 715357209, 385045367, 28487971], [1, 45, 990, 14190, 148995, 1221759, 8145060, 45379620, 215553195, 886163135, 1059480853, 1627770178, 1060838116, 562190323, 676233186, 1823689871, 1022373771], [1, 44, 946, 13244, 135751, 1086008, 7059052, 38320568, 177232627, 708930508, 350550345, 1277219833, 1914324716, 778572040, 2028367579], [1, 43, 903, 12341, 123410, 962598, 6096454, 32224114, 145008513, 563921995, 1917334783, 1490591483, 423733233], [1, 42, 861, 11480, 111930, 850668, 5245786, 26978328, 118030185, 445891810, 1471442973], [1, 41, 820, 10660, 101270, 749398, 4496388, 22481940, 95548245], [1, 40, 780, 9880, 91390, 658008, 3838380], [1, 39, 741, 9139, 82251], [1, 38, 703], [1]]
  ]
private theorem cell_55_15 : (CJ0.blockMatrix source 55 ((15 : ℤ)-28)).rank ≤ 143 :=
  Fast.cell (z := matrix_55_15) (Fast.bands [(27, 27, 1), (28, 28, 2), (29, 29, 3), (30, 30, 4), (31, 31, 5), (32, 32, 6), (33, 33, 7), (34, 34, 8), (35, 35, 9), (36, 36, 10), (37, 37, 11), (38, 38, 12), (39, 39, 13), (40, 40, 13), (41, 41, 13), (42, 42, 13), (43, 44, 12), (44, 46, 10), (45, 48, 8), (46, 50, 6), (47, 52, 4), (48, 54, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_55 (u : ℕ) : ℕ :=
  match u with
  | 13 => 153
  | 14 => 150
  | 15 => 143
  | u => nominal 55 u

private theorem bound_55 (u : ℕ) :
    (CJ0.blockMatrix source 55 ((u : ℤ)-28)).rank ≤ allowance_55 u := by
  unfold allowance_55
  split
  · exact cell_55_13
  · exact cell_55_14
  · exact cell_55_15
  · exact (block_rank_le 55 _).trans (rank_le_nominal 55 _)

theorem grade_55 : (∑ u ∈ Finset.range (93-55), (CJ0.blockMatrix source 55 ((u : ℤ)-28)).rank) ≤ 2637 := by
  refine (Finset.sum_le_sum fun u _ => bound_55 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_55)]
  decide +kernel

private def matrix_56_13 : CJ1.Block where
  bank := .leftLow
  cap := 147
  free := [(9, 3), (9, 4), (9, 5), (10, 0), (10, 1), (10, 2), (10, 3), (11, 0), (11, 1)]
  vectors := [
    [[925784888, 1245311366, 1061810962, 97729336, 1482730086, 12352718, 717698530, 664288623, 1661886031, 225452583, 1244360510, 693421722, 1568348571, 255716731, 710513050, 616036060, 1720644828, 228520580, 1260570601, 527035422, 139062886, 1239238651, 178629751, 378543276], [2093300487, 1096541876, 1374345442, 506159604, 952050600, 1104856656, 1814796816, 745798733, 628531052, 520114481, 124944609, 1280899524, 2096721574, 1073304552, 487927499, 219516259, 1433305263, 713314625, 165056533, 133463026, 753881626, 1400878763], [952178419, 1770112386, 2012520944, 400501274, 2125898641, 427971802, 1863468644, 1699447958, 467902329, 1710725606, 568095167, 1116624134, 1109168944, 370448171, 1336652464, 975071300, 78444013, 1980663998, 962528829, 659325988], [1471545515, 1485970588, 804639574, 1962387242, 1826580044, 987589418, 1281188192, 991059575, 820666725, 1187149508, 1717011679, 924758552, 1293970940, 1650614740, 1523745913, 662219002, 1134428766, 773293618], [1130044233, 156748368, 1629614768, 1668350723, 186673105, 1236202106, 1052909170, 353527994, 628750428, 1764344079, 1773466360, 184815925, 794684158, 1860469695, 1756271745, 57164370], [1569364823, 2010293609, 1992466003, 1902487558, 389458915, 899534377, 170646134, 1165604616, 138057400, 1339384976, 621048741, 2116435164, 1897959696, 1559724210], [71419595, 1166550530, 431401728, 866176457, 1957600277, 992517767, 519822938, 762024302, 2045157678, 1076696741, 32191375, 2071662481], [211875084, 1305742953, 318719752, 449644129, 1975484146, 893100695, 1058188605, 729022094, 2047237385, 1995976638], [1206619885, 1245254642, 1532699357, 1416849961, 1091555187, 1325700563, 1799207289, 1292396169], [42471086, 1823573972, 1307549466, 1]],
    [[42170551, 374082494, 1170483030, 1020168452, 879408092, 2127848066, 848111564, 1126368845, 1643537415, 2019980596, 1592193008, 790033810, 988646704, 1605227135, 670490558, 1239759698, 1880841073, 1851800966, 1217284739, 75667146, 1483374754, 1374783786, 2040649298, 1452610923], [789492986, 322598284, 1849206793, 1266527292, 1380802488, 367619943, 2002433351, 1945329899, 727986952, 1704835411, 955140015, 551566081, 390663023, 1529066090, 1257671182, 1059670298, 341256524, 911964090, 610782642, 1466095472, 1181982520, 1336732982], [1687361617, 708525248, 1852557304, 2021504953, 1887868475, 964753132, 1689967822, 633568120, 1124140059, 119328144, 1407089144, 191486477, 2013237743, 946817116, 673256429, 768445306, 1225857861, 2044744924, 1599048507, 1984433430], [1361462118, 1013797383, 583959069, 1058635242, 1170972521, 892437283, 953084645, 2081718074, 2077300989, 81364975, 1460822985, 196159224, 1545479675, 242333624, 1735506200, 1540069307, 1933487109, 1333846287], [443325222, 1472873778, 1222809689, 1655384506, 566084063, 1972152171, 75400532, 1653706793, 1658998221, 1912564998, 684858990, 1269881252, 273002129, 1867793282, 77040379, 1554352295], [1570326721, 1566339051, 904332893, 1988313666, 749801814, 1587817386, 1752893972, 1614946805, 301027224, 1263830, 530582487, 1345701212, 144689593, 905569249], [862861734, 645210219, 333575291, 2118458502, 1080485786, 670805658, 1878754009, 1417997883, 2084347602, 1836240688, 576124921, 30882356], [708583305, 685950001, 872950352, 976479784, 1955061552, 1448311373, 1217665064, 1608125990, 641239220, 118925559], [1239576671, 522654389, 1887568205, 501969937, 1890767090, 793163499, 643518953, 1808531274], [332359262, 732772384, 479057696, 0, 1]],
    [[2076114713, 106716222, 47420651, 1027245144, 269386474, 1203262821, 448816650, 811090202, 912262286, 1090761450, 760187648, 1963516586, 203215179, 2124809627, 753720692, 5575792, 2094064718, 163974884, 1908923890, 1302840153, 1163544785, 675932735, 1579426536, 1057308146], [1668229324, 545492099, 1453530702, 239428618, 1523522478, 490607357, 1726135734, 1375362535, 909875089, 1804914892, 1845099149, 1970914744, 761630362, 737602066, 857865947, 198603880, 1727862638, 1619172472, 2063442537, 1248228469, 124735897, 1453524769], [1344562994, 1526571578, 198668173, 1779454621, 912076144, 1644828711, 1332316257, 1484898294, 691655826, 524295717, 835056362, 1107020902, 2003743790, 1839019519, 93668552, 444830306, 1865585216, 130829695, 1096551310, 1373233896], [886516123, 1898183928, 1620252887, 500495859, 2085659092, 808788486, 806930444, 1072813571, 218377673, 859096762, 1827808696, 666814710, 108929219, 1233424640, 1362837897, 913150902, 1112964052, 661881203], [455694829, 915829071, 314445435, 355268185, 1894994391, 351486174, 911608343, 1600921158, 1686868832, 1486208321, 388634363, 336860201, 1802752243, 1828672321, 99249096, 951403510], [593910948, 602661858, 1363176398, 2097157432, 1452964639, 64072808, 2110739020, 2075453004, 663182923, 581162347, 1434856337, 771667046, 1492802833, 813433448], [92475601, 1717757046, 388719813, 378021264, 461459307, 1946851607, 180292020, 1272897426, 1695673275, 1607825669, 1878195245, 776582991], [253612060, 1855080708, 1271948904, 373236678, 2116042552, 306185467, 1267731924, 678460421, 1845651698, 1156434560], [629042882, 2065287375, 1220961789, 143370800, 1549018510, 120963690, 601154615, 1608566545], [1150696342, 693278580, 719150854, 0, 0, 1]],
    [[39604019, 198900808, 1879812183, 1384047079, 1187268630, 230876738, 297564201, 2018965006, 1763465269, 1618413582, 356906583, 519434744, 940418185, 1099776565, 724665730, 1042953789, 626964034, 566330255, 1382816120, 784477342, 1182640860, 1678975830, 222516264, 979497734], [1402215177, 504081449, 2095889918, 2104580812, 341159421, 730976025, 313101669, 473059987, 590280101, 1478818738, 430407756, 1300674431, 1953235484, 1520845611, 798537253, 428911914, 1658038636, 756992635, 2029674946, 248631199, 749570684, 1307551308], [1204261241, 1610337025, 1524308845, 1992573941, 965968202, 2110484587, 1214147971, 1505270196, 1148099879, 868611947, 1387509848, 1964697454, 787310886, 456794247, 767181752, 1445866833, 2080559201, 1986301517, 131606523, 279501643], [961612206, 865893907, 868211810, 522993234, 1401808564, 1996179786, 1880066331, 1800786329, 78999430, 687330952, 794037636, 1352217884, 1952056697, 801905193, 1818813621, 2018924890, 1099575538, 715480320], [2059984782, 1655325120, 1418846787, 1312345769, 346540080, 1390614842, 316661020, 53951625, 1855087383, 599716751, 1181093195, 726084845, 512348672, 1517001142, 56801219, 121476255], [1493529528, 1266078170, 1678495893, 1654705603, 535096449, 2124332967, 294503077, 62351736, 1356752133, 55829658, 134555306, 1006156984, 21798993, 38509761], [387656584, 62067201, 553930860, 777126889, 246101843, 943045863, 1433677294, 187582680, 578357594, 851407234, 1952783195, 996533471], [1868329238, 3732987, 728275665, 1539918354, 1888246169, 263186384, 1928137306, 1474203735, 639680748, 490573711], [408531761, 1037396491, 1557744153, 1614318381, 279086317, 1888736422, 1863906125, 79336961], [1004627304, 1746025290, 669610550], [1]],
    [[435358605, 1426962593, 368681325, 836413376, 1493824090, 1186292159, 128543089, 560556801, 275259158, 565374473, 1474054786, 1681424347, 886094410, 1797947976, 28279899, 1830345018, 1792966117, 1968327448, 1725608490, 1690531961, 1246773444, 2088784566, 340019445, 515246181], [818802444, 1811904436, 2021928786, 1757631420, 284756189, 1835579442, 147863091, 165764371, 448273519, 1824507689, 562617380, 1870390913, 592644277, 786677119, 1739678382, 33470962, 1449591593, 503475717, 476269003, 191767365, 1248039056, 2004358350], [694751179, 96962377, 809808239, 197726749, 1703417823, 1683481748, 40827998, 214993449, 2034174699, 1455894522, 962941399, 585942710, 588197619, 259313385, 1532871406, 1954033380, 1460383054, 1410729638, 429712886, 442327185], [172244868, 1014410736, 14701719, 1113338483, 10770185, 1029292037, 1790544292, 1842409052, 1405810333, 2127943757, 952372282, 60249294, 1954726969, 23851573, 1675910073, 1306582946, 1333405008, 1308404659], [1364944665, 1938414362, 1106941710, 190350696, 2060373884, 1789730067, 477803580, 1559157712, 1672256125, 714108696, 1849443832, 486553696, 1793607619, 1211502813, 2099407265, 749095969], [1999013521, 2038281050, 461815441, 1905285821, 1225579197, 265250270, 169366804, 995762842, 1362077969, 1897514671, 542466634, 798533682, 961642807, 139918214], [1805235483, 778181793, 1230940591, 1411117843, 677521860, 411891982, 1879328075, 153949227, 482108494, 1951905227, 1852829050, 33717742], [388309261, 678283900, 2015296609, 712391498, 1384330891, 508324331, 543837316, 1978747625, 734478451, 709935926], [1488261094, 1553058382, 692627443, 1752147716, 2002605926, 491202183, 1278407793, 1833895912], [196206152, 1141706637, 614977080], [0, 1]],
    [[1778814726, 521142346, 1827530181, 995517422, 1672199218, 43891633, 810211829, 780445578, 830994654, 1414798549, 966548165, 1991151853, 1870447712, 706961052, 1249220358, 2051540214, 442941670, 1227691054, 1222008699, 909978515, 1164610480, 184438588, 1837544512, 1991953377], [226415289, 1973746357, 995030944, 1280202643, 908185477, 1377872734, 1398504944, 1483033586, 2083396089, 388671262, 1833699315, 2094721, 1475717881, 781446922, 1163135980, 544631101, 763091371, 1884852013, 697923870, 990012667, 1369345867, 1722032322], [1612448910, 251524906, 10859458, 377163327, 470423096, 1358732095, 1889411306, 311755789, 1622905414, 265595073, 916047192, 1727049934, 197381699, 345012538, 600935933, 1509535355, 1390710646, 1644310872, 998007065, 1257853185], [1223588200, 1477338170, 1023485552, 1067738106, 1246869696, 191339753, 1648014457, 676249782, 1640017261, 1093471769, 1303142326, 380182098, 148570104, 1876984012, 1375651981, 225976700, 1464239573, 691485954], [250018969, 1406791917, 158045114, 165863247, 1763068680, 264538141, 1498238109, 1061216656, 97078039, 1668117954, 836938568, 350486724, 2022211046, 301611381, 76622886, 870600781], [1524027360, 655506604, 945304639, 1694076848, 1843548928, 534600556, 139833494, 1201832979, 1936103603, 1744051002, 1997425977, 156588273, 2102448285, 1263064434], [997174117, 750028578, 1245176380, 1105401392, 1376693563, 334993874, 1644551361, 1844880079, 535878697, 2065882029, 621643567, 1003266967], [524533183, 178741277, 540325628, 266446819, 1617805073, 1169755608, 29273997, 335480350, 121611565, 2093313020], [1472572401, 1096308596, 2031392925, 2120341760, 1439024971, 1661845214, 1420446656, 658929337], [457740648, 1113173222, 1011005478], [0, 0, 1]],
    [[263993635, 1970352347, 350436458, 499630075, 1950882905, 1610767877, 1316266476, 1056258994, 1612407814, 351598772, 1774052532, 1879361018, 674731904, 708272727, 60478381, 1863732657, 1666643877, 1402617450, 1880978535, 1766841621, 1798782508, 1616439766, 1415900240, 1607062439], [990556013, 1070629745, 269637284, 1273798923, 183308809, 1344322854, 1795151141, 332745245, 1722741390, 2064214024, 2010285316, 1948506525, 1330142279, 1776444955, 174678010, 693993846, 837879478, 1890900638, 1303919246, 776906184, 878996649, 1623191128], [1116630319, 1195707503, 1276490478, 451625198, 518860845, 170203664, 601460069, 1704740650, 1799448916, 352460385, 1358858947, 1875801174, 781489898, 232255711, 1380039890, 2074708413, 1868762495, 1115244421, 1952998214, 1308355058], [929569730, 1618782597, 848817760, 375416984, 110266557, 1593723672, 2032227151, 1518462684, 511530850, 1943146712, 1750191019, 1121351360, 1068187048, 1065565883, 781287296, 99135591, 1499420938, 31962584], [1203388463, 1911107351, 1072263060, 1282724926, 2125141475, 1895162219, 602379443, 1584975804, 1581149706, 626753836, 343643598, 353227237, 1255116482, 1531814596, 909787134, 762680414], [1068055342, 1639390670, 317669909, 605590086, 1245227283, 127029949, 2122157355, 586532929, 76385554, 1150963294, 1899304464, 2109979569, 1454633782, 653650435], [140200231, 63199273, 741200162, 27037198, 1148006284, 447246944, 842703033, 356085422, 1591191054, 1204195459, 666250183, 1186962794], [653820467, 93771792, 1777303991, 1130970489, 2022061875, 400056863, 1323694375, 235147188, 62860680, 671183949], [1068161561, 1599300706, 931605478, 311519295, 547139834, 1473478141, 512389255, 35595730], [329130064, 1102333574, 1873703808], [0, 0, 0, 1]],
    [[1897551352, 1146667835, 1758274126, 326942721, 835636678, 572174637, 1490024823, 1774466815, 1983989488, 165541086, 853759890, 1557115148, 649707052, 1734650312, 677787729, 1058404303, 6850195, 536750168, 1608796050, 2007679172, 2109489221, 1410143024, 493478133, 99820177], [950785527, 1574601515, 1327346772, 1213560907, 2091523132, 1924475997, 1318356146, 1741568685, 1443401014, 652953710, 546375287, 1138966667, 1736223481, 1885238873, 736345410, 1743091852, 1879503447, 1726478407, 1481447674, 1016352699, 1383796512, 1596947527], [1437007725, 1315182252, 1129274215, 1112465275, 241287033, 689991099, 1418587464, 1527594854, 94209252, 1605724850, 1959203504, 1897456660, 767079264, 669114516, 133574994, 688190280, 1718755021, 408098038, 1519269542, 855737998], [478104946, 1382153620, 1439294734, 5118983, 1012164730, 2044720600, 1367370102, 515157340, 338160945, 2044185216, 1212689895, 1906113721, 335662595, 991200840, 557280496, 266771445, 1924833989, 1104164653], [922308312, 1786493065, 389822333, 1287250458, 1276996424, 2010163887, 644741924, 197295522, 1793327358, 2015241030, 414960436, 275039081, 168072252, 460432229, 1668649305, 657029074], [690660902, 603874924, 998760733, 558930603, 2097050890, 1279495403, 295368576, 1428148653, 605276091, 714417319, 1351970619, 1220574131, 793154871, 1946652552], [1299843484, 1564959176, 1819070410, 587105106, 1227825746, 772931069, 353376610, 291400264, 1691824685, 1803193602, 1337436636, 1572426354], [1470055216, 338615863, 1039478741, 1167987891, 233107967, 1033404202, 1168807880, 1840172931, 621956119, 512244948], [1386426512, 645039573, 1252094660, 2106391937, 1964078354, 1946497117, 598418393, 506637810], [568312609, 538973861, 2102689226], [], [1]],
    [[1103397520, 1736777919, 761747235, 1914970427, 353038532, 2109854915, 788065455, 1773283853, 1949443681, 1844363249, 584389848, 1959385876, 1362095235, 299125418, 1485932689, 2048141287, 562842607, 1281943599, 1417194336, 1635204054, 589030630, 910890390, 1367971487, 1596956868], [728024642, 456863619, 1262612710, 168471823, 1076513682, 489073666, 577776117, 1589986989, 1239203972, 1038303617, 822930740, 1677274166, 1970583644, 2046609429, 1750864541, 1126969947, 1479567200, 1511105427, 80514739, 782102484, 1344398518, 2022121897], [422373958, 1272311083, 583177307, 1150486208, 588245382, 350061623, 420989132, 647697820, 584824349, 903877479, 277661258, 645938234, 1766462141, 743145407, 1206827257, 986780387, 612402261, 1906363237, 1326399535, 579651406], [343250018, 1975512207, 46388865, 1993571062, 1216159028, 1229547526, 116328849, 103401791, 74423992, 406878636, 147442884, 1922557050, 2006356299, 1023755618, 277537382, 1995481302, 815638342, 1163041736], [656997138, 94151795, 1806023142, 2056634300, 1244541999, 2125998917, 414978744, 1135659808, 1555106985, 1341123597, 1224905253, 851496876, 362737355, 1153808186, 715505558, 1945287578], [1539499400, 1366334461, 127046873, 607446157, 1857177586, 1633775063, 439505548, 721283346, 1756628993, 1440352095, 1426603234, 309265017, 2026003879, 1361785631], [1045474219, 516527902, 508260947, 781946579, 1243340795, 379933428, 1883079311, 441355401, 594470137, 349714163, 1576647570, 84360577], [1500591642, 384221965, 595324280, 310098413, 1629198419, 1381174855, 1750600157, 45369822, 573617305, 439127858], [978648616, 1222697652, 1066764240, 634991081, 266572136, 816349435, 1999007245, 127669520], [1824394720, 651328290, 1748138531], [], [0, 1]]
  ]
private theorem cell_56_13 : (CJ0.blockMatrix source 56 ((13 : ℤ)-28)).rank ≤ 147 :=
  Fast.cell (z := matrix_56_13) (Fast.bands [(28, 28, 1), (29, 29, 2), (30, 30, 3), (31, 31, 4), (32, 32, 5), (33, 33, 6), (34, 34, 7), (35, 35, 8), (36, 36, 9), (37, 37, 10), (38, 38, 11), (39, 39, 12), (40, 40, 13), (41, 41, 13), (42, 43, 12), (43, 45, 11), (44, 47, 10), (45, 49, 8), (46, 51, 6), (47, 53, 4), (48, 55, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_56_14 : CJ1.Block where
  bank := .leftLow
  cap := 142
  free := [(10, 2), (11, 0)]
  vectors := [
    [[1991057352, 1857755957, 1366868290, 256023503, 2111665502, 334330334, 899392895, 1416374715, 1576524563, 1274919397, 2114815687, 243620623, 1704369915, 760218335, 430580352, 406471934, 552393532, 858431533, 2090869294, 2075022466, 1945180879, 195749074, 416624509], [2003752723, 450685671, 1855640072, 1838713061, 1872569010, 1991072939, 175730498, 1054382988, 1721541863, 489365916, 494651470, 13087149, 352930321, 1393245287, 1431802728, 1685650345, 27292599, 440721470, 289216573, 1278589250, 808770902], [2016448094, 1148931076, 1062179383, 1728686488, 791346281, 1950868081, 871837969, 1610721104, 2012751395, 1772085133, 688416723, 1884350902, 962665797, 1053156818, 19829812, 474204904, 1905252736, 54299095, 1616568732], [2029143465, 1821785739, 1155278769, 1741381837, 660160518, 431652912, 1815508827, 1978771025, 1883058691, 1335418733, 2003162518, 1921410765, 1625825462, 1726751120, 2026962129, 2044569441, 746228103], [2041838836, 338543227, 42317910, 1510749244, 947922031, 1087578339, 499406800, 1760740228, 1690020781, 1654794358, 989136282, 201022309, 479212891, 231135389, 153993718], [2054534207, 960616406, 2022795785, 619957361, 994471525, 1030447417, 433801525, 643472564, 1167010241, 246012066, 1625664389, 1222978439, 2055142970], [2067229578, 1557298843, 742679208, 732099789, 74056955, 2082045846, 321648870, 1929877230, 2010954365, 1611583595, 1781507939], [2079924949, 2128590538, 501467158, 1328782212, 1720223247, 643235912, 1366892836, 482558052, 121231143], [2092620320, 543785058, 1337245748, 1840828830, 1005050555, 924648965, 844260141], [2105315691, 1064295269, 1157394658, 1648282359, 1648282580], [2118011062, 1559414738, 1]],
    [[1206060238, 1969898063, 1366860394, 2050181671, 1325303149, 1555782051, 474962150, 990508238, 2004108600, 1242132276, 816507425, 2023897797, 1214165971, 1835311015, 360857393, 222552556, 541214672, 1599235023, 1257635827, 2103482153, 2031497835, 299892443, 1402670067], [321616059, 562827818, 1407063494, 1165756215, 1647152486, 1196222574, 1899771340, 745095875, 1007981878, 1277056494, 93363803, 113384361, 2041452010, 31826231, 906951568, 1865449741, 1644756004, 1608451388, 275098621, 540877354, 540394405], [1567878313, 924645931, 1286458488, 1728601273, 1687559652, 1157953925, 1713558176, 1844862348, 360176900, 762728320, 38699629, 1810883819, 1565745937, 1630282640, 951799854, 1788367714, 1950661536, 1348195408, 2123824705], [683434134, 924645969, 482419272, 844172361, 883698937, 1883234345, 1323791668, 1840927492, 527156399, 204220089, 573895518, 103064977, 1801075597, 524308319, 1407521185, 275534706, 1744005466], [1929696388, 562827932, 603026175, 1286408144, 723046914, 1643410667, 690625602, 1459914101, 765537078, 1970449265, 1072508843, 1819689519, 1792060196, 1878088147, 1625035530], [1045252209, 1969898253, 1125653093, 844198271, 321161544, 1363159458, 296800410, 503391636, 489455844, 1654742840, 1713079174, 600430559, 377777108], [160808030, 884444066, 1527673922, 844209107, 522287013, 1967154637, 303404280, 1827919660, 1522327148, 1706787013, 727234011], [1407070284, 1567878237, 1286462558, 1889470867, 1607839270, 641280868, 1353916418, 410142540, 1906129841], [522626105, 1889494333, 2010099330, 1728671183, 1004891565, 923337759, 835423209], [1768888359, 1849292354, 1045251701, 1648274403, 1648192152], [884444180, 1447272300], [1]]
  ]
private theorem cell_56_14 : (CJ0.blockMatrix source 56 ((14 : ℤ)-28)).rank ≤ 142 :=
  Fast.cell (z := matrix_56_14) (Fast.bands [(28, 28, 1), (29, 29, 2), (30, 30, 3), (31, 31, 4), (32, 32, 5), (33, 33, 6), (34, 34, 7), (35, 35, 8), (36, 36, 9), (37, 37, 10), (38, 38, 11), (39, 39, 12), (40, 40, 13), (41, 41, 13), (42, 42, 13), (43, 44, 12), (44, 46, 11), (45, 48, 9), (46, 50, 7), (47, 52, 5), (48, 54, 3), (49, 56, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_56 (u : ℕ) : ℕ :=
  match u with
  | 13 => 147
  | 14 => 142
  | u => nominal 56 u

private theorem bound_56 (u : ℕ) :
    (CJ0.blockMatrix source 56 ((u : ℤ)-28)).rank ≤ allowance_56 u := by
  unfold allowance_56
  split
  · exact cell_56_13
  · exact cell_56_14
  · exact (block_rank_le 56 _).trans (rank_le_nominal 56 _)

theorem grade_56 : (∑ u ∈ Finset.range (93-56), (CJ0.blockMatrix source 56 ((u : ℤ)-28)).rank) ≤ 2480 := by
  refine (Finset.sum_le_sum fun u _ => bound_56 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_56)]
  decide +kernel

private def matrix_57_12 : CJ1.Block where
  bank := .rightLow
  cap := 144
  free := [(20, 4), (22, 3), (24, 2), (26, 1), (28, 0)]
  vectors := [
    [[0, 0, 0, 0, 1], [0, 0, 0, 8, 2130706429], [0, 0, 0, 28, 2130706393, 6], [0, 0, 56, 2130706265, 80, 2130706429], [0, 0, 70, 2130706041, 420, 2130706353, 1], [0, 56, 2130705873, 1176, 2130705873, 40], [0, 28, 2130705929, 1960, 2130704473, 420, 2130706425], [8, 2130706153, 2016, 2130702513, 1960, 2130706265], [1, 2130706345, 1260, 2130701729, 4900, 2130705257, 28], [2130706421, 440, 2130703073, 7056, 2130702513, 392], [0, 66, 2130705113, 5880, 2130699377, 1960, 2130706377], [0, 2130706213, 2640, 2130699377, 4704, 2130705873], [0, 0, 495, 2130702737, 5880, 2130704417, 70], [0, 0, 2130705641, 3696, 2130703073, 504], [0, 0, 0, 924, 2130703793, 1260, 2130706377], [0, 0, 0, 2130705641, 1320, 2130706153], [0, 0, 0, 0, 495, 2130705993, 28], [0, 0, 0, 0, 2130706213, 88], [0, 0, 0, 0, 66, 2130706425], [0, 0, 0, 0, 2130706421], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 9], [0, 0, 0, 72, 2130706398], [0, 0, 0, 252, 2130706082, 51], [0, 0, 504, 2130704957, 684, 2130706400], [0, 0, 630, 2130702989, 3600, 2130705767, 8], [0, 504, 2130701519, 10080, 2130701753, 324], [0, 252, 2130702023, 16758, 2130690053, 3420, 2130706370], [72, 2130703997, 17136, 2130673799, 15960, 2130705101], [9, 2130705677, 10584, 2130667625, 39690, 2130697109, 216], [2130706334, 3600, 2130679217, 56448, 2130675563, 3024], [1, 495, 2130696173, 45864, 2130651749, 14994, 2130706013], [2130706421, 2130704948, 19440, 2130653513, 35280, 2130702275], [0, 66, 2970, 2130680729, 42336, 2130691817, 504], [0, 2130706213, 2130702275, 24192, 2130683249, 3528], [0, 0, 495, 4158, 2130690233, 8316, 2130706055], [0, 0, 2130705641, 2130703463, 7560, 2130704669], [0, 0, 0, 924, 1485, 2130704093, 168], [0, 0, 0, 2130705641, 2130705938, 432], [0, 0, 0, 495, 99, 2130706397], [0, 0, 0, 2130706213, 2130706424], [0, 0, 0, 66], [0, 0, 0, 2130706421], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 45], [0, 0, 0, 360, 2130706263], [0, 0, 0, 1260, 2130704723, 241], [0, 0, 2520, 2130699233, 3250, 2130706281], [0, 0, 3150, 2130689633, 17145, 2130703343, 36], [0, 2520, 2130682493, 48000, 2130684653, 1470], [0, 1260, 2130685013, 79590, 2130630233, 15570, 2130706153], [360, 2130694673, 80892, 2130555233, 72600, 2130700493], [45, 2130702833, 49350, 2130528269, 179550, 2130664913, 945], [2130705983, 16320, 2130583793, 252252, 2130569933, 13200], [10, 2025, 2130662153, 199920, 2130468293, 64890, 2130704633], [2130706323, 2130701033, 79920, 2130482993, 149940, 2130688793], [1, 550, 9450, 2130605633, 173460, 2130645701, 2100], [2130706421, 2130704783, 2130695093, 90720, 2130614033, 14364], [0, 66, 3300, 9450, 2130648113, 32340, 2130704921], [0, 2130706213, 2130701813, 2130701033, 26280, 2130699713], [0, 0, 495, 4620, 2025, 2130698513, 630], [0, 0, 2130705641, 2130703133, 2130705983, 1440], [0, 0, 924, 1650, 45, 2130706313], [0, 0, 2130705641, 2130705883], [0, 0, 495, 110], [0, 0, 2130706213, 2130706423], [0, 0, 66], [0, 0, 2130706421], [0, 0, 1]],
    [[0, 0, 0, 0, 165], [0, 0, 0, 1320, 2130705828], [0, 0, 0, 4620, 2130700328, 836], [0, 0, 9240, 2130680693, 11330, 2130705917], [0, 0, 11550, 2130646373, 59895, 2130695884, 120], [0, 9240, 2130620963, 167640, 2130631908, 4928], [0, 4620, 2130630203, 277200, 2130445898, 52305, 2130705509], [1320, 2130664853, 279972, 2130191633, 243540, 2130686798], [165, 2130693893, 168630, 2130105371, 598950, 2130569483, 3080], [2130704948, 54120, 2130300335, 831600, 2130259283, 42900], [55, 5940, 2130566183, 643566, 2129937203, 209220, 2130700658], [2130705883, 2130692573, 242880, 2130004655, 475860, 2130650333], [11, 2475, 20790, 2130410753, 533610, 2130516551, 6600], [2130706312, 2130699833, 2130685643, 258720, 2130426923, 44352], [1, 605, 11550, 13860, 2130543413, 96558, 2130701813], [2130706421, 2130704618, 2130692573, 2130700493, 72600, 2130686567], [0, 66, 3630, 11550, 1485, 2130684653, 1848], [0, 2130706213, 2130701351, 2130699833, 2130706268, 3960], [0, 495, 5082, 2475, 0, 2130706103], [0, 2130705641, 2130702803, 2130705883], [0, 924, 1815, 55], [0, 2130705641, 2130705828], [0, 495, 121], [0, 2130706213, 2130706422], [0, 66], [0, 2130706421], [0, 1]],
    [[0, 0, 0, 0, 495], [0, 0, 0, 3960, 2130704673], [0, 0, 0, 13860, 2130688613, 2376], [0, 0, 27720, 2130631193, 32340, 2130704993], [0, 0, 34650, 2130530873, 171270, 2130676865, 330], [0, 27720, 2130456953, 479160, 2130497213, 13608], [0, 13860, 2130484673, 790020, 2129975813, 144606, 2130703913], [3960, 2130586313, 792792, 2129268953, 672100, 2130652841], [495, 2130670793, 471240, 2129043233, 1643895, 2130333533, 8316], [2130702473, 146520, 2129603177, 2257200, 2129496653, 115500], [220, 13860, 2130342113, 1708476, 2128651193, 559350, 2130691033], [2130704453, 2130678713, 610632, 2128876913, 1255320, 2130557933], [66, 7920, 34650, 2129980169, 1372140, 2130210641, 17325], [2130705773, 2130687953, 2130678713, 626472, 2129994953, 114840], [12, 2970, 27720, 13860, 2130314393, 243936, 2130694553], [2130706301, 2130698513, 2130678713, 2130702473, 174240, 2130656537], [1, 660, 13860, 18480, 495, 2130654161, 4620], [2130706421, 2130704453, 2130689801, 2130698513, 0, 9504], [66, 3960, 13860, 1980, 0, 2130705641], [2130706213, 2130700889, 2130698513, 2130706213], [495, 5544, 2970], [2130705641, 2130702473, 2130705773], [924, 1980, 66], [2130705641, 2130705773], [495, 132], [2130706213, 2130706421], [66], [2130706421], [1]]
  ]
private theorem cell_57_12 : (CJ0.blockMatrix source 57 ((12 : ℤ)-28)).rank ≤ 144 :=
  Fast.cell (z := matrix_57_12) (Fast.bands [(0, 34, 24), (1, 35, 22), (2, 36, 20), (3, 37, 18), (4, 38, 16), (5, 39, 14), (6, 40, 12), (7, 41, 10), (8, 42, 8), (9, 43, 6), (10, 44, 4), (11, 45, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_57_13 : CJ1.Block where
  bank := .leftLow
  cap := 140
  free := [(10, 0), (10, 1), (10, 2), (11, 0)]
  vectors := [
    [[1293644658, 761036145, 1904043560, 1242571624, 2111021071, 1642095237, 2101725700, 203141125, 864293493, 2010181494, 59384433, 1253717172, 819603867, 1027677435, 123421503, 1713033976, 854224723, 380624682, 377508925, 1891225345, 1379104705, 1798578966, 380514902], [1445837709, 1750279069, 1599315036, 95528058, 217443150, 1311939812, 1695038153, 1808910129, 51231261, 48304290, 767748578, 1921852669, 192980012, 1618323713, 1494021157, 733052909, 1915429139, 1038289095, 375217058, 1391287544, 1408057234], [304387595, 913203889, 1827313426, 927938517, 2065232000, 1721310278, 250293673, 1433550740, 632358695, 448019865, 701833516, 1326442065, 133163043, 2025191461, 1437476163, 1219905298, 853188892, 1604270536, 1044103679], [749, 33667, 1598777961, 1456795184, 727795993, 717707512, 300511927, 1136599927, 1504087793, 797157306, 522999294, 1516155590, 154832366, 911681934, 803048354, 1700816504, 807635457], [532677171, 760991465, 685414614, 921031140, 1378095838, 1782627208, 1291020586, 2047157281, 681860168, 24187701, 1886386211, 1632084907, 626405019, 1086030279, 1203186980], [1902416861, 684887479, 1750602533, 233713416, 590341339, 1018757305, 184206363, 1504927653, 564309264, 1718976274, 497857658, 19888577, 656041596], [1978513386, 1521944771, 1826568309, 3529612, 1635407936, 314443350, 54791310, 1316660328, 163349981, 849639528, 1805300680], [760966746, 760973537, 837211708, 686980949, 1848780039, 1407909539, 574457036, 798053662, 1764506491], [380483374, 152196839, 1598105671, 609868888, 1077269114, 1625622602, 1813713940], [837063270, 1445837739, 1293670582, 380901048, 1374616459], [1]],
    [[380483215, 1978509482, 684784894, 607465090, 898272106, 475100204, 231397025, 245661399, 2130182505, 1122149747, 1138137787, 1535433235, 350452636, 1319541511, 1439757249, 1871628366, 1301984055, 218270483, 354575885, 1583591921, 1264203503, 1930206133, 1895809589], [2054609712, 1141446955, 1597962705, 1901401253, 2119340799, 1725874824, 1933647235, 1835112904, 1232078075, 799502765, 290989494, 652504486, 1233708101, 2001855472, 1482335246, 1360589888, 1163115869, 374724093, 1639923886, 1530166029, 1955799048], [1217546483, 1521930872, 913108049, 1521161546, 676363839, 1143472904, 1447907764, 1960471681, 1391869183, 1075874609, 268183603, 247025541, 1197790336, 324429326, 1576544877, 1953143243, 2060295172, 2106805355, 176710875], [2130706394, 2130704679, 1597990822, 2054038032, 298171814, 859745091, 1220107200, 400932634, 1095786603, 385276985, 196530758, 1441543531, 1664509385, 1652800068, 516826965, 1461449449, 249791347], [532676579, 1978511822, 76068296, 1521522868, 376076131, 1027879555, 270129326, 573254603, 1231714220, 905996935, 1853160082, 518750745, 979206236, 1835426836, 1146865701], [684869904, 76095747, 1141430150, 1445554101, 529669156, 507286323, 888530487, 935117456, 999246009, 1769102897, 1842494283, 1022675090, 1647449728], [456579936, 1826319199, 913147006, 2130522866, 1596081392, 2114280193, 2016321968, 2064112963, 1122155104, 766567330, 1197911267], [1978513108, 1978512758, 1750215460, 75987017, 911989262, 598821319, 82206343, 1865404771, 133545993], [989256554, 1674126303, 1598025917, 304329789, 1064731394, 1820884847, 1026005252], [1750223140, 2054609713, 380481890, 989234831, 151936913], [0, 1]],
    [[1902416460, 1369739943, 1293645373, 913193473, 304768844, 916592847, 1851654579, 157960044, 1914388453, 37423968, 1881034271, 2028882257, 355654323, 1567033417, 1232984185, 56531225, 866101730, 1161429522, 1645702426, 1474709940, 438629046, 520490570, 1055903536], [1750223143, 1445836583, 1598031547, 989282618, 291870, 611353768, 551431688, 1865432917, 1827835121, 699411022, 2111614400, 588047766, 1913568028, 150671601, 1029891213, 422205922, 1669140071, 1753061264, 68609204, 928353314, 709877947], [1826319801, 1217546592, 304387964, 1217566346, 1293861712, 1828223697, 1383384447, 387074804, 1878096089, 1674114931, 410497707, 1656174906, 1781718054, 2041696286, 1927669502, 1225226929, 1627398409, 684024413, 296851894], [1, 45, 1598030826, 1750237828, 1522092910, 305760428, 1607755296, 590928332, 301076325, 1362649145, 514911371, 449993639, 845726619, 2102632120, 1121034106, 158181881, 276229678], [532676609, 1369739883, 380484020, 1217557079, 1902529826, 1066317900, 539439917, 40143510, 1499319116, 1074966280, 849341179, 2035304311, 1437100800, 799641225, 1023044791], [1293643192, 380483315, 1445837015, 837070507, 532754062, 533331122, 1069914979, 1396674586, 1887533326, 232350305, 517269245, 529101015, 810009400], [152193317, 608773282, 304386965, 4730, 1598080101, 424350, 2957617, 930633315, 1611058000, 93329591, 1568115315], [1369739850, 1369739859, 228290173, 380486125, 304416944, 913417948, 762782933, 771806090, 816769970], [684869925, 1978513121, 1598029926, 1521934645, 1065369434, 608915221, 1066381354], [228289975, 1750223143, 1902416495, 684870502, 760973411], [0, 0, 1]],
    [[1750223208, 152196472, 1445910269, 1523067687, 1230462959, 1638020521, 1770912552, 1095958274, 95758470, 993292441, 1759392575, 837888683, 1738790926, 1361000954, 1501831424, 1581324437, 1966499108, 431552852, 1575764491, 1887302148, 219441833, 65084271, 971375468], [76096712, 989259056, 532734008, 229158540, 9735486, 390588353, 95177110, 1812724362, 1984787494, 1906886927, 48747773, 538509770, 1150449817, 1589905834, 779167936, 38538948, 1267745991, 29213791, 1400414520, 842244986, 397266820], [913159942, 608775194, 1217590112, 609422734, 1453012964, 975853842, 603033841, 1830021912, 479666721, 1121628324, 921411049, 125876216, 1927912284, 191853227, 899421267, 708366015, 924337696, 674315103, 496040411], [32, 1440, 532708688, 76568351, 1831468224, 1262018804, 849143762, 1373834677, 1392621238, 425534437, 2127896460, 1424888472, 1283369526, 1800044879, 1875424174, 1307731727, 681017554], [1598029848, 152194348, 2054632467, 609103375, 1753793092, 1095943309, 1814150265, 1293319170, 1736379476, 2084296792, 671160695, 1451130659, 1059629387, 140772811, 2076125410], [1445836524, 2054610472, 989271773, 685089896, 1600398254, 1618261572, 1207966694, 1003986137, 206976721, 723898608, 670081767, 1842556530, 1571185424], [1674126493, 304387067, 1217555987, 136912, 534156083, 12699258, 89998649, 2062306993, 364069049, 804132017, 1661300219], [152193322, 152193553, 380488516, 2054686698, 1218392861, 1529333110, 2031912064, 173875106, 1562134901], [1141449877, 456580051, 532678958, 1826356144, 1065772499, 308221520, 1094209609], [380483292, 76096682, 1750223803, 1141461722, 1978668250], [], [1]]
  ]
private theorem cell_57_13 : (CJ0.blockMatrix source 57 ((13 : ℤ)-28)).rank ≤ 140 :=
  Fast.cell (z := matrix_57_13) (Fast.bands [(29, 29, 1), (30, 30, 2), (31, 31, 3), (32, 32, 4), (33, 33, 5), (34, 34, 6), (35, 35, 7), (36, 36, 8), (37, 37, 9), (38, 38, 10), (39, 39, 11), (40, 40, 12), (41, 41, 13), (42, 42, 13), (43, 44, 12), (44, 46, 11), (45, 48, 10), (46, 50, 8), (47, 52, 6), (48, 54, 4), (49, 56, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_57 (u : ℕ) : ℕ :=
  match u with
  | 12 => 144
  | 13 => 140
  | u => nominal 57 u

private theorem bound_57 (u : ℕ) :
    (CJ0.blockMatrix source 57 ((u : ℤ)-28)).rank ≤ allowance_57 u := by
  unfold allowance_57
  split
  · exact cell_57_12
  · exact cell_57_13
  · exact (block_rank_le 57 _).trans (rank_le_nominal 57 _)

theorem grade_57 : (∑ u ∈ Finset.range (93-57), (CJ0.blockMatrix source 57 ((u : ℤ)-28)).rank) ≤ 2326 := by
  refine (Finset.sum_le_sum fun u _ => bound_57 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_57)]
  decide +kernel

private def matrix_58_12 : CJ1.Block where
  bank := .leftLow
  cap := 138
  free := [(9, 3), (9, 4), (10, 0), (10, 1), (10, 2), (11, 0)]
  vectors := [
    [[1187951046, 1022036948, 59796435, 1267023442, 1498016346, 1377681099, 1363323312, 1328401296, 1205205186, 754141749, 1614875707, 1929349257, 1455154720, 1193834416, 1254210749, 1963961644, 1385919292, 747628044, 654772764, 1933238449, 1828955977, 558369413, 1104240174], [1193791958, 1670538382, 1521434095, 2049809583, 1605853233, 564559750, 1852477558, 1849962392, 1895699583, 763757324, 2081295917, 259028251, 1207780253, 985054618, 1805068066, 650182642, 850748942, 1652022478, 364938071, 793537212, 1200402814], [512657304, 144465221, 1057787583, 960544991, 2099771397, 121970133, 313779534, 1544349834, 1083731493, 1304296895, 2046203442, 1956789538, 793400684, 599727006, 1107627406, 911742957, 1341670638, 1916538500, 1117634419], [1380435924, 791698824, 2055807058, 1989479367, 1669158667, 197607994, 1329697275, 927627271, 638708009, 1940103029, 1726041983, 984536652, 1672675398, 418524449, 1033236437, 437709260, 1631020212], [1771603792, 1147271623, 1445619566, 284583250, 1429096767, 1391064888, 661460353, 786158051, 1055880034, 815583856, 1360159761, 584592367, 314906786, 1505471513, 74783300], [1791343315, 456192855, 1405885275, 1264376415, 1808611635, 1095382266, 1847733292, 296167934, 764774417, 738397903, 711283216, 1663335344, 1459350093], [1544836900, 1804154995, 1892795813, 1405098770, 843095844, 1583246134, 689522447, 401304116, 1431267745, 1592949667, 1671685687], [1137266954, 1464001591, 1691898338, 1015536041, 1813700236, 916157242, 1775701251, 636428043, 362227558], [673815884, 1679965862, 1600626041, 2123958719, 1954482519, 47302825, 565597232], [259666097, 14138533, 1218709350, 1]],
    [[325795898, 15236642, 898871735, 137475739, 1741600090, 1347471717, 490056958, 2082223076, 780724850, 1393820240, 682137266, 1955556919, 1526963264, 1394626839, 588817736, 1017216814, 1310385554, 1545767992, 1890626450, 1018060008, 1644500739, 1532390705, 2061908047], [888501332, 509452628, 690157438, 823676804, 584135928, 1164067167, 838130148, 1336500808, 2108023726, 1624992267, 149849355, 526933212, 1404776687, 266938809, 1910844292, 1499740942, 991444410, 29037193, 614206610, 775568433, 1534809081], [201110866, 728274104, 1801228529, 1806476799, 262360833, 1062041349, 1315205796, 1659256352, 2073475157, 963286013, 2081587009, 1499411550, 113020372, 654827348, 517140878, 430321983, 877390846, 1925608515, 7961716], [564927393, 933507925, 1615379152, 1815854918, 2012392649, 1631676400, 872447641, 267791532, 1661144305, 68867398, 94065168, 1915992616, 1818888829, 2126331136, 1152961041, 639088694, 469337103], [19840940, 704575106, 390224405, 1205969182, 1201094, 615699669, 146172296, 1794490151, 1873608688, 1679077677, 944198498, 995438908, 1258384344, 549493727, 944215871], [867154400, 1069217255, 832958507, 1727854985, 1019154715, 1578710080, 640937264, 2094858710, 1701862284, 1452547570, 1518048378, 848478733, 501499850], [1146757800, 242083707, 1283493666, 759488007, 1021918626, 1330048382, 1867278795, 1220334847, 1906536606, 1342147503, 916018949], [1029247600, 16850823, 1681837545, 1300275824, 1198010717, 436186552, 446300204, 1820260946, 258718801], [685220260, 1504809124, 1012644996, 1507968854, 1350286578, 1291997568, 895451055], [285272240, 873450425, 1141889093, 0, 1]],
    [[759818980, 2045248146, 1939006073, 1327779041, 838630761, 1994681282, 1448773261, 888112124, 1674488403, 1219827288, 637626268, 988118767, 1110308711, 618080004, 1504949271, 1636516729, 1564049318, 969498087, 1667015647, 1092299093, 895331363, 1372642825, 326062989], [427345614, 1736619515, 171883721, 1904862943, 1408180858, 1718664202, 1717566420, 7867940, 302332706, 278506745, 62982499, 1532134714, 1641327692, 507001184, 917479814, 310040888, 1357053165, 819290345, 867903211, 347268066, 1458351178], [147676806, 401014527, 812390101, 718563263, 2011657721, 1574172764, 1878744553, 1541745536, 1486634481, 1599268515, 415625820, 332337349, 954011308, 1349034722, 331725144, 314285885, 664456377, 1762777485, 479164839], [153211666, 1248662829, 1514397765, 690151492, 277276435, 649179007, 278745682, 873387768, 1841185807, 730977633, 267838188, 2073244701, 2120755358, 1380428727, 488065266, 1821572076, 2044416030], [676349304, 168078329, 487868367, 70834435, 2061397335, 1266042506, 944259202, 1304640568, 741772286, 108541763, 898908883, 1547981824, 547799461, 477486034, 1085653255], [1949488830, 641004227, 953550196, 1775801744, 1549400962, 1902630768, 817430789, 1476950870, 1525982939, 1759088955, 1847555841, 580880937, 2009608704], [2074322921, 958174417, 682730678, 1024639787, 340088188, 980661331, 1136525791, 1850542420, 2101348007, 1961365303, 1244749110], [1283250687, 611432786, 713346775, 294359812, 1203555638, 2027927631, 106791923, 893123369, 682091777], [1939377671, 293733214, 1281856786, 448086014, 1692166723, 1968133408, 68212804], [13690117, 1899139574, 2016525014], [1]],
    [[1691291333, 1888329595, 1908295137, 436769139, 1655314995, 1863409354, 941122639, 511223419, 496606827, 385452186, 429693631, 260626562, 1916434084, 1646978903, 1376731593, 1400450187, 288547788, 1285150761, 202830040, 1845103687, 125926066, 530314737, 100431790], [590672491, 917701944, 610127267, 2079221298, 1097376014, 2077039956, 834211902, 1611788869, 183850296, 323568137, 1860058745, 297064864, 2012371115, 276903728, 1448229509, 1067399949, 1198188885, 1194436145, 818667716, 321936389, 1959479371], [1193953025, 1654178286, 572463383, 1191954964, 452446734, 266658746, 1826447593, 1483850248, 1512768287, 1945383329, 966219927, 955694850, 1127701045, 1310052897, 1451488280, 1280143207, 2045736291, 427097293, 838980979], [1537079743, 1724083749, 1557242784, 1209019042, 98812312, 132398870, 894750249, 1459425187, 283004777, 1739537824, 104275356, 346108373, 1431651299, 702816565, 1842349764, 1739749575, 1103612264], [1786705886, 217836930, 1133614532, 308504546, 1214763260, 1251259649, 1012506520, 2123723212, 1404208336, 531344217, 1860636127, 552749101, 1520060134, 358319926, 462323817], [2109484695, 1951362761, 605882728, 551425012, 1099807837, 909042752, 510705684, 236501576, 1164923719, 569324579, 113789936, 82638666, 94598688], [541362978, 420441045, 287919623, 903293493, 1253700916, 1243785806, 774646983, 612052946, 1369995566, 182791280, 1135515917], [1510406842, 1238477219, 1169698028, 1837579765, 2085556266, 889093076, 1811302290, 616276737, 534775731], [921856662, 829438024, 191704425, 213983414, 739437849, 632961476, 669821506], [1073072112, 1342796536, 434297109], [0, 1]],
    [[695469850, 1467764324, 2024414029, 1192473466, 1301119122, 291780898, 325649941, 750952768, 479289854, 1518568583, 731583478, 1196928347, 275157837, 553439841, 2042396060, 1784442747, 158030796, 584124091, 37017040, 2064866664, 1114971689, 336271181, 1482847698], [111304739, 2069707384, 389346343, 1239693290, 1545899117, 952729017, 2103568434, 1157671488, 419671576, 172298723, 873865029, 1265912032, 1425936170, 1734952556, 685233755, 1274849026, 440004646, 1478033639, 296235920, 2023988161, 1332980660], [1117515164, 268743153, 1919373087, 208185590, 271260545, 1145481721, 605363655, 833614399, 1256148395, 689960831, 937550504, 316605015, 441641580, 967009436, 230224111, 51471933, 1341243224, 457971122, 36147570], [674770971, 7090267, 814717308, 1384797849, 985869457, 1361186729, 1755793779, 29468557, 496808328, 60652612, 1742591604, 617414498, 2014035374, 1225917247, 117932097, 729291706, 1674204502], [5154872, 338636514, 682695203, 1269208092, 1248299302, 623004069, 834063632, 2107142353, 600911658, 1039319392, 70803858, 876667034, 778489749, 883070746, 736101836], [330749579, 1821058133, 1190066043, 139958365, 190400218, 1527405111, 374518298, 919418900, 728408622, 1945081639, 1532828200, 1936623078, 1069014305], [742931371, 123700515, 1761033561, 963072572, 1398377925, 1642054917, 384210777, 2018631925, 856694151, 699981427, 350397970], [333076527, 942523234, 1013834474, 904671536, 656816315, 1424583223, 1433854965, 2075031310, 1863404556], [323267759, 823742150, 458739871, 1016062480, 1328538659, 1043449661, 428438158], [1935587779, 2078774440, 1803937302], [0, 0, 1]],
    [[503496476, 1726442760, 1457411902, 1313172396, 780003226, 1953924588, 1820920002, 950089997, 123279213, 1709435531, 358515658, 123733535, 1639233977, 2018819564, 532857084, 371537532, 1954119134, 574262421, 1608572461, 84845347, 1206229719, 1402165531, 525979602], [2014818822, 1774881258, 1630960652, 1235035335, 808351563, 338661912, 237648926, 480293820, 1740879562, 1248937231, 94372185, 1082552231, 1666079498, 274974059, 894046091, 1615519502, 1337636662, 378626851, 406081365, 1110483504, 1366791512], [27380130, 1259486012, 1680573398, 1472847728, 690091841, 236899439, 370958900, 693920575, 902067776, 1341288942, 1878826082, 916538246, 567147116, 1454801523, 166925894, 1894215394, 1613566048, 177880832, 1122433022], [730236574, 17182453, 932316699, 274126380, 1211332853, 1258384658, 806374048, 1409452955, 776308966, 1799790747, 359876215, 233470444, 501577350, 986791847, 295089457, 522721942, 1803754119], [1789618596, 827854945, 368511221, 970198234, 739511194, 1732432866, 1094908963, 2050906450, 821170789, 34666452, 121592351, 939077211, 953046847, 1735388522, 633045814], [871756638, 891521053, 597100487, 1960570112, 293953070, 862202007, 1389483686, 795127440, 284034735, 1548095168, 1518479594, 118110258, 1178862035], [2035000441, 351157275, 1951726060, 1412093121, 1596817088, 817768543, 2090719359, 1814502071, 1301459541, 937333008, 366903388], [814874014, 161992609, 330389860, 1757976693, 1650740817, 1800902442, 49049106, 956369608, 1534209532], [1269727098, 2091508553, 79767945, 1212413661, 173752508, 878093667, 221957579], [1065790135, 196613373, 1311047096], [], [1]]
  ]
private theorem cell_58_12 : (CJ0.blockMatrix source 58 ((12 : ℤ)-28)).rank ≤ 138 :=
  Fast.cell (z := matrix_58_12) (Fast.bands [(30, 30, 1), (31, 31, 2), (32, 32, 3), (33, 33, 4), (34, 34, 5), (35, 35, 6), (36, 36, 7), (37, 37, 8), (38, 38, 9), (39, 39, 10), (40, 40, 11), (41, 41, 12), (42, 42, 13), (43, 44, 12), (44, 46, 11), (45, 48, 10), (46, 50, 9), (47, 52, 7), (48, 54, 5), (49, 56, 3), (50, 58, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_58_13 : CJ1.Block where
  bank := .leftLow
  cap := 131
  free := [(10, 1)]
  vectors := [
    [[1225156199, 1598029826, 799014943, 490, 1065358974, 52969, 1065750484, 2497110, 1611451791, 1127989059, 1854836779, 933843470, 1969638061, 348687233, 1073723861, 872372120, 842960796, 1685921592, 960149819, 1617094432, 2080355083, 2058775933], [1225156199, 372873627, 426141316, 1704565607, 1491499800, 639259602, 426490882, 1706712661, 2035445563, 1223249929, 631586850, 302256620, 1667381441, 812012225, 261711636, 610660484, 232300312, 1453621280, 1637234972, 2110565893], [1225156199, 1278423861, 1278423888, 426141719, 1065358081, 1704607954, 852589361, 854123300, 1181322263, 41927666, 589659184, 1843303869, 1954784005, 987934653, 1404483416, 1336883501, 1026123244, 427498036], [1225156199, 53267662, 1225156226, 1331691926, 1864372588, 1970941799, 1012353995, 1972475738, 1339552958, 833081141, 1887284476, 2086725826, 1998764612, 1119876474, 284606942, 1052276559], [1225156199, 958817896, 266338330, 1065353596, 799018992, 1171922807, 1971137621, 1338117, 1338214841, 1625572733, 261711743, 1825014083, 173750529, 946125945], [1225156199, 1864368130, 532676633, 532676963, 266342029, 905580778, 1065556843, 1066487707, 271727134, 1353845599, 1038572577, 786441506], [1225156199, 639211931, 2024171135, 639212261, 1757836201, 1278451010, 1917812266, 1279381874, 1123051693, 230793906], [1225156199, 1544762165, 479408970, 159803291, 1598032910, 1811124533, 106687733, 1172694141], [1225156199, 319605966, 159803004, 287, 1598032623, 213091910], [1225156199, 1225156200, 1065353237, 1065353483], [1225156199, 1]]
  ]
private theorem cell_58_13 : (CJ0.blockMatrix source 58 ((13 : ℤ)-28)).rank ≤ 131 :=
  Fast.cell (z := matrix_58_13) (Fast.bands [(30, 30, 1), (31, 31, 2), (32, 32, 3), (33, 33, 4), (34, 34, 5), (35, 35, 6), (36, 36, 7), (37, 37, 8), (38, 38, 9), (39, 39, 10), (40, 40, 11), (41, 41, 12), (42, 42, 13), (43, 43, 13), (44, 45, 12), (45, 47, 11), (46, 49, 10), (47, 51, 8), (48, 53, 6), (49, 55, 4), (50, 57, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_58 (u : ℕ) : ℕ :=
  match u with
  | 12 => 138
  | 13 => 131
  | u => nominal 58 u

private theorem bound_58 (u : ℕ) :
    (CJ0.blockMatrix source 58 ((u : ℤ)-28)).rank ≤ allowance_58 u := by
  unfold allowance_58
  split
  · exact cell_58_12
  · exact cell_58_13
  · exact (block_rank_le 58 _).trans (rank_le_nominal 58 _)

theorem grade_58 : (∑ u ∈ Finset.range (93-58), (CJ0.blockMatrix source 58 ((u : ℤ)-28)).rank) ≤ 2179 := by
  refine (Finset.sum_le_sum fun u _ => bound_58 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_58)]
  decide +kernel

private def matrix_59_11 : CJ1.Block where
  bank := .rightLow
  cap := 135
  free := [(18, 5), (20, 4), (22, 3), (24, 2), (26, 1)]
  vectors := [
    [[0, 0, 0, 2130706432], [0, 0, 0, 2130706426, 4], [0, 0, 2130706412, 35, 2130706427], [0, 0, 2130706398, 126, 2130706363, 4], [0, 2130706398, 245, 2130706118, 70, 2130706432], [0, 2130706412, 280, 2130705698, 420, 2130706398], [2130706426, 189, 2130705453, 1225, 2130706118, 7], [2130706432, 70, 2130705677, 1960, 2130705208, 126], [11, 2130706118, 1764, 2130703983, 735, 2130706412], [0, 2130706378, 840, 2130703787, 1960, 2130706188], [0, 165, 2130704963, 2646, 2130705453, 35], [0, 0, 2130706103, 1764, 2130704669, 280], [0, 0, 462, 2130704963, 756, 2130706398], [0, 0, 0, 2130705971, 840, 2130706244], [0, 0, 0, 330, 2130706118, 21], [0, 0, 0, 0, 2130706268, 70], [0, 0, 0, 0, 55, 2130706426], [0, 0, 0, 0, 0, 2130706422], [0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 2130706425], [0, 0, 0, 2130706377, 31], [0, 0, 2130706265, 272, 2130706388], [0, 0, 2130706153, 980, 2130705905, 29], [0, 2130706153, 1904, 2130704053, 512, 2130706426], [0, 2130706265, 2170, 2130700889, 3080, 2130706185], [2130706377, 1456, 2130699083, 8960, 2130704193, 48], [2130706425, 532, 2130700833, 14210, 2130697753, 868], [80, 2130704165, 12544, 2130689283, 5040, 2130706293], [2130706432, 2130706073, 5712, 2130688401, 13230, 2130704809], [11, 960, 2130697025, 17248, 2130700063, 224], [0, 2130706378, 2130704753, 10584, 2130695457, 1750], [0, 165, 2016, 2130698201, 4480, 2130706223], [0, 0, 2130706103, 2130704753, 4368, 2130705369], [0, 0, 462, 960, 2130704921, 112], [0, 0, 0, 2130705971, 2130706073, 308], [0, 0, 0, 330, 80, 2130706405], [0, 0, 0, 0, 2130706268, 2130706425], [0, 0, 0, 0, 55], [0, 0, 0, 0, 2130706422], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 2130706397], [0, 0, 0, 2130706181, 135], [0, 0, 2130705677, 1188, 2130706243], [0, 0, 2130705173, 4284, 2130704192, 119], [0, 2130705173, 8316, 2130696317, 2115, 2130706405], [0, 2130705677, 9450, 2130682913, 12744, 2130705434], [2130706181, 6300, 2130675437, 36960, 2130697397, 189], [2130706397, 2268, 2130683123, 58086, 2130671573, 3420], [324, 2130697277, 50274, 2130638393, 19740, 2130705893], [2130706424, 2130705137, 21840, 2130636755, 51030, 2130700217], [90, 3024, 2130672329, 64386, 2130682493, 840], [2130706432, 2130706028, 2130701897, 36456, 2130666743, 6426], [11, 1080, 4536, 2130679385, 15750, 2130705677], [0, 2130706378, 2130704543, 2130703409, 13776, 2130702779], [0, 165, 2268, 1296, 2130701813, 378], [0, 0, 2130706103, 2130704543, 2130706109, 924], [0, 0, 462, 1080, 36, 2130706349], [0, 0, 0, 2130705971, 2130706028], [0, 0, 0, 330, 90], [0, 0, 0, 2130706268, 2130706424], [0, 0, 0, 55], [0, 0, 0, 2130706422], [0, 0, 0, 1]],
    [[0, 0, 0, 2130706313], [0, 0, 0, 2130705593, 435], [0, 0, 2130703913, 3840, 2130705838], [0, 0, 2130702233, 13860, 2130699383, 364], [0, 2130702233, 26880, 2130674573, 6500, 2130706349], [0, 2130703913, 30450, 2130632513, 39195, 2130703423], [2130705593, 20160, 2130609623, 113280, 2130679208, 560], [2130706313, 7140, 2130634613, 176400, 2130601913, 10125], [960, 2130679133, 149688, 2130504833, 58080, 2130704858], [2130706388, 2130703073, 61950, 2130505085, 148050, 2130688433], [405, 6720, 2130613823, 181440, 2130638183, 2400], [2130706423, 2130704813, 2130698033, 95550, 2130596813, 18060], [100, 3780, 6720, 2130637343, 42840, 2130704333], [2130706432, 2130705983, 2130700763, 2130703073, 34650, 2130696605], [11, 1200, 5670, 960, 2130694883, 1008], [0, 2130706378, 2130704333, 2130702653, 2130706313, 2310], [0, 165, 2520, 1620, 0, 2130706223], [0, 0, 2130706103, 2130704333, 2130706028], [0, 0, 462, 1200, 45], [0, 0, 2130705971, 2130705983], [0, 0, 330, 100], [0, 0, 2130706268, 2130706423], [0, 0, 55], [0, 0, 2130706422], [0, 0, 1]],
    [[0, 0, 0, 2130706103], [0, 0, 0, 2130704123, 1155], [0, 0, 2130699503, 10230, 2130704893], [0, 0, 2130694883, 36960, 2130688118, 924], [0, 2130694883, 71610, 2130623603, 16555, 2130706223], [0, 2130699503, 80850, 2130514703, 99825, 2130698887], [2130704123, 53130, 2130456953, 287430, 2130638233, 1386], [2130706103, 18480, 2130523943, 443520, 2130445898, 25025], [2310, 2130639443, 369138, 2130209453, 142725, 2130702583], [2130706268, 2130699503, 145530, 2130221333, 359370, 2130662708], [1320, 11550, 2130495761, 429660, 2130542753, 5775], [2130706378, 2130701813, 2130694883, 212982, 2130450023, 42900], [495, 9240, 6930, 2130553973, 99330, 2130701483], [2130706422, 2130704453, 2130694883, 2130704123, 76230, 2130683795], [110, 4620, 9240, 330, 2130681023, 2310], [2130706432, 2130705938, 2130699503, 2130701813, 0, 5082], [11, 1320, 6930, 1320, 0, 2130705971], [0, 2130706378, 2130704123, 2130701813, 2130706268], [0, 165, 2772, 1980], [0, 2130706103, 2130704123, 2130705938], [0, 462, 1320, 55], [0, 2130705971, 2130705938], [0, 330, 110], [0, 2130706268, 2130706422], [0, 55], [0, 2130706422], [0, 1]]
  ]
private theorem cell_59_11 : (CJ0.blockMatrix source 59 ((11 : ℤ)-28)).rank ≤ 135 :=
  Fast.cell (z := matrix_59_11) (Fast.bands [(0, 37, 23), (1, 38, 21), (2, 39, 19), (3, 40, 17), (4, 41, 15), (5, 42, 13), (6, 43, 11), (7, 44, 9), (8, 45, 7), (9, 46, 5), (10, 47, 3), (11, 48, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_59_12 : CJ1.Block where
  bank := .leftLow
  cap := 130
  free := [(10, 0), (10, 1)]
  vectors := [
    [[532676558, 532674107, 2130645183, 2129722758, 2119053008, 2022108468, 1301741583, 1063059549, 1457437766, 1952500965, 1561648642, 462207542, 1812081490, 21128031, 1324870103, 1153537799, 93014750, 2063687263, 1703712454, 1044187058, 1970015204, 233941818], [266338259, 2130704228, 2130653415, 2129870199, 1055621890, 2041612575, 1462502498, 40797544, 1064519769, 230857547, 833002932, 1932031586, 780216029, 1639022786, 69071872, 558185600, 280851584, 1476297459, 1339674274, 1967821383], [2130706393, 2130704514, 2130661115, 2130004159, 2122674603, 2058419963, 1597680467, 951172504, 1514584251, 919325527, 1474249877, 1200036213, 1868797870, 2010424079, 463086051, 1425793830, 401092340, 1353338746], [1864368094, 532674965, 1331653386, 1064772179, 1857831457, 1540141464, 911583977, 1693598980, 1698918237, 1676232988, 1033470096, 1804073847, 715834347, 752972138, 525463332, 1415675360], [1598029795, 1598028447, 1065321764, 1064881429, 527448047, 487041923, 1804238522, 163674443, 1008156342, 1520283363, 2027139656, 1031195431, 1212194433, 1733017460], [1331691496, 1065352094, 532651352, 1064979409, 794923758, 2095424417, 815910754, 645687458, 668164096, 1398630772, 465243869, 1983477817], [1065353197, 1065352339, 1065333686, 1065066815, 2127597404, 2104099237, 1944048808, 1028737994, 1879434836, 2087111573], [799014898, 1598029182, 1864353869, 2130497539, 1595762166, 1045946994, 1462022749, 1329893654], [532676599, 532676190, 2130697004, 2130565803, 1063799829, 1051860055], [266338300, 2130706229, 1065348194, 2130625458], [1]],
    [[1598029826, 1598029887, 1525, 24500, 290325, 2706025, 20657910, 132800850, 1798879279, 338391463, 117657169, 1566084412, 2008941055, 858117318, 419972143, 1506716010, 839731682, 546004309, 1864389277, 2125137511, 700953941, 394679232], [1864368130, 55, 1323, 20874, 1065596183, 2224698, 16685235, 105378042, 39099154, 575161963, 645973822, 1539533923, 655325659, 404143400, 837976996, 1876849460, 2062793528, 1868636546, 332403603, 1893436608], [1, 48, 1134, 17578, 201066, 1809594, 13341702, 82832706, 441774432, 2054455634, 2035341567, 941205176, 593732623, 1262856811, 1075528837, 509022417, 684567757, 1177285042], [266338305, 1598029866, 799015870, 1065367810, 266502481, 534130283, 809560743, 64425438, 71703503, 2078759292, 1173692060, 2118122584, 1266025577, 789568163, 993632397, 646126524], [532676609, 532676643, 1065354010, 1065365119, 1598161701, 1599180279, 8224524, 49510329, 1853944701, 619776658, 1376063120, 139814781, 257458151, 62893153], [799014913, 1065353245, 1598030466, 1065362704, 1331795285, 893970, 1071665638, 37525455, 457783576, 1915590819, 659728715, 1939997835], [1065353217, 1065353239, 1065353717, 1065360548, 79464, 678755, 4751285, 27984099, 1206660311, 1685667411], [1331691521, 532676625, 266338675, 5418, 532735228, 1065853027, 536166026, 20466667], [1598029825, 1598029836, 252, 3731, 1065394114, 1065705796], [1864368129, 6, 1065353360, 2255], [0, 1]]
  ]
private theorem cell_59_12 : (CJ0.blockMatrix source 59 ((12 : ℤ)-28)).rank ≤ 130 :=
  Fast.cell (z := matrix_59_12) (Fast.bands [(31, 31, 1), (32, 32, 2), (33, 33, 3), (34, 34, 4), (35, 35, 5), (36, 36, 6), (37, 37, 7), (38, 38, 8), (39, 39, 9), (40, 40, 10), (41, 41, 11), (42, 42, 12), (43, 43, 13), (44, 45, 12), (45, 47, 11), (46, 49, 10), (47, 51, 9), (48, 53, 7), (49, 55, 5), (50, 57, 3), (51, 59, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_59 (u : ℕ) : ℕ :=
  match u with
  | 11 => 135
  | 12 => 130
  | u => nominal 59 u

private theorem bound_59 (u : ℕ) :
    (CJ0.blockMatrix source 59 ((u : ℤ)-28)).rank ≤ allowance_59 u := by
  unfold allowance_59
  split
  · exact cell_59_11
  · exact cell_59_12
  · exact (block_rank_le 59 _).trans (rank_le_nominal 59 _)

theorem grade_59 : (∑ u ∈ Finset.range (93-59), (CJ0.blockMatrix source 59 ((u : ℤ)-28)).rank) ≤ 2035 := by
  refine (Finset.sum_le_sum fun u _ => bound_59 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_59)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_60_11 : CJ1.Block where
  bank := .leftLow
  cap := 128
  free := [(9, 2), (9, 3), (10, 0), (10, 1)]
  vectors := [
    [[1284131109, 1777308384, 1794075240, 1658645744, 1543817818, 1101072396, 1053237936, 900456146, 2092825078, 263012752, 513076525, 1125522885, 1138208088, 732582231, 1548875493, 206365365, 1330720311, 1588261585, 925277863, 479849559, 1103600668, 167787329], [1187881734, 677131275, 231256293, 1979929277, 1005734893, 568501087, 1902757296, 658847915, 622992674, 1453511045, 1656994137, 288681000, 753227956, 1643206622, 858133839, 810195638, 1952655675, 1171701549, 268536661, 979335817], [516296480, 1003186111, 517328180, 115561851, 9006207, 1151819097, 1087238325, 90788338, 1198762365, 1989917783, 1758103735, 923434693, 2067467252, 618567686, 2060121267, 450145021, 686471189, 50948746], [1400081780, 220067663, 1197748420, 93184837, 1419864306, 889767992, 1078442100, 403811052, 313507961, 2107088576, 64652448, 1356326980, 136949747, 1768193651, 936562176, 386318996], [1708531201, 53783568, 1627372124, 1455508927, 1872257631, 1204810566, 1593811548, 1469446551, 1481297929, 1508704428, 142607943, 848404896, 302960507, 183658031], [1441644743, 99635030, 1970451995, 752260058, 41911117, 561635216, 1723954193, 2069577311, 885170469, 1962171150, 685929112, 19413650], [599422406, 2083629686, 1069931895, 1554951068, 551761473, 1245885005, 794211781, 648641230, 1870255469, 61741391], [1312570623, 1339655874, 708859711, 1033882589, 724528545, 861742645, 457576954, 116626954], [1450382961, 1724427664, 1348974489, 2103621136, 665844989, 1937489189], [1012859420, 702539827, 1]],
    [[1999161295, 652248084, 1769349560, 989602852, 1592747984, 1276779604, 168245644, 1364584965, 545778014, 203971770, 1807709872, 1644811469, 3536991, 261431787, 2046229267, 808146471, 1363776485, 530589266, 2033706429, 1822750391, 1762890183, 861427809], [578038899, 624722422, 1415501668, 849265955, 111117897, 1393700939, 484838945, 1171131422, 1205362099, 693196901, 783810711, 1246715845, 1875435271, 1610648437, 1581469608, 1221653417, 1575738060, 329101963, 1593223472, 387899594], [138531151, 1718173834, 160904018, 2038044188, 13874613, 1801382998, 353196616, 1725598145, 1997805921, 1646347565, 774758865, 1491884032, 963227939, 1544412878, 1242762108, 1516458551, 1232349591, 1325732772], [680638051, 987758376, 1850836520, 1494368284, 440824661, 707436977, 1502984469, 2024707990, 1663086011, 1913894521, 686110765, 153377913, 369987692, 304525014, 1915993644, 2006420665], [73653166, 1880751403, 1305321941, 1041240806, 876115097, 271608638, 1743443777, 966403646, 1149751941, 1332443071, 1507753760, 1487045911, 1066058721, 1298531861], [448282929, 1452308971, 1364777369, 1831502533, 220315917, 31604279, 622997607, 1002392274, 504659026, 1697012692, 1334511108, 487057779], [1804527340, 1019000002, 105775615, 923805279, 2063896458, 1498720183, 1480683299, 386566283, 1872886730, 1595849067], [2011679966, 1897393418, 1494577378, 642823310, 593618591, 1178661505, 661796292, 253788347], [1069740807, 1142645275, 472186214, 893813297, 399507531, 409890948], [1109416296, 71324495, 0, 1]],
    [[532676768, 505599268, 108534486, 1844913237, 1156704047, 314395673, 1130012122, 944803184, 1034270417, 1772761567, 1552852845, 115254874, 1170827028, 1107693247, 1571451128, 133460056, 1831037062, 1925348451, 1385262143, 1502545871, 1139295431, 489183808], [866728168, 1986257965, 1191900382, 1591369625, 1472392426, 222768123, 609448404, 130785530, 1823077918, 86623492, 173695721, 1341767133, 1440343210, 745291886, 312987560, 514988660, 2012539158, 1306811897, 1925928393, 1570461272], [830614471, 686164431, 1986363894, 1590754444, 1609340578, 1378512311, 4761129, 860798167, 338906334, 703985490, 968122054, 1598326502, 1821690665, 302746860, 624058097, 1532835587, 490401623, 1242070868], [424335677, 1977226823, 198706492, 1030494717, 240108225, 1259416709, 1956259143, 1975583108, 1097766600, 117963777, 1163412638, 1211932334, 1409188042, 26671836, 2030828268, 1449645398], [1778598219, 577821133, 1968251229, 181428610, 867484895, 846720639, 1019772364, 1856165882, 1242179183, 1641087149, 665554319, 711894905, 396252932, 422215810], [631989231, 1859855518, 559798411, 1968749969, 78517559, 598400064, 1361739212, 1595042640, 1703667956, 1613051117, 1148516350, 1928312604], [1245921579, 541705970, 1932102793, 758714259, 75951875, 1983960798, 1590911419, 1559376094, 1265091845, 1250138552], [1489688830, 1995280646, 1300102816, 975234565, 742251946, 1047141842, 1438880411, 699567945], [1363290984, 938955538, 180572071, 1625174665, 1066088654, 946353780], [866728041, 613932370], [1]],
    [[1797783549, 848671016, 1399399994, 884709944, 2030500520, 768031178, 539728801, 1793863273, 547337216, 1472699600, 1777658928, 334156764, 1037340889, 904663509, 271878629, 149742531, 454212846, 1040148706, 922591274, 1403472112, 554707459, 20783339], [9028414, 442392287, 957911437, 1685548175, 582562922, 1302875142, 1225286005, 1654156799, 1470641353, 1035170796, 1667202892, 732082290, 1782459665, 1569602210, 1219717044, 1123297777, 308416137, 1579783692, 1169490120, 2074660859], [1797557840, 1973611860, 1667545899, 353871224, 459954535, 793579707, 1802172303, 1955373875, 244029096, 1517212980, 501848250, 1697989472, 1467618762, 53318835, 950217422, 537431308, 2025554504, 1362777245], [771252528, 1102595351, 1029688964, 643243848, 1871914954, 1261457351, 851862652, 1872848029, 1738907246, 542189116, 556723533, 757352881, 844221668, 1677374630, 1808732819, 2075947612], [1191525344, 2012434108, 963782118, 1178187031, 136312499, 1057759297, 156291614, 1117145085, 480935182, 2087347765, 1189465175, 1713694476, 889293299, 377873460], [927669855, 363393747, 1415203450, 164754601, 311322699, 337154286, 576394859, 322440961, 1381771722, 1483980628, 1559287087, 1522690270], [2110392494, 338565616, 355267652, 101109847, 258117871, 1750660445, 29756380, 21030914, 720083194, 32723804], [478280395, 1859628197, 173345318, 1834569971, 1794347918, 1548366758, 1181928469, 321135682], [292746424, 586847106, 1284743645, 749356973, 932164387, 373583576], [1553790581, 703313691], [0, 1]]
  ]
private theorem cell_60_11 : (CJ0.blockMatrix source 60 ((11 : ℤ)-28)).rank ≤ 128 :=
  Fast.cell (z := matrix_60_11) (Fast.bands [(32, 32, 1), (33, 33, 2), (34, 34, 3), (35, 35, 4), (36, 36, 5), (37, 37, 6), (38, 38, 7), (39, 39, 8), (40, 40, 9), (41, 41, 10), (42, 42, 11), (43, 43, 12), (44, 45, 12), (45, 47, 11), (46, 49, 10), (47, 51, 9), (48, 53, 8), (49, 55, 6), (50, 57, 4), (51, 59, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_60 (u : ℕ) : ℕ :=
  match u with
  | 11 => 128
  | u => nominal 60 u

private theorem bound_60 (u : ℕ) :
    (CJ0.blockMatrix source 60 ((u : ℤ)-28)).rank ≤ allowance_60 u := by
  unfold allowance_60
  split
  · exact cell_60_11
  · exact (block_rank_le 60 _).trans (rank_le_nominal 60 _)

theorem grade_60 : (∑ u ∈ Finset.range (93-60), (CJ0.blockMatrix source 60 ((u : ℤ)-28)).rank) ≤ 1898 := by
  refine (Finset.sum_le_sum fun u _ => bound_60 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_60)]
  decide +kernel

private def matrix_61_10 : CJ1.Block where
  bank := .rightLow
  cap := 126
  free := [(16, 5), (18, 5), (20, 4), (22, 3), (24, 2)]
  vectors := [
    [[0, 0, 0, 1], [0, 0, 6, 2130706429], [0, 0, 15, 2130706403, 6], [0, 20, 2130706343, 60, 2130706429], [0, 15, 2130706293, 225, 2130706373, 1], [6, 2130706313, 420, 2130706133, 30], [1, 2130706379, 420, 2130705733, 225, 2130706427], [2130706423, 216, 2130705593, 700, 2130706343], [0, 45, 2130705929, 1050, 2130706013, 15], [0, 2130706313, 756, 2130705593, 140], [0, 0, 210, 2130705677, 420, 2130706413], [0, 0, 2130706181, 504, 2130706313], [0, 0, 0, 210, 2130706217, 15], [0, 0, 0, 2130706313, 54], [0, 0, 0, 0, 45, 2130706427], [0, 0, 0, 0, 2130706423], [0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 7], [0, 0, 42, 2130706406], [0, 0, 105, 2130706230, 39], [0, 140, 2130705824, 392, 2130706408], [0, 105, 2130705488, 1470, 2130706055, 6], [42, 2130705628, 2730, 2130704543, 182], [7, 2130706076, 2695, 2130702058, 1365, 2130706398], [2130706370, 1344, 2130701288, 4200, 2130705908], [1, 252, 2130703493, 6125, 2130704018, 84], [2130706423, 2130705845, 4116, 2130701778, 770], [0, 45, 882, 2130702611, 2205, 2130706328], [0, 2130706313, 2130705551, 2352, 2130705838], [0, 0, 210, 588, 2130705509, 70], [0, 0, 2130706181, 2130706181, 210], [0, 0, 0, 210, 63, 2130706412], [0, 0, 0, 2130706313, 2130706426], [0, 0, 0, 0, 45], [0, 0, 0, 0, 2130706423], [0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 28], [0, 0, 168, 2130706329], [0, 0, 420, 2130705649, 145], [0, 560, 2130704081, 1464, 2130706343], [0, 420, 2130702793, 5488, 2130705065, 21], [168, 2130703353, 10136, 2130699601, 640], [28, 2130705089, 9870, 2130690753, 4788, 2130706313], [2130706209, 4760, 2130688373, 14560, 2130704641], [8, 784, 2130696633, 20650, 2130698313, 280], [2130706361, 2130704865, 12936, 2130691313, 2520], [1, 288, 1960, 2130695065, 6930, 2130706097], [2130706423, 2130705761, 2130704865, 6664, 2130704613], [0, 45, 1008, 784, 2130703913, 210], [0, 2130706313, 2130705425, 2130706209, 560], [0, 0, 210, 672, 28, 2130706377], [0, 0, 2130706181, 2130706145], [0, 0, 0, 210, 72], [0, 0, 0, 2130706313, 2130706425], [0, 0, 0, 0, 45], [0, 0, 0, 0, 2130706423], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 84], [0, 0, 504, 2130706133], [0, 0, 1260, 2130704165, 405], [0, 1680, 2130699629, 4104, 2130706188], [0, 1260, 2130695933, 15372, 2130702698, 56], [504, 2130697613, 28224, 2130687821, 1710], [84, 2130702653, 27090, 2130664097, 12744, 2130706118], [2130705845, 12600, 2130658679, 38304, 2130701753], [36, 1764, 2130681863, 52920, 2130685517, 720], [2130706145, 2130703493, 30996, 2130668633, 6384], [9, 1008, 2940, 2130680099, 17010, 2130705593], [2130706352, 2130704417, 2130704669, 15120, 2130702023], [1, 324, 2520, 588, 2130700763, 504], [2130706423, 2130705677, 2130704417, 2130706349, 1260], [0, 45, 1134, 1008, 0, 2130706307], [0, 2130706313, 2130705299, 2130706145], [0, 0, 210, 756, 36], [0, 0, 2130706181, 2130706109], [0, 0, 0, 210, 81], [0, 0, 0, 2130706313, 2130706424], [0, 0, 0, 45], [0, 0, 0, 2130706423], [0, 0, 0, 1]],
    [[0, 0, 0, 210], [0, 0, 1260, 2130705713], [0, 0, 3150, 2130700973, 945], [0, 4200, 2130690053, 9600, 2130705873], [0, 3150, 2130681233, 35910, 2130697883, 126], [1260, 2130685433, 65520, 2130663953, 3850], [210, 2130697613, 61950, 2130610673, 28575, 2130705733], [2130705173, 27720, 2130600593, 84960, 2130696083], [120, 3150, 2130654773, 114660, 2130660713, 1575], [2130705593, 2130702233, 63252, 2130625793, 13800], [45, 2520, 3150, 2130653513, 35910, 2130704633], [2130706073, 2130702233, 2130705173, 30240, 2130697193], [10, 1260, 4200, 210, 2130695093, 1050], [2130706343, 2130703913, 2130703913, 0, 2520], [1, 360, 3150, 840, 0, 2130706181], [2130706423, 2130705593, 2130703913, 2130706313], [0, 45, 1260, 1260], [0, 2130706313, 2130705173, 2130706073], [0, 0, 210, 840, 45], [0, 0, 2130706181, 2130706073], [0, 0, 210, 90], [0, 0, 2130706313, 2130706423], [0, 0, 45], [0, 0, 2130706423], [0, 0, 1]]
  ]
private theorem cell_61_10 : (CJ0.blockMatrix source 61 ((10 : ℤ)-28)).rank ≤ 126 :=
  Fast.cell (z := matrix_61_10) (Fast.bands [(0, 40, 22), (1, 41, 20), (2, 42, 18), (3, 43, 16), (4, 44, 14), (5, 45, 12), (6, 46, 10), (7, 47, 8), (8, 48, 6), (9, 49, 4), (10, 50, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_61_11 : CJ1.Block where
  bank := .leftLow
  cap := 120
  free := [(10, 0)]
  vectors := [
    [[1, 52, 1326, 22100, 270725, 2598960, 20358520, 133784560, 752538150, 1548368967, 905079189, 743948716, 1831589302, 63042566, 480005210, 505777721, 1569118436, 1442803953, 319627959, 123396046, 1695097979], [1, 51, 1275, 20825, 249900, 2349060, 18009460, 115775100, 636763050, 911605917, 2124179705, 750475444, 1081113858, 1112635141, 1498076502, 1138407652, 430710784, 1012093169, 1438241223], [1, 50, 1225, 19600, 230300, 2118760, 15890700, 99884400, 536878650, 374727267, 1749452438, 1131729439, 2080090852, 1163250722, 334825780, 803581872, 1757835345], [1, 49, 1176, 18424, 211876, 1906884, 13983816, 85900584, 450978066, 2054455634, 1825703237, 1436732635, 643358217, 519892505, 1945639708], [1, 48, 1128, 17296, 194580, 1712304, 12271512, 73629072, 377348994, 1677106640, 148596597, 1288136038, 1485928612], [1, 47, 1081, 16215, 178365, 1533939, 10737573, 62891499, 314457495, 1362649145, 916653885], [1, 46, 1035, 15180, 163185, 1370754, 9366819, 53524680, 260932815], [1, 45, 990, 14190, 148995, 1221759, 8145060], [1, 44, 946, 13244, 135751], [1, 43, 903], [1]]
  ]
private theorem cell_61_11 : (CJ0.blockMatrix source 61 ((11 : ℤ)-28)).rank ≤ 120 :=
  Fast.cell (z := matrix_61_11) (Fast.bands [(33, 33, 1), (34, 34, 2), (35, 35, 3), (36, 36, 4), (37, 37, 5), (38, 38, 6), (39, 39, 7), (40, 40, 8), (41, 41, 9), (42, 42, 10), (43, 43, 11), (44, 44, 12), (45, 46, 12), (46, 48, 11), (47, 50, 10), (48, 52, 9), (49, 54, 8), (50, 56, 6), (51, 58, 4), (52, 60, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_61 (u : ℕ) : ℕ :=
  match u with
  | 10 => 126
  | 11 => 120
  | u => nominal 61 u

private theorem bound_61 (u : ℕ) :
    (CJ0.blockMatrix source 61 ((u : ℤ)-28)).rank ≤ allowance_61 u := by
  unfold allowance_61
  split
  · exact cell_61_10
  · exact cell_61_11
  · exact (block_rank_le 61 _).trans (rank_le_nominal 61 _)

theorem grade_61 : (∑ u ∈ Finset.range (93-61), (CJ0.blockMatrix source 61 ((u : ℤ)-28)).rank) ≤ 1764 := by
  refine (Finset.sum_le_sum fun u _ => bound_61 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_61)]
  decide +kernel

private def matrix_62_10 : CJ1.Block where
  bank := .leftLow
  cap := 119
  free := [(9, 2), (10, 0)]
  vectors := [
    [[835978593, 856758176, 199803689, 1584043735, 1499328888, 764069578, 1851143758, 33063860, 1914872734, 137612666, 215449145, 2083935346, 809503606, 848144668, 699532561, 1198067094, 260424027, 2484565, 1542502979, 611046513, 1940582713], [965451377, 102299484, 1110908464, 1400224326, 570641057, 364458708, 2087681006, 286995119, 657153258, 1471418605, 1140081155, 770660815, 882002493, 364914848, 808227416, 1984218232, 798204325, 1388574014, 255149498], [1094924161, 1219601657, 823191165, 572237858, 474734997, 1715128533, 1278850040, 443459777, 2069067292, 1668643132, 1731903252, 866511824, 1161602543, 586679537, 1442496783, 915151099, 2031622106], [1224396945, 2077958262, 1855776577, 1993241603, 2073164169, 6404844, 1814302283, 1653321538, 1377661954, 1595356797, 1092636065, 645540410, 790509356, 905090190, 649435488], [1353869729, 546662866, 335670186, 1646382398, 1898935132, 1261169697, 71996121, 825213060, 139771018, 1041932841, 1420445772, 857723174, 705311302], [1483342513, 887128335, 912703210, 1389035243, 1326697195, 140668748, 1374701095, 1512438752, 414140469, 558037664, 171198931], [1612815297, 968648236, 1844587568, 429977569, 827987038, 1718316977, 824829006, 1581091645, 1857081561], [1742288081, 791222569, 1389035179, 1721508537, 618592632, 1993245481, 1237213710], [1871760865, 354851334, 2065170828, 1305916873, 1305917159], [2001233649, 1790240964, 1]],
    [[1787044099, 1305916530, 618584121, 1511978948, 685649155, 1633236117, 281650338, 836328015, 517184396, 2092417494, 1055668121, 1149641114, 1708736189, 695394748, 1434945733, 1150134363, 745006410, 661523899, 2088520383, 1945172483, 565486340], [756057116, 1237184106, 1649572284, 687211030, 1373264785, 399103338, 238990235, 1366825410, 1251834518, 937669386, 525761657, 400417812, 563446227, 28038504, 820479121, 587697722, 737904268, 366949437, 1848736213], [1855776566, 1099719215, 1099713663, 1993147572, 480000101, 1089058788, 467125564, 351993359, 1418316745, 1228669898, 126243857, 1352266645, 1649627608, 97465719, 548236904, 472279796, 413401074], [824789583, 893521857, 137460175, 68656367, 1167551219, 335255635, 1035315980, 2126937707, 1261007162, 1838058302, 1508354953, 1963247850, 5491626, 1491917048, 1743013269], [1924509033, 618592032, 2061970170, 68672439, 1923806456, 130976002, 88259206, 1403606735, 331393884, 772360094, 429055715, 1829761004, 329980054], [893522050, 274929740, 1649576266, 618546579, 2061443580, 1163581975, 1406666205, 1141292656, 650448992, 57965447, 128096779], [1993241500, 1993241414, 68730380, 206164644, 824407761, 202682076, 1691758808, 106111295, 1348108014], [962254517, 1512114188, 618590862, 1443360423, 755802388, 66338933, 1493735309], [2061973967, 962254495, 206196763, 412383472, 412247721], [1030986984, 343662335], [1]]
  ]
private theorem cell_62_10 : (CJ0.blockMatrix source 62 ((10 : ℤ)-28)).rank ≤ 119 :=
  Fast.cell (z := matrix_62_10) (Fast.bands [(34, 34, 1), (35, 35, 2), (36, 36, 3), (37, 37, 4), (38, 38, 5), (39, 39, 6), (40, 40, 7), (41, 41, 8), (42, 42, 9), (43, 43, 10), (44, 44, 11), (45, 46, 11), (46, 48, 11), (47, 50, 10), (48, 52, 9), (49, 54, 8), (50, 56, 7), (51, 58, 5), (52, 60, 3), (53, 62, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_62 (u : ℕ) : ℕ :=
  match u with
  | 10 => 119
  | u => nominal 62 u

private theorem bound_62 (u : ℕ) :
    (CJ0.blockMatrix source 62 ((u : ℤ)-28)).rank ≤ allowance_62 u := by
  unfold allowance_62
  split
  · exact cell_62_10
  · exact (block_rank_le 62 _).trans (rank_le_nominal 62 _)

theorem grade_62 : (∑ u ∈ Finset.range (93-62), (CJ0.blockMatrix source 62 ((u : ℤ)-28)).rank) ≤ 1637 := by
  refine (Finset.sum_le_sum fun u _ => bound_62 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_62)]
  decide +kernel

private def matrix_63_9 : CJ1.Block where
  bank := .leftLow
  cap := 116
  free := [(8, 4), (9, 0), (9, 1), (9, 2), (10, 0)]
  vectors := [
    [[0, 0, 574773144, 1980941384, 2058603290, 1188549508, 74997267, 1041003893, 221577029, 1266979490, 431091819, 2107560004, 1736227599, 1161463679, 1716266895, 448672778, 1849777757, 247562895, 306203894, 469509092, 114499323], [59461931, 782928186, 354692792, 1360905659, 1664375130, 707593923, 390874546, 2076879693, 992765178, 1440509274, 645046562, 803981325, 580284991, 475095678, 1077388711, 156911883, 1084046011, 1625361519, 1725718770], [1702088204, 733389338, 1095773285, 1199345464, 1022054581, 24195188, 1024160267, 1650172339, 1735047168, 1271926372, 44274028, 1937982828, 2066880529, 1657536426, 684455537, 1697152062, 218255653], [666465953, 1494009729, 1343697226, 27403329, 925005911, 1805373278, 1236985935, 1145841108, 237444348, 1364773673, 1191450960, 1880436297, 702940980, 1588047652, 1352674462], [1214008044, 446002766, 620307538, 558326553, 119505774, 1701992518, 18376226, 787415771, 146782078, 685835745, 1625091218, 400570594, 427797665], [1214008044, 1362701155, 1554313897, 247943083, 1226166886, 1877231406, 1487371509, 1413729967, 747450236, 186926506, 2028058898], [666465953, 1625318303, 1358467000, 1031495290, 2056111037, 1582823637, 1400877579, 126244306, 1572398053], [1702088204, 745774050, 352384297, 2014822281, 21075068, 1849931435, 996718650], [59461931, 366694669, 1962549991, 688367943, 1]],
    [[956, 49669, 1470241637, 1010969564, 1696371889, 11882678, 260578515, 297891427, 1784779374, 708300484, 69667205, 518130999, 40284101, 1833571424, 1367667641, 1310850348, 885873642, 405363142, 1718272722, 1884888173, 1949602493], [1728985632, 1859491897, 1011544883, 1840642737, 1309449063, 1578471309, 48283585, 2093436843, 1749483654, 1705349278, 44322428, 1639411744, 1225944720, 664361439, 868772554, 113285903, 1295893280, 1941090642, 543607960], [125595912, 109976240, 2070467626, 579329766, 1917149425, 375028260, 1533792135, 831220487, 1058293147, 541375244, 1887566198, 904470748, 1711605399, 2038944576, 892932250, 692956539, 156062809], [1581951095, 487213020, 289806305, 901414975, 1493342945, 370718558, 1489708589, 1750311241, 1451644335, 369304611, 1824029940, 967509226, 1055338312, 977839460, 1548005050], [1836638315, 204086827, 1148001045, 295189744, 44289896, 1050543692, 1915597842, 1357025410, 277042656, 895842765, 2055373353, 1217937480, 1155577161], [889657572, 734895117, 782777760, 2079532139, 1412594303, 610864947, 2116232604, 233568399, 642938850, 884340949, 1617676031], [871715299, 1423228913, 906093184, 1852109346, 1317550813, 1087194776, 2038021143, 731351443, 1582110232], [1782811496, 1612679238, 281309139, 1636763734, 2115307213, 165861206, 110453011], [1492239730, 646837115, 1115311834, 593128155], [1]],
    [[2130706389, 2130704146, 1920956059, 1261128999, 1466702051, 968733728, 170232938, 980049484, 2103397419, 1714409415, 1555914713, 1914107717, 1364735539, 240223201, 98219295, 844746594, 1352522554, 1188877578, 232451255, 1894674785, 718639910], [2099722288, 849228410, 1282415837, 1980228093, 1705981388, 1393665771, 789480919, 1296774237, 1396517942, 1840130465, 173397908, 247999139, 1444159057, 1242674163, 498012977, 284237578, 1149151207, 321466214, 249183811], [1307062446, 1422001102, 518609147, 1689685463, 622387696, 1908984940, 48401553, 591400034, 2048453947, 1474570695, 1525345568, 614412894, 274763731, 1183405632, 835795485, 221581535, 647267985], [1883433296, 1872636579, 397541517, 1618063501, 311138148, 14983172, 229229928, 1469070808, 883308639, 1076025361, 1344960202, 1530556124, 2064611172, 2006244446, 611027853], [1698128405, 224749198, 1378576895, 1704586921, 1391354132, 552648881, 1875967338, 789121061, 1342495336, 196793217, 1038327521, 408959004, 1400107846], [751147773, 894072615, 1481731216, 1823780870, 430782050, 1412913903, 817338354, 1525366426, 940401751, 525347093, 1696551355], [1173197833, 1904221187, 549085268, 879402606, 1513855198, 879598505, 1366875052, 1070107286, 733608169], [833572152, 1278809271, 244784692, 159786042, 1469674500, 2117822792, 1882333458], [1862977163, 1302864090, 1924333549, 301066991], [0, 1]],
    [[1, 52, 447714102, 184396130, 2058141121, 1505410537, 1329629732, 1971462047, 1764353120, 330654020, 1132193134, 1617538399, 61451222, 2083400892, 770552232, 1443263549, 1440468856, 1293223041, 390263118, 296295369, 790893228], [1986020329, 1669951797, 1657504219, 1005373087, 138269889, 1110784188, 556832559, 1495091393, 1056951530, 1599923639, 280286923, 677141151, 1264420413, 448017187, 466930491, 1990075775, 1753400188, 1940054221, 662556635], [1640760591, 393860667, 976548942, 573855583, 1843378696, 870197845, 693141553, 1064099073, 1311832288, 1446871832, 961598396, 736164961, 982481457, 733743947, 184898113, 1887054360, 1438205994], [1094927220, 1034860427, 683195013, 1101232373, 2011279587, 999243440, 1155432287, 1563536361, 1613003794, 1340295070, 569651539, 1590404878, 926944400, 1259710618, 1102531898], [348520216, 2063965543, 1852347376, 1156268316, 748985337, 1640344758, 907445593, 321239817, 2027870002, 1627846853, 617635142, 1160250604, 1936332804], [1532246012, 1952190481, 94056311, 1932253571, 1347037157, 1182570812, 1650104665, 783676123, 423803633, 1067498463, 1578617933], [384691742, 1301256140, 468462465, 729914195, 923815039, 1566886213, 1396893621, 1730987952, 1931521249], [1167270272, 712883419, 440145388, 1485974205, 1499014369, 1351114065, 1995462869], [1749275169, 788793217, 531655698, 1863946877], [0, 0, 1]],
    [[35, 1820, 868061429, 662643069, 271065510, 644182346, 1419468843, 1243694563, 994968951, 1737192210, 285914917, 882781946, 1379805529, 1715907680, 420868605, 97375272, 1546593942, 94917101, 1860802715, 94271977, 642074928], [89098490, 1998374480, 751290479, 270176013, 329266385, 58203793, 1223763916, 1010787635, 1756923351, 759057945, 1872811216, 862065826, 411841508, 1884986427, 237379918, 628055897, 586298086, 611329182, 775951630], [1458020706, 1328897768, 99624784, 1721728903, 176018106, 299011104, 1205264581, 1197623928, 1141979276, 1466270609, 1501893354, 162900908, 22445360, 2041471172, 1405732245, 403833483, 313142338], [1976060250, 544219700, 1965962646, 2102677888, 1141311968, 1294287554, 494123246, 1885694557, 616276602, 1032770866, 156005584, 263713110, 816578169, 307039287, 311080836], [1643217122, 66281859, 36493469, 1937508321, 2062803567, 1503748731, 1007215478, 972524589, 1940511693, 2033159146, 1372492573, 1319940220, 680068705], [459491322, 317025828, 2068468522, 914402881, 1232055968, 792840728, 691369434, 1845596893, 2041361570, 565591879, 599438700], [555589283, 1718393190, 60310877, 1948994, 492487824, 1565075964, 1575323701, 227023437, 1719136062], [1931511005, 430912662, 81505471, 1435139821, 835494281, 453065550, 153528591], [325843622, 1137938693, 965534776, 178549514], [], [1]]
  ]
private theorem cell_63_9 : (CJ0.blockMatrix source 63 ((9 : ℤ)-28)).rank ≤ 116 :=
  Fast.cell (z := matrix_63_9) (Fast.bands [(35, 35, 1), (36, 36, 2), (37, 37, 3), (38, 38, 4), (39, 39, 5), (40, 40, 6), (41, 41, 7), (42, 42, 8), (43, 43, 9), (44, 44, 10), (45, 46, 10), (46, 48, 10), (47, 50, 10), (48, 52, 9), (49, 54, 8), (50, 56, 7), (51, 58, 6), (52, 60, 4), (53, 62, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_63 (u : ℕ) : ℕ :=
  match u with
  | 9 => 116
  | u => nominal 63 u

private theorem bound_63 (u : ℕ) :
    (CJ0.blockMatrix source 63 ((u : ℤ)-28)).rank ≤ allowance_63 u := by
  unfold allowance_63
  split
  · exact cell_63_9
  · exact (block_rank_le 63 _).trans (rank_le_nominal 63 _)

theorem grade_63 : (∑ u ∈ Finset.range (93-63), (CJ0.blockMatrix source 63 ((u : ℤ)-28)).rank) ≤ 1513 := by
  refine (Finset.sum_le_sum fun u _ => bound_63 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_63)]
  decide +kernel

private def matrix_64_9 : CJ1.Block where
  bank := .leftLow
  cap := 109
  free := [(9, 1)]
  vectors := [
    [[615537414, 1278423861, 852282605, 1278424411, 852289601, 70278, 573937, 3935568, 23121462, 828411839, 531793626, 2127174504, 1230256007, 1188364841, 1806084837, 554813366, 20666059, 1675558463, 484889017, 806594641], [615537414, 662886447, 189396158, 1089028253, 1893967781, 236808930, 1894471440, 240170561, 1913657334, 1045460938, 1617039121, 510135383, 720120624, 468244217, 1337840620, 1347679179, 803693313, 871865150], [615537414, 47349033, 142047125, 946981128, 946986653, 1420528710, 473942730, 1896934264, 16723070, 1028737868, 588301253, 2052540563, 798286494, 1800664156, 1667882897, 1810502715], [615537414, 1562518052, 710235506, 236745622, 710241031, 710287679, 1894361484, 2572780, 14150290, 1014587578, 1704420108, 348120455, 450166039, 1350498117], [615537414, 946980638, 1893961301, 473490754, 236750277, 473537402, 1420824082, 712455131, 1432401592, 1712892419, 2122234122, 356592766], [615537414, 331443224, 1562518077, 1041679110, 1325777600, 1278466235, 142357847, 570097284, 862304308, 850588111], [615537414, 1846612243, 1846612267, 1325773276, 4324, 1278461911, 994602369, 1706201348], [615537414, 1231074829, 615537438, 710235838, 1420474919, 1988693425], [615537414, 615537415, 23, 710235815], [615537414, 1]]
  ]
private theorem cell_64_9 : (CJ0.blockMatrix source 64 ((9 : ℤ)-28)).rank ≤ 109 :=
  Fast.cell (z := matrix_64_9) (Fast.bands [(36, 36, 1), (37, 37, 2), (38, 38, 3), (39, 39, 4), (40, 40, 5), (41, 41, 6), (42, 42, 7), (43, 43, 8), (44, 44, 9), (45, 45, 10), (46, 47, 10), (47, 49, 10), (48, 51, 10), (49, 53, 9), (50, 55, 8), (51, 57, 7), (52, 59, 6), (53, 61, 4), (54, 63, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_64 (u : ℕ) : ℕ :=
  match u with
  | 9 => 109
  | u => nominal 64 u

private theorem bound_64 (u : ℕ) :
    (CJ0.blockMatrix source 64 ((u : ℤ)-28)).rank ≤ allowance_64 u := by
  unfold allowance_64
  split
  · exact cell_64_9
  · exact (block_rank_le 64 _).trans (rank_le_nominal 64 _)

theorem grade_64 : (∑ u ∈ Finset.range (93-64), (CJ0.blockMatrix source 64 ((u : ℤ)-28)).rank) ≤ 1396 := by
  refine (Finset.sum_le_sum fun u _ => bound_64 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_64)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_65_8 : CJ1.Block where
  bank := .leftLow
  cap := 106
  free := [(8, 2), (8, 3), (9, 0), (9, 1)]
  vectors := [
    [[413659460, 48424668, 1807431516, 1597763075, 1516981364, 1410547455, 1303271351, 1300746766, 1326299367, 408355016, 1084314178, 1660892269, 1913585919, 1375065701, 269989882, 851040179, 1337672003, 2117317413, 755571003, 1812618933], [1837216622, 1215718910, 2003563482, 157893722, 947791739, 267327446, 1603224178, 1375697988, 1077284197, 703072043, 1730493368, 943331764, 1319459526, 337443717, 737796285, 76187773, 77363268, 480141907], [1130067351, 1666605261, 167855395, 722835282, 1211570032, 4422002, 1217417861, 87133409, 57273891, 819969840, 2085603073, 826288442, 1004523137, 1234112502, 1490897399, 1911043804], [422918080, 1401083721, 570978741, 1211152862, 2058440857, 1098034912, 847357733, 571360607, 1482864322, 1775739034, 1177016501, 750679230, 432340474, 1660657619], [1846475242, 419154290, 1091485707, 239302220, 1626820826, 684879231, 1807494574, 581141325, 1081398743, 822591628, 292367838, 493191137], [1139325971, 851523401, 1738634913, 1383042631, 1430497926, 1412033152, 2013532080, 897520312, 361163916, 1952126473], [432176700, 567484621, 390978546, 393198289, 692178731, 1091920741, 1992508926, 1079746316], [1855733862, 1697744383, 1319188092, 110603338, 225079908, 779554799], [1148584591, 2111596254, 1]],
    [[1045122605, 934791426, 1447853926, 1289098139, 1987969958, 674794388, 1141546351, 2065299651, 1676203312, 1534673226, 1465447980, 1932350708, 1543371158, 1161968605, 401478661, 47502096, 1031364541, 1482460709, 1537731410, 1817071615], [635211227, 2012047928, 1345838292, 453212350, 451691380, 1967151285, 342542684, 1347594732, 834808770, 1100158973, 848161022, 2003277366, 626194239, 191456702, 1661350271, 1307322863, 846062827, 540299694], [225299849, 1778420753, 1485777159, 1820440940, 1087297762, 167854478, 2054834869, 1298863831, 166747594, 702903241, 858637934, 1350346959, 156240200, 941212351, 1589147806, 1905316522], [1946094904, 233909901, 637936393, 388028295, 1819086608, 778364550, 727020302, 996691081, 1506718049, 890428384, 1118052944, 1418864581, 1333637756, 2108401404], [1536183526, 1639928238, 1833994726, 1315690045, 992263661, 1726830471, 771423098, 1009588701, 2049470166, 1113567025, 310127467, 868889195], [1126272148, 1735062898, 1713511591, 749255167, 1715505312, 479557923, 1594865678, 1026749671, 1046641745, 1257944982], [716360770, 519313881, 1177459287, 735611016, 1288575978, 1481239460, 209549859, 1180932648], [306449392, 123387620, 1126810113, 699877593, 950221027, 1583852660], [2027244447, 547284115, 0, 1]],
    [[1599600523, 1745884943, 176361383, 907436580, 1349142956, 124736980, 1285397390, 366694403, 1225812063, 1747776142, 1558293732, 1016180413, 1991540277, 1100038588, 535197781, 1383362210, 1712742005, 1451834549, 1257868864, 268088541], [941438102, 13141456, 896344247, 1820673608, 1906524172, 1494509613, 432785021, 591151278, 152388821, 1314733934, 287108755, 1867811414, 1978611576, 2021232815, 1320165004, 1819480579, 1466430270, 1304206476], [283275681, 1727429244, 35182287, 598098879, 612459693, 592899459, 770933267, 1677118635, 397510464, 845036238, 1688515139, 1202299842, 1608190880, 350262159, 1696553315, 1906618480], [1755819693, 496629008, 2010507539, 1320363937, 124770425, 1477010337, 1346795765, 134350659, 250665861, 534677089, 1329267527, 720606405, 50511145, 2033474912], [1097657272, 582153614, 586419874, 47237845, 1596913467, 1500303719, 279158032, 1357260863, 1640255684, 349290297, 1747649936, 1506136021], [439494851, 1984003062, 180551328, 1863258649, 1387170006, 79825374, 665306983, 1728047791, 1835840794, 1664286897], [1912038863, 440764486, 949121071, 1701375481, 552071810, 758874373, 55949816, 1783010573], [1253876442, 213850752, 917641840, 1388600023, 954312738, 2053561622], [595714021, 1303261860], [1]],
    [[316820591, 495979834, 302934437, 821089617, 1110869724, 1529621593, 1753792760, 1841361932, 229035987, 1384542104, 953914435, 1183663907, 1706365588, 378709725, 2070471859, 1757577552, 1938478656, 1583385408, 1497694912, 293587197], [65044636, 2001754614, 789768845, 1853911919, 1797636029, 340578823, 2020547143, 854757125, 1058034428, 222459774, 1552067752, 1677243820, 1862122513, 691778675, 1810179903, 1495404405, 1474434537, 991963408], [1943975114, 1880374871, 1706094058, 1304415357, 1877301400, 1949202820, 1454164998, 1182420221, 1908248112, 438942721, 1939713496, 956589524, 1519474534, 733554059, 1269395131, 151174911], [1692199159, 131840605, 165875778, 1572808317, 1254305073, 1100304721, 1331273978, 655560636, 350200555, 985253713, 884536701, 1361035105, 338349013, 1310666146], [1440423204, 1017564682, 1805905439, 1804990139, 491746096, 2102240870, 843470997, 1132772576, 1255670987, 718557698, 821184114, 187554322], [1188647249, 276134236, 1609442310, 23257550, 1683209987, 697991687, 1480956395, 1767728466, 373028771, 1799220631], [936871294, 38255700, 951864959, 1649130396, 801769660, 1538199195, 1361225484, 1080370177], [685095339, 303929074, 1208551954, 326993745, 1066875071, 1073475432], [433319384, 1073154358], [0, 1]]
  ]
private theorem cell_65_8 : (CJ0.blockMatrix source 65 ((8 : ℤ)-28)).rank ≤ 106 :=
  Fast.cell (z := matrix_65_8) (Fast.bands [(37, 37, 1), (38, 38, 2), (39, 39, 3), (40, 40, 4), (41, 41, 5), (42, 42, 6), (43, 43, 7), (44, 44, 8), (45, 45, 9), (46, 47, 9), (47, 49, 9), (48, 51, 9), (49, 53, 9), (50, 55, 8), (51, 57, 7), (52, 59, 6), (53, 61, 5), (54, 63, 3), (55, 65, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_65 (u : ℕ) : ℕ :=
  match u with
  | 8 => 106
  | u => nominal 65 u

private theorem bound_65 (u : ℕ) :
    (CJ0.blockMatrix source 65 ((u : ℤ)-28)).rank ≤ allowance_65 u := by
  unfold allowance_65
  split
  · exact cell_65_8
  · exact (block_rank_le 65 _).trans (rank_le_nominal 65 _)

theorem grade_65 : (∑ u ∈ Finset.range (93-65), (CJ0.blockMatrix source 65 ((u : ℤ)-28)).rank) ≤ 1282 := by
  refine (Finset.sum_le_sum fun u _ => bound_65 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_65)]
  decide +kernel

private def matrix_66_8 : CJ1.Block where
  bank := .leftLow
  cap := 99
  free := [(9, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028990103], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 215553195], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2092385865], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6096454], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129855765], [0, 0, 0, 0, 0, 0, 0, 0, 101270], [0, 0, 0, 0, 0, 0, 2130696553], [0, 0, 0, 0, 741], [0, 0, 2130706395], [1]]
  ]
private theorem cell_66_8 : (CJ0.blockMatrix source 66 ((8 : ℤ)-28)).rank ≤ 99 :=
  Fast.cell (z := matrix_66_8) (Fast.bands [(38, 38, 1), (39, 39, 2), (40, 40, 3), (41, 41, 4), (42, 42, 5), (43, 43, 6), (44, 44, 7), (45, 45, 8), (46, 46, 9), (47, 48, 9), (48, 50, 9), (49, 52, 9), (50, 54, 9), (51, 56, 8), (52, 58, 7), (53, 60, 6), (54, 62, 5), (55, 64, 3), (56, 66, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_66 (u : ℕ) : ℕ :=
  match u with
  | 8 => 99
  | u => nominal 66 u

private theorem bound_66 (u : ℕ) :
    (CJ0.blockMatrix source 66 ((u : ℤ)-28)).rank ≤ allowance_66 u := by
  unfold allowance_66
  split
  · exact cell_66_8
  · exact (block_rank_le 66 _).trans (rank_le_nominal 66 _)

theorem grade_66 : (∑ u ∈ Finset.range (93-66), (CJ0.blockMatrix source 66 ((u : ℤ)-28)).rank) ≤ 1175 := by
  refine (Finset.sum_le_sum fun u _ => bound_66 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_66)]
  decide +kernel

private def matrix_67_7 : CJ1.Block where
  bank := .leftLow
  cap := 95
  free := [(7, 4), (8, 0), (8, 1), (8, 2), (9, 0)]
  vectors := [
    [[832707381, 1886778243, 1814800507, 705812631, 1361868237, 100767207, 1921874476, 334662964, 984457438, 1699262281, 1807484065, 1553851597, 2098207231, 873405670, 247510063, 1119169463, 1012380113, 1560351941, 973620023], [832707381, 1054070862, 760729645, 2075789419, 1416785251, 814688389, 1107186087, 1358183310, 1756980561, 2072988153, 1865202345, 1819355685, 278851546, 594554124, 1404870359, 756998193, 678852424], [832707381, 221363481, 539366164, 1536423255, 2011068429, 934326393, 172859694, 1185323616, 571656945, 1501331208, 363871137, 1455484548, 1146491801, 1940432860, 26194520], [832707381, 1519362533, 1150710064, 385713191, 1625355238, 1439677588, 863888539, 321435077, 250221868, 1251109340, 1403649002, 840986322, 1311594934], [832707381, 686655152, 464054912, 2052364712, 1703696959, 1866687062, 1127907910, 1324233600, 565406519, 930507363, 1996369366], [832707381, 1984654204, 610107141, 1442257571, 261439388, 1605247674, 1698029231, 164505776, 324672222], [832707381, 1151946823, 1588866751, 1984097253, 1495061448, 944670936, 2006088687], [832707381, 319239442, 1319327002, 479968970, 1]],
    [[51223118, 737788175, 47463699, 854346582, 1731913263, 113963898, 968693133, 222730732, 298872517, 173515802, 1241665556, 737306147, 101515010, 999191244, 1851398002, 496360253, 2119617478, 208550800, 263999396], [51223118, 686565057, 1491605075, 1493447940, 238465323, 2006205008, 1093194558, 1260242607, 1169336343, 1134885892, 106779664, 630526483, 1601694960, 1528202717, 781174081, 274000518, 974069338], [51223118, 635341939, 856263136, 637184804, 1731986952, 274218056, 818976502, 441266105, 728070238, 406815654, 1830670443, 930562473, 1872279903, 1308757054, 1784880022], [51223118, 584118821, 272144315, 365040489, 1366946463, 1037978026, 1911704909, 660267629, 67802609, 339013045, 686510125, 1100474739, 1635699635], [51223118, 532895703, 1869955045, 625791877, 741154586, 296823440, 1614881469, 1176092593, 2058857894, 1917026565, 1985236487], [51223118, 481672585, 1388282460, 1368215850, 1503645169, 923884704, 15673061, 1880316856, 1074398739], [51223118, 430449467, 957832993, 410382857, 1734993668, 1598322594, 1094587911], [51223118, 379226349, 548048008, 1776247963], [1]],
    [[1593150360, 1857456407, 1008450017, 1106448842, 810855342, 762352398, 87876084, 323299681, 1713872242, 1328061703, 488982635, 1657435304, 1953969524, 221316013, 527563009, 624893852, 1565675734, 302710790, 857927951], [1593150360, 264306047, 744143970, 362304872, 448550470, 313801928, 1904780589, 549225525, 1164646717, 163414986, 325567649, 1331867655, 622101869, 1729920577, 1733299571, 425686198, 695810958], [1593150360, 801862120, 2072988283, 420023022, 28527448, 285274480, 1619506109, 1060425849, 104220868, 59194118, 266373531, 1065494124, 434073417, 1413666408, 1942347528], [1593150360, 1339418193, 733570090, 1817159365, 342074516, 2073906397, 1676306145, 1514826137, 720101164, 1469799387, 1646583224, 49162730, 1493607945], [1593150360, 1876974266, 987302257, 829857108, 1642923841, 430982556, 1245323589, 269502548, 1791147055, 14246760, 1116449928], [1593150360, 283823906, 703478351, 126378757, 1516545084, 1045143905, 1240515153, 1026366451, 1744603572], [1593150360, 821379979, 2012804805, 244280385, 1744747591, 1019737853, 1805675079], [1593150360, 1358936052, 2051840523, 2117200335], [0, 1]],
    [[514991364, 1140332755, 463907484, 1958215413, 1975906851, 1799214640, 378379409, 267616998, 41124288, 219329536, 178566246, 940432159, 863237555, 2102224635, 1130066725, 1033480397, 1130108613, 1193945575, 2010104351], [514991364, 625341391, 1969272526, 2119649320, 1986963964, 1942957109, 566128733, 1832194698, 339636023, 2010399946, 298872733, 641559426, 221678129, 1880546506, 1522283176, 1823745898, 861387720], [514991364, 110350027, 1858922499, 260726821, 1726237143, 216719966, 349408767, 1482785931, 987556525, 1022843421, 1406735745, 1365530114, 2099051579, 1102156385, 1028645332], [514991364, 1726065096, 132857403, 127869418, 1598367725, 749058674, 1731056526, 1882435838, 1235827120, 1917722734, 1474650253, 837870063, 14285436], [514991364, 1211073732, 1052490104, 1206085747, 392281978, 356776696, 1374279830, 508156008, 743789911, 67777796, 1153085616], [514991364, 696082368, 356407736, 849678011, 1673310400, 814172729, 171240586, 23605965, 2008673833], [514991364, 181091004, 175316732, 674361279, 778322781, 620157143, 1532027985], [514991364, 1796806073, 316798686, 1673138366], [0, 0, 1]],
    [[1262010184, 359258015, 291416464, 984083486, 1320220808, 93775232, 797089472, 823310096, 781361472, 2036554751, 1262052241, 822559557, 1486568514, 1589552271, 164203445, 459769646, 164999317, 1377901595, 1564567597], [1262010184, 1227954264, 1194168633, 1920621286, 1530305955, 694175710, 102913762, 720396334, 60965138, 1975589613, 1417169061, 1536096929, 2081178018, 1639080686, 1224196715, 559869134, 804762064], [1262010184, 2096650513, 1228224553, 692396733, 837909222, 1986972921, 246647274, 473749060, 1717922511, 257667102, 1159501959, 376594970, 1529264207, 1764613418, 463704831], [1262010184, 834640329, 393584224, 298812509, 539096713, 1447876208, 929477499, 1674977994, 42944517, 214722585, 319171178, 1004586166, 259230376], [1262010184, 1703336578, 820954079, 1608564863, 1061238283, 386637925, 542839574, 1132138420, 1347769711, 1287778124, 602838376], [1262010184, 441326394, 379627685, 1228937178, 1963007538, 554336820, 1122864701, 448513335, 1942692196], [1262010184, 1310022643, 1200311475, 28625703, 2003894241, 1129453552, 1409353026], [1262010184, 48012459, 1757762168, 1959738892], [], [1]]
  ]
private theorem cell_67_7 : (CJ0.blockMatrix source 67 ((7 : ℤ)-28)).rank ≤ 95 :=
  Fast.cell (z := matrix_67_7) (Fast.bands [(39, 39, 1), (40, 40, 2), (41, 41, 3), (42, 42, 4), (43, 43, 5), (44, 44, 6), (45, 45, 7), (46, 46, 8), (47, 48, 8), (48, 50, 8), (49, 52, 8), (50, 54, 8), (51, 56, 8), (52, 58, 7), (53, 60, 6), (54, 62, 5), (55, 64, 4), (56, 66, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_67 (u : ℕ) : ℕ :=
  match u with
  | 7 => 95
  | u => nominal 67 u

private theorem bound_67 (u : ℕ) :
    (CJ0.blockMatrix source 67 ((u : ℤ)-28)).rank ≤ allowance_67 u := by
  unfold allowance_67
  split
  · exact cell_67_7
  · exact (block_rank_le 67 _).trans (rank_le_nominal 67 _)

theorem grade_67 : (∑ u ∈ Finset.range (93-67), (CJ0.blockMatrix source 67 ((u : ℤ)-28)).rank) ≤ 1071 := by
  refine (Finset.sum_le_sum fun u _ => bound_67 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_67)]
  decide +kernel

private def matrix_68_7 : CJ1.Block where
  bank := .leftLow
  cap := 88
  free := [(8, 0), (8, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 377348994, 769907054], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2067814934, 1390727732], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9366819, 95297202], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129484674, 2120253606], [0, 0, 0, 0, 0, 0, 0, 0, 135751, 937916], [0, 0, 0, 0, 0, 0, 2130694092, 2130641858], [0, 0, 0, 0, 861, 3034], [0, 0, 2130706392, 2130706360], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 314457495], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2077181753], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8145060], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129620425], [0, 0, 0, 0, 0, 0, 0, 0, 0, 123410], [0, 0, 0, 0, 0, 0, 0, 2130694953], [0, 0, 0, 0, 0, 820], [0, 0, 0, 2130706393], [0, 1]]
  ]
private theorem cell_68_7 : (CJ0.blockMatrix source 68 ((7 : ℤ)-28)).rank ≤ 88 :=
  Fast.cell (z := matrix_68_7) (Fast.bands [(40, 40, 1), (41, 41, 2), (42, 42, 3), (43, 43, 4), (44, 44, 5), (45, 45, 6), (46, 46, 7), (47, 47, 8), (48, 49, 8), (49, 51, 8), (50, 53, 8), (51, 55, 8), (52, 57, 8), (53, 59, 7), (54, 61, 6), (55, 63, 5), (56, 65, 4), (57, 67, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_68 (u : ℕ) : ℕ :=
  match u with
  | 7 => 88
  | u => nominal 68 u

private theorem bound_68 (u : ℕ) :
    (CJ0.blockMatrix source 68 ((u : ℤ)-28)).rank ≤ allowance_68 u := by
  unfold allowance_68
  split
  · exact cell_68_7
  · exact (block_rank_le 68 _).trans (rank_le_nominal 68 _)

theorem grade_68 : (∑ u ∈ Finset.range (93-68), (CJ0.blockMatrix source 68 ((u : ℤ)-28)).rank) ≤ 974 := by
  refine (Finset.sum_le_sum fun u _ => bound_68 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_68)]
  decide +kernel

private def matrix_69_6 : CJ1.Block where
  bank := .rightLow
  cap := 84
  free := [(8, 3), (10, 3), (12, 3), (14, 3), (16, 3)]
  vectors := [
    [[0, 1], [2, 2130706429], [1, 2130706423, 6], [2130706427, 20, 2130706429], [0, 15, 2130706413, 1], [0, 2130706413, 10], [0, 0, 15, 2130706431], [0, 0, 2130706427], [0, 0, 0, 1]],
    [[0, 3], [6, 2130706422], [3, 2130706406, 15], [2130706418, 48, 2130706424], [1, 30, 2130706391, 2], [2130706427, 2130706403, 18], [0, 15, 15, 2130706430], [0, 2130706413, 2130706430], [0, 0, 15], [0, 0, 2130706427], [0, 0, 0, 1]],
    [[0, 6], [12, 2130706413], [6, 2130706385, 25], [2130706409, 76, 2130706419], [4, 36, 2130706373, 3], [2130706413, 2130706409, 24], [1, 40, 6, 2130706429], [2130706427, 2130706393], [0, 15, 20], [0, 2130706413, 2130706429], [0, 0, 15], [0, 0, 2130706427], [0, 0, 0, 1]],
    [[0, 10], [20, 2130706403], [10, 2130706363, 35], [2130706403, 100, 2130706414], [10, 30, 2130706358, 4], [2130706393, 2130706423, 30], [5, 60, 0, 2130706428], [2130706408, 2130706393], [1, 50, 10], [2130706427, 2130706383], [0, 15, 25], [0, 2130706413, 2130706428], [0, 0, 15], [0, 0, 2130706427], [0, 0, 0, 1]],
    [[0, 15], [30, 2130706393], [15, 2130706343, 45], [2130706403, 120, 2130706409], [20, 15, 2130706343, 5], [2130706373, 0, 36], [15, 60, 0, 2130706427], [2130706373, 2130706413], [6, 90], [2130706403, 2130706373], [1, 60, 15], [2130706427, 2130706373], [0, 15, 30], [0, 2130706413, 2130706427], [0, 0, 15], [0, 0, 2130706427], [0, 0, 0, 1]]
  ]
private theorem cell_69_6 : (CJ0.blockMatrix source 69 ((6 : ℤ)-28)).rank ≤ 84 :=
  Fast.cell (z := matrix_69_6) (Fast.bands [(0, 52, 18), (1, 53, 16), (2, 54, 14), (3, 55, 12), (4, 56, 10), (5, 57, 8), (6, 58, 6), (7, 59, 4), (8, 60, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_69_7 : CJ1.Block where
  bank := .leftLow
  cap := 80
  free := [(8, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 377348994], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2067814934], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9366819], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129484674], [0, 0, 0, 0, 0, 0, 0, 0, 135751], [0, 0, 0, 0, 0, 0, 2130694092], [0, 0, 0, 0, 861], [0, 0, 2130706392], [1]]
  ]
private theorem cell_69_7 : (CJ0.blockMatrix source 69 ((7 : ℤ)-28)).rank ≤ 80 :=
  Fast.cell (z := matrix_69_7) (Fast.bands [(41, 41, 1), (42, 42, 2), (43, 43, 3), (44, 44, 4), (45, 45, 5), (46, 46, 6), (47, 47, 7), (48, 48, 8), (49, 50, 8), (50, 52, 8), (51, 54, 8), (52, 56, 8), (53, 58, 8), (54, 60, 7), (55, 62, 6), (56, 64, 5), (57, 66, 4), (58, 68, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_69 (u : ℕ) : ℕ :=
  match u with
  | 6 => 84
  | 7 => 80
  | u => nominal 69 u

private theorem bound_69 (u : ℕ) :
    (CJ0.blockMatrix source 69 ((u : ℤ)-28)).rank ≤ allowance_69 u := by
  unfold allowance_69
  split
  · exact cell_69_6
  · exact cell_69_7
  · exact (block_rank_le 69 _).trans (rank_le_nominal 69 _)

theorem grade_69 : (∑ u ∈ Finset.range (93-69), (CJ0.blockMatrix source 69 ((u : ℤ)-28)).rank) ≤ 880 := by
  refine (Finset.sum_le_sum fun u _ => bound_69 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_69)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_70_6 : CJ1.Block where
  bank := .leftLow
  cap := 77
  free := [(7, 0), (7, 1), (7, 2), (8, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2030822033, 928098257, 276369668], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13983816, 145545840, 880480986], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128994129, 2115723773, 2052362453], [0, 0, 0, 0, 0, 0, 0, 0, 178365, 1259940, 5537070], [0, 0, 0, 0, 0, 0, 2130691253, 2130625253, 2130418585], [0, 0, 0, 0, 990, 3564, 9556], [0, 0, 2130706389, 2130706353, 2130706289], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2044805849, 1099899425], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12271512, 127316937], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129172494, 2117325263], [0, 0, 0, 0, 0, 0, 0, 0, 0, 163185, 1149390], [0, 0, 0, 0, 0, 0, 0, 2130692243, 2130630753], [0, 0, 0, 0, 0, 946, 3397], [0, 0, 0, 2130706390, 2130706355], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2057077361], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10737573], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129335679], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148995], [0, 0, 0, 0, 0, 0, 0, 0, 2130693189], [0, 0, 0, 0, 0, 0, 903], [0, 0, 0, 0, 2130706391], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1619969908], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 377348994], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2083872338], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4887036], [0, 0, 0, 0, 0, 0, 0, 0, 2130299180], [0, 0, 0, 0, 0, 0, 24682], [0, 0, 0, 0, 2130705572], [], [1]]
  ]
private theorem cell_70_6 : (CJ0.blockMatrix source 70 ((6 : ℤ)-28)).rank ≤ 77 :=
  Fast.cell (z := matrix_70_6) (Fast.bands [(42, 42, 1), (43, 43, 2), (44, 44, 3), (45, 45, 4), (46, 46, 5), (47, 47, 6), (48, 48, 7), (49, 50, 7), (50, 52, 7), (51, 54, 7), (52, 56, 7), (53, 58, 7), (54, 60, 7), (55, 62, 6), (56, 64, 5), (57, 66, 4), (58, 68, 3), (59, 70, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_70 (u : ℕ) : ℕ :=
  match u with
  | 6 => 77
  | u => nominal 70 u

private theorem bound_70 (u : ℕ) :
    (CJ0.blockMatrix source 70 ((u : ℤ)-28)).rank ≤ allowance_70 u := by
  unfold allowance_70
  split
  · exact cell_70_6
  · exact (block_rank_le 70 _).trans (rank_le_nominal 70 _)

theorem grade_70 : (∑ u ∈ Finset.range (93-70), (CJ0.blockMatrix source 70 ((u : ℤ)-28)).rank) ≤ 793 := by
  refine (Finset.sum_le_sum fun u _ => bound_70 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_70)]
  decide +kernel

private def matrix_71_5 : CJ1.Block where
  bank := .rightLow
  cap := 72
  free := [(6, 2), (8, 2), (10, 2), (12, 2), (14, 2)]
  vectors := [
    [[2130706432], [2130706432, 4], [5, 2130706427], [0, 2130706423, 4], [0, 10, 2130706432], [0, 0, 2130706428], [0, 0, 1]],
    [[2130706431], [2130706431, 7], [8, 2130706424], [2130706432, 2130706421, 5], [5, 8, 2130706432], [0, 2130706423, 2130706431], [0, 10], [0, 0, 2130706428], [0, 0, 1]],
    [[2130706430], [2130706430, 9], [9, 2130706423], [2130706430, 2130706424, 5], [12, 3, 2130706432], [2130706432, 2130706415], [5, 12], [0, 2130706423, 2130706430], [0, 10], [0, 0, 2130706428], [0, 0, 1]],
    [[2130706429], [2130706429, 10], [8, 2130706423], [2130706427, 2130706429, 5], [18, 0, 2130706432], [2130706429, 2130706415], [16, 6], [2130706432, 2130706409], [5, 16], [0, 2130706423, 2130706429], [0, 10], [0, 0, 2130706428], [0, 0, 1]],
    [[2130706428], [2130706428, 10], [5, 2130706423], [2130706423, 0, 5], [20, 0, 2130706432], [2130706423, 2130706423], [30], [2130706428, 2130706403], [20, 10], [2130706432, 2130706403], [5, 20], [0, 2130706423, 2130706428], [0, 10], [0, 0, 2130706428], [0, 0, 1]]
  ]
private theorem cell_71_5 : (CJ0.blockMatrix source 71 ((5 : ℤ)-28)).rank ≤ 72 :=
  Fast.cell (z := matrix_71_5) (Fast.bands [(0, 55, 17), (1, 56, 15), (2, 57, 13), (3, 58, 11), (4, 59, 9), (5, 60, 7), (6, 61, 5), (7, 62, 3), (8, 63, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_71_6 : CJ1.Block where
  bank := .leftLow
  cap := 70
  free := [(7, 0), (7, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2030822033, 928098257], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13983816, 145545840], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128994129, 2115723773], [0, 0, 0, 0, 0, 0, 0, 0, 178365, 1259940], [0, 0, 0, 0, 0, 0, 2130691253, 2130625253], [0, 0, 0, 0, 990, 3564], [0, 0, 2130706389, 2130706353], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2044805849], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12271512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129172494], [0, 0, 0, 0, 0, 0, 0, 0, 0, 163185], [0, 0, 0, 0, 0, 0, 0, 2130692243], [0, 0, 0, 0, 0, 946], [0, 0, 0, 2130706390], [0, 1]]
  ]
private theorem cell_71_6 : (CJ0.blockMatrix source 71 ((6 : ℤ)-28)).rank ≤ 70 :=
  Fast.cell (z := matrix_71_6) (Fast.bands [(43, 43, 1), (44, 44, 2), (45, 45, 3), (46, 46, 4), (47, 47, 5), (48, 48, 6), (49, 49, 7), (50, 51, 7), (51, 53, 7), (52, 55, 7), (53, 57, 7), (54, 59, 7), (55, 61, 7), (56, 63, 6), (57, 65, 5), (58, 67, 4), (59, 69, 3), (60, 71, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_71 (u : ℕ) : ℕ :=
  match u with
  | 5 => 72
  | 6 => 70
  | u => nominal 71 u

private theorem bound_71 (u : ℕ) :
    (CJ0.blockMatrix source 71 ((u : ℤ)-28)).rank ≤ allowance_71 u := by
  unfold allowance_71
  split
  · exact cell_71_5
  · exact cell_71_6
  · exact (block_rank_le 71 _).trans (rank_le_nominal 71 _)

theorem grade_71 : (∑ u ∈ Finset.range (93-71), (CJ0.blockMatrix source 71 ((u : ℤ)-28)).rank) ≤ 709 := by
  refine (Finset.sum_le_sum fun u _ => bound_71 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_71)]
  decide +kernel

private def matrix_72_5 : CJ1.Block where
  bank := .leftLow
  cap := 66
  free := [(6, 0), (6, 1), (6, 2), (6, 3), (7, 0), (7, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20358520, 216113520, 1334818800, 2003336702], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373, 2109749133, 2018835905, 1667606033], [0, 0, 0, 0, 0, 0, 0, 0, 230300, 1658160, 7438408, 26605572], [0, 0, 0, 0, 0, 0, 2130688009, 2130606041, 2130343076, 2129614854], [0, 0, 0, 0, 1128, 4136, 11322, 27408], [0, 0, 2130706386, 2130706346, 2130706273, 2130706141], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18009460, 190688400, 1174640544], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128587673, 2111849469, 2030303153], [0, 0, 0, 0, 0, 0, 0, 0, 0, 211876, 1522048, 6811381], [0, 0, 0, 0, 0, 0, 0, 2130689137, 2130612386, 2130366815], [0, 0, 0, 0, 0, 1081, 3956, 10806], [0, 0, 0, 2130706387, 2130706348, 2130706277], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15890700, 167805792], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128799549, 2113777973], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194580, 1394490], [0, 0, 0, 0, 0, 0, 0, 0, 2130690218, 2130618458], [0, 0, 0, 0, 0, 0, 1035, 3780], [0, 0, 0, 0, 2130706388, 2130706350], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13983816], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128994129], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 178365], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130691253], [0, 0, 0, 0, 0, 0, 0, 990], [0, 0, 0, 0, 0, 2130706389], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 599306400, 907432653], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2060787353, 1394415713], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6849216, 60644100], [0, 0, 0, 0, 0, 0, 0, 0, 2130171338, 2126881073], [0, 0, 0, 0, 0, 0, 30360, 164340], [0, 0, 0, 0, 2130705443, 2130702825], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 515403504], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2069348873], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6135756], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130216878], [0, 0, 0, 0, 0, 0, 0, 28380], [0, 0, 0, 0, 0, 2130705487], [], [0, 1]]
  ]
private theorem cell_72_5 : (CJ0.blockMatrix source 72 ((5 : ℤ)-28)).rank ≤ 66 :=
  Fast.cell (z := matrix_72_5) (Fast.bands [(44, 44, 1), (45, 45, 2), (46, 46, 3), (47, 47, 4), (48, 48, 5), (49, 49, 6), (50, 51, 6), (51, 53, 6), (52, 55, 6), (53, 57, 6), (54, 59, 6), (55, 61, 6), (56, 63, 6), (57, 65, 5), (58, 67, 4), (59, 69, 3), (60, 71, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_72_6 : CJ1.Block where
  bank := .leftLow
  cap := 63
  free := [(7, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2030822033], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13983816], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128994129], [0, 0, 0, 0, 0, 0, 0, 0, 178365], [0, 0, 0, 0, 0, 0, 2130691253], [0, 0, 0, 0, 990], [0, 0, 2130706389], [1]]
  ]
private theorem cell_72_6 : (CJ0.blockMatrix source 72 ((6 : ℤ)-28)).rank ≤ 63 :=
  Fast.cell (z := matrix_72_6) (Fast.bands [(44, 44, 1), (45, 45, 2), (46, 46, 3), (47, 47, 4), (48, 48, 5), (49, 49, 6), (50, 50, 7), (51, 52, 7), (52, 54, 7), (53, 56, 7), (54, 58, 7), (55, 60, 7), (56, 62, 7), (57, 64, 6), (58, 66, 5), (59, 68, 4), (60, 70, 3), (61, 72, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_72 (u : ℕ) : ℕ :=
  match u with
  | 5 => 66
  | 6 => 63
  | u => nominal 72 u

private theorem bound_72 (u : ℕ) :
    (CJ0.blockMatrix source 72 ((u : ℤ)-28)).rank ≤ allowance_72 u := by
  unfold allowance_72
  split
  · exact cell_72_5
  · exact cell_72_6
  · exact (block_rank_le 72 _).trans (rank_le_nominal 72 _)

theorem grade_72 : (∑ u ∈ Finset.range (93-72), (CJ0.blockMatrix source 72 ((u : ℤ)-28)).rank) ≤ 632 := by
  refine (Finset.sum_le_sum fun u _ => bound_72 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_72)]
  decide +kernel

private def matrix_73_4 : CJ1.Block where
  bank := .rightLow
  cap := 60
  free := [(4, 2), (6, 2), (8, 2), (10, 2), (12, 2)]
  vectors := [
    [[1], [2130706429], [0, 6], [0, 2130706429], [0, 0, 1]],
    [[1], [2130706430], [1, 3], [2130706429, 2130706432], [0, 6], [0, 2130706429], [0, 0, 1]],
    [[1], [2130706431], [2, 1], [2130706427], [1, 6], [2130706429, 2130706431], [0, 6], [0, 2130706429], [0, 0, 1]],
    [[1], [2130706432], [3], [2130706427], [3, 3], [2130706424], [1, 9], [2130706429, 2130706430], [0, 6], [0, 2130706429], [0, 0, 1]],
    [[1], [], [4], [2130706429], [6], [2130706421], [4, 6], [2130706421], [1, 12], [2130706429, 2130706429], [0, 6], [0, 2130706429], [0, 0, 1]]
  ]
private theorem cell_73_4 : (CJ0.blockMatrix source 73 ((4 : ℤ)-28)).rank ≤ 60 :=
  Fast.cell (z := matrix_73_4) (Fast.bands [(0, 58, 16), (1, 59, 14), (2, 60, 12), (3, 61, 10), (4, 62, 8), (5, 63, 6), (6, 64, 4), (7, 65, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_73_5 : CJ1.Block where
  bank := .leftLow
  cap := 60
  free := [(6, 0), (6, 1), (6, 2), (7, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20358520, 216113520, 1334818800], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373, 2109749133, 2018835905], [0, 0, 0, 0, 0, 0, 0, 0, 230300, 1658160, 7438408], [0, 0, 0, 0, 0, 0, 2130688009, 2130606041, 2130343076], [0, 0, 0, 0, 1128, 4136, 11322], [0, 0, 2130706386, 2130706346, 2130706273], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18009460, 190688400], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128587673, 2111849469], [0, 0, 0, 0, 0, 0, 0, 0, 0, 211876, 1522048], [0, 0, 0, 0, 0, 0, 0, 2130689137, 2130612386], [0, 0, 0, 0, 0, 1081, 3956], [0, 0, 0, 2130706387, 2130706348], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15890700], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128799549], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194580], [0, 0, 0, 0, 0, 0, 0, 0, 2130690218], [0, 0, 0, 0, 0, 0, 1035], [0, 0, 0, 0, 2130706388], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 599306400], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2060787353], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6849216], [0, 0, 0, 0, 0, 0, 0, 0, 2130171338], [0, 0, 0, 0, 0, 0, 30360], [0, 0, 0, 0, 2130705443], [], [1]]
  ]
private theorem cell_73_5 : (CJ0.blockMatrix source 73 ((5 : ℤ)-28)).rank ≤ 60 :=
  Fast.cell (z := matrix_73_5) (Fast.bands [(45, 45, 1), (46, 46, 2), (47, 47, 3), (48, 48, 4), (49, 49, 5), (50, 50, 6), (51, 52, 6), (52, 54, 6), (53, 56, 6), (54, 58, 6), (55, 60, 6), (56, 62, 6), (57, 64, 6), (58, 66, 5), (59, 68, 4), (60, 70, 3), (61, 72, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_73 (u : ℕ) : ℕ :=
  match u with
  | 4 => 60
  | 5 => 60
  | u => nominal 73 u

private theorem bound_73 (u : ℕ) :
    (CJ0.blockMatrix source 73 ((u : ℤ)-28)).rank ≤ allowance_73 u := by
  unfold allowance_73
  split
  · exact cell_73_4
  · exact cell_73_5
  · exact (block_rank_le 73 _).trans (rank_le_nominal 73 _)

theorem grade_73 : (∑ u ∈ Finset.range (93-73), (CJ0.blockMatrix source 73 ((u : ℤ)-28)).rank) ≤ 558 := by
  refine (Finset.sum_le_sum fun u _ => bound_73 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_73)]
  decide +kernel

private def matrix_74_4 : CJ1.Block where
  bank := .leftLow
  cap := 55
  free := [(5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (6, 0), (6, 1), (6, 2), (7, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127543923, 2102009583, 1974768833, 1472969633, 1888401666], [0, 0, 0, 0, 0, 0, 0, 0, 292825, 2143700, 9787750, 35672000, 113491840], [0, 0, 0, 0, 0, 0, 2130684333, 2130584033, 2130255583, 2129326103, 2126913473], [0, 0, 0, 0, 1275, 4750, 13233, 32664, 75320], [0, 0, 2130706383, 2130706339, 2130706257, 2130706105, 2130705825], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127836748, 2104716833, 1989762833, 1537453633], [0, 0, 0, 0, 0, 0, 0, 0, 0, 270725, 1978375, 9016000, 32794720], [0, 0, 0, 0, 0, 0, 0, 2130685608, 2130591283, 2130283024, 2129412513], [0, 0, 0, 0, 0, 1225, 4557, 12675, 31232], [0, 0, 0, 2130706384, 2130706341, 2130706261, 2130706113], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128107473, 2107215833, 2003580833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249900, 1822800, 8290800], [0, 0, 0, 0, 0, 0, 0, 0, 2130686833, 2130598241, 2130309329], [0, 0, 0, 0, 0, 0, 1176, 4368, 12129], [0, 0, 0, 0, 2130706385, 2130706343, 2130706265], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373, 2109518833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 230300, 1676584], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130688009, 2130604913], [0, 0, 0, 0, 0, 0, 0, 1128, 4183], [0, 0, 0, 0, 0, 2130706386, 2130706345], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128587673], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 211876], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2130689137], [0, 0, 0, 0, 0, 0, 0, 0, 1081], [0, 0, 0, 0, 0, 0, 2130706387], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2028913833, 1038393533, 1700418532], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9396240, 84750400, 457560040], [0, 0, 0, 0, 0, 0, 0, 0, 2130015533, 2125676681, 2107881353], [0, 0, 0, 0, 0, 0, 36848, 203040, 743587], [0, 0, 0, 0, 2130705305, 2130702250, 2130694843], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040659133, 1166670633], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8475040, 76275360], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130070805, 2126088401], [0, 0, 0, 0, 0, 0, 0, 34592, 190256], [0, 0, 0, 0, 0, 2130705352, 2130702431], [], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2051252933], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7627536], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2130122693], [0, 0, 0, 0, 0, 0, 0, 0, 32430], [0, 0, 0, 0, 0, 0, 2130705398], [], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 632440433], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 139838160], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2120432609], [0, 0, 0, 0, 0, 0, 0, 0, 535095], [0, 0, 0, 0, 0, 0, 2130691253], [], [], [1]]
  ]
private theorem cell_74_4 : (CJ0.blockMatrix source 74 ((4 : ℤ)-28)).rank ≤ 55 :=
  Fast.cell (z := matrix_74_4) (Fast.bands [(46, 46, 1), (47, 47, 2), (48, 48, 3), (49, 49, 4), (50, 50, 5), (51, 52, 5), (52, 54, 5), (53, 56, 5), (54, 58, 5), (55, 60, 5), (56, 62, 5), (57, 64, 5), (58, 66, 5), (59, 68, 4), (60, 70, 3), (61, 72, 2), (62, 74, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_74_5 : CJ1.Block where
  bank := .leftLow
  cap := 54
  free := [(6, 0), (6, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20358520, 216113520], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373, 2109749133], [0, 0, 0, 0, 0, 0, 0, 0, 230300, 1658160], [0, 0, 0, 0, 0, 0, 2130688009, 2130606041], [0, 0, 0, 0, 1128, 4136], [0, 0, 2130706386, 2130706346], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18009460], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128587673], [0, 0, 0, 0, 0, 0, 0, 0, 0, 211876], [0, 0, 0, 0, 0, 0, 0, 2130689137], [0, 0, 0, 0, 0, 1081], [0, 0, 0, 2130706387], [0, 1]]
  ]
private theorem cell_74_5 : (CJ0.blockMatrix source 74 ((5 : ℤ)-28)).rank ≤ 54 :=
  Fast.cell (z := matrix_74_5) (Fast.bands [(46, 46, 1), (47, 47, 2), (48, 48, 3), (49, 49, 4), (50, 50, 5), (51, 51, 6), (52, 53, 6), (53, 55, 6), (54, 57, 6), (55, 59, 6), (56, 61, 6), (57, 63, 6), (58, 65, 6), (59, 67, 5), (60, 69, 4), (61, 71, 3), (62, 73, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_74 (u : ℕ) : ℕ :=
  match u with
  | 4 => 55
  | 5 => 54
  | u => nominal 74 u

private theorem bound_74 (u : ℕ) :
    (CJ0.blockMatrix source 74 ((u : ℤ)-28)).rank ≤ allowance_74 u := by
  unfold allowance_74
  split
  · exact cell_74_4
  · exact cell_74_5
  · exact (block_rank_le 74 _).trans (rank_le_nominal 74 _)

theorem grade_74 : (∑ u ∈ Finset.range (93-74), (CJ0.blockMatrix source 74 ((u : ℤ)-28)).rank) ≤ 491 := by
  refine (Finset.sum_le_sum fun u _ => bound_74 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_74)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_75_3 : CJ1.Block where
  bank := .rightLow
  cap := 48
  free := [(4, 1), (6, 1), (8, 1), (10, 1)]
  vectors := [
    [[], [2130706432], [3], [0, 2130706430], [0, 1]],
    [[], [2130706432], [2], [2130706432, 2130706432], [3], [0, 2130706430], [0, 1]],
    [[], [2130706432], [1], [2130706431], [4], [2130706432, 2130706431], [3], [0, 2130706430], [0, 1]],
    [[], [2130706432], [], [2130706430], [3], [2130706430], [6], [2130706432, 2130706430], [3], [0, 2130706430], [0, 1]]
  ]
private theorem cell_75_3 : (CJ0.blockMatrix source 75 ((3 : ℤ)-28)).rank ≤ 48 :=
  Fast.cell (z := matrix_75_3) (Fast.bands [(0, 61, 15), (1, 62, 13), (2, 63, 11), (3, 64, 9), (4, 65, 7), (5, 66, 5), (6, 67, 3), (7, 68, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_75_4 : CJ1.Block where
  bank := .leftLow
  cap := 50
  free := [(5, 0), (5, 1), (5, 2), (5, 3), (6, 0), (6, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127543923, 2102009583, 1974768833, 1472969633], [0, 0, 0, 0, 0, 0, 0, 0, 292825, 2143700, 9787750, 35672000], [0, 0, 0, 0, 0, 0, 2130684333, 2130584033, 2130255583, 2129326103], [0, 0, 0, 0, 1275, 4750, 13233, 32664], [0, 0, 2130706383, 2130706339, 2130706257, 2130706105], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127836748, 2104716833, 1989762833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 270725, 1978375, 9016000], [0, 0, 0, 0, 0, 0, 0, 2130685608, 2130591283, 2130283024], [0, 0, 0, 0, 0, 1225, 4557, 12675], [0, 0, 0, 2130706384, 2130706341, 2130706261], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128107473, 2107215833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249900, 1822800], [0, 0, 0, 0, 0, 0, 0, 0, 2130686833, 2130598241], [0, 0, 0, 0, 0, 0, 1176, 4368], [0, 0, 0, 0, 2130706385, 2130706343], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 230300], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130688009], [0, 0, 0, 0, 0, 0, 0, 1128], [0, 0, 0, 0, 0, 2130706386], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2028913833, 1038393533], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9396240, 84750400], [0, 0, 0, 0, 0, 0, 0, 0, 2130015533, 2125676681], [0, 0, 0, 0, 0, 0, 36848, 203040], [0, 0, 0, 0, 2130705305, 2130702250], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040659133], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8475040], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130070805], [0, 0, 0, 0, 0, 0, 0, 34592], [0, 0, 0, 0, 0, 2130705352], [], [0, 1]]
  ]
private theorem cell_75_4 : (CJ0.blockMatrix source 75 ((4 : ℤ)-28)).rank ≤ 50 :=
  Fast.cell (z := matrix_75_4) (Fast.bands [(47, 47, 1), (48, 48, 2), (49, 49, 3), (50, 50, 4), (51, 51, 5), (52, 53, 5), (53, 55, 5), (54, 57, 5), (55, 59, 5), (56, 61, 5), (57, 63, 5), (58, 65, 5), (59, 67, 5), (60, 69, 4), (61, 71, 3), (62, 73, 2), (63, 75, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_75_5 : CJ1.Block where
  bank := .leftLow
  cap := 48
  free := [(6, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20358520], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128357373], [0, 0, 0, 0, 0, 0, 0, 0, 230300], [0, 0, 0, 0, 0, 0, 2130688009], [0, 0, 0, 0, 1128], [0, 0, 2130706386], [1]]
  ]
private theorem cell_75_5 : (CJ0.blockMatrix source 75 ((5 : ℤ)-28)).rank ≤ 48 :=
  Fast.cell (z := matrix_75_5) (Fast.bands [(47, 47, 1), (48, 48, 2), (49, 49, 3), (50, 50, 4), (51, 51, 5), (52, 52, 6), (53, 54, 6), (54, 56, 6), (55, 58, 6), (56, 60, 6), (57, 62, 6), (58, 64, 6), (59, 66, 6), (60, 68, 5), (61, 70, 4), (62, 72, 3), (63, 74, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance_75 (u : ℕ) : ℕ :=
  match u with
  | 3 => 48
  | 4 => 50
  | 5 => 48
  | u => nominal 75 u

private theorem bound_75 (u : ℕ) :
    (CJ0.blockMatrix source 75 ((u : ℤ)-28)).rank ≤ allowance_75 u := by
  unfold allowance_75
  split
  · exact cell_75_3
  · exact cell_75_4
  · exact cell_75_5
  · exact (block_rank_le 75 _).trans (rank_le_nominal 75 _)

theorem grade_75 : (∑ u ∈ Finset.range (93-75), (CJ0.blockMatrix source 75 ((u : ℤ)-28)).rank) ≤ 427 := by
  refine (Finset.sum_le_sum fun u _ => bound_75 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_75)]
  decide +kernel

private def matrix_76_3 : CJ1.Block where
  bank := .rightLow
  cap := 44
  free := [(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (12, 1)]
  vectors := [
    [[], [1], [2130706431], [0, 1]],
    [[], [2], [2130706430], [], [0, 1]],
    [[], [1], [2130706432], [1], [2130706431], [0, 1]],
    [[], [3], [2130706430], [2], [2130706430], [], [0, 1]],
    [[], [1], [], [2], [2130706431], [1], [2130706431], [0, 1]],
    [[], [4], [2130706432], [6], [2130706427], [2], [2130706430], [], [0, 1]],
    [[], [2], [], [3], [2130706430], [], [], [2130706432], [3], [0, 2130706430], [0, 1]],
    [[], [], [], [2130706432], [], [2130706430], [3], [2130706430], [6], [2130706432, 2130706430], [3], [0, 2130706430], [0, 1]]
  ]
private theorem cell_76_3 : (CJ0.blockMatrix source 76 ((3 : ℤ)-28)).rank ≤ 44 :=
  Fast.cell (z := matrix_76_3) (Fast.bands [(0, 63, 14), (1, 64, 12), (2, 65, 10), (3, 66, 8), (4, 67, 6), (5, 68, 4), (6, 69, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_76_4 : CJ1.Block where
  bank := .leftLow
  cap := 45
  free := [(5, 0), (5, 1), (5, 2), (6, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127543923, 2102009583, 1974768833], [0, 0, 0, 0, 0, 0, 0, 0, 292825, 2143700, 9787750], [0, 0, 0, 0, 0, 0, 2130684333, 2130584033, 2130255583], [0, 0, 0, 0, 1275, 4750, 13233], [0, 0, 2130706383, 2130706339, 2130706257], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127836748, 2104716833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 270725, 1978375], [0, 0, 0, 0, 0, 0, 0, 2130685608, 2130591283], [0, 0, 0, 0, 0, 1225, 4557], [0, 0, 0, 2130706384, 2130706341], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2128107473], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 249900], [0, 0, 0, 0, 0, 0, 0, 0, 2130686833], [0, 0, 0, 0, 0, 0, 1176], [0, 0, 0, 0, 2130706385], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2028913833], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9396240], [0, 0, 0, 0, 0, 0, 0, 0, 2130015533], [0, 0, 0, 0, 0, 0, 36848], [0, 0, 0, 0, 2130705305], [], [1]]
  ]
private theorem cell_76_4 : (CJ0.blockMatrix source 76 ((4 : ℤ)-28)).rank ≤ 45 :=
  Fast.cell (z := matrix_76_4) (Fast.bands [(48, 48, 1), (49, 49, 2), (50, 50, 3), (51, 51, 4), (52, 52, 5), (53, 54, 5), (54, 56, 5), (55, 58, 5), (56, 60, 5), (57, 62, 5), (58, 64, 5), (59, 66, 5), (60, 68, 5), (61, 70, 4), (62, 72, 3), (63, 74, 2), (64, 76, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_76 (u : ℕ) : ℕ :=
  match u with
  | 3 => 44
  | 4 => 45
  | u => nominal 76 u

private theorem bound_76 (u : ℕ) :
    (CJ0.blockMatrix source 76 ((u : ℤ)-28)).rank ≤ allowance_76 u := by
  unfold allowance_76
  split
  · exact cell_76_3
  · exact cell_76_4
  · exact (block_rank_le 76 _).trans (rank_le_nominal 76 _)

theorem grade_76 : (∑ u ∈ Finset.range (93-76), (CJ0.blockMatrix source 76 ((u : ℤ)-28)).rank) ≤ 370 := by
  refine (Finset.sum_le_sum fun u _ => bound_76 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_76)]
  decide +kernel

private def matrix_77_2 : CJ1.Block where
  bank := .rightLow
  cap := 36
  free := [(4, 1), (6, 1), (8, 1)]
  vectors := [
    [[], [], [1], [2130706431], [0, 1]],
    [[], [], [1], [2130706432], [1], [2130706431], [0, 1]],
    [[], [], [1], [], [2], [2130706431], [1], [2130706431], [0, 1]]
  ]
private theorem cell_77_2 : (CJ0.blockMatrix source 77 ((2 : ℤ)-28)).rank ≤ 36 :=
  Fast.cell (z := matrix_77_2) (Fast.bands [(0, 64, 14), (1, 65, 12), (2, 66, 10), (3, 67, 8), (4, 68, 6), (5, 69, 4), (6, 70, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_77_3 : CJ1.Block where
  bank := .leftLow
  cap := 40
  free := [(4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (6, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 367290, 2728440, 12650040, 46852000, 151606000], [0, 0, 0, 0, 0, 0, 2130680198, 2130559040, 2130155233, 2128991473, 2125912433], [0, 0, 0, 0, 1431, 5406, 15289, 38360, 90040], [0, 0, 2130706380, 2130706332, 2130706241, 2130706069, 2130705745], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 341055, 2530008, 11713000, 43316000], [0, 0, 0, 0, 0, 0, 0, 2130681629, 2130567255, 2130186641, 2129091433], [0, 0, 0, 0, 0, 1378, 5200, 14689, 36808], [0, 0, 0, 2130706381, 2130706334, 2130706245, 2130706077], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316251, 2342600, 10829000], [0, 0, 0, 0, 0, 0, 0, 0, 2130683007, 2130575159, 2130216833], [0, 0, 0, 0, 0, 0, 1326, 4998, 14101], [0, 0, 0, 0, 2130706382, 2130706336, 2130706249], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 292825, 2165800], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130684333, 2130582758], [0, 0, 0, 0, 0, 0, 0, 1275, 4800], [0, 0, 0, 0, 0, 2130706383, 2130706338], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 270725], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2130685608], [0, 0, 0, 0, 0, 0, 0, 0, 1225], [0, 0, 0, 0, 0, 0, 2130706384], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12650040, 115958700, 636745200], [0, 0, 0, 0, 0, 0, 0, 0, 2129827958, 2124209033, 2100723533], [0, 0, 0, 0, 0, 0, 44200, 247350, 921000], [0, 0, 0, 0, 2130705158, 2130701633, 2130692912], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11478740, 105041300], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2129894258, 2124708833], [0, 0, 0, 0, 0, 0, 0, 41650, 232750], [0, 0, 0, 0, 0, 2130705208, 2130701827], [], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10395840], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129956733], [0, 0, 0, 0, 0, 0, 0, 0, 39200], [0, 0, 0, 0, 0, 0, 2130705257], [], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 203585200], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2116612073], [0, 0, 0, 0, 0, 0, 0, 0, 690900], [0, 0, 0, 0, 0, 0, 2130688009], [], [], [1]]
  ]
private theorem cell_77_3 : (CJ0.blockMatrix source 77 ((3 : ℤ)-28)).rank ≤ 40 :=
  Fast.cell (z := matrix_77_3) (Fast.bands [(49, 49, 1), (50, 50, 2), (51, 51, 3), (52, 52, 4), (53, 54, 4), (54, 56, 4), (55, 58, 4), (56, 60, 4), (57, 62, 4), (58, 64, 4), (59, 66, 4), (60, 68, 4), (61, 70, 4), (62, 72, 3), (63, 74, 2), (64, 76, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_77_4 : CJ1.Block where
  bank := .leftLow
  cap := 40
  free := [(5, 0), (5, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127543923, 2102009583], [0, 0, 0, 0, 0, 0, 0, 0, 292825, 2143700], [0, 0, 0, 0, 0, 0, 2130684333, 2130584033], [0, 0, 0, 0, 1275, 4750], [0, 0, 2130706383, 2130706339], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127836748], [0, 0, 0, 0, 0, 0, 0, 0, 0, 270725], [0, 0, 0, 0, 0, 0, 0, 2130685608], [0, 0, 0, 0, 0, 1225], [0, 0, 0, 2130706384], [0, 1]]
  ]
private theorem cell_77_4 : (CJ0.blockMatrix source 77 ((4 : ℤ)-28)).rank ≤ 40 :=
  Fast.cell (z := matrix_77_4) (Fast.bands [(49, 49, 1), (50, 50, 2), (51, 51, 3), (52, 52, 4), (53, 53, 5), (54, 55, 5), (55, 57, 5), (56, 59, 5), (57, 61, 5), (58, 63, 5), (59, 65, 5), (60, 67, 5), (61, 69, 5), (62, 71, 4), (63, 73, 3), (64, 75, 2), (65, 77, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_77 (u : ℕ) : ℕ :=
  match u with
  | 2 => 36
  | 3 => 40
  | 4 => 40
  | u => nominal 77 u

private theorem bound_77 (u : ℕ) :
    (CJ0.blockMatrix source 77 ((u : ℤ)-28)).rank ≤ allowance_77 u := by
  unfold allowance_77
  split
  · exact cell_77_2
  · exact cell_77_3
  · exact cell_77_4
  · exact (block_rank_le 77 _).trans (rank_le_nominal 77 _)

theorem grade_77 : (∑ u ∈ Finset.range (93-77), (CJ0.blockMatrix source 77 ((u : ℤ)-28)).rank) ≤ 316 := by
  refine (Finset.sum_le_sum fun u _ => bound_77 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_77)]
  decide +kernel

private def matrix_78_2 : CJ1.Block where
  bank := .rightLow
  cap := 33
  free := [(3, 0), (4, 1), (5, 0), (6, 1), (8, 1), (10, 1)]
  vectors := [
    [[], [], [2130706432], [1]],
    [[], [], [2130706432], [], [0, 1]],
    [[], [], [2130706432], [], [2130706432], [1]],
    [[], [], [2130706431], [], [2130706432], [], [0, 1]],
    [[], [], [2130706432], [], [], [], [1], [2130706431], [0, 1]],
    [[], [], [], [], [1], [], [2], [2130706431], [1], [2130706431], [0, 1]]
  ]
private theorem cell_78_2 : (CJ0.blockMatrix source 78 ((2 : ℤ)-28)).rank ≤ 33 :=
  Fast.cell (z := matrix_78_2) (Fast.bands [(0, 66, 13), (1, 67, 11), (2, 68, 9), (3, 69, 7), (4, 70, 5), (5, 71, 3), (6, 72, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_78_3 : CJ1.Block where
  bank := .leftLow
  cap := 36
  free := [(4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 367290, 2728440, 12650040, 46852000], [0, 0, 0, 0, 0, 0, 2130680198, 2130559040, 2130155233, 2128991473], [0, 0, 0, 0, 1431, 5406, 15289, 38360], [0, 0, 2130706380, 2130706332, 2130706241, 2130706069], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 341055, 2530008, 11713000], [0, 0, 0, 0, 0, 0, 0, 2130681629, 2130567255, 2130186641], [0, 0, 0, 0, 0, 1378, 5200, 14689], [0, 0, 0, 2130706381, 2130706334, 2130706245], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316251, 2342600], [0, 0, 0, 0, 0, 0, 0, 0, 2130683007, 2130575159], [0, 0, 0, 0, 0, 0, 1326, 4998], [0, 0, 0, 0, 2130706382, 2130706336], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 292825], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2130684333], [0, 0, 0, 0, 0, 0, 0, 1275], [0, 0, 0, 0, 0, 2130706383], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12650040, 115958700], [0, 0, 0, 0, 0, 0, 0, 0, 2129827958, 2124209033], [0, 0, 0, 0, 0, 0, 44200, 247350], [0, 0, 0, 0, 2130705158, 2130701633], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11478740], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2129894258], [0, 0, 0, 0, 0, 0, 0, 41650], [0, 0, 0, 0, 0, 2130705208], [], [0, 1]]
  ]
private theorem cell_78_3 : (CJ0.blockMatrix source 78 ((3 : ℤ)-28)).rank ≤ 36 :=
  Fast.cell (z := matrix_78_3) (Fast.bands [(50, 50, 1), (51, 51, 2), (52, 52, 3), (53, 53, 4), (54, 55, 4), (55, 57, 4), (56, 59, 4), (57, 61, 4), (58, 63, 4), (59, 65, 4), (60, 67, 4), (61, 69, 4), (62, 71, 4), (63, 73, 3), (64, 75, 2), (65, 77, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_78_4 : CJ1.Block where
  bank := .leftLow
  cap := 35
  free := [(5, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2127543923], [0, 0, 0, 0, 0, 0, 0, 0, 292825], [0, 0, 0, 0, 0, 0, 2130684333], [0, 0, 0, 0, 1275], [0, 0, 2130706383], [1]]
  ]
private theorem cell_78_4 : (CJ0.blockMatrix source 78 ((4 : ℤ)-28)).rank ≤ 35 :=
  Fast.cell (z := matrix_78_4) (Fast.bands [(50, 50, 1), (51, 51, 2), (52, 52, 3), (53, 53, 4), (54, 54, 5), (55, 56, 5), (56, 58, 5), (57, 60, 5), (58, 62, 5), (59, 64, 5), (60, 66, 5), (61, 68, 5), (62, 70, 5), (63, 72, 4), (64, 74, 3), (65, 76, 2), (66, 78, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_78 (u : ℕ) : ℕ :=
  match u with
  | 2 => 33
  | 3 => 36
  | 4 => 35
  | u => nominal 78 u

private theorem bound_78 (u : ℕ) :
    (CJ0.blockMatrix source 78 ((u : ℤ)-28)).rank ≤ allowance_78 u := by
  unfold allowance_78
  split
  · exact cell_78_2
  · exact cell_78_3
  · exact cell_78_4
  · exact (block_rank_le 78 _).trans (rank_le_nominal 78 _)

theorem grade_78 : (∑ u ∈ Finset.range (93-78), (CJ0.blockMatrix source 78 ((u : ℤ)-28)).rank) ≤ 268 := by
  refine (Finset.sum_le_sum fun u _ => bound_78 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_78)]
  decide +kernel

private def matrix_79_1 : CJ1.Block where
  bank := .rightLow
  cap := 24
  free := [(4, 0), (6, 0)]
  vectors := [
    [[], [], [], [2130706432], [1]],
    [[], [], [], [2130706432], [], [2130706432], [1]]
  ]
private theorem cell_79_1 : (CJ0.blockMatrix source 79 ((1 : ℤ)-28)).rank ≤ 24 :=
  Fast.cell (z := matrix_79_1) (Fast.bands [(0, 67, 13), (1, 68, 11), (2, 69, 9), (3, 70, 7), (4, 71, 5), (5, 72, 3), (6, 73, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_79_2 : CJ1.Block where
  bank := .rightLow
  cap := 30
  free := [(2, 0), (3, 0), (4, 1), (5, 0), (6, 1), (7, 0), (8, 1), (10, 1), (12, 1)]
  vectors := [
    [[], [], [1]],
    [[], [], [], [1]],
    [[], [], [], [], [0, 1]],
    [[], [], [], [], [2130706432], [1]],
    [[], [], [], [], [2130706432], [], [0, 1]],
    [[], [], [], [], [2130706432], [], [2130706432], [1]],
    [[], [], [], [], [2130706431], [], [2130706432], [], [0, 1]],
    [[], [], [], [], [2130706432], [], [], [], [1], [2130706431], [0, 1]],
    [[], [], [], [], [], [], [1], [], [2], [2130706431], [1], [2130706431], [0, 1]]
  ]
private theorem cell_79_2 : (CJ0.blockMatrix source 79 ((2 : ℤ)-28)).rank ≤ 30 :=
  Fast.cell (z := matrix_79_2) (Fast.bands [(0, 68, 12), (1, 69, 10), (2, 70, 8), (3, 71, 6), (4, 72, 4), (5, 73, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_79_3 : CJ1.Block where
  bank := .leftLow
  cap := 32
  free := [(4, 0), (4, 1), (4, 2), (5, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 367290, 2728440, 12650040], [0, 0, 0, 0, 0, 0, 2130680198, 2130559040, 2130155233], [0, 0, 0, 0, 1431, 5406, 15289], [0, 0, 2130706380, 2130706332, 2130706241], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 341055, 2530008], [0, 0, 0, 0, 0, 0, 0, 2130681629, 2130567255], [0, 0, 0, 0, 0, 1378, 5200], [0, 0, 0, 2130706381, 2130706334], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 316251], [0, 0, 0, 0, 0, 0, 0, 0, 2130683007], [0, 0, 0, 0, 0, 0, 1326], [0, 0, 0, 0, 2130706382], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12650040], [0, 0, 0, 0, 0, 0, 0, 0, 2129827958], [0, 0, 0, 0, 0, 0, 44200], [0, 0, 0, 0, 2130705158], [], [1]]
  ]
private theorem cell_79_3 : (CJ0.blockMatrix source 79 ((3 : ℤ)-28)).rank ≤ 32 :=
  Fast.cell (z := matrix_79_3) (Fast.bands [(51, 51, 1), (52, 52, 2), (53, 53, 3), (54, 54, 4), (55, 56, 4), (56, 58, 4), (57, 60, 4), (58, 62, 4), (59, 64, 4), (60, 66, 4), (61, 68, 4), (62, 70, 4), (63, 72, 4), (64, 74, 3), (65, 76, 2), (66, 78, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_79 (u : ℕ) : ℕ :=
  match u with
  | 1 => 24
  | 2 => 30
  | 3 => 32
  | u => nominal 79 u

private theorem bound_79 (u : ℕ) :
    (CJ0.blockMatrix source 79 ((u : ℤ)-28)).rank ≤ allowance_79 u := by
  unfold allowance_79
  split
  · exact cell_79_1
  · exact cell_79_2
  · exact cell_79_3
  · exact (block_rank_le 79 _).trans (rank_le_nominal 79 _)

theorem grade_79 : (∑ u ∈ Finset.range (93-79), (CJ0.blockMatrix source 79 ((u : ℤ)-28)).rank) ≤ 224 := by
  refine (Finset.sum_le_sum fun u _ => bound_79 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_79)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_80_1 : CJ1.Block where
  bank := .rightLow
  cap := 22
  free := [(3, 0), (4, 0), (6, 0), (8, 0)]
  vectors := [
    [[], [], [], [1]],
    [[], [], [], [], [1]],
    [[], [], [], [], [], [2130706432], [1]],
    [[], [], [], [], [], [2130706432], [], [2130706432], [1]]
  ]
private theorem cell_80_1 : (CJ0.blockMatrix source 80 ((1 : ℤ)-28)).rank ≤ 22 :=
  Fast.cell (z := matrix_80_1) (Fast.bands [(0, 69, 12), (1, 70, 10), (2, 71, 8), (3, 72, 6), (4, 73, 4), (5, 74, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_80_2 : CJ1.Block where
  bank := .leftLow
  cap := 27
  free := [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (5, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 2130675577, 2130530873, 2130041153, 2128607633, 2124753473], [0, 0, 0, 0, 1596, 6104, 17490, 44496, 106000], [0, 0, 2130706377, 2130706325, 2130706225, 2130706033, 2130705665], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130677173, 2130540113, 2130076793, 2128722113], [0, 0, 0, 0, 0, 1540, 5885, 16848, 42824], [0, 0, 0, 2130706378, 2130706327, 2130706229, 2130706041], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2130678713, 2130549023, 2130111137], [0, 0, 0, 0, 0, 0, 1485, 5670, 16218], [0, 0, 0, 0, 2130706379, 2130706329, 2130706233], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 2130680198, 2130557609], [0, 0, 0, 0, 0, 0, 0, 1431, 5459], [0, 0, 0, 0, 0, 2130706380, 2130706331], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2130681629], [0, 0, 0, 0, 0, 0, 0, 0, 1378], [0, 0, 0, 0, 0, 0, 2130706381], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2129604563, 2122442408, 2092012193], [0, 0, 0, 0, 0, 0, 52470, 297648, 1124289], [0, 0, 0, 0, 2130705002, 2130700974, 2130690836], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 2129683268, 2123041997], [0, 0, 0, 0, 0, 0, 0, 49608, 281112], [0, 0, 0, 0, 0, 2130705055, 2130701181], [], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2129757680], [0, 0, 0, 0, 0, 0, 0, 0, 46852], [0, 0, 0, 0, 0, 0, 2130705107], [], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2111731373], [0, 0, 0, 0, 0, 0, 0, 0, 878475], [0, 0, 0, 0, 0, 0, 2130684333], [], [], [1]]
  ]
private theorem cell_80_2 : (CJ0.blockMatrix source 80 ((2 : ℤ)-28)).rank ≤ 27 :=
  Fast.cell (z := matrix_80_2) (Fast.bands [(52, 52, 1), (53, 53, 2), (54, 54, 3), (55, 56, 3), (56, 58, 3), (57, 60, 3), (58, 62, 3), (59, 64, 3), (60, 66, 3), (61, 68, 3), (62, 70, 3), (63, 72, 3), (64, 74, 3), (65, 76, 2), (66, 78, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_80_3 : CJ1.Block where
  bank := .leftLow
  cap := 28
  free := [(4, 0), (4, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 367290, 2728440], [0, 0, 0, 0, 0, 0, 2130680198, 2130559040], [0, 0, 0, 0, 1431, 5406], [0, 0, 2130706380, 2130706332], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 341055], [0, 0, 0, 0, 0, 0, 0, 2130681629], [0, 0, 0, 0, 0, 1378], [0, 0, 0, 2130706381], [0, 1]]
  ]
private theorem cell_80_3 : (CJ0.blockMatrix source 80 ((3 : ℤ)-28)).rank ≤ 28 :=
  Fast.cell (z := matrix_80_3) (Fast.bands [(52, 52, 1), (53, 53, 2), (54, 54, 3), (55, 55, 4), (56, 57, 4), (57, 59, 4), (58, 61, 4), (59, 63, 4), (60, 65, 4), (61, 67, 4), (62, 69, 4), (63, 71, 4), (64, 73, 4), (65, 75, 3), (66, 77, 2), (67, 79, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_80 (u : ℕ) : ℕ :=
  match u with
  | 1 => 22
  | 2 => 27
  | 3 => 28
  | u => nominal 80 u

private theorem bound_80 (u : ℕ) :
    (CJ0.blockMatrix source 80 ((u : ℤ)-28)).rank ≤ allowance_80 u := by
  unfold allowance_80
  split
  · exact cell_80_1
  · exact cell_80_2
  · exact cell_80_3
  · exact (block_rank_le 80 _).trans (rank_le_nominal 80 _)

theorem grade_80 : (∑ u ∈ Finset.range (93-80), (CJ0.blockMatrix source 80 ((u : ℤ)-28)).rank) ≤ 185 := by
  refine (Finset.sum_le_sum fun u _ => bound_80 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_80)]
  decide +kernel

private def matrix_81_0 : CJ1.Block where
  bank := .rightLow
  cap := 12
  free := [(4, 0)]
  vectors := [
    [[], [], [], [], [1]]
  ]
private theorem cell_81_0 : (CJ0.blockMatrix source 81 ((0 : ℤ)-28)).rank ≤ 12 :=
  Fast.cell (z := matrix_81_0) (Fast.bands [(0, 70, 12), (1, 71, 10), (2, 72, 8), (3, 73, 6), (4, 74, 4), (5, 75, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_81_1 : CJ1.Block where
  bank := .rightLow
  cap := 20
  free := [(3, 0), (4, 0), (5, 0), (6, 0), (8, 0), (10, 0)]
  vectors := [
    [[], [], [], [1]],
    [[], [], [], [], [1]],
    [[], [], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [2130706432], [1]],
    [[], [], [], [], [], [], [], [2130706432], [], [2130706432], [1]]
  ]
private theorem cell_81_1 : (CJ0.blockMatrix source 81 ((1 : ℤ)-28)).rank ≤ 20 :=
  Fast.cell (z := matrix_81_1) (Fast.bands [(0, 71, 11), (1, 72, 9), (2, 73, 7), (3, 74, 5), (4, 75, 3), (5, 76, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_81_2 : CJ1.Block where
  bank := .leftLow
  cap := 24
  free := [(3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 2130675577, 2130530873, 2130041153, 2128607633], [0, 0, 0, 0, 1596, 6104, 17490, 44496], [0, 0, 2130706377, 2130706325, 2130706225, 2130706033], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130677173, 2130540113, 2130076793], [0, 0, 0, 0, 0, 1540, 5885, 16848], [0, 0, 0, 2130706378, 2130706327, 2130706229], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2130678713, 2130549023], [0, 0, 0, 0, 0, 0, 1485, 5670], [0, 0, 0, 0, 2130706379, 2130706329], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 2130680198], [0, 0, 0, 0, 0, 0, 0, 1431], [0, 0, 0, 0, 0, 2130706380], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2129604563, 2122442408], [0, 0, 0, 0, 0, 0, 52470, 297648], [0, 0, 0, 0, 2130705002, 2130700974], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 2129683268], [0, 0, 0, 0, 0, 0, 0, 49608], [0, 0, 0, 0, 0, 2130705055], [], [0, 1]]
  ]
private theorem cell_81_2 : (CJ0.blockMatrix source 81 ((2 : ℤ)-28)).rank ≤ 24 :=
  Fast.cell (z := matrix_81_2) (Fast.bands [(53, 53, 1), (54, 54, 2), (55, 55, 3), (56, 57, 3), (57, 59, 3), (58, 61, 3), (59, 63, 3), (60, 65, 3), (61, 67, 3), (62, 69, 3), (63, 71, 3), (64, 73, 3), (65, 75, 3), (66, 77, 2), (67, 79, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_81_3 : CJ1.Block where
  bank := .leftLow
  cap := 24
  free := [(4, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 0, 367290], [0, 0, 0, 0, 0, 0, 2130680198], [0, 0, 0, 0, 1431], [0, 0, 2130706380], [1]]
  ]
private theorem cell_81_3 : (CJ0.blockMatrix source 81 ((3 : ℤ)-28)).rank ≤ 24 :=
  Fast.cell (z := matrix_81_3) (Fast.bands [(53, 53, 1), (54, 54, 2), (55, 55, 3), (56, 56, 4), (57, 58, 4), (58, 60, 4), (59, 62, 4), (60, 64, 4), (61, 66, 4), (62, 68, 4), (63, 70, 4), (64, 72, 4), (65, 74, 4), (66, 76, 3), (67, 78, 2), (68, 80, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_81 (u : ℕ) : ℕ :=
  match u with
  | 0 => 12
  | 1 => 20
  | 2 => 24
  | 3 => 24
  | u => nominal 81 u

private theorem bound_81 (u : ℕ) :
    (CJ0.blockMatrix source 81 ((u : ℤ)-28)).rank ≤ allowance_81 u := by
  unfold allowance_81
  split
  · exact cell_81_0
  · exact cell_81_1
  · exact cell_81_2
  · exact cell_81_3
  · exact (block_rank_le 81 _).trans (rank_le_nominal 81 _)

theorem grade_81 : (∑ u ∈ Finset.range (93-81), (CJ0.blockMatrix source 81 ((u : ℤ)-28)).rank) ≤ 150 := by
  refine (Finset.sum_le_sum fun u _ => bound_81 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_81)]
  decide +kernel

private def matrix_82_0 : CJ1.Block where
  bank := .rightLow
  cap := 11
  free := [(4, 0), (6, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]]
  ]
private theorem cell_82_0 : (CJ0.blockMatrix source 82 ((0 : ℤ)-28)).rank ≤ 11 :=
  Fast.cell (z := matrix_82_0) (Fast.bands [(0, 72, 11), (1, 73, 9), (2, 74, 7), (3, 75, 5), (4, 76, 3), (5, 77, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_82_1 : CJ1.Block where
  bank := .rightLow
  cap := 18
  free := [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (10, 0), (12, 0)]
  vectors := [
    [[], [], [], [1]],
    [[], [], [], [], [1]],
    [[], [], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [2130706432], [1]],
    [[], [], [], [], [], [], [], [], [], [2130706432], [], [2130706432], [1]]
  ]
private theorem cell_82_1 : (CJ0.blockMatrix source 82 ((1 : ℤ)-28)).rank ≤ 18 :=
  Fast.cell (z := matrix_82_1) (Fast.bands [(0, 73, 10), (1, 74, 8), (2, 75, 6), (3, 76, 4), (4, 77, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_82_2 : CJ1.Block where
  bank := .leftLow
  cap := 21
  free := [(3, 0), (3, 1), (3, 2), (4, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 2130675577, 2130530873, 2130041153], [0, 0, 0, 0, 1596, 6104, 17490], [0, 0, 2130706377, 2130706325, 2130706225], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130677173, 2130540113], [0, 0, 0, 0, 0, 1540, 5885], [0, 0, 0, 2130706378, 2130706327], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2130678713], [0, 0, 0, 0, 0, 0, 1485], [0, 0, 0, 0, 2130706379], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 2129604563], [0, 0, 0, 0, 0, 0, 52470], [0, 0, 0, 0, 2130705002], [], [1]]
  ]
private theorem cell_82_2 : (CJ0.blockMatrix source 82 ((2 : ℤ)-28)).rank ≤ 21 :=
  Fast.cell (z := matrix_82_2) (Fast.bands [(54, 54, 1), (55, 55, 2), (56, 56, 3), (57, 58, 3), (58, 60, 3), (59, 62, 3), (60, 64, 3), (61, 66, 3), (62, 68, 3), (63, 70, 3), (64, 72, 3), (65, 74, 3), (66, 76, 3), (67, 78, 2), (68, 80, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_82 (u : ℕ) : ℕ :=
  match u with
  | 0 => 11
  | 1 => 18
  | 2 => 21
  | u => nominal 82 u

private theorem bound_82 (u : ℕ) :
    (CJ0.blockMatrix source 82 ((u : ℤ)-28)).rank ≤ allowance_82 u := by
  unfold allowance_82
  split
  · exact cell_82_0
  · exact cell_82_1
  · exact cell_82_2
  · exact (block_rank_le 82 _).trans (rank_le_nominal 82 _)

theorem grade_82 : (∑ u ∈ Finset.range (93-82), (CJ0.blockMatrix source 82 ((u : ℤ)-28)).rank) ≤ 120 := by
  refine (Finset.sum_le_sum fun u _ => bound_82 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_82)]
  decide +kernel

private def matrix_83_0 : CJ1.Block where
  bank := .rightLow
  cap := 10
  free := [(4, 0), (6, 0), (8, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]]
  ]
private theorem cell_83_0 : (CJ0.blockMatrix source 83 ((0 : ℤ)-28)).rank ≤ 10 :=
  Fast.cell (z := matrix_83_0) (Fast.bands [(0, 74, 10), (1, 75, 8), (2, 76, 6), (3, 77, 4), (4, 78, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_83_1 : CJ1.Block where
  bank := .leftLow
  cap := 16
  free := [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (4, 0)]
  vectors := [
    [[0, 0, 0, 0, 1770, 6844, 19836, 51072, 123200], [0, 0, 2130706374, 2130706318, 2130706209, 2130705997, 2130705585], [1]],
    [[0, 0, 0, 0, 0, 1711, 6612, 19152, 49280], [0, 0, 0, 2130706375, 2130706320, 2130706213, 2130706005], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 1653, 6384, 18480], [0, 0, 0, 0, 2130706376, 2130706322, 2130706217], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 1596, 6160], [0, 0, 0, 0, 0, 2130706377, 2130706324], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 1540], [0, 0, 0, 0, 0, 0, 2130706378], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 61712, 354312, 1355200], [0, 0, 0, 0, 2130704837, 2130700273, 2130688615], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 58520, 335720], [0, 0, 0, 0, 0, 2130704893, 2130700493], [], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 55440], [0, 0, 0, 0, 0, 0, 2130704948], [], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 1101870], [0, 0, 0, 0, 0, 0, 2130680198], [], [], [1]]
  ]
private theorem cell_83_1 : (CJ0.blockMatrix source 83 ((1 : ℤ)-28)).rank ≤ 16 :=
  Fast.cell (z := matrix_83_1) (Fast.bands [(55, 55, 1), (56, 56, 2), (57, 58, 2), (58, 60, 2), (59, 62, 2), (60, 64, 2), (61, 66, 2), (62, 68, 2), (63, 70, 2), (64, 72, 2), (65, 74, 2), (66, 76, 2), (67, 78, 2), (68, 80, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_83_2 : CJ1.Block where
  bank := .leftLow
  cap := 18
  free := [(3, 0), (3, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 2130675577, 2130530873], [0, 0, 0, 0, 1596, 6104], [0, 0, 2130706377, 2130706325], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130677173], [0, 0, 0, 0, 0, 1540], [0, 0, 0, 2130706378], [0, 1]]
  ]
private theorem cell_83_2 : (CJ0.blockMatrix source 83 ((2 : ℤ)-28)).rank ≤ 18 :=
  Fast.cell (z := matrix_83_2) (Fast.bands [(55, 55, 1), (56, 56, 2), (57, 57, 3), (58, 59, 3), (59, 61, 3), (60, 63, 3), (61, 65, 3), (62, 67, 3), (63, 69, 3), (64, 71, 3), (65, 73, 3), (66, 75, 3), (67, 77, 3), (68, 79, 2), (69, 81, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_83 (u : ℕ) : ℕ :=
  match u with
  | 0 => 10
  | 1 => 16
  | 2 => 18
  | u => nominal 83 u

private theorem bound_83 (u : ℕ) :
    (CJ0.blockMatrix source 83 ((u : ℤ)-28)).rank ≤ allowance_83 u := by
  unfold allowance_83
  split
  · exact cell_83_0
  · exact cell_83_1
  · exact cell_83_2
  · exact (block_rank_le 83 _).trans (rank_le_nominal 83 _)

theorem grade_83 : (∑ u ∈ Finset.range (93-83), (CJ0.blockMatrix source 83 ((u : ℤ)-28)).rank) ≤ 94 := by
  refine (Finset.sum_le_sum fun u _ => bound_83 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_83)]
  decide +kernel

private def matrix_84_0 : CJ1.Block where
  bank := .rightLow
  cap := 8
  free := [(4, 0), (6, 0), (8, 0), (10, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [1]]
  ]
private theorem cell_84_0 : (CJ0.blockMatrix source 84 ((0 : ℤ)-28)).rank ≤ 8 :=
  Fast.cell (z := matrix_84_0) (Fast.bands [(0, 76, 9), (1, 77, 7), (2, 78, 5), (3, 79, 3), (4, 80, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_84_1 : CJ1.Block where
  bank := .leftLow
  cap := 13
  free := [(1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 0, 2130706376], [0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 1770, 6844, 19836, 26220], [0, 0, 2130706374, 2130706318, 2130706209], [1]],
    [[0, 0, 0, 0, 0, 1711, 6612, 6612], [0, 0, 0, 2130706375, 2130706320], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 1653, 57], [0, 0, 0, 0, 2130706376], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130704837], [], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 61712, 3192], [0, 0, 0, 0, 2130704837], [], [1]],
    [[0, 0, 0, 0, 0, 0, 0, 2130677173], [], [], [0, 1]]
  ]
private theorem cell_84_1 : (CJ0.blockMatrix source 84 ((1 : ℤ)-28)).rank ≤ 13 :=
  Fast.cell (z := matrix_84_1) (Fast.bands [(57, 57, 2), (58, 59, 2), (59, 61, 2), (60, 63, 2), (61, 65, 2), (62, 67, 2), (63, 69, 2), (64, 71, 2), (65, 73, 2), (66, 75, 2), (67, 77, 2), (68, 79, 2), (69, 81, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_84_2 : CJ1.Block where
  bank := .leftLow
  cap := 14
  free := [(2, 2), (3, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 1653], [0, 0, 0, 0, 2130706376], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 61712], [0, 0, 0, 0, 2130704837], [], [1]]
  ]
private theorem cell_84_2 : (CJ0.blockMatrix source 84 ((2 : ℤ)-28)).rank ≤ 14 :=
  Fast.cell (z := matrix_84_2) (Fast.bands [(57, 57, 2), (58, 58, 3), (59, 60, 3), (60, 62, 3), (61, 64, 3), (62, 66, 3), (63, 68, 3), (64, 70, 3), (65, 72, 3), (66, 74, 3), (67, 76, 3), (68, 78, 3), (69, 80, 2), (70, 82, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_84 (u : ℕ) : ℕ :=
  match u with
  | 0 => 8
  | 1 => 13
  | 2 => 14
  | u => nominal 84 u

private theorem bound_84 (u : ℕ) :
    (CJ0.blockMatrix source 84 ((u : ℤ)-28)).rank ≤ allowance_84 u := by
  unfold allowance_84
  split
  · exact cell_84_0
  · exact cell_84_1
  · exact cell_84_2
  · exact (block_rank_le 84 _).trans (rank_le_nominal 84 _)

theorem grade_84 : (∑ u ∈ Finset.range (93-84), (CJ0.blockMatrix source 84 ((u : ℤ)-28)).rank) ≤ 69 := by
  refine (Finset.sum_le_sum fun u _ => bound_84 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_84)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def matrix_85_0 : CJ1.Block where
  bank := .rightLow
  cap := 7
  free := [(4, 0), (6, 0), (8, 0), (10, 0), (12, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [1]]
  ]
private theorem cell_85_0 : (CJ0.blockMatrix source 85 ((0 : ℤ)-28)).rank ≤ 7 :=
  Fast.cell (z := matrix_85_0) (Fast.bands [(0, 78, 8), (1, 79, 6), (2, 80, 4), (3, 81, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_85_1 : CJ1.Block where
  bank := .leftLow
  cap := 11
  free := [(1, 4), (2, 0), (2, 1), (2, 2), (3, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 0, 2130706375], [0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 1770, 6844, 6844], [0, 0, 2130706374, 2130706318], [1]],
    [[0, 0, 0, 0, 0, 1711, 58], [0, 0, 0, 2130706375], [0, 1]],
    [[0, 0, 0, 0, 0, 0, 2130704780], [], [0, 0, 1]],
    [[0, 0, 0, 0, 0, 0, 2130675577], [], [], [1]]
  ]
private theorem cell_85_1 : (CJ0.blockMatrix source 85 ((1 : ℤ)-28)).rank ≤ 11 :=
  Fast.cell (z := matrix_85_1) (Fast.bands [(58, 58, 2), (59, 60, 2), (60, 62, 2), (61, 64, 2), (62, 66, 2), (63, 68, 2), (64, 70, 2), (65, 72, 2), (66, 74, 2), (67, 76, 2), (68, 78, 2), (69, 80, 2), (70, 82, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_85_2 : CJ1.Block where
  bank := .leftLow
  cap := 11
  free := [(2, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 1711], [0, 0, 0, 2130706375], [0, 1]]
  ]
private theorem cell_85_2 : (CJ0.blockMatrix source 85 ((2 : ℤ)-28)).rank ≤ 11 :=
  Fast.cell (z := matrix_85_2) (Fast.bands [(58, 58, 2), (59, 59, 3), (60, 61, 3), (61, 63, 3), (62, 65, 3), (63, 67, 3), (64, 69, 3), (65, 71, 3), (66, 73, 3), (67, 75, 3), (68, 77, 3), (69, 79, 3), (70, 81, 2), (71, 83, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_85 (u : ℕ) : ℕ :=
  match u with
  | 0 => 7
  | 1 => 11
  | 2 => 11
  | u => nominal 85 u

private theorem bound_85 (u : ℕ) :
    (CJ0.blockMatrix source 85 ((u : ℤ)-28)).rank ≤ allowance_85 u := by
  unfold allowance_85
  split
  · exact cell_85_0
  · exact cell_85_1
  · exact cell_85_2
  · exact (block_rank_le 85 _).trans (rank_le_nominal 85 _)

theorem grade_85 : (∑ u ∈ Finset.range (93-85), (CJ0.blockMatrix source 85 ((u : ℤ)-28)).rank) ≤ 51 := by
  refine (Finset.sum_le_sum fun u _ => bound_85 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_85)]
  decide +kernel

private def matrix_86_0 : CJ1.Block where
  bank := .rightLow
  cap := 5
  free := [(4, 0), (6, 0), (8, 0), (10, 0), (12, 0), (14, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]]
  ]
private theorem cell_86_0 : (CJ0.blockMatrix source 86 ((0 : ℤ)-28)).rank ≤ 5 :=
  Fast.cell (z := matrix_86_0) (Fast.bands [(0, 80, 7), (1, 81, 5), (2, 82, 3), (3, 83, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_86_1 : CJ1.Block where
  bank := .leftLow
  cap := 7
  free := [(0, 5), (1, 2), (1, 3), (2, 0), (2, 1)]
  vectors := [
    [[0, 0, 0, 0, 0, 1]],
    [[0, 0, 0, 0, 2130706373], [0, 0, 1]],
    [[], [0, 0, 0, 1]],
    [[0, 0, 0, 0, 2130704663], [], [1]],
    [[], [], [0, 1]]
  ]
private theorem cell_86_1 : (CJ0.blockMatrix source 86 ((1 : ℤ)-28)).rank ≤ 7 :=
  Fast.cell (z := matrix_86_1) (Fast.bands [(60, 61, 2), (61, 63, 2), (62, 65, 2), (63, 67, 2), (64, 69, 2), (65, 71, 2), (66, 73, 2), (67, 75, 2), (68, 77, 2), (69, 79, 2), (70, 81, 2), (71, 83, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_86_2 : CJ1.Block where
  bank := .leftLow
  cap := 7
  free := [(1, 2), (2, 0)]
  vectors := [
    [[0, 0, 0, 0, 2130706373], [0, 0, 1]],
    [[0, 0, 0, 0, 2130704663], [], [1]]
  ]
private theorem cell_86_2 : (CJ0.blockMatrix source 86 ((2 : ℤ)-28)).rank ≤ 7 :=
  Fast.cell (z := matrix_86_2) (Fast.bands [(60, 60, 3), (61, 62, 3), (62, 64, 3), (63, 66, 3), (64, 68, 3), (65, 70, 3), (66, 72, 3), (67, 74, 3), (68, 76, 3), (69, 78, 3), (70, 80, 3), (71, 82, 2), (72, 84, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_86 (u : ℕ) : ℕ :=
  match u with
  | 0 => 5
  | 1 => 7
  | 2 => 7
  | u => nominal 86 u

private theorem bound_86 (u : ℕ) :
    (CJ0.blockMatrix source 86 ((u : ℤ)-28)).rank ≤ allowance_86 u := by
  unfold allowance_86
  split
  · exact cell_86_0
  · exact cell_86_1
  · exact cell_86_2
  · exact (block_rank_le 86 _).trans (rank_le_nominal 86 _)

theorem grade_86 : (∑ u ∈ Finset.range (93-86), (CJ0.blockMatrix source 86 ((u : ℤ)-28)).rank) ≤ 32 := by
  refine (Finset.sum_le_sum fun u _ => bound_86 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_86)]
  decide +kernel

private def matrix_87_0 : CJ1.Block where
  bank := .rightLow
  cap := 4
  free := [(4, 0), (6, 0), (8, 0), (10, 0), (12, 0), (14, 0), (16, 0)]
  vectors := [
    [[], [], [], [], [1]],
    [[], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]],
    [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]]
  ]
private theorem cell_87_0 : (CJ0.blockMatrix source 87 ((0 : ℤ)-28)).rank ≤ 4 :=
  Fast.cell (z := matrix_87_0) (Fast.bands [(0, 82, 6), (1, 83, 4), (2, 84, 2)]) (by decide +kernel) (by decide +kernel)

private def matrix_87_1 : CJ1.Block where
  bank := .leftLow
  cap := 5
  free := [(0, 4), (1, 1), (1, 2), (2, 0)]
  vectors := [
    [[0, 0, 0, 0, 1]],
    [[0, 0, 0, 2130706372], [0, 1]],
    [[], [0, 0, 1]],
    [[], [], [1]]
  ]
private theorem cell_87_1 : (CJ0.blockMatrix source 87 ((1 : ℤ)-28)).rank ≤ 5 :=
  Fast.cell (z := matrix_87_1) (Fast.bands [(61, 62, 2), (62, 64, 2), (63, 66, 2), (64, 68, 2), (65, 70, 2), (66, 72, 2), (67, 74, 2), (68, 76, 2), (69, 78, 2), (70, 80, 2), (71, 82, 2), (72, 84, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_87_2 : CJ1.Block where
  bank := .leftLow
  cap := 5
  free := [(1, 1)]
  vectors := [
    [[0, 0, 0, 2130706372], [0, 1]]
  ]
private theorem cell_87_2 : (CJ0.blockMatrix source 87 ((2 : ℤ)-28)).rank ≤ 5 :=
  Fast.cell (z := matrix_87_2) (Fast.bands [(61, 61, 3), (62, 63, 3), (63, 65, 3), (64, 67, 3), (65, 69, 3), (66, 71, 3), (67, 73, 3), (68, 75, 3), (69, 77, 3), (70, 79, 3), (71, 81, 3), (72, 83, 2), (73, 85, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_87 (u : ℕ) : ℕ :=
  match u with
  | 0 => 4
  | 1 => 5
  | 2 => 5
  | u => nominal 87 u

private theorem bound_87 (u : ℕ) :
    (CJ0.blockMatrix source 87 ((u : ℤ)-28)).rank ≤ allowance_87 u := by
  unfold allowance_87
  split
  · exact cell_87_0
  · exact cell_87_1
  · exact cell_87_2
  · exact (block_rank_le 87 _).trans (rank_le_nominal 87 _)

theorem grade_87 : (∑ u ∈ Finset.range (93-87), (CJ0.blockMatrix source 87 ((u : ℤ)-28)).rank) ≤ 21 := by
  refine (Finset.sum_le_sum fun u _ => bound_87 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_87)]
  decide +kernel

private def matrix_88_0 : CJ1.Block where
  bank := .leftLow
  cap := 2
  free := [(0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0)]
  vectors := [
    [[0, 0, 1]],
    [[0, 0, 0, 1]],
    [[0, 0, 0, 0, 1]],
    [[], [1]],
    [[], [0, 1]],
    [[], [0, 0, 1]],
    [[], [], [1]]
  ]
private theorem cell_88_0 : (CJ0.blockMatrix source 88 ((0 : ℤ)-28)).rank ≤ 2 :=
  Fast.cell (z := matrix_88_0) (Fast.bands [(63, 66, 1), (64, 68, 1), (65, 70, 1), (66, 72, 1), (67, 74, 1), (68, 76, 1), (69, 78, 1), (70, 80, 1), (71, 82, 1), (72, 84, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_88_1 : CJ1.Block where
  bank := .leftLow
  cap := 2
  free := [(0, 2), (0, 3), (1, 0), (1, 1)]
  vectors := [
    [[0, 0, 1]],
    [[0, 0, 0, 1]],
    [[], [1]],
    [[], [0, 1]]
  ]
private theorem cell_88_1 : (CJ0.blockMatrix source 88 ((1 : ℤ)-28)).rank ≤ 2 :=
  Fast.cell (z := matrix_88_1) (Fast.bands [(63, 65, 2), (64, 67, 2), (65, 69, 2), (66, 71, 2), (67, 73, 2), (68, 75, 2), (69, 77, 2), (70, 79, 2), (71, 81, 2), (72, 83, 2), (73, 85, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_88_2 : CJ1.Block where
  bank := .leftLow
  cap := 2
  free := [(0, 2), (1, 0)]
  vectors := [
    [[0, 0, 1]],
    [[], [1]]
  ]
private theorem cell_88_2 : (CJ0.blockMatrix source 88 ((2 : ℤ)-28)).rank ≤ 2 :=
  Fast.cell (z := matrix_88_2) (Fast.bands [(63, 64, 3), (64, 66, 3), (65, 68, 3), (66, 70, 3), (67, 72, 3), (68, 74, 3), (69, 76, 3), (70, 78, 3), (71, 80, 3), (72, 82, 3), (73, 84, 2), (74, 86, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_88 (u : ℕ) : ℕ :=
  match u with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | u => nominal 88 u

private theorem bound_88 (u : ℕ) :
    (CJ0.blockMatrix source 88 ((u : ℤ)-28)).rank ≤ allowance_88 u := by
  unfold allowance_88
  split
  · exact cell_88_0
  · exact cell_88_1
  · exact cell_88_2
  · exact (block_rank_le 88 _).trans (rank_le_nominal 88 _)

theorem grade_88 : (∑ u ∈ Finset.range (93-88), (CJ0.blockMatrix source 88 ((u : ℤ)-28)).rank) ≤ 9 := by
  refine (Finset.sum_le_sum fun u _ => bound_88 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_88)]
  decide +kernel

private def matrix_89_0 : CJ1.Block where
  bank := .leftLow
  cap := 1
  free := [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1)]
  vectors := [
    [[0, 1]],
    [[0, 0, 1]],
    [[0, 0, 0, 1]],
    [[], [1]],
    [[], [0, 1]]
  ]
private theorem cell_89_0 : (CJ0.blockMatrix source 89 ((0 : ℤ)-28)).rank ≤ 1 :=
  Fast.cell (z := matrix_89_0) (Fast.bands [(64, 67, 1), (65, 69, 1), (66, 71, 1), (67, 73, 1), (68, 75, 1), (69, 77, 1), (70, 79, 1), (71, 81, 1), (72, 83, 1), (73, 85, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_89_1 : CJ1.Block where
  bank := .leftLow
  cap := 1
  free := [(0, 1), (0, 2), (1, 0)]
  vectors := [
    [[0, 1]],
    [[0, 0, 1]],
    [[], [1]]
  ]
private theorem cell_89_1 : (CJ0.blockMatrix source 89 ((1 : ℤ)-28)).rank ≤ 1 :=
  Fast.cell (z := matrix_89_1) (Fast.bands [(64, 66, 2), (65, 68, 2), (66, 70, 2), (67, 72, 2), (68, 74, 2), (69, 76, 2), (70, 78, 2), (71, 80, 2), (72, 82, 2), (73, 84, 2), (74, 86, 1)]) (by decide +kernel) (by decide +kernel)

private def matrix_89_2 : CJ1.Block where
  bank := .leftLow
  cap := 1
  free := [(0, 1)]
  vectors := [
    [[0, 1]]
  ]
private theorem cell_89_2 : (CJ0.blockMatrix source 89 ((2 : ℤ)-28)).rank ≤ 1 :=
  Fast.cell (z := matrix_89_2) (Fast.bands [(64, 65, 3), (65, 67, 3), (66, 69, 3), (67, 71, 3), (68, 73, 3), (69, 75, 3), (70, 77, 3), (71, 79, 3), (72, 81, 3), (73, 83, 3), (74, 85, 2), (75, 87, 1)]) (by decide +kernel) (by decide +kernel)

private def allowance_89 (u : ℕ) : ℕ :=
  match u with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | u => nominal 89 u

private theorem bound_89 (u : ℕ) :
    (CJ0.blockMatrix source 89 ((u : ℤ)-28)).rank ≤ allowance_89 u := by
  unfold allowance_89
  split
  · exact cell_89_0
  · exact cell_89_1
  · exact cell_89_2
  · exact (block_rank_le 89 _).trans (rank_le_nominal 89 _)

theorem grade_89 : (∑ u ∈ Finset.range (93-89), (CJ0.blockMatrix source 89 ((u : ℤ)-28)).rank) ≤ 4 := by
  refine (Finset.sum_le_sum fun u _ => bound_89 u).trans_eq ?_
  rw [← CJ1.total_eq_sum (allowance_89)]
  decide +kernel

end Small6977.Bank

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Small6977.Bank
open scoped BigOperators

private def rankTable : List ℕ := [65, 192, 378, 620, 915, 1260, 1652, 2088, 2565, 3080, 3630, 4212, 4823, 5408, 5967, 6500, 7007, 7440, 7802, 8096, 8325, 8492, 8600, 8652, 8651, 8600, 8502, 8360, 8177, 7956, 7735, 7514, 7293, 7072, 6851, 6630, 6409, 6188, 5968, 5749, 5531, 5315, 5101, 4889, 4680, 4474, 4271, 4072, 3877, 3686, 3500, 3318, 3141, 2968, 2801, 2637, 2480, 2326, 2179, 2035, 1898, 1764, 1637, 1513, 1396, 1282, 1175, 1071, 974, 880, 793, 709, 632, 558, 491, 427, 370, 316, 268, 224, 185, 150, 120, 94, 69, 51, 32, 21, 9, 4]

private theorem grades (q : Fin 90) :
    (∑ u ∈ Finset.range (93-q.val), (CJ0.blockMatrix source q.val ((u : ℤ)-28)).rank) ≤
      rankTable[q.val]'(by simpa [rankTable] using q.isLt) := by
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

theorem prefix_bound : CJ0.prefixRank source 90 ≤ 317818 := by
  unfold CJ0.prefixRank
  change (∑ q ∈ Finset.range 90, ∑ u ∈ Finset.range (93-q),
    (CJ0.blockMatrix source q ((u : ℤ)-28)).rank) ≤ _
  rw [← Fin.sum_univ_eq_sum_range]
  apply (Finset.sum_le_sum fun q _ => grades q).trans_eq
  decide +kernel

#print axioms prefix_bound
end Small6977.Bank

end Merged_CP_ListRank

-- merge9 module CP_List
section Merged_CP_List

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 15000

namespace Small6977.Bank

open scoped BigOperators

abbrev agreement : ℕ := 179662

theorem rank_certificate : CJ0.RankCertificate agreement source 317818 := by
  refine Or.inr ⟨90, by decide, ?_, prefix_bound⟩
  intro j hj high
  have low := (shape.support j hj).1
  change j.q ≤ 89 at low
  omega

theorem surplus_amount :
    source.m*agreement*source.E.card+(∑ j∈source.E,j.v) -
      (CJ0.n*317818+CJ0.N*(∑ j∈source.E,j.q)) = 961601 := by
  rw [size_exact, jet_exact, weight_exact]
  decide +kernel

theorem surplus : CJ0.Surplus agreement source 317818 := by
  unfold CJ0.Surplus
  rw [size_exact, jet_exact, weight_exact]
  decide +kernel

theorem tariff_exact : StructuralList.tariff agreement source = 13665925000226259 := by
  decide +kernel

/-- The independent shortened-chart list certificate for the tapered source. -/
theorem scalar_list : CJ0.ScalarList 179662 13665925000226259 := by
  rw [← tariff_exact]
  exact StructuralList.scalar_list_of_shortening ShortenChart.shortenChart
    agreement source 317818 ⟨by decide, by decide, by decide, by decide⟩
    (by decide) shape (by decide) (by decide) surplus rank_certificate

#print axioms scalar_list

end Small6977.Bank

namespace Checkpoint
theorem scalar_list {A : ℕ} (h : 179662 ≤ A) : CJ0.ScalarList A 13665925000226259 := by
  intro w
  obtain ⟨finite, paid⟩ := Small6977.Bank.scalar_list w
  have sub : CJ0.close A w ⊆ CJ0.close 179662 w := fun _ hf => ⟨hf.1, h.trans hf.2⟩
  exact ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans paid⟩
#print axioms scalar_list
end Checkpoint

end Merged_CP_List

-- merge9 module CP_Outer
section Merged_CP_Outer

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace Checkpoint.Outer
noncomputable section

open Polynomial Code LinearCode CoreDefinitions ToyProblem FrobeniusLocator
open ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open Profile
open scoped NNReal

abbrev δ (i : Rung) := claimedRadius (num i) den
abbrev scalarCap := fieldCap-listCap

/-- The numerical room for all bad labels, including the front and anchor exceptions. -/
theorem roster (i : Rung) : markCap i+anchorFee i+rankFee i=scalarCap := by
  fin_cases i <;> decide +kernel

def ScalarCountAt (i : Rung) (cap : ℕ) : Prop :=
  ∀ (u : P1.Words) (T : Finset K1.K),
    (∀ γ ∈ T, Nonempty (P1.BadMarkAt (agreement i) u γ)) → T.card ≤ cap

abbrev ScalarCount (i : Rung) := ScalarCountAt i scalarCap

private theorem threshold' {i : Rung} {s : ℕ}
    (t : (Fintype.card K1.I:ℝ)*(1-((δ i:ℝ≥0):ℝ))≤s) : agreement i≤s := by
  rw [IRSProfile.card_index] at t
  exact threshold i t

private theorem list_error (i : Rung) {listCap : ℕ} (list : CJ0.ScalarList (agreement i) listCap)
    (room : (listCap+1)^2 ≤ (2130706433:ℕ)^6) :
    Code.Lambda (squaredCode : Set (K1.I → A16)) (δ i:ℝ) ≤ (listCap : ℕ∞) := by
  apply CJ0.squared_lambda_le list (Sol1.C64.native_field_card ▸ room)
  intro f w hd
  have pos : 0<Fintype.card K1.I := by rw [IRSProfile.card_index]; decide
  have nonzero : (Fintype.card K1.I:ℝ)≠0 := by exact_mod_cast pos.ne'
  have rad : (δ i:ℝ)=1-((Fintype.card K1.I:ℝ)*(1-(δ i:ℝ)))/Fintype.card K1.I := by
    rw [mul_comm,mul_div_cancel_right₀ _ nonzero]
    ring
  have near := (Code.relHammingDist_le_one_sub_div_iff pos).mp
    (show (δᵣ(w,f):ℝ)≤1-((Fintype.card K1.I:ℝ)*(1-(δ i:ℝ)))/Fintype.card K1.I by rwa [←rad])
  apply (threshold' near).trans
  unfold Code.agree agreementCard
  apply Finset.card_le_card
  intro t mem
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using mem

set_option linter.constructorNameAsVariable false in
private theorem mca (i : Rung) {scalarCap : ℕ} (count : ScalarCountAt i scalarCap)
    (room : scalarCap+1≤(2130706433:ℕ)^6) :
    mcaError (AffineLineGenerator K1.K) IRSProfile.code (δ i:ℝ) ≤
      (scalarCap:ENNReal)/Fintype.card K1.K := by
  classical
  refine iSup_le fun U => ?_
  let T := Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K1.K) IRSProfile.code γ U (δ i:ℝ)
  have c : T.card≤scalarCap := by
    apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode K1.I K1.K K1.K)
      (δ i:ℝ) scalarCap (Sol1.C64.native_field_card ▸ room)
      _ U (by simp) T
    · intro γ hγ
      change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K1.K) IRSProfile.code z U (δ i:ℝ)) at hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      rwa [Sol1.C64.native_code_eq] at hγ
    · intro u _ Γ bad
      apply count u Γ
      intro γ hγ
      let : NeZero P1.k := ⟨by decide⟩
      obtain ⟨S, hS, ⟨P,hP,he⟩, hn⟩ :=
        Principal.isMCA_implies_badSlope P1.node u P1.k (agreement i) (δ i:ℝ)
          (fun _ h => threshold' h) γ (bad γ hγ)
      exact ⟨⟨S,P,hS,hP,he,hn⟩⟩
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal ((T.card:ℝ)/Fintype.card K1.K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((scalarCap:ℝ)/Fintype.card K1.K) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity))
    _ = _ := by rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]

/-- Combine a checked scalar list and a uniform bad-label count using their
actual shares of the field budget. -/
theorem of_bounds (i : Rung) {scalarCap listCap : ℕ} (count : ScalarCountAt i scalarCap)
    (cert : CJ0.ScalarList (agreement i) listCap)
    (listRoom : (listCap+1)^2 ≤ (2130706433:ℕ)^6)
    (scalarRoom : scalarCap+1 ≤ (2130706433:ℕ)^6)
    (fieldRoom : (scalarCap+listCap)*2^128 ≤ (2130706433:ℕ)^6) :
    ProtocolClaim (bits i) (num i) den := by
  refine ⟨admissible i,?_,score i⟩
  change ToyProblem.certifiedGammaError IRSProfile.code (δ i) ≤ reductionTarget
  have list := ENat.toNat_le_of_le_natCast (list_error i cert listRoom)
  have lf :
      ((Code.Lambda (squaredCode : Set (K1.I → A16)) (δ i:ℝ)).toNat:ENNReal)/Fintype.card K1.K ≤
      (listCap:ENNReal)/Fintype.card K1.K := ENNReal.div_le_div_right (by exact_mod_cast list) _
  have budget : (scalarCap+listCap)*2^128 ≤ Fintype.card K1.K :=
    Sol1.C64.native_field_card ▸ fieldRoom
  have ratio : ((scalarCap+listCap:ℕ):ℝ)/Fintype.card K1.K ≤ (1:ℝ)/2^128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast budget
  have en := ENNReal.ofReal_le_ofReal ratio
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos (by positivity)] at en
  rw [←ENNReal.coe_le_coe,ToyProblem.coe_certifiedGammaError]
  calc
    _ ≤ (scalarCap:ENNReal)/Fintype.card K1.K+(listCap:ENNReal)/Fintype.card K1.K := add_le_add (mca i count scalarRoom) lf
    _ = ((scalarCap+listCap:ℕ):ENNReal)/Fintype.card K1.K := by rw [←ENNReal.add_div,Nat.cast_add]
    _ ≤ (1:ENNReal)/2^128 := by simpa using en
    _ = (reductionTarget:ENNReal) := by norm_num [reductionTarget,ProximityGap.prizeThreshold]

theorem of_scalar_count (i : Rung) (count : ScalarCount i) : ProtocolClaim (bits i) (num i) den := by
  have hA : 179662≤agreement i := by fin_cases i <;> decide
  exact of_bounds i count (Checkpoint.scalar_list hA) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms of_bounds
#print axioms of_scalar_count
end
end Checkpoint.Outer

end Merged_CP_Outer
