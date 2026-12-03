import ProximityPrize.SubmissionLower.CP_FrontJoinArithmetic
import ProximityPrize.SubmissionLower.CP_Outer
import ProximityPrize.SubmissionLower.CP_LightPacketQuadRows
import ProximityPrize.SubmissionLower.CP_Batch_FrontJoinThree_fe506243c0edc3d6
import ProximityPrize.SubmissionLower.CP_ListGeometry
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinRates_12e2a37960c09fbd
set_option Elab.async false

-- merge9 module CP_CompactRankGeometry
section Merged_CP_CompactRankGeometry

set_option Elab.async false

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace Checkpoint.CompactRank
open CJ1 (Block total total_eq_sum entryZ)
open CJ0 (Jet blockRows blockCols blockMatrix)
open scoped BigOperators
def source : CJ0.Source := ⟨62,84,26,11,(CJ0.fullBox 84 26 11).filter fun j => j.b+j.c≤26-(j.q-76)/2⟩
def rowLo (q u h : ℕ) := u + 2*q + h + 1 - 88
def rowHi (q u h : ℕ) := min (q + 1 - h) (u + 2*q + h + 1 - 26)
def rowLen (q u h : ℕ) := rowHi q u h - rowLo q u h
def colLo (u b : ℕ) := (27 - (u+b)) / 2
def colHi (q b : ℕ) := min 12 (min (q-b+1) (min ((26-b)/2+1) (26-(q-76)/2+1-b)))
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
  change (⟨c,b,a⟩ : Jet) ∈ ((CJ0.fullBox 84 26 11).filter _).filter _ at hs
  rw [Finset.mem_filter, Finset.mem_filter, CJ0.mem_fullBox (by decide) (by decide)] at hs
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


open CJ0 (Jet)
open Finset
open scoped BigOperators

private def slots : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (range 85).sigma fun q => (range (min q 26+1)).sigma fun b => range (colHi q b)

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
  change jet ⟨q,b,c⟩ ∈ (CJ0.fullBox 84 26 11).filter _
  rw [mem_filter, CJ0.mem_fullBox (by decide) (by decide),sumq]
  unfold colHi at h
  simp only [jet,Jet.v,Jet.b,Jet.c]
  omega

private theorem to_slot (j : Jet) (h : j ∈ source.E) :
    (⟨j.q,j.b,j.c⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ slots ∧ jet ⟨j.q,j.b,j.c⟩=j := by
  change j ∈ (CJ0.fullBox 84 26 11).filter _ at h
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

private theorem slot_q (q b c : ℕ) (hb : b < min q 26+1) (hc : c < colHi q b) :
    (jet ⟨q,b,c⟩).q = q := by
  unfold colHi at hc
  simp [jet,Jet.q,Jet.a,Jet.b,Jet.c]
  omega

private theorem size_sum : source.E.card =
    CJ1.total (fun q => CJ1.total (colHi q) (min q 26+1)) 85 := by
  calc
    _ = ∑ j ∈ source.E, (fun _ : Jet => (1 : ℕ)) j := by simp
    _ = _ := by
      rw [← slot_sum]
      simp [slots,CJ1.total_eq_sum]

theorem size_exact : source.E.card = 13794 := by
  rw [size_sum]
  decide +kernel

private theorem jet_sum : (∑ j∈source.E,j.q) =
    CJ1.total (fun q => CJ1.total (fun b => colHi q b*q) (min q 26+1)) 85 := by
  rw [←slot_sum]
  simp only [slots,Finset.sum_sigma,CJ1.total_eq_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_congr rfl (g := fun _ => q) (fun c hc =>
    slot_q q b c (Finset.mem_range.mp hb) (Finset.mem_range.mp hc))]
  simp

theorem jet_exact : (∑ j∈source.E,j.q) = 664810 := by
  rw [jet_sum]
  decide +kernel

private theorem weight_sum : (∑ j∈source.E,j.v) =
    CJ1.total (fun q => CJ1.total (fun b => colHi q b*b + colHi q b*(colHi q b-1))
      (min q 26+1)) 85 := by
  rw [←slot_sum]
  simp only [slots,Finset.sum_sigma,CJ1.total_eq_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro b _
  simp only [jet,Jet.v,Jet.b,Jet.c,Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul]
  rw [← Finset.mul_sum,Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  rfl

theorem weight_exact : (∑ j∈source.E,j.v) = 228024 := by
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
    have h : j ∈ (CJ0.fullBox 84 26 11).filter _ := hj
    rw [mem_filter,CJ0.mem_fullBox (by decide) (by decide)] at h
    exact h.1
  lower := by
    rintro ⟨c,b,a⟩ hj apos
    change (⟨c,b,a⟩ : Jet) ∈ (CJ0.fullBox 84 26 11).filter _ at hj
    change (⟨c,b,a-1⟩ : Jet) ∈ (CJ0.fullBox 84 26 11).filter _
    rw [mem_filter,CJ0.mem_fullBox (by decide) (by decide)] at hj ⊢
    simp only [Jet.q,Jet.v,Jet.a,Jet.b,Jet.c] at hj ⊢
    omega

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


end Checkpoint.CompactRank

end Merged_CP_CompactRankGeometry

-- merge9 module CP_CompactRank
section Merged_CP_CompactRank

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace R6970Scalar84Rank
def compactAllowance : ℕ → ℕ → ℕ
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

theorem compactBound (q u : ℕ) : (CJ0.blockMatrix source q ((u : ℤ)-26)).rank ≤ compactAllowance q u := by
  unfold compactAllowance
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

end R6970Scalar84Rank

namespace Checkpoint.CompactRank
open Finset
open scoped BigOperators

private theorem block_le_original (q u : ℕ) :
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank ≤
      (CJ0.blockMatrix R6970Scalar84Rank.source q ((u : ℤ)-26)).rank := by
  let embed : ↥(CJ0.blockCols source q ((u : ℤ)-26)) →
      ↥(CJ0.blockCols R6970Scalar84Rank.source q ((u : ℤ)-26)) := fun x =>
      ⟨x.val, by
        have hx := Finset.mem_filter.mp x.property
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩⟩
  have submatrix : CJ0.blockMatrix source q ((u : ℤ)-26) =
      (CJ0.blockMatrix R6970Scalar84Rank.source q ((u : ℤ)-26)).submatrix id embed := by
    ext r c
    rfl
  rw [submatrix]
  exact Matrix.rank_submatrix_le _ _ _

private def witness_39_23 : CJ1.Block where
  bank := .leftLow
  cap := 179
  free := [(11, 3), (12, 0), (12, 1)]
  vectors := [
    [[2051214693, 1320218486, 326161985, 254045770, 28682612, 1467729099, 1435769229, 1488220453, 1852090441, 49217996, 990092962, 1849126425, 1843773558, 103807989, 1641353828, 1380365772, 832649720, 276553266, 1727752362, 1727752362, 276553266, 832649720, 1380365772, 1641353828, 247220922, 810380938], [2051214693, 1399710226, 1057158192, 1327594011, 831795034, 635934065, 799835164, 688385289, 1163705152, 1016219277, 2104580118, 698447187, 922421698, 1312092724, 329261104, 1051104668, 1912251485, 495008214, 1232744148, 495008214, 1912251485, 1051104668, 329261104, 1312092724], [2051214693, 1479201966, 1708662659, 1749637785, 1212863682, 1553776816, 1376764781, 1442326941, 1852084644, 1294841066, 1684148192, 922100755, 320943, 1311771781, 1148195756, 2033615345, 2009342573, 616372074, 616372074, 2009342573, 2033615345, 1148195756], [2051214693, 1558693706, 149968953, 1599668832, 1743901283, 1940581966, 1566889248, 2006144126, 1976646951, 113111515, 1348132004, 1704675184, 426352192, 885419589, 262776167, 1770839178, 238503395, 377868679, 238503395, 1770839178], [2051214693, 1638185446, 642489940, 957178892, 786722391, 1153859575, 413029673, 1593114453, 1098958158, 921955117, 426176887, 1278498297, 1278560328, 1737565694, 655916906, 1114922272, 1254287556, 1254287556], [2051214693, 1717677186, 1055519187, 2032366138, 885062686, 268796889, 144232784, 2084815589, 921944329, 10788, 426166099, 852332198, 426228130, 1311337564, 1475285775, 1770342930], [2051214693, 1797168926, 1389056694, 643309444, 241753242, 27043647, 673631317, 1188279599, 1864371163, 266346058, 159820041, 692512157, 1864422406, 1577621591], [2051214693, 1876660666, 1643102461, 1130913416, 1241546259, 1393154261, 1188278816, 783, 1864370380, 532682111, 1757844363, 1065374227], [2051214693, 1956152406, 1817656488, 1443963361, 195041598, 975207990, 213070826, 1917636390, 2077440423, 585948121], [2051214693, 2035644146, 1912718775, 1979917979, 122925379, 852282611, 1491494648, 426141742], [2051214693, 2115135886, 36058109, 1720955197, 532676615, 319605996], [2051214693, 222904673, 1720955196, 1], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 5, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0], [0, 2, 0, 0], [1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0], [0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_39_23 : (CJ0.blockMatrix source 39 ((23 : ℤ)-26)).rank ≤ 179 :=
  Fast.cell (z := witness_39_23) (Fast.bands [(13, 13, 1), (14, 14, 2), (15, 15, 3), (16, 16, 4), (17, 17, 5), (18, 18, 6), (19, 19, 7), (20, 20, 8), (21, 21, 9), (22, 22, 10), (23, 23, 11), (24, 24, 12), (25, 25, 12), (26, 26, 12), (27, 27, 12), (28, 28, 12), (29, 29, 11), (30, 30, 10), (31, 31, 9), (32, 32, 8), (33, 33, 7), (34, 34, 6), (35, 35, 5), (36, 36, 4), (37, 38, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_40_22 : CJ1.Block where
  bank := .leftLow
  cap := 178
  free := [(11, 2), (11, 3), (12, 0), (12, 1)]
  vectors := [
    [[95881789, 1448880357, 63920887, 1747175783, 1544733007, 1576532815, 1618331420, 2041031196, 1986095297, 1223686267, 99185018, 201084765, 676164896, 125002243, 1014478384, 1513237852, 1858049596, 1875701933, 1569110765, 953565830, 908884720, 1961432389, 20413140, 1445393037, 362213438, 1996365974], [1448880374, 1832407517, 468755153, 1065350308, 1917612192, 1619187506, 1959481483, 1786490505, 2118602297, 813885564, 489933465, 1826279842, 1345869415, 1013824793, 171486965, 740023929, 1127273947, 1135315333, 1907529737, 1563629873, 1485209560, 2005202304, 316750643, 1232627926], [671172526, 1640643940, 585944047, 639209538, 426122437, 1874905736, 1363072649, 849861746, 630587733, 399545810, 407601160, 1746406279, 1767719900, 1443246527, 963345044, 1201260187, 641387171, 165442098, 1413601575, 865401709, 2044389153, 65211324], [2024171111, 873589626, 213070458, 85226320, 1960235093, 1107878767, 340482660, 850534198, 931452038, 1409396932, 165339999, 741658106, 1903020299, 860409357, 1017857164, 693062848, 154037909, 1607910972, 11404189, 1363657345], [1246463263, 1661951008, 1278423708, 2130704893, 255673328, 1619270435, 170142440, 1703323088, 1519263152, 200821731, 820966088, 355542457, 1989585908, 1879604945, 1305805066, 1990777626, 26866891, 1313944256], [468755415, 1875021653, 1448880253, 1960248723, 1704556516, 1534059870, 596373267, 1618470828, 210218079, 2122572281, 1684285864, 381627841, 339694885, 1555541872, 1902184229, 540192206], [1821754000, 1512801561, 522022982, 2130705534, 159796667, 276957036, 1981400381, 1277832730, 1862461687, 1592709318, 1744869879, 824542310, 320517911, 445290437], [1044046152, 575290732, 426141217, 1917635143, 745742816, 213046691, 1278317929, 2130312845, 531427136, 1594602612, 1270240170, 622113585], [266338304, 1193195599, 958817847, 1576722326, 362217161, 2130690756, 639143052, 2130451958, 691677740, 1276249173], [1619336889, 1235809729, 1917635761, 937510572, 2130704679, 1704555646, 852240149, 2130547664], [841629041, 703133122, 980124947, 2130706317, 532675760, 213065624], [63921193, 1022739088, 1, 0], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1575903258, 1652116990, 1693092146, 1268590221, 553167435, 1865208908, 1927582482, 715104581, 1801507347, 1317341644, 1859792042, 844191700, 1313487056, 2053108362, 855777813, 1807599961, 1050439449, 1961272680, 423533566, 1071646722, 23401697, 57785800, 781130959, 2051883433, 2111977492, 8036623], [478589445, 22946071, 711328177, 344191365, 49172793, 2071719002, 111538513, 177383043, 1410902359, 1610533715, 588900422, 2051914685, 277233568, 1764320846, 1203181914, 1855002394, 2035351379, 2013640251, 1560577288, 1598788384, 1264527637, 43842510, 718306963, 1322022522], [1511982065, 588402778, 1348081595, 1819295761, 1639007063, 1540677661, 1979983029, 754214111, 17358639, 1805892682, 708740160, 232301548, 40759761, 1716179396, 1606109154, 1511077384, 2102004175, 421624846, 1648941212, 1527577352, 999134429, 1163814717], [414668252, 1217780678, 311410961, 2019254314, 386806833, 1494782466, 1422704669, 950819433, 1069312472, 1937708581, 644578097, 864716822, 25583742, 833673162, 1617758687, 310180146, 821986327, 1079464991, 1730344952, 214093849], [1448060872, 1911079771, 701494135, 1658673181, 1284981167, 124571855, 190159931, 1357235943, 1040420619, 1919014712, 1708089586, 1712507272, 868150103, 814939800, 798724841, 2063117233, 1629488763, 189889464], [350747059, 537593624, 1357096111, 1580000905, 983403942, 2038927655, 537618950, 144330125, 1917957488, 916980, 428426185, 857294678, 862009034, 2081900331, 845173765, 1641256141], [1384139679, 1358735103, 1116981883, 622821982, 1479202680, 208157564, 1112902070, 852349405, 266553727, 533277365, 2078901153, 429267649, 1763727303, 1116156675], [286825866, 113091342, 950622878, 2015976160, 368776617, 2081539004, 852294595, 44631, 1598171352, 533064302, 924462, 1493423267], [1320218486, 1062075207, 1827490523, 593319841, 706411468, 1704566937, 639219786, 28971, 159894078, 1278670383], [222904673, 2074980265, 455643379, 1461992444, 203, 1278424956, 1278428736, 1704583321], [1256297293, 1021100083, 619543872, 14, 1598029926, 1917636381], [158983480, 1907801760, 0, 1], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 5, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0], [0, 2, 0, 0], [1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[2034824644, 681826076, 2066785546, 383530650, 585973426, 554173618, 512375013, 89675237, 144611136, 907020166, 2031521415, 1929621668, 1454541537, 2005704191, 1116228049, 617468581, 272656837, 255004500, 561595668, 1177140603, 1221821713, 169274044, 2110293293, 685313396, 1768492995, 134340459], [681826059, 298298916, 1661951280, 1065356125, 213094241, 511518927, 171224950, 344215928, 12104136, 1316820869, 1640772968, 304426591, 784837019, 1116881640, 1959219468, 1390682504, 1003432486, 995391100, 223176696, 567076560, 645496873, 125504129, 1813955790, 898078507], [1459533907, 490062493, 1544762386, 1491496895, 1704583996, 255800697, 767633784, 1280844687, 1500118700, 1731160623, 1723105273, 384300155, 362986533, 687459906, 1167361389, 929446246, 1489319262, 1965264335, 717104858, 1265304724, 86317280, 2065495109], [106535322, 1257116807, 1917635975, 2045480113, 170471340, 1022827666, 1790223773, 1280172235, 1199254395, 721309501, 1965366435, 1389048327, 227686134, 1270297076, 1112849269, 1437643585, 1976668524, 522795461, 2119302244, 767049088], [884243170, 468755425, 852282725, 1540, 1875033105, 511435998, 1960563993, 427383345, 611443281, 1929884703, 1309740345, 1775163976, 141120525, 251101488, 824901367, 139928807, 2103839542, 816762177], [1661951018, 255684780, 681826180, 170457710, 426149917, 596646563, 1534333166, 512235605, 1920488355, 8134152, 446420569, 1749078592, 1791011548, 575164561, 228522204, 1590514227], [308952433, 617904872, 1608683451, 899, 1970909766, 1853749397, 149306052, 852873704, 268244746, 537997115, 385836554, 1306164123, 1810188522, 1685415996], [1086660281, 1555415701, 1704565216, 213071290, 1384963617, 1917659742, 852388505, 393588, 1599279297, 536103821, 860466263, 1508592848], [1864368129, 937510834, 1171888586, 553984107, 1768489272, 15678, 1491563381, 254475, 1439028693, 854457260], [511369544, 894896704, 213070672, 1193195861, 1755, 426150787, 1278466284, 158769], [1289077392, 1427573311, 1150581486, 117, 1598030673, 1917640809], [2066785240, 1107967345, 0, 0], [0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_40_22 : (CJ0.blockMatrix source 40 ((22 : ℤ)-26)).rank ≤ 178 :=
  Fast.cell (z := witness_40_22) (Fast.bands [(14, 14, 1), (15, 15, 2), (16, 16, 3), (17, 17, 4), (18, 18, 5), (19, 19, 6), (20, 20, 7), (21, 21, 8), (22, 22, 9), (23, 23, 10), (24, 24, 11), (25, 25, 12), (26, 26, 12), (27, 27, 12), (28, 28, 12), (29, 29, 12), (30, 30, 11), (31, 31, 10), (32, 32, 9), (33, 33, 8), (34, 34, 7), (35, 35, 6), (36, 36, 5), (37, 38, 3), (38, 40, 1)]) (by decide +kernel) (by decide +kernel)

private def witness_41_21 : CJ1.Block where
  bank := .leftLow
  cap := 176
  free := [(10, 5), (11, 1), (11, 2), (11, 3), (12, 0), (12, 1)]
  vectors := [
    [[1830500294, 2118595559, 524194511, 975939083, 969677318, 309338676, 1768995218, 1360132896, 134622985, 615873411, 59300841, 887243467, 631162202, 1966477322, 1593071904, 1570276373, 447193367, 588586669, 11884467, 824190175, 387330531, 1869988909, 1572760775, 1595294790, 423656874, 1888594369], [2051492346, 1851689838, 965173861, 1900330697, 1281061344, 1693638479, 796142114, 712173967, 510812570, 297577835, 1579194449, 1310911248, 818843875, 655901964, 702974950, 1218437916, 2108612866, 282745312, 1258728291, 1095051020, 1095051020, 1524088871, 399808397, 961291403], [141777965, 1142800013, 551448463, 378666661, 1953618546, 1354157217, 679339421, 1074369640, 1613977821, 959994983, 1990776234, 818738475, 94860, 164086161, 796414742, 515633714, 117813161, 1312163218, 328923142, 1913358945, 1967938950, 1780466894], [362770017, 2122632517, 2076700906, 75984521, 1154839122, 405543849, 1304924342, 1910558055, 1870548333, 1250205398, 818706855, 1420499062, 1420530682, 1803018951, 452871138, 827604202, 1311614208, 1257081261, 328374132, 1475683629], [583762069, 529774484, 1942494480, 1642647182, 1672359195, 1040656019, 1118632161, 2078674813, 814031133, 311386966, 710243207, 1927799979, 1116121463, 2122970200, 484010006, 1085033187, 1506547279, 1857806408], [804754121, 625638780, 811805341, 583636475, 1365388908, 1706072288, 366824967, 276397255, 1731855648, 1521935115, 710240479, 913171237, 22816, 1631241073, 1498584312, 1943485353], [1025746173, 279518972, 1478316078, 42791755, 661791983, 1605184219, 1869470430, 1123081850, 1217546976, 507312325, 1521936355, 2029251284, 1521947019, 327825122], [1246738225, 1622121493, 343589981, 149277736, 1532339548, 418677405, 818695106, 1521933255, 1217546821, 101463023, 1927784014, 101466557], [1467730277, 392033477, 201309639, 148290924, 1098590838, 818695086, 15, 608773323, 913160082, 1826320309], [1688722329, 850667790, 1714451208, 1778504275, 818695083, 2, 9, 1826319834], [1909714381, 867317999, 621601822, 1333003532, 808198992, 1], [0, 0, 0, 0], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1461580893, 1319892095, 2031141809, 605179607, 905742250, 1997674367, 700271, 1518871168, 1828562926, 60303347, 880118234, 1105237907, 1976751700, 548731196, 770716521, 1194278013, 1493520337, 1557543828, 620612552, 302084317, 1325352137, 2087737341, 1091438743, 1831223295, 568115653, 994143755], [1716111048, 1563924364, 593142586, 1481180046, 1791544186, 1127026063, 1657475539, 1242591852, 1001888641, 464157603, 1886982721, 355685020, 1466637263, 2012735139, 1997904368, 1254190518, 1285408242, 1859814077, 1780602181, 507476603, 1958046156, 1823356420, 1636599261, 492395169], [106273079, 1565234788, 1975973682, 423360149, 686561056, 2044566451, 800521880, 668435438, 1703095643, 206727001, 1398759853, 840661398, 525056309, 1062854202, 994654824, 1045819350, 582502785, 1737624029, 1818017260, 1114240261, 477973473, 1930444081], [893479852, 524808440, 551105795, 1690496758, 757837862, 1130412967, 1020593734, 680654410, 382429245, 685725787, 770900551, 1159650740, 847822065, 701005410, 261042745, 2128682858, 1272343631, 2025927238, 1695291921, 465543287], [1947024934, 1905043259, 810865209, 533097878, 202540271, 794913800, 1714523045, 661633627, 2086990657, 2104936301, 2060983933, 1998441393, 1292463450, 245618850, 1006728753, 138583011, 1568318239, 347067474], [1136201892, 645511452, 322782330, 1837083917, 978076443, 1333652946, 357315307, 3542252, 1101824059, 1366262793, 1910381009, 270463008, 122007825, 1423420399, 1573052388, 481020188], [591717159, 208610958, 383123851, 414753132, 220229164, 577117097, 1444549357, 97946904, 1984154288, 1792983634, 470090440, 841874575, 1488999139, 829863398], [313570735, 1926033283, 1755479886, 1779169302, 571307645, 1672211139, 1133737944, 1282394201, 724076509, 863830147, 44161480, 602268786], [301762620, 737350634, 409351104, 304420741, 1390981974, 1119317109, 1605401556, 1477159184, 2017742585, 1512112860], [556292814, 104960950, 304387327, 1112593569, 585225532, 1065821509, 535314227, 621343078], [1077161317, 1360555737, 375234914, 1246408750, 734719195, 0], [1864368129, 1, 0, 0], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1806377189, 1687560147, 26847231, 1209735329, 4213389, 1118060881, 1867588687, 604943811, 1296693975, 632429556, 1163811538, 1457722236, 1041463384, 390129359, 1299581801, 1210046844, 794035656, 77418864, 1839472506, 1974616377, 1148463017, 1742034969, 592247197, 1675212902, 1918891704, 1168049003], [425721412, 1314529363, 1791455362, 1960480760, 476062730, 1354184471, 49847150, 631237980, 413613763, 2001434128, 2008880823, 1107668742, 1941070164, 1747869726, 166223610, 2084122179, 1951263939, 1988308033, 1581806959, 1462997005, 1977461536, 447787732, 1136958400, 1933205773], [643095459, 1039427067, 1865142355, 991743621, 1020204724, 1640743411, 898978505, 1574895504, 988000999, 593813129, 1790172032, 1182147393, 275708760, 2016225725, 741887977, 1616098551, 1323058005, 1201687998, 1367207389, 330001712, 1269285882, 630626974], [327792897, 329576653, 367353817, 558295984, 2063853393, 1412206770, 140321071, 488919981, 1449694624, 461430858, 1182034171, 1796897588, 48960131, 245193574, 1635968352, 1984157825, 1996560181, 1725820420, 1781577804, 1642588828], [1610520159, 783007948, 613595000, 980060374, 1650347592, 1030443355, 624718632, 1661914811, 745250871, 940943074, 930906660, 1827807191, 694079079, 1318360805, 1206234719, 1115454820, 1260778099, 665606637], [229864379, 1867044346, 592605069, 1707462993, 1320110947, 1732245638, 515427469, 91099165, 1422262900, 2085001900, 1182427283, 1304611721, 1033817054, 146910165, 1732008612, 754708257], [447238423, 918302808, 1489182834, 256080511, 1870756225, 1609226029, 370080204, 757009997, 1989486342, 1855160397, 1468910271, 953168683, 2099720265, 529884088], [131935858, 1665519594, 1292067451, 1794819022, 1780572734, 16283638, 925416948, 294436853, 2019372822, 195025502, 1435726641, 432096928], [1414663117, 1445311665, 1186057721, 1034909371, 724192170, 927627663, 1064223640, 756158510, 1656403064, 95190184], [34007334, 1855708848, 1290599224, 1857806889, 288632148, 852211133, 1064948689, 363330906], [251381375, 233328104, 1264778996, 729478641, 1910289680, 0], [2066785240, 0, 1, 0], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[231277326, 61719779, 45392816, 1242476701, 1046656375, 1401244236, 322158834, 1078856925, 2001204975, 1475399791, 94766193, 1857289638, 186860501, 1429032805, 933107207, 246813171, 149156617, 447660956, 1660655948, 2127523123, 727863116, 1073755899, 493773277, 1039061479, 1823867007, 1131469927], [1254150, 1848022544, 1608857910, 1081592247, 1086630772, 685627976, 1615301102, 1530268009, 763896013, 472317510, 1368312284, 62482467, 147849060, 1582633286, 130367096, 517684639, 38177541, 320939972, 252476320, 469381347, 1440895099, 1010293096, 834354938, 2124967749], [392687017, 1164650317, 1039100251, 806793632, 2057575285, 62284495, 1387387201, 955031633, 1776477433, 1818748816, 2028728716, 550227373, 1400800782, 872323458, 1574817267, 1424076138, 437498164, 823949964, 253226904, 1883688403, 1338123464, 1496056568], [1405575927, 408647835, 1907463173, 1227563498, 989754303, 347031074, 1020752832, 56021594, 371022958, 317017501, 78265672, 372388740, 823305750, 983280944, 2032045701, 510061805, 191956870, 339861115, 589353434, 232506831], [909214447, 1977059835, 860494103, 344740941, 827086037, 612383133, 716845412, 1283327697, 2042721565, 1725624015, 1794550477, 1436539811, 599155020, 129882014, 1500327592, 572816606, 2097931436, 1379066015], [1034309010, 1874811755, 404183159, 2050906112, 1819554112, 393078709, 1162736919, 150854257, 1698992008, 1541297653, 52477575, 187502187, 699303565, 1033864140, 611691249, 1402551733], [1780859616, 368241899, 381137418, 1392994055, 106753371, 874697271, 929684324, 1617602909, 2020160690, 962239150, 1977960166, 254569239, 1090282599, 643574533], [1018159832, 1985101437, 101287349, 1795505040, 2015395623, 1862034586, 1844997257, 1522482367, 953155375, 462628433, 488362738, 1775125635], [876916091, 599609374, 472593246, 323118401, 131203220, 1844875346, 1598092026, 1141715190, 381462748, 231443376], [1357128393, 739516880, 1870338795, 104960971, 886045559, 213074552, 532698872, 548002671], [328090305, 540455826, 1603277867, 224791259, 1395980011, 0], [2051214693, 0, 0, 1], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1338251080, 1621628676, 199129248, 920347219, 319221933, 266064132, 2129305891, 1223670530, 604287014, 2010099739, 370469965, 2050937052, 307909479, 1033244041, 589273391, 1872856840, 1274372192, 1146325210, 889481329, 1526537799, 1610708592, 85938184, 2078535380, 598966276, 994475127, 142418923], [829190770, 1133564138, 944421261, 1299052774, 678324494, 2007360740, 946461788, 1776229162, 126929151, 1202391227, 487447424, 1419336405, 1328138340, 235942588, 265604130, 1753031830, 1690596382, 541784712, 700208504, 1115753227, 345320554, 614700026, 988214344, 1145916095], [1918160275, 1130943290, 309465502, 1283986135, 757584321, 172279964, 529662673, 793835557, 855221580, 1717252431, 1463893171, 449383637, 1080593815, 4998029, 141396785, 39067733, 965700863, 786164808, 625378346, 2032932344, 1174759487, 400524704], [343746729, 1081089553, 1028494843, 880419350, 615030709, 2000586932, 89518965, 769397613, 1365847943, 759254869, 588905331, 1942111386, 435062303, 728695613, 1608620943, 4047150, 1716725604, 209558390, 870829024, 1199619859], [367362998, 451326348, 508976015, 1064510677, 1725625891, 540878833, 832366776, 807439179, 87431561, 51540264, 139445000, 264530080, 1676485966, 1639468733, 117248927, 1853540411, 1124776388, 1436571485], [1989009082, 839683529, 1485141773, 587245032, 174553547, 1594106974, 1416075819, 2123621937, 2057764748, 1528887280, 440650848, 1589780417, 1886690783, 1414572068, 1115308090, 1168666057], [947272115, 1713484517, 1364458731, 1301200169, 1690248105, 976472239, 1372314159, 1934812625, 293104290, 675445598, 1190525553, 446957283, 1283414588, 470979637], [1503564963, 409346300, 750453094, 703074262, 988091143, 916990594, 1993936978, 1696624464, 682553415, 403046139, 2042383473, 926168861], [1527181193, 656005165, 1312004225, 1521864951, 1479448923, 2022778648, 1050609754, 1307094498, 225927696, 1237187146], [1018120805, 1920784533, 1521931779, 2036225732, 960255369, 2129769848, 1060077979, 888020277], [2107090232, 1540301392, 1380236608, 1768595366, 661268043, 0], [532676608, 0, 0, 0], [1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[324329244, 443146286, 2103859202, 920971104, 2126493044, 1012645552, 263117746, 1525762622, 834012458, 1498276877, 966894895, 672984197, 1089243049, 1740577075, 831124632, 920659589, 1336670777, 2053287569, 291233927, 156090056, 982243416, 388671464, 1538459236, 455493531, 211814729, 962657430], [1704985021, 816177070, 339251071, 170225673, 1654643703, 776521962, 2080859283, 1499468453, 1717092670, 129272305, 121825610, 1023037691, 189636270, 382836707, 1964482823, 46584254, 179442494, 142398400, 548899474, 667709428, 153244897, 1682918701, 993748033, 197500660], [1487610974, 1091279366, 265564078, 1138962812, 1110501709, 489963022, 1231727928, 555810929, 1142705434, 1536893304, 340534401, 948559041, 1854997673, 114480708, 1388818456, 514607882, 807648428, 929018435, 763499044, 1800704721, 861420551, 1500079459], [1802913536, 1801129780, 1763352616, 1572410449, 66853040, 718499663, 1990385362, 1641786452, 681011809, 1669275575, 948672263, 333808845, 2081746302, 1885512859, 494738081, 146548608, 134146252, 404886013, 349128629, 488117605], [520186274, 1347698485, 1517111433, 1150646059, 480358841, 1100263078, 1505987801, 468791622, 1385455562, 1189763360, 1199799773, 302899242, 1436627354, 812345628, 924471714, 1015251613, 869928334, 1465099796], [1900842054, 263662087, 1538101364, 423243440, 810595486, 398460795, 1615278964, 2039607268, 708443534, 45704533, 948279150, 826094712, 1096889379, 1983796268, 398697821, 1375998176], [1683468010, 1212403625, 641523599, 1874625922, 259950208, 521480404, 1760626229, 1373696437, 141220091, 275546036, 661796162, 1177537750, 30986168, 1600822345], [1998770575, 465186839, 838638982, 335887411, 350133699, 2114422795, 1205289486, 1836269580, 111333611, 1935680931, 694979792, 1698609505], [716043316, 685394768, 944648712, 1095797062, 1406514263, 1203078771, 1066482793, 1374547923, 474303369, 2035516249], [2096699099, 274997585, 840107209, 272899544, 1842074286, 1278495300, 1065757744, 1767375527], [1879325058, 1897378329, 865927437, 1401227793, 220416753, 0], [63921193, 0, 0, 0], [0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_41_21 : (CJ0.blockMatrix source 41 ((21 : ℤ)-26)).rank ≤ 176 :=
  Fast.cell (z := witness_41_21) (Fast.bands [(15, 15, 1), (16, 16, 2), (17, 17, 3), (18, 18, 4), (19, 19, 5), (20, 20, 6), (21, 21, 7), (22, 22, 8), (23, 23, 9), (24, 24, 10), (25, 25, 11), (26, 26, 12), (27, 27, 12), (28, 28, 12), (29, 29, 12), (30, 30, 12), (31, 31, 11), (32, 32, 10), (33, 33, 9), (34, 34, 8), (35, 35, 7), (36, 36, 6), (37, 38, 4), (38, 40, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_42_21 : CJ1.Block where
  bank := .leftLow
  cap := 167
  free := [(11, 2), (12, 0)]
  vectors := [
    [[1595211430, 422759213, 1640305748, 343844184, 963891223, 355119262, 1302107007, 1268318329, 811860450, 2086172739, 1997105351, 1391084229, 1650651771, 21487898, 1866225896, 1689905538, 404151874, 1048136402, 807565284, 892572156, 892572156, 807565284, 1048136402, 404151874, 1689905538], [1595211430, 958254216, 682051532, 1792499085, 1302098571, 1183727124, 118379883, 1149938446, 1792628437, 293544302, 1703561049, 223018183, 1427633588, 724560743, 1141665153, 548240385, 1986617922, 1192224913, 1746046804, 1277231785, 1746046804, 1192224913, 1986617922], [1595211430, 1493749219, 1319008746, 473490339, 828608232, 355118892, 1893967424, 1386677455, 405950982, 2018299753, 220756299, 2261884, 1425371704, 1429895472, 1842476114, 836470704, 1150147218, 42077695, 1703969109, 1703969109, 42077695], [1595211430, 2029244222, 1420470957, 1183725815, 1775588850, 710236475, 1183730949, 202946506, 203004476, 220083847, 672452, 1589432, 1423782272, 6113200, 1836362914, 1130814223, 19332995, 22744700, 1681224409], [1595211430, 434032792, 986438165, 197287650, 1578301200, 1262641708, 2051795674, 281857265, 456642214, 1894148066, 237230819, 1895065046, 1659423659, 477395974, 1358966940, 1902553716, 247485712], [1595211430, 969527795, 16910370, 180377280, 1397923920, 1995424221, 56371453, 760980815, 1826367832, 67780234, 169450585, 1725614461, 2064515631, 543586776, 815380164], [1595211430, 1505022798, 642594005, 1668489708, 1860140645, 135283576, 456582880, 304397935, 1521969897, 676516770, 1623640248, 101974213, 1962541418], [1595211430, 2040517801, 732782637, 935707071, 924433574, 1877051438, 710237875, 1724866493, 1927809837, 879413366, 744226882], [1595211430, 445306371, 287476266, 648230805, 811697772, 1065353666, 1775590642, 2079982284, 1978533986], [1595211430, 980801374, 1437381325, 1877050916, 1065353289, 377, 1775590265], [1595211430, 1516296377, 456579951, 1420470965, 1775588757], [1595211430, 456579950, 1], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 1, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_42_21 : (CJ0.blockMatrix source 42 ((21 : ℤ)-26)).rank ≤ 167 :=
  Fast.cell (z := witness_42_21) (Fast.bands [(16, 16, 1), (17, 17, 2), (18, 18, 3), (19, 19, 4), (20, 20, 5), (21, 21, 6), (22, 22, 7), (23, 23, 8), (24, 24, 9), (25, 25, 10), (26, 26, 11), (27, 27, 12), (28, 28, 12), (29, 29, 12), (30, 30, 12), (31, 31, 12), (32, 32, 11), (33, 33, 10), (34, 34, 9), (35, 35, 8), (36, 36, 7), (37, 37, 6), (38, 39, 4), (39, 41, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_43_20 : CJ1.Block where
  bank := .leftLow
  cap := 166
  free := [(11, 1), (11, 2), (12, 0)]
  vectors := [
    [[1630911093, 1499385861, 1893958525, 1709792747, 236447634, 708163971, 1250900619, 181056155, 1905119357, 207293078, 5418273, 208477693, 305165700, 214320102, 993353341, 72553936, 998206330, 902886128, 519550326, 187854455, 1959087128, 1069613518, 492984029, 1983372527, 1663547968], [894370598, 315660082, 1551993677, 1972848311, 1893718192, 1339907185, 1016792569, 2088638913, 228564367, 642106310, 1926318930, 1553919764, 1614550164, 64965528, 2022875343, 1931565074, 1583962575, 1573948115, 1576464200, 1717145996, 742096688, 451834959, 427763956], [157830103, 605015293, 473488304, 1657192895, 1578104845, 945684198, 2123732081, 836658449, 1062944657, 702206946, 1348822773, 1221440770, 109363410, 1704543692, 1794584040, 411908693, 1283741109, 302837908, 1761150946, 443519704, 311207886], [1551996041, 236745061, 710233787, 631301452, 473334164, 2129701121, 389303583, 923833860, 1333670542, 112477500, 617114966, 109193457, 211556316, 899836154, 833445064, 2045400543, 1144503745, 1526214752, 485286692], [815455546, 1341555819, 52608641, 1709810915, 1420348782, 1840584326, 2074172759, 62099459, 2069148018, 120400076, 2061826855, 248535156, 103945402, 61815288, 1444402418, 264455964, 992046688], [78915051, 1788741134, 552404247, 2130694465, 973192053, 315086524, 1575432620, 698214360, 2087669505, 1523771751, 742832322, 1502094170, 1007797004, 175409914, 820373516], [1473080989, 1578301006, 2130705553, 2078087263, 631250608, 1656797215, 708182472, 1412032342, 2101078989, 1488292116, 1655130936, 1573470273, 113765464], [736540494, 710235435, 447184641, 420873584, 1025845447, 473193759, 1182293789, 704433931, 216685073, 255753516, 554408811], [2130706432, 1315250854, 1815045758, 1104806116, 1183691445, 2130505057, 1419503931, 1653323045, 1407128297], [1394165937, 1262640830, 1893960986, 1183722910, 1420449302, 2130577731, 236119423], [657625442, 552405363, 1420470821, 1657214671, 1420459249], [2051791380, 1, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1666610764, 1848866968, 541131984, 1435504722, 980822118, 811842172, 868884709, 984687915, 776713733, 1287892680, 1376702055, 1817636120, 312845582, 1043474682, 880820517, 2056842465, 1219544123, 1877643540, 222438490, 100478390, 571777191, 260085327, 885524369, 1729654601, 1908384849], [982680304, 445306380, 832366082, 918798644, 693342076, 1854618870, 40093364, 155132409, 225798565, 1163289207, 1359161188, 1392654276, 1220791660, 162470864, 716340390, 485004681, 1369130067, 1455084072, 937040000, 1447317950, 1294144823, 2043217536, 1607603891], [298749844, 409606712, 896249672, 1995425107, 1617772302, 1183816442, 1065841006, 351678043, 346657556, 445289709, 448690785, 212617096, 1909414880, 1953016376, 1453473658, 1878003284, 1540658013, 942171861, 1136807919, 1452449811, 869440814], [1745525817, 1741767964, 811697807, 1499387336, 591873830, 1065423622, 1736500458, 272187584, 1020703440, 386152749, 766497295, 141520580, 1973733837, 1342696961, 1437511919, 1960228404, 110223800, 1329899672, 450896416], [1061595357, 180377270, 657625540, 1131116829, 1775597265, 1709879969, 1473356384, 1139811737, 765286524, 1828744317, 1695247011, 645593181, 1465367014, 1103518011, 434541066, 814170786, 537363757], [377664897, 2117553929, 512947924, 1065354058, 447191885, 1815086585, 552607193, 51576711, 3026034, 482867288, 1051311885, 1954668746, 1548950042, 873210692, 473941242], [1824440870, 1161178642, 456580012, 2081854902, 890617671, 1082293160, 355262638, 406444068, 306474625, 254355442, 557925826, 1865454554, 1253035628], [1140510410, 1572664275, 567436857, 1303977781, 191654409, 591883935, 947082124, 1116494951, 373445759, 906112810, 518285705], [456579950, 1221304395, 924433512, 721509388, 2012336311, 14384, 710304401, 169380463, 1624341468], [1903355923, 107099002, 1606485030, 946980847, 1775590265, 1065362511, 828653025], [1219425463, 360754529, 710235488, 473490428, 1775589569], [535495003, 0, 1], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[499795340, 631320572, 236747908, 420913686, 1894258799, 1422542462, 879805814, 1949650278, 225587076, 1923413355, 2125288160, 1922228740, 1825540734, 1916386331, 1137353092, 2058152497, 1132500103, 1227820305, 1611156107, 1942851978, 171619305, 1061092915, 1637722404, 147333906, 467158465], [1236335835, 1815046351, 578712756, 157858122, 236988241, 790799248, 1113913864, 42067520, 1902142066, 1488600123, 204387503, 576786670, 516156269, 2065740905, 107831090, 199141359, 546743858, 556758318, 554242233, 413560437, 1388609745, 1678871474, 1702942477], [1972876330, 1525691140, 1657218129, 473513538, 552601588, 1185022235, 6974352, 1294047984, 1067761776, 1428499487, 781883661, 909265663, 2021343023, 426162741, 336122393, 1718797740, 846965324, 1827868525, 369555487, 1687186729, 1819498547], [578710392, 1893961372, 1420472646, 1499404981, 1657372269, 1005312, 1741402850, 1206872573, 797035891, 2018228934, 1513591467, 2021512976, 1919150117, 1230870279, 1297261369, 85305890, 986202688, 604491681, 1645419741], [1315250887, 789150614, 2078097792, 420895518, 710357651, 290122107, 56533674, 2068606974, 61558416, 2010306357, 68879578, 1882171277, 2026761031, 2068891145, 686304015, 1866250469, 1138659745], [2051791382, 341965299, 1578302186, 11968, 1157514380, 1815619909, 555273813, 1432492074, 43036928, 606934682, 1387874111, 628612263, 1122909429, 1955296519, 1310332917], [657625444, 552405427, 880, 52619170, 1499455825, 473909218, 1422523962, 718674091, 29627444, 642414317, 475575497, 557236160, 2016940969], [1394165939, 1420470998, 1683521792, 1709832849, 1104860986, 1657512675, 948412644, 1426272502, 1914021360, 1874952917, 1576297622], [1, 815455579, 315660675, 1025900317, 947014989, 201376, 711202502, 477383388, 723578136], [736540496, 868065603, 236745447, 946983524, 710257131, 128702, 1894587010], [1473080991, 1578301070, 710235613, 473491762, 710247184], [78915053, 0, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_43_20 : (CJ0.blockMatrix source 43 ((20 : ℤ)-26)).rank ≤ 166 :=
  Fast.cell (z := witness_43_20) (Fast.bands [(17, 17, 1), (18, 18, 2), (19, 19, 3), (20, 20, 4), (21, 21, 5), (22, 22, 6), (23, 23, 7), (24, 24, 8), (25, 25, 9), (26, 26, 10), (27, 27, 11), (28, 28, 12), (29, 29, 12), (30, 30, 12), (31, 31, 12), (32, 32, 12), (33, 33, 11), (34, 34, 10), (35, 35, 9), (36, 36, 8), (37, 37, 7), (38, 39, 5), (39, 41, 3), (40, 43, 1)]) (by decide +kernel) (by decide +kernel)

private def witness_44_19 : CJ1.Block where
  bank := .leftLow
  cap := 164
  free := [(10, 4), (11, 0), (11, 1), (11, 2), (12, 0)]
  vectors := [
    [[997670360, 1046832695, 1051640582, 871852707, 1760973199, 40562519, 533744342, 1110898493, 757096795, 1354758697, 701070549, 456284655, 1999048734, 4206752, 312882087, 1050452219, 695458607, 1865330274, 53737320, 1589449075, 77396748, 385329863, 685961398, 1588987315, 1879312944], [1488074809, 1638879933, 582363748, 1220119771, 393705004, 747524980, 1761922131, 1662111136, 1955405456, 1202574906, 646747772, 1571540253, 1242904, 428846993, 979347568, 1896625441, 1537114351, 22207770, 1551480859, 35777742, 39428532, 1865852640, 644807038], [1978479258, 1250118273, 1042837409, 1528027673, 1629196462, 1716889718, 1552880415, 914517493, 965314555, 2116055424, 1571157821, 852626762, 812668, 1720944, 368546046, 1831974330, 8819838, 1534406395, 16007310, 18647112, 19714266], [338177274, 2011254148, 1773568479, 493925720, 1028616914, 1262781399, 1223438423, 1693732868, 1454767347, 1997199474, 1278512423, 852511026, 852807914, 1279506243, 610778878, 3351312, 1526992483, 6908418, 8537232], [828581723, 1791581125, 2115063872, 1246664722, 1068908356, 1612131907, 1257093492, 793506198, 1997175538, 20944, 852342114, 1704714964, 1278759603, 673200, 1211760, 1523895763, 2864466], [1318986172, 591099204, 1407830502, 692064827, 810569086, 1786096128, 132251033, 1997170302, 4488, 14212, 426180781, 1278520923, 212160, 414120, 1522657075], [1809390621, 540514818, 1123081716, 166447686, 480382382, 323279638, 962254723, 1217547388, 730530976, 1582819982, 365289798, 1521995299, 132600], [169088637, 1639827967, 601324428, 1175223587, 1792732314, 962254547, 852282714, 1826320378, 1521935203, 1887203353, 304403303], [659493086, 1758332218, 1313771985, 1131478589, 1388395808, 1278423879, 852282666, 1156669585, 669651917], [1149897535, 896027571, 470224868, 1388395805, 2, 852282585, 1704565204], [1640301984, 1183620459, 1182198408, 1168451915, 1], [0, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[307008420, 646212167, 620915502, 1654496786, 589251193, 631506954, 895431442, 2125696786, 1340536136, 2018986774, 1375550333, 1603324825, 217402756, 256989165, 1914774178, 1780283221, 1765096533, 653108498, 870152468, 1057034904, 1839154967, 1721152453, 1678841937, 442237292, 856419095], [343665087, 1732158311, 1903384910, 1656713678, 1169721210, 217116208, 1452630131, 2048434744, 959146210, 671637829, 1670010732, 1018131782, 6175529, 1451114638, 1819555661, 1390572838, 1451466036, 17656648, 377503876, 1772178275, 116057965, 1645819295, 1552286943], [1800792777, 1324322534, 70071728, 1871053737, 1255908426, 2050205856, 1506464348, 509958684, 499307210, 1049631710, 1515322664, 18078426, 2050108632, 960462283, 544692020, 1283794180, 608522408, 40831919, 1882471754, 2089043391, 394705888], [416978624, 1553411066, 1623058354, 1687905484, 89319699, 292664400, 856449504, 543707592, 1163137230, 208078672, 2034929234, 72509160, 1418851413, 350968764, 267969244, 1005860229, 228931092, 2029116417, 1753348573], [453635494, 288717271, 280188994, 351044170, 609572155, 6482538, 1699531011, 50072279, 1250168984, 1789454874, 2040994480, 989163232, 110202545, 1125265198, 1905507279, 903722437, 139543607], [1910763387, 1791653812, 412840425, 1929279443, 404593660, 350513312, 830727003, 1981130418, 3633694, 1039853595, 1762100565, 1606675402, 949122317, 1748834322, 1786053337], [526949437, 1800807620, 270531, 1111745118, 1837182204, 995094482, 1845514817, 1176593695, 1590858022, 679623498, 483986563, 151125334, 525277353], [563606510, 316178492, 1283150468, 963785442, 864501970, 1177748753, 1691811111, 1860178320, 830840289, 1877219347, 345168814], [2020734606, 1599179091, 110032499, 852951297, 679164724, 889623530, 1485014808, 114960163, 479341354], [636920859, 1388396348, 852295025, 673754977, 1779498, 1292156688, 511551466], [673578135, 1814536493, 742304664, 1030956573, 0], [1, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[203906072, 508611205, 2096174809, 696798988, 1975757320, 1074640065, 1077165437, 103295466, 962562987, 2011359227, 458378875, 1854243665, 383961330, 294169235, 44057617, 1096976295, 2114676526, 1107866323, 1543722919, 1651739003, 1132224411, 1564144802, 175015032, 1338154489, 1697686221], [927888089, 116838063, 801751627, 1943642849, 1423700077, 868499953, 712817916, 1755759051, 114605256, 236196027, 1632628315, 370886710, 1977017764, 732539304, 1402777485, 956015413, 540372890, 143827839, 6447532, 1679766470, 1996566433, 1637740193, 1868210010], [2006987840, 52689412, 1890047554, 961167889, 2011579199, 1719386522, 885294468, 1294121562, 1248729038, 2109969792, 1440025126, 1553130005, 1465426833, 468020744, 6705069, 493008439, 1573660218, 711101949, 1963619476, 1154297436, 1777709870], [1310498892, 1381518483, 1140889835, 95455374, 2124355592, 116736370, 2129301404, 318093144, 2059349942, 510283049, 1158875677, 2014203318, 1345863781, 43847168, 1071410554, 775104349, 1871972668, 966208570, 289580220], [969127678, 907265641, 726224985, 927363978, 1267307674, 9484499, 1602423657, 1064069352, 713445040, 197067368, 2034118569, 641838062, 34435405, 857178881, 2046118706, 1728571031, 2032013886], [982874198, 1825990550, 687293057, 721352443, 845001096, 24148437, 1615187524, 655268209, 612906347, 1306852893, 1573804487, 1761855103, 781616332, 321158096, 844782702], [1351738452, 941633575, 1065334075, 1658540837, 1744198741, 842141990, 1424725462, 1895307401, 801869920, 2087702654, 433249036, 9146479, 755308658], [2075720440, 1450254380, 1901588034, 893413915, 851417434, 1472211222, 1249034007, 1998249977, 1615782317, 1237614877, 1195984095], [1024113729, 155793330, 1106588467, 1917588810, 1051212169, 849634154, 198372611, 144111929, 574703279], [327624752, 254310089, 852281744, 2116947736, 1065228067, 212095208, 420044344], [2116959942, 680451455, 811043548, 1718313938, 0], [0, 1, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1166160841, 371155624, 378034229, 836312889, 1512713409, 1337566957, 621595321, 1040967933, 362276133, 1442874976, 590968173, 520939976, 130396200, 34396887, 546563413, 2113825485, 566471845, 929058029, 1140673518, 1306908231, 999656221, 1375857675, 474088676, 1015004712, 1166076403], [446761033, 1697692144, 1832870103, 1189122542, 818354992, 1851879012, 1349959441, 593100780, 1247889760, 1502223533, 879753158, 1807384577, 329923899, 1861502645, 957716903, 1738767474, 2029194755, 1933445346, 781772933, 1785757128, 975762922, 900060445, 2110778133], [82478964, 1977204114, 515496751, 68769647, 783863405, 1301124027, 265651157, 1014442080, 1031604300, 290199389, 852612788, 869702788, 1860949554, 350598855, 1416869786, 1655504802, 126122802, 1347247253, 153171516, 858587390, 1042519502], [73314634, 144338317, 659834031, 646111498, 217119, 1671612948, 571178977, 1285212505, 1838348836, 820859148, 98874973, 718771697, 1672868935, 1012922639, 1641928799, 1037185225, 1166446322, 1206839428, 151461977], [419268043, 1525860835, 107682503, 446778922, 928033164, 449980440, 1681973698, 1726475712, 448797964, 285206416, 2128947657, 553439338, 1956287110, 801027035, 721151810, 2000716451, 235210405], [1120339191, 795005585, 962255594, 584237487, 1328919692, 2103796631, 1707617884, 377832586, 51941494, 174175914, 89581675, 78933123, 1059821947, 327086161, 2051136995], [45821645, 1147832216, 1065353866, 77903679, 1677126790, 852628070, 792232631, 8043904, 1735450216, 955924780, 1158813884, 803706696, 1875544840], [1457128271, 1518987511, 389484315, 824793244, 852311914, 790611647, 1279425775, 4524696, 17618196, 912074924, 178173216], [1092846203, 843118253, 1037860371, 1917637365, 364295386, 852372450, 213571424, 215426786, 861785009], [1083681874, 185577658, 852282599, 1429635683, 1065357407, 213103712, 426349321], [1429635284, 611718942, 879775543, 274929780, 0], [0, 0, 1], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1926800361, 1622095228, 34531624, 1433907445, 154949113, 1056066368, 1053540996, 2027410967, 1168143446, 119347206, 1672327558, 276462768, 1746745104, 1836537198, 2086648816, 1033730138, 16029907, 1022840110, 586983514, 478967430, 998482022, 566561631, 1955691401, 792551944, 433020212], [1202818344, 2013868370, 1328954806, 187063584, 707006356, 1262206480, 1417888517, 374947382, 2016101177, 1894510406, 498078118, 1759819724, 153688669, 1398167129, 727928948, 1174691020, 1590333543, 1986878594, 2124258901, 450939963, 134140000, 492966240, 262496423], [123718593, 2078017021, 240658879, 1169538544, 119127234, 411319911, 1245411965, 836584871, 881977395, 20736641, 690681308, 577576428, 665279600, 1662685689, 2124001364, 1637697994, 557046215, 1419604484, 167086957, 976408997, 352996563], [820207541, 749187950, 989816598, 2035251059, 6350841, 2013970063, 1405029, 1812613289, 71356491, 1620423385, 971830756, 116503115, 784842652, 2086859265, 1059295879, 1355602084, 258733765, 1164497863, 1841126213], [1161578755, 1223440792, 1404481448, 1203342455, 863398759, 2121221934, 528282776, 1066637081, 1417261394, 1933639065, 96587864, 1488868371, 2096271028, 1273527552, 84587727, 402135402, 98692547], [1147832235, 304715883, 1443413376, 1409353990, 1285705337, 2106557996, 515518909, 1475438225, 1517800086, 823853540, 556901946, 368851330, 1349090101, 1809548337, 1285923731], [778967981, 1189072858, 1065372358, 472165596, 386507692, 1288564443, 705980972, 235399032, 1328836513, 43003779, 1697457397, 2121559954, 1375397775], [54985993, 680452053, 229118399, 1237292518, 1279288999, 658495212, 881672426, 132456456, 514924116, 893091556, 934722338], [1106592704, 1974913103, 1024117966, 213117623, 1079494265, 1281072279, 1932333822, 1986594504, 1556003154], [1803081681, 1876396344, 1278424689, 13758698, 1065478366, 1918611225, 1710662089], [13746491, 1450254978, 1319662886, 412392495, 0], [0, 0, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_44_19 : (CJ0.blockMatrix source 44 ((19 : ℤ)-26)).rank ≤ 164 :=
  Fast.cell (z := witness_44_19) (Fast.bands [(18, 18, 1), (19, 19, 2), (20, 20, 3), (21, 21, 4), (22, 22, 5), (23, 23, 6), (24, 24, 7), (25, 25, 8), (26, 26, 9), (27, 27, 10), (28, 28, 11), (29, 29, 12), (30, 30, 12), (31, 31, 12), (32, 32, 12), (33, 33, 12), (34, 34, 11), (35, 35, 10), (36, 36, 9), (37, 37, 8), (38, 39, 6), (39, 41, 4), (40, 43, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_45_18 : CJ1.Block where
  bank := .leftLow
  cap := 162
  free := [(10, 2), (10, 3), (10, 4), (11, 0), (11, 1), (11, 2), (12, 0)]
  vectors := [
    [[1031839400, 657244143, 2129500194, 1192450085, 612841884, 21503951, 764821613, 1230638122, 1721146503, 1764563653, 11490183, 117636205, 816591138, 1053066913, 1311304488, 1380821046, 651818288, 2057975958, 781068683, 1117122297, 860569583, 1641165727, 1035020186, 2006522849, 1802194017], [2047924411, 1344062697, 294900371, 479804123, 82352016, 30714994, 76332556, 2126917461, 1980851348, 411237011, 1786176452, 1645992408, 744068710, 691876200, 2016916646, 1372104232, 70271820, 280435944, 1671392979, 1125703371, 1423066469, 2017487131, 1049669978], [945691651, 1674116517, 1333468372, 906785919, 1299157814, 1687566065, 864679033, 1712020943, 1359680253, 739913483, 2029789077, 164745860, 517921319, 1271834924, 1861988887, 428610646, 290694888, 16712672, 916838593, 214739074, 74048768], [2063392327, 2015198437, 1260924740, 1623587311, 7539429, 1069068702, 1578268311, 337394251, 1279313997, 1616298192, 85931754, 2049916439, 1653383118, 2037541412, 1212292917, 1037013734, 1072050393, 966929207, 1013783207], [1216451914, 297041494, 1246959373, 60596777, 1142810069, 732791739, 55258831, 706847567, 589613914, 1401417058, 1846328933, 840880479, 1029740802, 1400909908, 1154025166, 753385794, 1394402212], [612415186, 534144660, 1991495635, 709453494, 476833641, 1234768735, 260941136, 385846214, 1413807010, 571443768, 1107009085, 2116596170, 768368783, 203453489, 1677368290], [328120484, 41534244, 231660900, 1060270247, 1313212177, 833376034, 1360986515, 1291604150, 1655270374, 1787049668, 840739760, 2079670220, 301391797], [440406149, 88296057, 163702127, 1570566714, 738879123, 1156741466, 137230049, 1807973115, 546792890, 1937423761, 1053407345], [1026110522, 1636162546, 1427130672, 1313197333, 272045069, 2068388162, 1397592879, 1549342347, 1347323191], [31365511, 1078099928, 2003812131, 1623988332, 278276737, 1567903620, 1212743530], [1794422323, 891840355, 1, 0, 0], [0, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[23846378, 189031800, 1034455864, 1783754397, 519070919, 1185102575, 252695110, 1380629849, 662019074, 1847044463, 1753100428, 1246682333, 135337219, 2126409120, 2080088743, 243797987, 1731670806, 1186503330, 1838088236, 1328817949, 1642460620, 957322002, 570345386, 2056043173, 1712037451], [537162508, 146832648, 1605000035, 330178642, 119962795, 914603652, 1953175394, 822770047, 1140818088, 1929003941, 1325715112, 616248673, 980112067, 1820127730, 169067027, 337130216, 1508400303, 1709468097, 2026252461, 1408710810, 4127961, 1272943359, 1697469190], [24981922, 1119235136, 1584816628, 253879376, 1983521434, 999611275, 1707534525, 2107476680, 1636574021, 440751975, 2123189543, 999178919, 1269582639, 1054977093, 1348361686, 948064950, 2034406376, 1796053856, 1911293878, 1497556895, 498965623], [1454925958, 1840324782, 540619693, 2080285855, 2011634328, 403303535, 242451371, 1343978051, 1707992349, 1424129130, 1347917844, 6606869, 1995251719, 894833833, 1621896973, 157777654, 635881270, 266473962, 1657391054], [1402496655, 1957940350, 1949888959, 516882965, 682493292, 397104331, 1384742519, 1900330408, 1928338662, 134658071, 22951456, 2012834181, 1701954899, 1788762814, 1786098113, 612607577, 739058623], [704608918, 2033673850, 262954554, 597733405, 169131319, 1193087978, 501190171, 1971851574, 1845950863, 1015324844, 1604885370, 2079013076, 141311986, 953753942, 327548418], [198177652, 1412164105, 2056384653, 44050306, 1688228914, 1880749236, 437970187, 2075007477, 235967178, 937352704, 550513012, 1987405616, 1568240687], [720117762, 351803184, 310831600, 1762013276, 410615087, 2041398173, 398658176, 1768945402, 701690886, 2106267426, 695760536], [976637720, 24736402, 1956538855, 1079460613, 1792202713, 12460331, 1709122823, 1841047451, 1921785565], [1804652431, 386155887, 20480683, 1947955843, 938674156, 1106889074, 751774151], [1910370367, 174300580, 0, 1, 0], [0, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[2008767638, 1533980151, 925513947, 29832990, 942987924, 337706694, 394724841, 236845115, 256706320, 824185314, 1228211077, 383195657, 1119928583, 233751982, 568777291, 364242121, 1853833302, 809078666, 419327112, 1355146946, 1606770801, 131553582, 676976882, 1824643320, 576896693], [1244513098, 1644710837, 2117898451, 1900837216, 312561516, 258591547, 593111223, 1268594674, 763120989, 1249196877, 1290647163, 944973880, 67644629, 437757746, 640324330, 435510145, 1985597176, 1715072948, 906920391, 1509859970, 1957135026, 1176218589, 1080340561], [797310065, 1049654097, 598350905, 1511716156, 2093275269, 801542833, 2040478322, 90806421, 207565241, 234991278, 72764383, 5839218, 258767052, 664317919, 1990484520, 1547602864, 219060845, 1323650127, 196522763, 502880704, 1388840614], [613164029, 1277249446, 918234077, 708116285, 1628346707, 813467830, 88659634, 1723103173, 1107882017, 1130721667, 1662296149, 1383673158, 1475348503, 447436273, 572338286, 591111838, 1057752860, 43050228, 198238849], [638080480, 1941208006, 1527572026, 556329906, 2010832224, 1917378249, 1030301590, 814108280, 1715862674, 404408800, 935403916, 1786637067, 1924838891, 2059458664, 219814486, 784899715, 539446018], [818064908, 740512506, 627224301, 610839877, 1982330021, 1739461126, 966900282, 132035893, 362159319, 484780508, 846244019, 1463882080, 700162717, 712260369, 317813243], [1099122803, 1982243014, 2021060140, 1392460971, 1807803751, 1971447241, 122959612, 524015669, 328512691, 548549158, 161610680, 1046158769, 1621908421], [1427259655, 1666631906, 1791774772, 1554252137, 1798948259, 2012750275, 1953777520, 1425492420, 1926411016, 1048415487, 1795605261], [1748480954, 271302464, 545182915, 388731827, 365501312, 1126408764, 2089174094, 833663775, 1262467544], [2008792190, 620562443, 739567243, 1661369536, 764229976, 1481941606, 487612147], [23492420, 1493284772, 0, 0, 1], [0, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1850338183, 111693095, 216097876, 574903322, 367443952, 352461519, 1617084370, 743309123, 1897160321, 29174599, 1931378073, 1744541075, 747420790, 188744107, 1103653053, 1503662300, 50347341, 809403700, 338964220, 1634201764, 905403305, 1068302772, 1734901667, 1434979628, 496208034], [1401771416, 1793949439, 1564130328, 99647253, 472129384, 209123989, 666793534, 1460637922, 722527432, 1257920051, 2058990354, 829375798, 679109054, 1157314653, 1611268320, 130159635, 2071316206, 236964326, 314202540, 1259268948, 1213124983, 942435512, 121560574], [112135779, 896904930, 1173420678, 850547548, 726674414, 2065402290, 1048284297, 1723737222, 1465333477, 1683994418, 1885917641, 2000027343, 930533187, 300145506, 1913482192, 1228768838, 1070041380, 1972846, 2080408102, 849742742, 1841526587], [1121419753, 1289477267, 1567265404, 530177062, 531317381, 629296007, 687273612, 2039505164, 206440714, 1679683078, 1422337904, 350300296, 170821131, 564912439, 1182688580, 582725768, 233621031, 429317294, 317909311], [1177492520, 672749524, 1007538033, 1102298222, 572804383, 1118681881, 1750774647, 601945942, 892161813, 1632829857, 2112365043, 1284322488, 1917502247, 763629996, 1632768273, 682763195, 34261406], [1289636128, 1233502315, 1456803188, 1951195925, 806258781, 2109014583, 1838370644, 381389519, 936743097, 382171491, 151621354, 126252286, 1486446237, 105475748, 619496790], [336426192, 1121388062, 1625485604, 554553105, 287360856, 584501608, 977009804, 1674127814, 1681575980, 96997535, 408281964, 633897537, 1538994826], [1457851193, 841050294, 672571309, 669868969, 88406371, 1250026867, 758380042, 310365684, 1756099975, 554563460, 314370458], [1401780313, 1121417214, 1906308805, 335236273, 943633847, 386137916, 105577097, 1848264113, 1850429611], [1177495600, 784995266, 1569965218, 1233253087, 53448916, 766948238, 678510476], [1794279102, 1009282001, 0, 0, 0], [1, 0, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1678270518, 784025762, 477354114, 833072541, 1886815908, 1986689313, 1028895602, 290878684, 1874886226, 1575327738, 1304213390, 478696043, 485974649, 838180049, 2000500420, 1708881763, 1703027980, 183521558, 490559775, 898642544, 617827988, 1824366389, 1375714062, 247455217, 938133104], [1170979719, 53587910, 233002796, 503224915, 907042847, 61910726, 843055477, 1715313136, 471313154, 1693051573, 1645572216, 1445326410, 974508882, 524777276, 618000789, 205304370, 651919906, 1223876531, 1565881475, 1549126044, 1263882300, 509463177, 10564], [1994932909, 385998533, 778840252, 209680789, 120635063, 1268916493, 241671411, 1951597293, 647707804, 51392195, 150301487, 34998340, 795091911, 1938150608, 2113794791, 689645769, 746224483, 408460417, 929542530, 1535581117, 1879881811], [2090031857, 117596330, 1239633850, 218590581, 1418848138, 30008159, 1832115034, 469354821, 1160735975, 833460909, 1818330718, 731691734, 1124836672, 1807837872, 932241186, 2020901299, 1025509644, 971023947, 906070079], [1526884765, 1563700058, 1820471469, 464131707, 1055370620, 445894539, 1117136734, 1526805049, 265728121, 246203232, 93195798, 1900298990, 162977507, 1497173504, 1830598322, 1973225400, 163647514], [376099835, 365076367, 251430653, 601785579, 1195392350, 253522639, 959363679, 1575849522, 249152997, 301519504, 1643876934, 1825395453, 2021490854, 1793351929, 935087587], [838991702, 402884831, 1016486363, 780156996, 1199117857, 303021274, 1065226791, 257796729, 1853316003, 1126079040, 723113375, 1967865403, 1861691456], [855462135, 1014439350, 1144647966, 1000629495, 940901953, 1323921464, 2029556282, 1822697700, 2082788195, 872130651, 1064340277], [496119336, 1254621016, 1569573420, 1195563095, 615450408, 465841711, 1118575784, 875235185, 1631541672], [1962277940, 2026584546, 1443531995, 1050841708, 2060308991, 827967115, 1545151376], [1063133283, 1820345416, 0, 0, 0], [0, 1, 0], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1934779378, 403904131, 1743304757, 1920566273, 466111072, 1469133018, 1741458048, 1207424740, 1495536390, 625933006, 1897981660, 1996935286, 14531104, 1051171025, 1448166477, 498995979, 1042054056, 1601856378, 1405153628, 1514720971, 1127840133, 1216144578, 1702051303, 1029243337, 1742043169], [1915147807, 1111224279, 450929906, 1183570250, 2045971549, 1377224505, 780788649, 1877049941, 77871136, 2126123612, 160604488, 1614994590, 1221590477, 254480668, 587330334, 532184432, 1739205368, 966358261, 2068386547, 1308936471, 1320134953, 135982715, 410057239], [910827420, 1052718494, 857171346, 81139685, 932459345, 1046972615, 994776788, 2036874640, 1766610365, 163824752, 1252272823, 746326879, 1200664204, 193313245, 20084602, 1544680788, 930329281, 63010786, 1737524942, 2109909522, 2099214654], [1486557442, 459883896, 1417354553, 1521083360, 497380014, 518518312, 1578638892, 245561815, 204567221, 1272349119, 424620421, 1674384162, 859729817, 963569261, 1213499829, 571199182, 706199564, 1771290765, 384776343], [1945664232, 2089499303, 912961288, 244862256, 1762963828, 1314611738, 278067243, 1478053595, 826172099, 1560612250, 837228560, 1393506944, 1577908526, 1187226581, 816923973, 670313014, 121411511], [591474149, 570093066, 661251084, 1512963686, 1463782838, 1059820944, 1603294640, 551776525, 812496678, 90180503, 401963489, 390720130, 158452893, 1209938715, 2009255039], [2119432851, 1578300966, 332763434, 1279729526, 433322517, 657728830, 548182894, 1119684553, 320584075, 545587499, 1518522956, 154255364, 1567006813], [571453831, 531801884, 160939278, 301657266, 1284346344, 1341150604, 944842188, 463812890, 1912089749, 779635389, 92118041], [642982747, 1765675698, 1021036057, 1042219489, 1815018902, 1893786296, 906579518, 1032775534, 1199596147], [637345958, 1486751819, 247629901, 2051790394, 986430115, 986384087, 1341244406], [988576256, 557847789, 0, 0, 0], [0, 0, 1], [0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1551302948, 689436528, 1654558558, 105183807, 1761755074, 122513169, 336989218, 609189627, 665380137, 921521475, 815002860, 1534374185, 828140647, 239459471, 949607958, 1171710057, 1906566598, 2019915350, 859077975, 114941592, 652308862, 795880750, 1850678618, 2007434800, 1521085745], [1042508736, 733055826, 1602803266, 1147677395, 1141311570, 2038080713, 1211318400, 419182269, 1809248364, 26417849, 829664198, 1170094049, 412128841, 914052957, 1626495431, 553297831, 1408514707, 626393958, 1024138412, 1586583451, 1574464097, 1734462558, 1081025891], [1320788306, 70591383, 18397809, 1014239725, 710913556, 1304930308, 1024355989, 597794630, 123318376, 1339400755, 2081322303, 1930962233, 817693203, 1051427334, 285629188, 1012450018, 1093787062, 1705533344, 284325310, 380386242, 176775854], [107988682, 2128618099, 1760854276, 288528541, 704318866, 1031629572, 851029521, 1323957361, 1821362894, 1811653766, 226443961, 1479804693, 1483193076, 416033582, 2116878763, 1203497833, 33146396, 192753279, 210853147], [1518076187, 269964881, 1193982024, 1605977949, 2063232177, 952020155, 958310868, 2027760250, 1275364399, 483086143, 191181702, 1520233397, 937988124, 1363329454, 1276789378, 1534801672, 572656707], [1142191412, 1231485406, 2018486578, 819467360, 458480442, 642415059, 910401618, 169010698, 467746426, 1257743161, 1510526847, 319421243, 1471553229, 133901015, 1648956989], [963594247, 1686287358, 882559170, 290279190, 1749082832, 994309125, 1835199561, 581305554, 752826489, 1348284158, 566853298, 213877243, 2098329613], [834838149, 1027971026, 822356340, 1690216657, 450925357, 1780749937, 2094626535, 630742051, 1631831781, 1451858454, 12958811], [608476575, 1370629304, 1264708774, 1752652438, 1243210957, 1727182993, 1745244203, 1836835334, 1282548003], [137062982, 1156728392, 814068740, 1586582827, 1922827138, 1865542131, 1503517960], [1403857260, 1549227095, 0, 0, 0], [0, 0, 0], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_45_18 : (CJ0.blockMatrix source 45 ((18 : ℤ)-26)).rank ≤ 162 :=
  Fast.cell (z := witness_45_18) (Fast.bands [(19, 19, 1), (20, 20, 2), (21, 21, 3), (22, 22, 4), (23, 23, 5), (24, 24, 6), (25, 25, 7), (26, 26, 8), (27, 27, 9), (28, 28, 10), (29, 29, 11), (30, 30, 12), (31, 31, 12), (32, 32, 12), (33, 33, 12), (34, 34, 12), (35, 35, 11), (36, 36, 10), (37, 37, 9), (38, 39, 7), (39, 41, 5), (40, 43, 3), (41, 45, 1)]) (by decide +kernel) (by decide +kernel)

private def witness_45_19 : CJ1.Block where
  bank := .leftLow
  cap := 155
  free := [(11, 1)]
  vectors := [
    [[923306121, 1633541600, 710235505, 710235833, 1420474331, 284119171, 1704715026, 749398, 1068538158, 1787266813, 1031699649, 389409590, 973523975, 2007806834, 1884907235, 1262126590, 452925884, 791403149, 344968721, 1763303041, 448138842, 448138842, 1763303041, 344968721], [923306121, 710235479, 26, 710235807, 710238524, 1704587080, 127946, 621452, 1067916706, 719350107, 312349542, 77060048, 896463927, 1111342907, 773564328, 488562262, 2095070055, 827039527, 1648635627, 114667414, 333471428, 114667414], [923306121, 1917635791, 213070668, 497165139, 213073385, 1491513695, 639320684, 1492007201, 1706615938, 1143440602, 1299615373, 908151108, 2119019252, 1123030088, 1781240673, 838028022, 1257042033, 1700703927, 2078638133, 166735714], [923306121, 994329670, 1349447431, 1278424141, 1065355677, 426158018, 213162666, 1278844535, 427771403, 715669199, 583946174, 324204934, 1794814318, 1458922203, 322318470, 515709552, 741332481, 959371446], [923306121, 71023549, 1278423882, 259, 1065355418, 1491509033, 852360066, 426484469, 1286934, 714382265, 2000270342, 454641025, 1340173293, 118748910, 203569560, 312139992], [923306121, 1278423861, 21, 238, 1065355180, 426153853, 426206213, 278256, 1008678, 713373587, 1286896755, 1298450703, 41722590, 77026320], [923306121, 355117740, 1775588714, 355117957, 710237223, 1846623063, 710289583, 1420695106, 711020005, 2353582, 1284543173, 13907530], [923306121, 1562518052, 213070662, 142047295, 568189928, 1278433135, 1562562881, 1988838658, 852887780, 1280172235], [923306121, 639211931, 1704565164, 568188564, 1364, 1278431771, 284131110, 1704707548], [923306121, 1846612243, 1988659354, 710235643, 1420472154, 1988666050], [923306121, 923306122, 1065353232, 1775588844], [923306121, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_45_19 : (CJ0.blockMatrix source 45 ((19 : ℤ)-26)).rank ≤ 155 :=
  Fast.cell (z := witness_45_19) (Fast.bands [(19, 19, 1), (20, 20, 2), (21, 21, 3), (22, 22, 4), (23, 23, 5), (24, 24, 6), (25, 25, 7), (26, 26, 8), (27, 27, 9), (28, 28, 10), (29, 29, 11), (30, 30, 12), (31, 31, 12), (32, 32, 12), (33, 33, 12), (34, 34, 12), (35, 35, 11), (36, 36, 10), (37, 37, 9), (38, 38, 8), (39, 40, 6), (40, 42, 4), (41, 44, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_47_15 : CJ1.Block where
  bank := .rightLow
  cap := 155
  free := [(26, 0)]
  vectors := [
    [[0, 0, 0, 0, 0, 2130706432], [0, 0, 0, 0, 0, 2130706422, 4], [0, 0, 0, 0, 2130706378, 55, 2130706427], [0, 0, 0, 0, 2130706268, 330, 2130706323, 4], [0, 0, 0, 2130706103, 1155, 2130705608, 110, 2130706432], [0, 0, 0, 2130705971, 2640, 2130702968, 1100, 2130706378], [0, 0, 2130705971, 4158, 2130697193, 5775, 2130705608, 11], [0, 0, 2130706103, 4620, 2130689801, 18480, 2130700658, 330], [0, 2130706268, 3630, 2130685643, 38808, 2130683333, 3465, 2130706378], [0, 2130706378, 1980, 2130688283, 55440, 2130648221, 18480, 2130705278], [2130706422, 715, 2130695543, 54450, 2130609413, 58212, 2130697193, 165], [2130706432, 154, 2130702143, 36300, 2130597533, 116424, 2130667625, 2640], [15, 2130705432, 15730, 2130624758, 152460, 2130609413, 16632, 2130706103], [2130706328, 4004, 2130667108, 130680, 2130553973, 55440, 2130702275], [455, 2130695422, 70785, 2130553973, 108900, 2130685643, 462], [2130705068, 22022, 2130612053, 130680, 2130651983, 4620], [3003, 2130673400, 94380, 2130624758, 18150, 2130705971], [2130701428, 37752, 2130635648, 36300, 2130702803], [6435, 2130673400, 39325, 2130695543, 330], [2130699998, 22022, 2130690703, 1980], [5005, 2130695422, 4290, 2130706268], [2130703430, 4004, 2130705718], [1365, 2130705432, 55], [2130705978, 154], [105, 2130706422], [2130706418], [1]]]

private theorem rank_47_15 : (CJ0.blockMatrix source 47 ((15 : ℤ)-26)).rank ≤ 155 :=
  Fast.cell (z := witness_47_15) (Fast.bands [(0, 22, 26), (1, 23, 24), (2, 24, 22), (3, 25, 20), (4, 26, 18), (5, 27, 16), (6, 28, 14), (7, 29, 12), (8, 30, 10), (9, 31, 8), (10, 32, 6), (11, 33, 4), (12, 34, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_48_17 : CJ1.Block where
  bank := .leftLow
  cap := 143
  free := [(11, 0)]
  vectors := [
    [[1, 43, 903, 12341, 123410, 962598, 6096454, 32224114, 145008513, 563921995, 1917334783, 1490591483, 423733233, 354838807, 1673528772, 252499953, 974551526, 1422481457, 1107714801, 1457519475, 1749023370, 1611210391, 1611210391], [1, 42, 861, 11480, 111930, 850668, 5245786, 26978328, 118030185, 445891810, 1471442973, 19148510, 404584723, 2080960517, 1723274688, 659931698, 314619828, 1107861629, 2130559605, 1457666303, 291357067], [1, 41, 820, 10660, 101270, 749398, 4496388, 22481940, 95548245, 350343565, 1121099408, 1028755535, 1506535621, 574424896, 1148849792, 1641788339, 803537922, 304323707, 1826235898], [1, 40, 780, 9880, 91390, 658008, 3838380, 18643560, 76904685, 273438880, 847660528, 181095007, 1325440614, 1379690715, 1899865510, 1872629262, 1061615093], [1, 39, 741, 9139, 82251, 575757, 3262623, 15380937, 61523748, 211915132, 635745396, 1676056044, 1780091003, 1730306145, 169559365], [1, 38, 703, 8436, 73815, 501942, 2760681, 12620256, 48903492, 163011640, 472733756, 1203322288, 576768715], [1, 37, 666, 7770, 66045, 435897, 2324784, 10295472, 38608020, 124403620, 348330136], [1, 36, 630, 7140, 58905, 376992, 1947792, 8347680, 30260340], [1, 35, 595, 6545, 52360, 324632, 1623160], [1, 34, 561, 5984, 46376], [1, 33, 528], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_48_17 : (CJ0.blockMatrix source 48 ((17 : ℤ)-26)).rank ≤ 143 :=
  Fast.cell (z := witness_48_17) (Fast.bands [(22, 22, 1), (23, 23, 2), (24, 24, 3), (25, 25, 4), (26, 26, 5), (27, 27, 6), (28, 28, 7), (29, 29, 8), (30, 30, 9), (31, 31, 10), (32, 32, 11), (33, 33, 12), (34, 34, 12), (35, 35, 12), (36, 36, 12), (37, 37, 12), (38, 38, 11), (39, 39, 10), (40, 41, 8), (41, 43, 6), (42, 45, 4), (43, 47, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_51_15 : CJ1.Block where
  bank := .leftLow
  cap := 131
  free := [(10, 1)]
  vectors := [
    [[182631980, 1826319801, 1826319828, 608773672, 4257, 426176194, 232716, 1523229727, 310545296, 329705580, 1186940088, 290017026, 821714907, 2085891687, 1115112828, 1452283938, 1125002559, 164422597, 19023325, 1484884916, 651926531, 674640802], [182631980, 1643687821, 182632007, 426141665, 1704569025, 852313602, 1278625547, 244604180, 65941116, 263764464, 923175624, 1497547835, 1454873505, 631018182, 484094646, 968189292, 156813267, 7609330, 11413995, 1473470921], [182631980, 1461055841, 852282599, 1704565499, 3526, 852310076, 426315471, 1948995142, 247652407, 16112057, 907063567, 590484268, 864389237, 1897335378, 717465701, 250723591, 2036796109, 101519654], [182631980, 1278423861, 1704565171, 328, 3198, 852306878, 1704715026, 244280116, 3372291, 12739766, 894323801, 1826866900, 1168228770, 729106608, 2119065526, 262364498], [182631980, 1095791881, 608773290, 1521933471, 608776160, 243530718, 1461184308, 913802241, 1220276483, 923169716, 2101860518, 1855712815, 1443222388, 1416590653], [182631980, 913159901, 1826319822, 1826320082, 913162511, 1461074640, 109668, 913692573, 306583910, 616585806, 1485274712, 370438103], [182631980, 730527921, 1095791901, 730528181, 182634330, 1278440310, 852375791, 61316782, 245267128, 371318678], [182631980, 547895941, 547895960, 182632221, 2109, 1278438201, 1704644023, 487379192], [182631980, 365263961, 182631999, 222, 1887, 1278436314], [182631980, 182631981, 18, 204], [182631980, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_51_15 : (CJ0.blockMatrix source 51 ((15 : ℤ)-26)).rank ≤ 131 :=
  Fast.cell (z := witness_51_15) (Fast.bands [(25, 25, 1), (26, 26, 2), (27, 27, 3), (28, 28, 4), (29, 29, 5), (30, 30, 6), (31, 31, 7), (32, 32, 8), (33, 33, 9), (34, 34, 10), (35, 35, 11), (36, 36, 12), (37, 37, 12), (38, 38, 12), (39, 39, 12), (40, 40, 12), (41, 42, 10), (42, 44, 8), (43, 46, 6), (44, 48, 4), (45, 50, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_54_13 : CJ1.Block where
  bank := .leftLow
  cap := 120
  free := [(10, 0)]
  vectors := [
    [[1, 47, 1081, 16215, 178365, 1533939, 10737573, 62891499, 314457495, 1362649145, 916653885, 371482153, 1114446459, 50223867, 730745515, 1607640133, 1084573833, 1100402576, 413533338, 1528322014, 1713509533], [1, 46, 1035, 15180, 163185, 1370754, 9366819, 53524680, 260932815, 1101716330, 1945643988, 556544598, 557901861, 1623028439, 1238423509, 369216624, 715357209, 385045367, 28487971], [1, 45, 990, 14190, 148995, 1221759, 8145060, 45379620, 215553195, 886163135, 1059480853, 1627770178, 1060838116, 562190323, 676233186, 1823689871, 1022373771], [1, 44, 946, 13244, 135751, 1086008, 7059052, 38320568, 177232627, 708930508, 350550345, 1277219833, 1914324716, 778572040, 2028367579], [1, 43, 903, 12341, 123410, 962598, 6096454, 32224114, 145008513, 563921995, 1917334783, 1490591483, 423733233], [1, 42, 861, 11480, 111930, 850668, 5245786, 26978328, 118030185, 445891810, 1471442973], [1, 41, 820, 10660, 101270, 749398, 4496388, 22481940, 95548245], [1, 40, 780, 9880, 91390, 658008, 3838380], [1, 39, 741, 9139, 82251], [1, 38, 703], [1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_54_13 : (CJ0.blockMatrix source 54 ((13 : ℤ)-26)).rank ≤ 120 :=
  Fast.cell (z := witness_54_13) (Fast.bands [(28, 28, 1), (29, 29, 2), (30, 30, 3), (31, 31, 4), (32, 32, 5), (33, 33, 6), (34, 34, 7), (35, 35, 8), (36, 36, 9), (37, 37, 10), (38, 38, 11), (39, 39, 12), (40, 40, 12), (41, 41, 12), (42, 43, 11), (43, 45, 10), (44, 47, 8), (45, 49, 6), (46, 51, 4), (47, 53, 2)]) (by decide +kernel) (by decide +kernel)

private def witness_63_7 : CJ1.Block where
  bank := .leftLow
  cap := 87
  free := [(7, 3), (8, 0), (8, 1)]
  vectors := [
    [[201454564, 23559727, 612552902, 1890573602, 194399262, 1478971481, 1178239683, 910145306, 2037275860, 1663553568, 75233827, 487796454, 1707287589, 139706561, 1616708136, 1646593434, 1634676242, 1255637646], [201454564, 1952811596, 790447739, 1100125863, 1224979832, 253991649, 924248034, 2116603705, 2051378588, 1742881413, 463058847, 24737607, 1682549982, 587863012, 249738557, 827504142], [201454564, 1751357032, 1169797140, 2061035156, 1294651109, 1090046973, 1964907494, 151696211, 1899682377, 1973905469, 619859811, 1535584229, 28788794, 227456270], [201454564, 1549902468, 1750601105, 310434051, 984217058, 105829915, 1859077579, 423325065, 1476357312, 497548157, 485660649, 1640053115], [201454564, 1348447904, 402153201, 2038987283, 1075936208, 1160600140, 698477439, 1855554059, 1961909381, 931927296], [201454564, 1146993340, 1385866294, 653120989, 422815219, 737784921, 251976416, 1038144223], [201454564, 945538776, 440327518, 212793471, 81640134, 1920054845], [201454564, 744084212, 959397439, 1], [0, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[713217190, 1578501709, 557622207, 956751787, 240511956, 1078593309, 105920740, 1319955378, 132270908, 661354540, 779253543, 721765923, 1460827514, 837513855, 1784123462, 1655731995, 1072833326, 1735186994], [713217190, 865284519, 1823044121, 1264414099, 1106804290, 2102495452, 134131721, 1185823657, 1077153684, 1714907289, 1195052687, 1657419669, 1934114278, 1034106010, 1779217720, 1730075547], [713217190, 152067329, 1670976792, 1724143740, 1513366983, 589128469, 1675709685, 1640820405, 1567039712, 147867577, 1047185110, 610234559, 1934945652, 385873155], [713217190, 1569556572, 101420220, 1622723520, 2021349896, 698485006, 977224679, 663595726, 903443986, 1375130024, 577816320, 1210340452], [713217190, 856339382, 1375787271, 246936249, 1774413647, 1054777792, 2053153320, 741148839, 1474937384, 649333875], [713217190, 143122192, 1232665079, 1144977603, 629436044, 425341748, 1967464961, 1373005956], [713217190, 1560611435, 1802760077, 1472923959, 1208476853, 801291219], [713217190, 847394245, 358435385, 0], [1, 0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    [[1061699569, 871709899, 1357393044, 1768617418, 800653395, 1454283972, 980739611, 1714779827, 804481665, 1891701892, 652945166, 1002817334, 1379154236, 907729891, 158420908, 1264176934, 823240830, 1890990436], [1061699569, 1940716763, 1547382714, 221234704, 579418691, 874865281, 105874330, 1608905497, 1326282601, 565419291, 87525875, 915291459, 463862777, 443867114, 717500877, 755539078], [1061699569, 879017194, 668365520, 1683575617, 1026549507, 1979022207, 257558556, 1351346941, 2105642093, 590483631, 1627748677, 1418249215, 1065185378, 2029008477], [1061699569, 1948024058, 851047895, 832527722, 194021785, 1785000422, 603264567, 748082374, 1357559719, 1363630345, 923792549, 1021435733], [1061699569, 886324489, 2095429839, 867804316, 1456923902, 328076520, 275188047, 472894327, 146628375, 390098414], [1061699569, 1955331353, 140098486, 727705830, 729218072, 1729564881, 800301660, 58611318], [1061699569, 893631784, 1377173135, 1481239128, 889978525, 728717679], [1061699569, 1962638648, 1406402315, 0], [0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]

private theorem rank_63_7 : (CJ0.blockMatrix source 63 ((7 : ℤ)-26)).rank ≤ 87 :=
  Fast.cell (z := witness_63_7) (Fast.bands [(37, 37, 1), (38, 38, 2), (39, 39, 3), (40, 40, 4), (41, 41, 5), (42, 42, 6), (43, 43, 7), (44, 44, 8), (45, 46, 8), (46, 48, 8), (47, 50, 8), (48, 52, 8), (49, 54, 7), (50, 56, 6), (51, 58, 5), (52, 60, 4), (53, 62, 2)]) (by decide +kernel) (by decide +kernel)

private def allowance : ℕ → ℕ → ℕ
  | 39, 23 => 179
  | 40, 22 => 178
  | 41, 21 => 176
  | 42, 21 => 167
  | 43, 20 => 166
  | 44, 19 => 164
  | 45, 18 => 162
  | 45, 19 => 155
  | 47, 15 => 155
  | 48, 17 => 143
  | 51, 15 => 131
  | 54, 13 => 120
  | 63, 7 => 87
  | 78, 0 => 9
  | 78, 1 => 15
  | 78, 2 => 17
  | 78, 3 => 15
  | 78, 4 => 12
  | 78, 5 => 9
  | 78, 6 => 6
  | 78, 7 => 4
  | 78, 8 => 2
  | 78, 9 => 1
  | 79, 0 => 8
  | 79, 1 => 13
  | 79, 2 => 14
  | 79, 3 => 12
  | 79, 4 => 9
  | 79, 5 => 6
  | 79, 6 => 4
  | 79, 7 => 2
  | 79, 8 => 1
  | 80, 0 => 6
  | 80, 1 => 9
  | 80, 2 => 9
  | 80, 3 => 8
  | 80, 4 => 6
  | 80, 5 => 4
  | 80, 6 => 2
  | 80, 7 => 1
  | 81, 0 => 5
  | 81, 1 => 7
  | 81, 2 => 7
  | 81, 3 => 6
  | 81, 4 => 4
  | 81, 5 => 2
  | 81, 6 => 1
  | 82, 0 => 3
  | 82, 1 => 3
  | 82, 2 => 3
  | 82, 3 => 3
  | 82, 4 => 2
  | 82, 5 => 1
  | 83, 0 => 2
  | 83, 1 => 2
  | 83, 2 => 2
  | 83, 3 => 2
  | 83, 4 => 1
  | 84, 0 => 0
  | 84, 1 => 0
  | 84, 2 => 0
  | 84, 3 => 0
  | q, u => R6970Scalar84Rank.compactAllowance q u

private theorem bound (q u : ℕ) :
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank ≤ allowance q u := by
  unfold allowance
  split
  · exact rank_39_23
  · exact rank_40_22
  · exact rank_41_21
  · exact rank_42_21
  · exact rank_43_20
  · exact rank_44_19
  · exact rank_45_18
  · exact rank_45_19
  · exact rank_47_15
  · exact rank_48_17
  · exact rank_51_15
  · exact rank_54_13
  · exact rank_63_7
  · exact (block_rank_le _ _).trans ((rank_le_cut 78 0 8).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 78 1 5).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 78 2 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 78 3 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 79 0 7).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 79 1 4).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 79 2 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 80 0 6).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 80 1 3).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 80 2 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 80 3 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 81 0 5).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 81 1 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 81 2 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 82 0 4).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 82 1 3).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 82 2 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 82 3 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 83 0 3).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 83 1 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 83 2 1).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_nominal _ _).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 84 0 4).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 84 1 3).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 84 2 2).trans (by decide +kernel))
  · exact (block_rank_le _ _).trans ((rank_le_cut 84 3 1).trans (by decide +kernel))
  · exact (block_le_original _ _).trans (R6970Scalar84Rank.compactBound _ _)

private def grade (q : ℕ) := CJ1.total (allowance q) (88-q)
private def gradeTable : Fin 85 → ℕ := ![62, 183, 360, 590, 870, 1197, 1568, 1980, 2430, 2915, 3432, 3978, 4500, 4998, 5472, 5922, 6302, 6615, 6864, 7052, 7182, 7257, 7280, 7254, 7182, 7067, 6912, 6720, 6528, 6336, 6144, 5952, 5760, 5568, 5376, 5184, 4992, 4801, 4611, 4422, 4235, 4050, 3867, 3687, 3510, 3336, 3166, 3000, 2838, 2680, 2527, 2377, 2233, 2092, 1957, 1825, 1700, 1577, 1461, 1348, 1241, 1137, 1040, 945, 857, 772, 693, 617, 548, 481, 421, 364, 313, 265, 223, 184, 150, 120, 90, 69, 45, 32, 15, 9, 0]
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
private theorem grade_39 : grade 39 = 4422 := by decide +kernel
private theorem grade_40 : grade 40 = 4235 := by decide +kernel
private theorem grade_41 : grade 41 = 4050 := by decide +kernel
private theorem grade_42 : grade 42 = 3867 := by decide +kernel
private theorem grade_43 : grade 43 = 3687 := by decide +kernel
private theorem grade_44 : grade 44 = 3510 := by decide +kernel
private theorem grade_45 : grade 45 = 3336 := by decide +kernel
private theorem grade_46 : grade 46 = 3166 := by decide +kernel
private theorem grade_47 : grade 47 = 3000 := by decide +kernel
private theorem grade_48 : grade 48 = 2838 := by decide +kernel
private theorem grade_49 : grade 49 = 2680 := by decide +kernel
private theorem grade_50 : grade 50 = 2527 := by decide +kernel
private theorem grade_51 : grade 51 = 2377 := by decide +kernel
private theorem grade_52 : grade 52 = 2233 := by decide +kernel
private theorem grade_53 : grade 53 = 2092 := by decide +kernel
private theorem grade_54 : grade 54 = 1957 := by decide +kernel
private theorem grade_55 : grade 55 = 1825 := by decide +kernel
private theorem grade_56 : grade 56 = 1700 := by decide +kernel
private theorem grade_57 : grade 57 = 1577 := by decide +kernel
private theorem grade_58 : grade 58 = 1461 := by decide +kernel
private theorem grade_59 : grade 59 = 1348 := by decide +kernel
private theorem grade_60 : grade 60 = 1241 := by decide +kernel
private theorem grade_61 : grade 61 = 1137 := by decide +kernel
private theorem grade_62 : grade 62 = 1040 := by decide +kernel
private theorem grade_63 : grade 63 = 945 := by decide +kernel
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
private theorem grade_78 : grade 78 = 90 := by decide +kernel
private theorem grade_79 : grade 79 = 69 := by decide +kernel
private theorem grade_80 : grade 80 = 45 := by decide +kernel
private theorem grade_81 : grade 81 = 32 := by decide +kernel
private theorem grade_82 : grade 82 = 15 := by decide +kernel
private theorem grade_83 : grade 83 = 9 := by decide +kernel
private theorem grade_84 : grade 84 = 0 := by decide +kernel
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

theorem prefix_bound : CJ0.prefixRank source 85 ≤ 253915 := by
  change (∑ q ∈ range 85, ∑ u ∈ range (88-q),
    (CJ0.blockMatrix source q ((u : ℤ)-26)).rank) ≤ _
  calc
    _ ≤ ∑ q ∈ range 85, ∑ u ∈ range (88-q), allowance q u :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun u _ => bound q u
    _ = ∑ q : Fin 85, grade q.val := by
      rw [Fin.sum_univ_eq_sum_range]
      simp only [grade, CJ1.total_eq_sum]
    _ = ∑ q : Fin 85, gradeTable q := Finset.sum_congr rfl fun q _ => grade_table q
    _ = 253915 := by decide +kernel

theorem certificate : CJ0.RankCertificate 179720 source 253915 := by
  refine Or.inr ⟨85, le_rfl, ?_, prefix_bound⟩
  intro x hx hq
  have hb : x.q ≤ 84 := (shape.support x hx).1
  omega

theorem surplus : CJ0.Surplus 179720 source 253915 := by
  unfold CJ0.Surplus
  rw [size_exact, jet_exact, weight_exact]
  decide +kernel

#print axioms certificate
#print axioms surplus

end Checkpoint.CompactRank

end Merged_CP_CompactRank

-- merge9 module CP_CompactDonor
section Merged_CP_CompactDonor

section Z6969Source2215
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 12000

namespace Checkpoint.CompactDonor
noncomputable section
open i4 PolynomialDifferential
open P5_8 (Equation small bo8 Moments small_shape donor_shape)
open scoped BigOperators
abbrev A : ℕ := 179720
abbrev donorMargin : ℕ := 25385110093743340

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
  let s := Checkpoint.CompactRank.source
  have hs : CJ0.ShapeOK s := Checkpoint.CompactRank.shape
  have hw : s.m ≤ s.m*A-CJ0.N*s.B := by decide
  have hrank : CJ0.originRank A s ≤ 253915 := by
    rcases Checkpoint.CompactRank.certificate with h | ⟨cut,hcut,htail,hpre⟩
    · exact h
    · exact (CJ0_1.proof A s cut hs hw hcut htail).trans hpre
  have hr := (CJ0_2.proof A s hs hw w).trans (Nat.mul_le_mul_left CJ0.n hrank)
  have hdim := CJ0.source_dimension A s hs hw
  have surplus := Checkpoint.CompactRank.surplus
  unfold CJ0.Surplus at surplus
  change CJ0.n*253915 + CJ0.N*(∑ j∈s.E,j.q) <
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
end Checkpoint.CompactDonor
end Z6969Source2215

-- Source: ProximityPrize.SubmissionLower.ProfileListCompanion
section Z6969Source2216
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

namespace Checkpoint.CompactDonor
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
end Checkpoint.CompactDonor

open _root_ renaming Fin.sum_univ_succ → zCS, Int.reduceAdd → z10, Int.reduceDiv → zS8, Int.reduceMod → z6y, Int.reduceSub → zci, MvPolynomial.eval → zY9, Nat.add_le_add_left → z3b, Nat.sub_le_sub_right → zIu, Polynomial → zM1, Polynomial.C → z1z, Polynomial.coeff_C → zFI, RingHom.injective → zyB, Submodule.subset_span → zBO
section
set_option autoImplicit true
namespace Checkpoint.CompactDonor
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
      change 179722 - i.val≤(131071 - i.val)+48651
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
end Checkpoint.CompactDonor
end
section
set_option autoImplicit true
namespace Checkpoint.CompactDonor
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
end Checkpoint.CompactDonor
end
end Z6969Source2216

section Z6969Source2217
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Checkpoint.CompactDonor

open i4 Finset
open P5_8 (Jn Gq small smallCaps donorCaps chartCaps tariffShape tW properDegree componentCap)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48651 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨26, 0, 0⟩ < donorMargin := by
  refine excluded (n := 240) (v := 0x77c3b8bef6) (cofactor_zero 26) ?_ (by decide)
  exact emptySum (capRow 26 0)
    +[32,0x22b1764fc0] +[32,0x1cbbd5afc0] +[32,0x16c6350fc0] +[32,0x10d0946fc0] +[32,0xadaf3cfc0] +[32,0x4fdfe9e6f] +[32,0xe3d5ecc7] +[16,0x2dae500]

private theorem cutoff_1 : (gap A + 2) * Gq ⟨25, 1, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 0x75d3498814) (cofactor_index 25 1 (by decide)) ?_ (by decide)
  exact emptySum (capRow 25 1)
    +[32,0x224d53eb60] +[32,0x1bd7575360] +[32,0x15c0dbeb60] +[32,0x100795b360] +[32,0xaa938ab60] +[32,0x5a4aa9d40] +[32,0x18794a5cc] +[26,0x10b4bc28]

private theorem cutoff_2 : (gap A + 2) * Gq ⟨23, 2, 0⟩ < donorMargin := by
  refine excluded (n := 271) (v := 0x7776392413) (cofactor_index 23 2 (by decide)) ?_ (by decide)
  exact emptySum (capRow 23 2)
    +[32,0x2205bd59f0] +[32,0x1b3ee415f0] +[32,0x1528a851f0] +[32,0xfbaca0df0] +[32,0xaed0949f0] +[32,0x6b72605f0] +[32,0x314a3c3a7] +[32,0x93a38434] +[15,0x1aebc98]

private theorem cutoff_3 : (gap A + 2) * Gq ⟨21, 3, 0⟩ < donorMargin := by
  refine excluded (n := 297) (v := 0x779fb74ef1) (cofactor_index 21 3 (by decide)) ?_ (by decide)
  exact emptySum (capRow 21 3)
    +[32,0x21bc824338] +[32,0x1a9a758838] +[32,0x146ddf5d38] +[32,0xf264bc238] +[32,0xab346b738] +[32,0x7045c3c38] +[32,0x409185138] +[32,0x1b2906aab] +[32,0x411da1fc] +[9,0x2b12c2]

private theorem cutoff_4 : (gap A + 2) * Gq ⟨18, 4, 0⟩ < donorMargin := by
  refine excluded (n := 347) (v := 0x7962302047) (cofactor_index 18 4 (by decide)) ?_ (by decide)
  exact emptySum (capRow 18 4)
    +[32,0x218d574810] +[32,0x1a329c6c10] +[32,0x13fb039010] +[32,0xece8cb410] +[32,0xa9537d810] +[32,0x73704fc10] +[32,0x49bf42010] +[32,0x2ac054410] +[32,0x14f386810] +[32,0x6dcf0987] +[27,0x76e7e30]

private theorem cutoff_5 : (gap A + 2) * Gq ⟨14, 5, 0⟩ < donorMargin := by
  refine excluded (n := 391) (v := 0x78b44dffb6) (cofactor_index 14 5 (by decide)) ?_ (by decide)
  exact emptySum (capRow 14 5)
    +[32,0x217668d2b8] +[32,0x19fc3567b8] +[32,0x13b61c0cb8] +[32,0xe8928c1b8] +[32,0xa5a6786b8] +[32,0x70ee45bb8] +[32,0x48bab40b8] +[32,0x2b5c835b8] +[32,0x172473ab8] +[32,0xa6344fb8] +[32,0x369b74b8] +[32,0x888a9b8] +[7,0xbf516]

private theorem cutoff_6 : (gap A + 2) * Gq ⟨7, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 0x7803f68aea) (cofactor_index 7 6 (by decide)) ?_ (by decide)
  exact emptySum (capRow 7 6)
    +[32,0x21aab749c0] +[32,0x1a6c564dc0] +[32,0x142ec7d1c0] +[32,0xee48bd5c0] +[32,0xa802259c0] +[32,0x6f40b5dc0] +[32,0x432c6e1c0] +[32,0x22ed4e5c0] +[32,0xdab569c0] +[32,0x28e86dc0] +[6,0x2df56a]

private theorem cutoff_7 : (gap A + 2) * Gq ⟨4, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 0x6ce2c95f64) (cofactor_index 4 7 (by decide)) ?_ (by decide)
  exact emptySum (capRow 4 7)
    +[32,0x2170641c30] +[32,0x19becd5830] +[32,0x13136f4430] +[32,0xd6bfde030] +[32,0x8c62d2c30] +[32,0x51fb12830] +[32,0x2763dd430] +[32,0xc7873030] +[23,0x10876de4]

private def cutoff : ℕ → ℕ
  | 0 => 26
  | 1 => 25
  | 2 => 23
  | 3 => 21
  | 4 => 18
  | 5 => 14
  | _ => 7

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

private theorem low_eq : lowFee small = 19566035512346913 := by decide +kernel

private def fee (r n : ℕ) := 82424 * r + 48649 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨21757372, 6422359, 2752440⟩) (componentCap a) + 19566035512346913

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82424 := rfl
  have hgap : gap A = 48649 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 2798370866613940777

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 2798370866613940777)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 26 0 0 :=
  0x1d0a300c765a7f9 |+| 0x1cec556af34b99b |+| 0x1cce7ac9705474f |+| 0x1cb0a141a56e7c2 |+|
  0x1c92c7b9dab8059 |+| 0x1c74ee321031114 |+| 0x1c5714aa45d99f3 |+| 0x1c393b227bb1af6 |+|
  0x1c1b619ab1b941d |+| 0x1bfd8812e7f0568 |+| 0x1bdfae8b1e56ed7 |+| 0x1bc1d50354ed06a |+|
  0x1ba3fb7b8bb2a21 |+| 0x1b8621f3c2a7bfc |+| 0x1b68486bf9cc5fb |+| 0x1b4a6ee4312081e |+|
  0x1b2c955c68a4265 |+| 0x1b0ebbd4a0574d0 |+| 0x1af0e24cd839f5f |+| 0x1ad308c5104c212 |+|
  0x1ab52f3d488dce9 |+| 0x1a9755b580fefe4 |+| 0x1a797c2db99fb03 |+| 0x1a5ba2a5f26fe46 |+|
  0x1a3dc91e2b6f9ad |+| 0x1a1fef96649ed38 |+|
  done

private theorem cost_1_0 : Band 1 25 1 0 :=
  0x1c605a3518ca58b |+| 0x1c42862de0817bf |+| 0x1c24b3406049cb2 |+| 0x1c06e052e0419c9 |+|
  0x1be90d656068f04 |+| 0x1bcb3a77e0bfc63 |+| 0x1bad678a61461e6 |+| 0x1b8f949ce1fbf8d |+|
  0x1b71c1af62e1558 |+| 0x1b53eec1e3f6347 |+| 0x1b361bd4653a95a |+| 0x1b1848e6e6ae791 |+|
  0x1afa75f96851dec |+| 0x1adca30bea24c6b |+| 0x1abed01e6c2730e |+| 0x1aa0fd30ee591d5 |+|
  0x1a832a4370ba8c0 |+| 0x1a655755f34b7cf |+| 0x1a478468760bf02 |+| 0x1a29b17af8fbe59 |+|
  0x1a0bde8d7c1b5d4 |+| 0x19ee0b9fff6a573 |+| 0x19d038b282e8d36 |+| 0x19b265c50696d1d |+|
  done

private theorem cost_2_0 : Band 2 23 2 0 :=
  0x1bb61172a275807 |+| 0x1b98463923f5042 |+| 0x1b7a7affa5a40a1 |+| 0x1b5cafc62782924 |+|
  0x1b3ee48ca9909cb |+| 0x1b2119532bce296 |+| 0x1b034e19ae3b385 |+| 0x1ae582e030d7c98 |+|
  0x1ac7b7a6b3a3dcf |+| 0x1aa9ec6d369f72a |+| 0x1a8c2133b9ca8a9 |+| 0x1a6e55fa3d2524c |+|
  0x1a508ac0c0af413 |+| 0x1a32bf874468dfe |+| 0x1a14f44dc85200d |+| 0x19f729144c6aa40 |+|
  0x19d95ddad0b2c97 |+| 0x19bb92a1552a712 |+| 0x199dc767d9d19b1 |+| 0x197ffc2e5ea8474 |+|
  0x196230f4e3ae75b |+|
  done

private theorem cost_2_1 : Band 1 23 2 1 :=
  0x1df08bcb490aa15 |+| 0x1dd2c091c981e59 |+| 0x20895e78aa49a85 |+| 0x233ffc5f8b40ed5 |+|
  0x25f69a466c67b49 |+| 0x28ad382d4dbdfe1 |+| 0x2b63d6142f43c9d |+| 0x2e1a73fb10f917d |+|
  0x30d111e1f2dde81 |+| 0x3387afc8d4f23a9 |+| 0x363e4dafb7360f5 |+| 0x38f4eb9699a9665 |+|
  0x3bab897d7c4c3f9 |+| 0x3e6227645f1e9b1 |+| 0x4118c54b422078d |+| 0x43cf63322551d8d |+|
  0x4686011908b2bb1 |+| 0x493c9effec431f9 |+| 0x4bf33ce6d003065 |+| 0x4ea9dacdb3f26f5 |+|
  0x516078b498115a9 |+| 0x5417169b7c5fc81 |+|
  done

private theorem cost_3_0 : Band 3 21 3 0 :=
  0x1b0c60dd583ff62 |+| 0x1aee9cdf1fd4091 |+| 0x1ad0d8e0e7979e4 |+| 0x1ab314e2af8ab5b |+|
  0x1a9550e477ad4f6 |+| 0x1a778ce63fff6b5 |+| 0x1a59c8e80881098 |+| 0x1a3c04e9d13229f |+|
  0x1a1e40eb9a12cca |+| 0x1a007ced6322f19 |+| 0x19e2b8ef2c6298c |+| 0x19c4f4f0f5d1c23 |+|
  0x19a730f2bf706de |+| 0x19896cf4893e9bd |+| 0x196ba8f6533c4c0 |+| 0x194de4f81d697e7 |+|
  0x193020f9e7c6332 |+| 0x19125cfbb2526a1 |+|
  done

private theorem cost_3_1 : Band 2 21 3 1 :=
  0x2b6ce653ed66df7 |+| 0x2b4f21b4b8a42cd |+| 0x37c4ea57391568d |+| 0x443ab2f9b9b6271 |+|
  0x50b07b9c3a86679 |+| 0x5d26443ebb862a5 |+| 0x699c0ce13cb56f5 |+| 0x7611d583be14369 |+|
  0x82879e263fa2801 |+| 0x8efd66c8c1604bd |+| 0x9b732f6b434d99d |+| 0xa7e8f80dc56a6a1 |+|
  0xb45ec0b047b6bc9 |+| 0xc0d48952ca32915 |+| 0xcd4a51f54cdde85 |+| 0xd9c01a97cfb8c19 |+|
  0xe635e33a52c31d1 |+| 0xf2ababdcd5fcfad |+| 0xff21747f59665ad |+|
  done

private theorem cost_4_0 : Band 4 18 4 0 :=
  0x1a626b94feb73c9 |+| 0x1a44afebc368cb4 |+| 0x1a26f4428849dc3 |+| 0x1a0938994d5a6f6 |+|
  0x19eb7cf0129a84d |+| 0x19cdc146d80a1c8 |+| 0x19b0059d9da9367 |+| 0x199249f46377d2a |+|
  0x19748e4b2975f11 |+| 0x1956d2a1efa391c |+| 0x193916f8b600b4b |+| 0x191b5b4f7c8d59e |+|
  0x18fd9fa64349815 |+| 0x18dfe3fd0a352b0 |+|
  done

private theorem cost_4_1 : Band 3 18 4 1 :=
  0x4348ec2fdb23d45 |+| 0x432b2f44a830175 |+| 0x59b0a0cb05f4b51 |+| 0x7036125163e8d51 |+|
  0x86bb83d7c20c775 |+| 0x9d40f55e205f9bd |+| 0xb3c666e47ee2429 |+| 0xca4bd86add946b9 |+|
  0xe0d149f13c7616d |+| 0xf756bb779b87445 |+| 0x10ddc2cfdfac7f41 |+| 0x124619e845a38261 |+|
  0x13ae7100ab9d7da5 |+| 0x1516c819119a710d |+| 0x167f1f31779a5c99 |+|
  done

private theorem cost_4_2 : Band 2 18 4 2 :=
  0x562d36bb8b61ecf |+| 0x560f7aea0f5f5b5 |+| 0x55f1bf1893748ad |+| 0x76d74f059677fe1 |+|
  0x97bcdef29a68fc9 |+| 0xb8a26edf9f47865 |+| 0xd987fecca5139b5 |+| 0xfa6d8eb9abcd3b9 |+|
  0x11b531ea6b374671 |+| 0x13c38ae93bc091dd |+| 0x15d1e3e80c58b5fd |+| 0x17e03ce6dcffb2d1 |+|
  0x19ee95e5adb58859 |+| 0x1bfceee47e7a3695 |+| 0x1e0b47e34f4dbd85 |+| 0x2019a0e220301d29 |+|
  done

private theorem cost_5_0 : Band 5 14 5 0 :=
  0x19a239fd8d10a84 |+| 0x198486a94edfb2b |+| 0x1966d35510de3f6 |+| 0x19492000d30c4e5 |+|
  0x192b6cac9569df8 |+| 0x190db95857f6f2f |+| 0x18f006041ab388a |+| 0x18d252afdd9fa09 |+|
  0x18b49f5ba0bb3ac |+|
  done

private theorem cost_5_1 : Band 4 14 5 1 :=
  0x65352a26d9c776f |+| 0x651773d5f199c31 |+| 0x85ac8d2675a8d61 |+| 0xa641a676f9e76b5 |+|
  0xc6d6bfc77e5582d |+| 0xe76bd91802f31c9 |+| 0x10800f26887c0389 |+| 0x128960bb90cbcd6d |+|
  0x1492b250991e8f75 |+| 0x169c03e5a17449a1 |+|
  done

private theorem cost_5_2 : Band 3 14 5 2 :=
  0x9fb70b1f52d17b7 |+| 0x9f9955e82194f2f |+| 0x9f7ba0b0f0702b9 |+| 0xd937cb8eebc9a31 |+|
  0x112f3f66ce810a5d |+| 0x14cb0214ae54533d |+| 0x1866c4c28e3674d1 |+| 0x1c0287706e276f19 |+|
  0x1f9e4a1e4e274215 |+| 0x233a0ccc2e35edc5 |+| 0x26d5cf7a0e537229 |+|
  done

private theorem cost_6_0 : Band 6 7 6 0 :=
  0x18f881dc84dcf5b |+|
  done

private theorem cost_6_1 : Band 5 7 6 1 :=
  0x9130c3f9a94dd05 |+| 0x9113155cc2ef121 |+|
  done

private theorem cost_6_2 : Band 4 7 6 2 :=
  0x10308781a42ef47b |+| 0x102eaca971381b4d |+| 0x102cd1d13e42be31 |+|
  done

private theorem cost_6_3 : Band 3 7 6 3 :=
  0x1204cf992ec86990 |+| 0x1202f4d29740a318 |+| 0x12011a0bffba58b2 |+| 0x11ff3f4568358a5e |+|
  done

private theorem total_le {b j c : ℕ} (hj : j ≤ 6) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 2798370866613940777 := by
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
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (57521652379574 + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Checkpoint.CompactDonor
end Z6969Source2217


#print axioms Checkpoint.CompactDonor.companion_exists
#print axioms Checkpoint.CompactDonor.list_tariff

end Merged_CP_CompactDonor

-- merge9 module CP_CompactList
section Merged_CP_CompactList

section Z6969Source2219
set_option autoImplicit true
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000

open P6_8 (FactorCharts)
open _root_ renaming Submodule.subset_span → zBO

open _root_ renaming Fin.last → zym, Finset → zJe, Finset.sum_add_distrib → zfW, Finset.sum_mul → zkq, Fintype.card → zhP, Fintype.equivFinOfCardEq → zFl, MvPolynomial.eval → zY9, Nat.add_le_add → z9f, Nat.add_le_add_left → z3b, Nat.cast_nonneg → zqJ, Nat.le_add_right → z8K, Nat.mul_add → zws, Nat.mul_le_mul_left → zBI
section
set_option autoImplicit true
namespace Checkpoint.CompactDonor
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
end Checkpoint.CompactDonor
end
section
set_option autoImplicit true
set_option maxRecDepth 4000
namespace Checkpoint.CompactDonor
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
end Checkpoint.CompactDonor
end
section
set_option autoImplicit true
namespace Checkpoint.CompactDonor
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
end Checkpoint.CompactDonor
end
section
set_option autoImplicit true
namespace Checkpoint.CompactDonor
noncomputable section
open i4 PolynomialDifferential Finset
open P5_8 (Equation small small_shape)
open scoped Polynomial
theorem scalar_list : CJ0.ScalarList A 57521652379574 := by
  change i4.axW A 57521652379574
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
  have hcard:gap A*T.card<gap A*(57521652379574+1):= by
    rw [← hzs,← huv,← add_assoc,zws,zws]
    exact (z9f (z9f hz hu) hv).trans_lt (list_tariff _ d.allocation.capacity d.allocation.top_index
      d.allocation.top_total d.allocation.index_total)
  exact ⟨hfin,by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (gap A) (Nat.succ_le_of_lt h))) hcard⟩
end
end Checkpoint.CompactDonor
end

namespace Checkpoint

/-- A tapered source and a donor companion certify the scalar list at 69.71. -/
theorem compact_scalar_list : CJ0.ScalarList 179720 57521652379574 :=
  CompactDonor.scalar_list

#print axioms compact_scalar_list

end Checkpoint

end Z6969Source2219
end Merged_CP_CompactList

-- merge9 module CP_CompactOuter
section Merged_CP_CompactOuter
set_option Elab.async false

namespace Checkpoint.CompactOuter
open ProximityPrize.Benchmark

abbrev scalarCap := 274923206459015513

theorem roster :
    DirectionalPrice.markAllowance + Profile.rankFee 0 + Profile.anchorFee 0 = scalarCap := by
  decide +kernel

/-- The compact list gives all remaining field capacity to scalar bad labels.
The geometric count must include the rank and anchor exceptional labels. -/
theorem of_scalar_count (count : Outer.ScalarCountAt 0 scalarCap) :
    ProtocolClaim 6971 337612799 1073741824 :=
  Outer.of_bounds 0 count compact_scalar_list (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms roster
#print axioms of_scalar_count
end Checkpoint.CompactOuter

end Merged_CP_CompactOuter

-- merge9 module CP_FrontJoin
section Merged_CP_FrontJoin
set_option Elab.async false


namespace Checkpoint.FrontJoin

open K1 (K I)

def PositiveHeightCount : Prop :=
  ∀ (u : P1.Words) (deleted : Finset I) (M : P1.ModelAt 33775 u deleted)
    (Γ : Finset K), P1.FamilyAt 179720 M Γ →
    1 ≤ M.overhead → M.overhead ≤ 33775 → Γ.card ≤ 274779277239088019

/-- All scalar bad-label cases reduce to one bound on the positive-height
anchored family extracted from the same labels. -/
theorem scalar_bad (positive : PositiveHeightCount) :
    Outer.ScalarCountAt 0 CompactOuter.scalarCap := by
  apply Checkpoint.FrontJoinCore.scalar_count Checkpoint.FrontJoinSaturation.proof Checkpoint.FrontJoinParallel.proof
    (Checkpoint.FrontJoinRankThree.of_children Checkpoint.FrontJoinRankThreeSource.proof Checkpoint.FrontJoinRankThreeCount.proof)
    (Checkpoint.FrontJoinRankFour.of_children Checkpoint.FrontJoinRankFourLift.proof Checkpoint.FrontJoinRankFourReduce.proof) Checkpoint.FrontJoinAnchor.proof
  · intro u deleted M Γ F lo hi
    exact positive u deleted M Γ F lo (hi.trans (by decide))
  · intro u deleted M Γ F lo hi
    exact positive u deleted M Γ F ((by decide : (1 : ℤ) ≤ 2328 + 1).trans lo) hi
  · exact compact_scalar_list

theorem of_positive_height (positive : PositiveHeightCount) :
    ProximityPrize.Benchmark.ProtocolClaim 6971 337612799 1073741824 :=
  CompactOuter.of_scalar_count (scalar_bad positive)

#print axioms scalar_bad
#print axioms of_positive_height

end Checkpoint.FrontJoin

end Merged_CP_FrontJoin

-- merge9 module CP_Batch_MidJoinRescue_b822a36c669ac42e
section Merged_CP_Batch_MidJoinRescue_b822a36c669ac42e

/- Transported from Checkpoint.MidJoinRescue. -/
section PackedOriginalSource


-- Source: Research6969.FarRescueRates
section Z6969Source2534
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960RescueGeometryTariffs

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Mid6971RescueGeometry
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators

private abbrev agreement : ℕ := 179720
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 164846

structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]
private def rho (s : ℕ) : ℚ :=
  ((blockLength - s : ℕ) : ℚ) / ((agreement - s : ℕ) : ℚ)
abbrev density : ℚ := (blockLength : ℚ) / agreement
private theorem weights {s d : ℕ} (hs : s ≤ d) (hd : d < agreement)
    (haux : rho d ≤ density * d) :
    rho s ≤ rho d ∧ rho s * (max 1 (d-s) : ℕ) ≤ density * d := by
  have hAN : agreement ≤ blockLength := by decide
  have hsA := hs.trans_lt hd
  have hdN := hd.le.trans hAN
  have hsN := hs.trans hdN
  have hAs : (0 : ℚ) < (agreement : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (agreement : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rho s ≤ rho d := by
    unfold rho
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (agreement : ℚ) ≤ blockLength by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hden : (0 : ℚ) < (agreement : ℚ) := by exact_mod_cast (by decide : 0 < agreement)
  have hfrac : ((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ) ≤ (d : ℚ) / agreement := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    _ = ((blockLength-s : ℕ) : ℚ) * (((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ)) := by
      unfold rho
      ring
    _ ≤ (blockLength : ℚ) * ((d : ℚ) / agreement) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
    _ = density * d := by ring
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 164846) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((179720 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 164846 := by exact_mod_cast hh
    linarith only [hQ]
  have hDensity : 1 ≤ density := by
    apply (le_div_iff₀ (show (0 : ℚ) < (agreement : ℚ) by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (by decide : agreement ≤ blockLength)
  exact hrho.trans (calc
    (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 17 ≤ d by omega)
    _ = 1 * (d : ℚ) := (one_mul _).symm
    _ ≤ density * d := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast {g : ℕ} (hg : 0 < g) :
    (taylorPower g : ℚ) = 2 * (g : ℚ) - 1 := by
  unfold taylorPower
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl
private theorem regular_count {n g H d : ℕ} {U : Finset K} {s : K → Polynomial K} {w}
    (A : K1_14_2_4.RegularChart U s g H n) (hw : FixedWord w U s d)
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 164846) :
    (U.card : ℚ) ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * H + 1 := by
  have hbound : 0 ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * (H : ℚ) := by
    unfold rho
    positivity
  by_cases hc : U.card ≤ 1
  · have h : (U.card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith only [h, hbound]
  let sites := persistentNodes w U s
  let t := max 1 (d-sites.card)
  have hd : d < agreement := hh.trans_lt (by decide)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have htp : t < p := (max_le (by omega : 1 ≤ d) (Nat.sub_le _ _)).trans_lt
    (hh.trans_lt (by decide))
  have hdt : d ≤ sites.card + t := by
    have h := le_max_right 1 (d-sites.card)
    omega
  obtain ⟨C, hreconstruct⟩ := persistent_taylor sites w hdt htp hg A.equation A.equation_degree
  let D := taylorPower t * (g * H) + ordinateBound t g * H
  have hsection := section_bounds (w := w) A ht hw.distinct C fun γ hγ =>
    hreconstruct _ _ (hw.degree γ hγ) (fun _ hi => hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
  have hinc : ((agreement - sites.card : ℕ) : ℚ) * U.card ≤ ((blockLength - sites.card : ℕ) : ℚ) * D := by
    exact_mod_cast section_incidence hw D hsection
  have hden : (0 : ℚ) < ((agreement - sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hcard : (U.card : ℚ) ≤ rho sites.card * (D : ℚ) := by
    rw [rho, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = ((agreement - sites.card : ℕ) : ℚ) * U.card := mul_comm _ _
      _ ≤ _ := hinc
  obtain ⟨hρ, hρt⟩ := weights hs hd (rho_at_endpoint hl hh)
  have hρb : rho sites.card * (taylorPower t : ℚ) ≤ 2 * density * d := by
    have hb : (taylorPower t : ℚ) ≤ 2 * (t : ℚ) := by
      exact_mod_cast (Nat.sub_le (2*t) 1 : taylorPower t ≤ 2*t)
    have hρ0 : 0 ≤ rho sites.card := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left hb hρ0
    nlinarith only [h, hρt]
  have hsum : g + (g - 1) = taylorPower g := by unfold taylorPower; omega
  have hD : D = (taylorPower t * taylorPower g + 1) * H := by
    rw [← hsum]
    dsimp [D, ordinateBound]
    ring
  refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  calc
    _ = (rho sites.card * (taylorPower t : ℚ) * (taylorPower g : ℚ) + rho sites.card) * H := by
      rw [hD]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)

/-- Degree and agreement at the new upper height, for an arbitrary set
of marks from the actual anchored family. -/
theorem fixed_word {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤33775) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      change (F.scalar γ).natDegree≤164846
      omega
  hits := by
    intro γ hγ
    let A := F.mark γ (hT hγ)
    exact ⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩

def curveUnit (g : ℕ) : ℚ :=
  (2*(g : ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree

def CurveTariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) : Prop :=
  ∀ T⊆Γ,∀ J g H,0<g → g≤80 →
    K1_14_2.SmallRootCurve J g H →
    Module.finrank SeedField (RootSeedSection J)<p →
    (∀ γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
    (T.card : ℚ)≤curveUnit g*H+g

theorem curve_tariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤33775) : CurveTariff F := by
  intro T hT J g H hg hgLimit hcurve _ hmarks
  obtain ⟨U,hU,hexc,n,⟨A⟩⟩ := regular_chart T M.label F.scalar J g H hg
    (hgLimit.trans_lt (by decide)) hcurve (label_injective M).injOn hmarks
  have hregular := regular_count A (fixed_word F hi (hU.trans hT)) hg (by decide) (by decide)
  have hgQ : (1 : ℚ)≤g := by exact_mod_cast hg
  have hexcQ : ((T \ U).card : ℚ)≤(taylorPower g : ℚ)*H := by exact_mod_cast hexc
  calc
    (T.card : ℚ) = ((T \ U).card : ℚ)+(U.card : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+1) :=
      add_le_add hexcQ hregular
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+g) :=
      add_le_add le_rfl (add_le_add le_rfl hgQ)
    _ = curveUnit g*H+g := by rw [taylorPower_cast hg]; unfold curveUnit; ring

theorem section_bound {w : I → K} {T : Finset K} {s : K → (Polynomial K)} {d a v : ℕ}
    (hw : FixedWord w T s d) (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) (ha : 0 < a) (hv : 0 < v)
    (i : I) (hmiss : ∃ γ ∈ T, (s γ).eval (node i) ≠ w i)
    (cut : MvPolynomial (Fin 2) CenterField)
    (hcut : cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval : ∀ γ ∈ T, MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v := by
  classical
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (T : Set K) := fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ : K) (hγ : γ ∈ T) : MvPolynomial.aeval (x γ) (plane f) = 0 := by
    dsimp only [x]
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hproper : cut ∉ Ideal.span {plane f} := by
    obtain ⟨η, hη, hbad⟩ := hmiss
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq, map_mul, hroot η hη, zero_mul]))
  let hits := T.filter fun γ => (s γ).eval (node i) = w i
  have hplane : plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1) := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm', MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc := capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hγT, hγi⟩ := Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT, (heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc

theorem fixed_bound {w T s d B J} (hw : FixedWord w T s d) (guard : ODEGuard B J)
    (G : ODE) (hG : ODECaps G B J) (hroot : ∀ γ ∈ T, fixedAt G (s γ) = 0)
    (a v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a)
    (count : ∀ U ⊆ T, ∀ f : Row 2, Irreducible f → 0 < f.degreeOf 1 →
      f.totalDegree ≤ B → f.degreeOf 1 ≤ J →
      (∀ γ ∈ U, RegularAt 1 f (extend (s γ))) →
      (U.card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1) :
    (T.card : ℚ) ≤ mix B J a v + (B^2 : ℕ) := by
  classical
  obtain ⟨q, hq, hb, hj, hsolve⟩ := clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A, R, hA, hAb, hAj, hR, hRd, hcover⟩ :=
    factor_cover q hq guard.bmin guard.small hb hj
  let ordinary := T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g : Row 2) := T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord : ordinary.card ≤ B * (B - 1) := by
    let v (γ : K) := extend (s γ)
    have hinj : Set.InjOn v (ordinary : Set K) := fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard : (ordinary.image v).card ≤ R.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal : T.card ≤ ordinary.card + ∑ g ∈ A, (reg g).card := by
    have hsub : T ⊆ ordinary ∪ A.biUnion reg := by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g, ha, hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, ha, Finset.mem_filter.mpr ⟨hγ, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum : A.card ≤ B := by
    calc
      A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ g ∈ A, g.totalDegree := Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B := hAb
  have hlocal (f : Row 2) (hf : f ∈ A) :
      ((reg f).card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1 :=
    count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
      ((Finset.single_le_sum (fun g _ => Nat.zero_le g.totalDegree) hf).trans hAb)
      ((Finset.single_le_sum (fun g _ => Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hreg : (∑ g ∈ A, ((reg g).card : ℚ)) ≤ mix B J a v + B := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    simp only [mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _), mix_eq guard.jb,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbt : (∑ g ∈ A, (g.totalDegree : ℚ)) ≤ B := by exact_mod_cast hAb
    have hjt : (∑ g ∈ A, (g.degreeOf 1 : ℚ)) ≤ J := by exact_mod_cast hAj
    have hnr : (A.card : ℚ) ≤ B := by exact_mod_cast hnum
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
      (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
  have hbox : B * (B-1) + B = B^2 := by
    calc
      _ = B * ((B-1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans guard.bmin), pow_two]
  have hs : (T.card : ℚ) ≤ ordinary.card + ∑ g ∈ A, ((reg g).card : ℚ) := by exact_mod_cast htotal
  have ho : (ordinary.card : ℚ) ≤ (B * (B-1) : ℕ) := by exact_mod_cast hord
  have hboxQ : (↑(B * (B-1) : ℕ) : ℚ) + B = (B^2 : ℕ) := by exact_mod_cast hbox
  linarith only [hs,ho,hreg,hboxQ]



private theorem word_subset {w T s d} (hw : FixedWord w T s d) {U : Finset K}
    (hU : U ⊆ T) : FixedWord w U s d :=
  ⟨hw.distinct.mono hU, fun γ hγ => hw.degree γ (hU hγ), fun γ hγ => hw.hits γ (hU hγ)⟩
def siteRatio (m : ℕ) : ℚ :=
  ((blockLength - m : ℕ) : ℚ) / ((agreement - m : ℕ) : ℚ)
def persistentTotal (d B : ℕ) : ℚ := siteRatio d + 2 * density * d * (B-1 : ℕ)
def persistentTop (d B J : ℕ) : ℚ :=
  min (persistentTotal d B) (density * d * (2*J-1 : ℕ))
private theorem persistentTotal_nonneg (d B : ℕ) : 0 ≤ persistentTotal d B := by
  unfold persistentTotal siteRatio
  positivity
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 164846)
    (hm : m ≤ d) (hJ : 0 < J) :
    let t := max 1 (d-m)
    siteRatio m * totalCap t B ≤ persistentTotal d B ∧
      siteRatio m * topCap t B J ≤ persistentTop d B J := by
  let t := max 1 (d-m)
  have hd : d < agreement := hh.trans_lt (by decide)
  obtain ⟨hMu, hLambda⟩ := weights hm hd (rho_at_endpoint hl hh)
  change siteRatio m ≤ siteRatio d at hMu
  change siteRatio m * t ≤ density * d at hLambda
  have hRatio : 0 ≤ siteRatio m := by unfold siteRatio; positivity
  have hp : (power t : ℚ) ≤ 2 * (t : ℚ) := by
    exact_mod_cast (Nat.sub_le (2 * t) 3)
  have hpow : siteRatio m * power t ≤ 2 * (density * d) := by
    have h := mul_le_mul_of_nonneg_left hp hRatio
    linarith only [h,hLambda]
  have htot : siteRatio m * totalCap t B ≤ persistentTotal d B := by
    unfold totalCap persistentTotal
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, show 2 * density * (d : ℚ) = 2 * (density * d) from
      mul_assoc _ _ _]
    exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  refine ⟨htot, ?_⟩
  unfold persistentTop
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show topCap t B J ≤ totalCap t B from min_le_left _ _)) hRatio).trans htot
  · have hcap : topCap t B J ≤ t * (2*J-1) := by
      apply (min_le_right _ _).trans
      rw [show 2*J-1 = 2*(J-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
    calc
      _ ≤ siteRatio m * ((t * (2*J-1) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
      _ = (siteRatio m * t) * (2*J-1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular {w T s d B J} (hw : FixedWord w T s d)
    (hl : 131071 ≤ d) (hh : d ≤ 164846) (hJ : 0 < J)
    (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hb : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) :
    (T.card : ℚ) ≤
      mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) + 1 := by
  have hpos : 0 ≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) := by
    have ha : 0 ≤ persistentTotal d B := persistentTotal_nonneg d B
    have hv : 0 ≤ persistentTop d B J := le_min ha (by positivity)
    unfold mix
    positivity
  by_cases hsmall : T.card ≤ 1
  · exact (show (T.card : ℚ) ≤ 1 from by exact_mod_cast hsmall).trans (by linarith only [hpos])
  let sites := persistentNodes w T s
  let t := max 1 (d-sites.card)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : t ≤ d := max_le (by omega) (Nat.sub_le _ _)
  have htpos : 0 < t := (Nat.le_max_left _ _)
  have hsum : d ≤ sites.card + t := by
    have h := Nat.le_max_right 1 (d-sites.card)
    omega
  have hd : d < agreement := hh.trans_lt (by decide)
  have hdp := hd.trans (by decide : agreement < p)
  have ha : 0 < totalCap t B := by simp [totalCap]
  have hv : 0 < topCap t B J := lt_min ha ((Nat.le_add_left _ _).trans' htpos)
  let D := MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
  have hcount := section_incidence hw D (fun i hi => by
    obtain ⟨cut, hc, he⟩ := short_cut f hdp ht hJ hb hj sites hsum w i
    exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
      (fun γ hγ => he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj => hits_persistent hγ hj)))
  have hgap : (0 : ℚ) < ((agreement-sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hratio : (T.card : ℚ) ≤ siteRatio sites.card * D := by
    unfold siteRatio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm (T.card : ℚ)]
    exact_mod_cast hcount
  have hvle : topCap t B J ≤ totalCap t B := min_le_left _ _
  dsimp only [D] at hratio
  rw [cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
  obtain ⟨hcapA, hcapV⟩ := caps_weighted (B := B) hl hh hs hJ
  refine hratio.trans ?_
  unfold mix
  calc
    _ = (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * (siteRatio sites.card * topCap t B J) +
        f.degreeOf 1 * (siteRatio sites.card * totalCap t B) := by ring
    _ ≤ (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * persistentTop d B J +
        f.degreeOf 1 * persistentTotal d B :=
      add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (by decide)

/-- The explicit persistent ODE tariff on the actual family. -/
def fixedFee (B J : ℕ) : ℕ :=
  (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2

theorem fixed_count {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤33775) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T,fixedAt G (F.scalar γ)=0) :
    T.card≤fixedFee B J := by
  have hw := fixed_word F hi hT
  let a := persistentTotal endpointDegree B
  let v := persistentTop endpointDegree B J
  have ha : 0≤a := persistentTotal_nonneg _ _
  have hv : 0≤v := le_min ha (by positivity)
  have h := fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
    (fun U hU=>persistent_regular (word_subset hw hU) (by decide) (by decide) guard.jpos)
  let r := mix B J a v
  have hceil : r≤(r.ceil.toNat : ℕ) := by
    have hs : (r.ceil : ℚ)≤(r.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat r.ceil
    exact Rat.le_ceil.trans hs
  change T.card≤r.ceil.toNat+B^2
  have bound : (T.card : ℚ)≤(r.ceil.toNat : ℚ)+(B^2 : ℕ) :=
    h.trans (add_le_add hceil le_rfl)
  exact_mod_cast bound


end Lower6960.Mid6971RescueGeometry

end
end Merged_R6960RescueGeometryTariffs

section Merged_R6960RescueGeometryRates

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Mid6971RescueGeometry
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators

structure RateOK (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81≤a
  height : 0≤h
  interpolation : ∀ g : ℕ,0<g → g≤80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*curveUnit g≤h

def curveMarks {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) (C : CutCover) : Finset K :=
  C.curves.biUnion (fun J=>Γ.filter (OnMark F J))

theorem mem_curveMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {C : CutCover} {J : Ideal Ambient} {γ : K} (mark : γ∈Γ)
    (curve : J∈C.curves) (on : OnMark F J γ) : γ∈curveMarks F C :=
  mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩

private theorem projected_curve : K1_14_2_3.c2 :=
  K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice {I : Ideal Ambient} (h : CurveGeometry I) : SeedSlice I :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem mark_graph {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : seedImage I = Ideal.span {C}) :
    ∀ z ∈ (Γ.filter (OnMark F I)).image M.label, graphEval z C = 0 := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
  apply on_seed (Finset.mem_filter.mp hγ).2
  rw [hC]
  exact Ideal.mem_span_singleton_self C
private theorem translated_card {u del} (M : Model u del) (T : Finset K) :
    (T.image M.label).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
private theorem direct_count {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : C ≠ 0) (hI : seedImage I = Ideal.span {C})
    (hp : C.totalDegree < p) :
    (Γ.filter (OnMark F I)).card ≤ (p+1)*C.totalDegree := by
  have h := seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
  rwa [translated_card] at h
private theorem interpolate (g : ℕ) (a h d H T : ℚ) (hg : 0 < g)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : RateOK a h)
    (direct : T ≤ ((p+1 : ℕ) : ℚ)*d)
    (tariff : g ≤ 80 → T ≤ curveUnit g * H + g) :
    T ≤ a*(d*g) + h*H + g := by
  let q : ℚ := (p+1 : ℕ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.succ_pos p)
  have ha : 0 ≤ a := (show 0 ≤ q/81 by positivity).trans hu.degree
  by_cases large : q ≤ a*g
  · calc
      T ≤ q*d := direct
      _ ≤ (a*g)*d := mul_le_mul_of_nonneg_right large hd
      _ = a*(d*g) := by ring
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        have hgq : (0 : ℚ) ≤ g := Nat.cast_nonneg _
        linarith
  · have hgsmall : g ≤ 80 := by
      by_contra! h
      have hgQ : (81 : ℚ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt h
      have he : q/81*81 = q := by ring
      apply large
      rw [← he]
      exact mul_le_mul hu.degree hgQ (by norm_num) ha
    let θ := a*g/q
    have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
    have hc : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
    have hh : (1-θ)*curveUnit g ≤ h := by
      have hf := hu.interpolation g hg hgsmall
      rw [max_eq_right hc] at hf
      exact hf
    calc
      T = θ*T+(1-θ)*T := by ring
      _ ≤ θ*(q*d)+(1-θ)*(curveUnit g*H+g) :=
        add_le_add (mul_le_mul_of_nonneg_left direct hθ)
          (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
      _ = a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g := by
        dsimp only [θ]
        field_simp [hq.ne']; ring
      _ ≤ _ := by
        have hlast : (1-θ)*(g : ℚ) ≤ g := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α := ℚ) g)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (tariff : CurveTariff F) {a h globalCap localCap : ℚ} (hu : RateOK a h)
    (hmin : min globalCap localCap ≤ a) {I : Ideal Ambient} (geom : CurveGeometry I)
    (hglobal : (seedLength I : ℚ) ≤ globalCap) (hlocal : (seedLength I : ℚ) ≤ localCap)
    (hp : seedLength I < p) :
    ((Γ.filter (OnMark F I)).card : ℚ) ≤
      a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
  let T := Γ.filter (OnMark F I)
  let D := seedLength I
  let H := yLength I
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hH : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have ha : 0 ≤ a := (show (0 : ℚ) ≤ ((p+1 : ℕ) : ℚ)/81 by positivity).trans hu.degree
  obtain ⟨f, hf, he, hpos, hd⟩ := K1_14_2_3_1.proof I (seed_slice geom)
  have hdq : (f.totalDegree : ℚ) ≤ D := by exact_mod_cast hd
  by_cases hconst : DefinedOverConstants (seedImage I)
  · obtain ⟨Q, hQ, heQ⟩ := hconst
    have hdeg : f.totalDegree = Q.totalDegree := equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
    obtain ⟨g, hg, hroot, hgD⟩ := projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
    have hgcap : g ≤ D := (Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
    have hp' : Module.finrank SeedField (RootSeedSection (rootImage I)) < p := by
      obtain ⟨_, Q', hQ', hQ'proj, _, hlen, _, _⟩ := hroot
      have heQ' : seedImage I = Ideal.span {MvPolynomial.map constantCoefficients Q'} := hQ'proj
      have hdeg' := equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
      rw [hlen, ← hdeg', hdeg]
      exact hgD.trans_lt hp
    have hdir : (T.card : ℚ) ≤ ((p+1 : ℕ) : ℚ)*(Q.totalDegree : ℚ) := by
      have hcount := direct_count F hf.ne_zero he (hd.trans_lt hp)
      rw [hdeg] at hcount
      exact_mod_cast hcount
    have htar (hgi : g ≤ 80) : (T.card : ℚ) ≤ curveUnit g * H + g :=
      tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
        (fun _ hz => on_root (Finset.mem_filter.mp hz).2)
    have hfirst := interpolate g a h Q.totalDegree H T.card hg hH
      (Nat.cast_nonneg _) hu hdir htar
    have hgDq : (Q.totalDegree : ℚ)*g ≤ D := by exact_mod_cast hgD
    have hgcapq : (g : ℚ) ≤ D := by exact_mod_cast hgcap
    exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
      hgcapq)
  · have hmov := moving_graph_count p f hf (he ▸ hconst)
      (T.image M.label) (mark_graph F he)
    rw [translated_card] at hmov
    have hcard : (T.card : ℚ) ≤ (f.totalDegree : ℚ)^2 := by exact_mod_cast hmov
    have hd0 : (0 : ℚ) ≤ f.totalDegree := Nat.cast_nonneg _
    have har : (f.totalDegree : ℚ) ≤ a :=
      (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
    calc
      _ ≤ (f.totalDegree : ℚ)^2 := hcard
      _ ≤ a*D := by rw [pow_two]; exact mul_le_mul har hdq hd0 ha
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        linarith
theorem rated_curve_count {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (tariff : CurveTariff F)
    {a h globalCap : ℚ} (hu : RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  have hsum : ∑ I ∈ C.curves, seedLength I = C.cost 0 := rfl
  have hsumH : ∑ I ∈ C.curves, yLength I = C.cost 1 := rfl
  have hcount (I : Ideal Ambient) (hI : I ∈ C.curves) :
      ((Γ.filter (OnMark F I)).card : ℚ) ≤
        a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
    have hn : seedLength I ≤ C.cost 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
    have hq : (seedLength I : ℚ) ≤ (C.cost 0 : ℚ) := by exact_mod_cast hn
    exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
  calc
    _ ≤ ∑ I ∈ C.curves, ((Γ.filter (OnMark F I)).card : ℚ) := union_card_le _ _
    _ ≤ ∑ I ∈ C.curves, (a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I) :=
      Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsumH]

end Lower6960.Mid6971RescueGeometry

end
end Merged_R6960RescueGeometryRates
end Z6969Source2534

-- Source: Research6969.FarRescueInvoice
section Z6969Source2535
set_option autoImplicit true
set_option Elab.async false


noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.Mid6971RescueGeometry
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open scoped Classical BigOperators

def degreeRates : List (List ℕ) :=
  [[250703355, 257411712, 209004978, 192250090, 151344180, 146945269, 129133574, 108902784, 133169153, 98027804, 107178122, 90561210, 111399090, 159856701, 155401324, 198768055, 150749576], [250703355, 257411712, 209004978, 192250090, 151344180, 146945269, 129133574, 108902784, 133169153, 98027804, 102814332, 87000554, 107157326, 154005122, 149641067, 191596945, 150749576], [250703355, 257411712, 209004978, 192250090, 151344180, 146945269, 129133574, 108902784, 133169153, 98027804, 97959228, 82217852, 103210618, 149781012, 144393038, 187541220, 150749576], [250703355, 257411712, 209004978, 192250090, 151344180, 146945269, 129133574, 108902784, 133169153, 98027804, 88312895, 79543745, 98079150, 149905130, 145594273, 194227079, 257834722]]

def heightRates : List (List ℕ) :=
  [[1781952, 1739558, 2205337, 2426099, 3143280, 3233627, 3716037, 4467010, 3606738, 4988040, 4540968, 5419337, 4359961, 2968444, 3059952, 2329007, 3155492], [1781952, 1739558, 2205337, 2426099, 3143280, 3233627, 3716037, 4467010, 3606738, 4988040, 4738487, 5641141, 4541860, 3088628, 3178259, 2435829, 3155492], [1781952, 1739558, 2205337, 2426099, 3143280, 3233627, 3716037, 4467010, 3606738, 4988040, 4991615, 5991597, 4717826, 3175385, 3302751, 2496243, 3155492], [1781952, 1739558, 2205337, 2426099, 3143280, 3233627, 3716037, 4467010, 3606738, 4988040, 5559391, 6198039, 4985363, 3172836, 3270217, 2396650, 1736885]]

def degreeRate (rect : Fin 4) (i : ℕ) : ℕ := (degreeRates.getD rect.val []).getD i 0

def heightRate (rect : Fin 4) (i : ℕ) : ℕ := (heightRates.getD rect.val []).getD i 0

private def heightTerms (a : ℕ) : List ℚ :=
  (List.range 80).map (fun i : ℕ =>
    let g := i+1
    max 0 (1-(a : ℚ)*(g : ℚ)/((p+1 : ℕ) : ℚ))*curveUnit g)

def heightBound (a : ℕ) : ℚ := (heightTerms a).foldr max 0

private theorem le_max_fold {q : ℚ} {terms : List ℚ} (mem : q∈terms) :
    q ≤ terms.foldr max 0 := by
  induction terms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem height_spec (a g : ℕ) (pos : 0<g) (small : g≤80) :
    max 0 (1-(a : ℚ)*g/((p+1 : ℕ) : ℚ))*curveUnit g≤heightBound a := by
  apply le_max_fold
  unfold heightTerms
  apply List.mem_map.mpr
  refine ⟨g-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1≤g)]

private theorem checked_rates (rect : Fin 4) (i : Fin 17) :
    ((p+1 : ℕ) : ℚ)/81 ≤ (degreeRate rect i.val : ℚ) ∧
    min (seedLimit rect) (dotQ (cutWeight rect 0 i.val) (history rect i.val)) ≤ (degreeRate rect i.val : ℚ) ∧
    heightBound (degreeRate rect i.val) ≤ (heightRate rect i.val : ℚ) := by
  fin_cases rect <;> fin_cases i <;> decide +kernel

theorem rate_spec (rect : Fin 4) {i : ℕ} (hi : i<17) :
    RateOK (degreeRate rect i) (heightRate rect i) ∧
      min (seedLimit rect) (dotQ (cutWeight rect 0 i) (history rect i)) ≤ degreeRate rect i := by
  obtain ⟨base,degree,height⟩ := checked_rates rect ⟨i,hi⟩
  exact ⟨⟨base,Nat.cast_nonneg _,fun g hp hg=>(height_spec _ g hp hg).trans height⟩,degree⟩

def lambda : ℚ := ((262144 : ℚ)/179720)*endpointDegree

def mu : ℚ := ((262144-endpointDegree : ℕ) : ℚ)/(179720-endpointDegree : ℕ)

def rankB (rect : Fin 4) : ℕ := initialCap rect 2+2

def rankJ (rect : Fin 4) : ℕ := initialCap rect 1+1

def tau : ℚ := 49/100

def pivot (rect : Fin 4) : ℚ := min (47843/5) (tau*rankB rect)

def rankWeight (rect : Fin 4) : Mass :=
  ![0,4*lambda*rankB rect*tau+mu-4*lambda*pivot rect,
    4*lambda*rankJ rect*(1-tau)+rankB rect,0]

def rankRound (rect : Fin 4) : ℚ :=
  rankWeight rect 1+2*rankWeight rect 2+2*lambda*pivot rect^2+1

def lossWeight (rect : Fin 4) (i : ℕ) : Mass :=
  fun k=>(degreeRate rect i : ℚ)*cutWeight rect 0 i k+(heightRate rect i : ℚ)*cutWeight rect 1 i k

def lossLimit (rect : Fin 4) : ℚ :=
  weightedBill 18 (beforeCuts (rankWeight rect) (lossWeight rect))
    (beforeCuts (initialMass rect) (history rect))+seedLimit rect+rankRound rect

def rescueFee (rect : Fin 4) : ℕ :=
  (lossLimit rect).ceil.toNat+(pointLimit rect).ceil.toNat+initialSeedLimit rect+initialCap rect 0

theorem rescue_fee_bound (rect : Fin 4) : rescueFee rect ≤ 119960000000000000 := by
  fin_cases rect <;> decide +kernel




theorem rank_guard (rect : Fin 4) :
    rankB rect < p ∧ 0≤rankWeight rect 1 ∧ 0≤rankWeight rect 2 := by
  fin_cases rect <;> decide +kernel


end Lower6960.Mid6971RescueGeometry
end
end Z6969Source2535

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinTerminal. -/
section PackedOriginalSource


-- Source: Research6970.FarTerminalArithmetic
section Z6969Source2531
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.Mid6971TerminalArithmetic
abbrev agreement : ℕ := 179720
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)
structure RectArgs where
  U : Fin 2 → ℕ
  order : Fin 2 → ℕ
abbrev RectArgs.slots (v : RectArgs) (r : ℕ) := KoalaRect.rectSlots v.U v.order r
def RectArgs.Fits (v : RectArgs) (r : ℕ) : Prop :=
  r * v.order 0 ≤ v.U 0 ∧ r * v.order 1 ≤ v.U 1
theorem slots_eq_zero (v : RectArgs) (a : ℕ) (ha : ¬ v.Fits a) : v.slots a = 0 := by
  unfold RectArgs.Fits at ha
  unfold RectArgs.slots KoalaRect.rectSlots
  by_cases h₀ : a * v.order 0 ≤ v.U 0
  · have h₁ : v.U 1 + 1 ≤ a * v.order 1 := by omega
    rw [Nat.sub_eq_zero_of_le h₁, mul_zero]
  · have h₀' : v.U 0 + 1 ≤ a * v.order 0 := by omega
    rw [Nat.sub_eq_zero_of_le h₀', zero_mul]
def seedEnd (s : Shape) (v : RectArgs) (d R : ℕ) : ℕ :=
  P1_7_6.seedEnd {s with U := v.U 1} (v.order 1) d
    (P1_7_6.seedEnd {s with U := v.U 0} (v.order 0) d R)
open P1_7_6 (lt_seedEnd) in
theorem lt_rectEnd (s : Shape) (v : RectArgs) (d R a : ℕ) :
    a < seedEnd s v d R ↔ a < R ∧ v.Fits (a+d) := by
  unfold seedEnd RectArgs.Fits
  rw [lt_seedEnd, lt_seedEnd]
  tauto
def orderEnd (s : Shape) (E : ℕ) (v : RectArgs) : ℕ :=
  seedEnd s v 0 (s.B/E+1)
theorem orderEnd_pos (s : Shape) (E : ℕ) (v : RectArgs) : 0 < orderEnd s E v :=
  (lt_rectEnd s v 0 (s.B/E+1) 0).mpr ⟨Nat.succ_pos _, by simp [RectArgs.Fits]⟩
def seedQuad (_ : Shape) (v : RectArgs) (d : ℕ) : Quad :=
  let x : ℤ := (v.U 0 : ℤ) + 1 - d * (v.order 0 : ℤ)
  let y : ℤ := (v.U 1 : ℤ) + 1 - d * (v.order 1 : ℤ)
  Quad.ofLines (2*x) (-2*(v.order 0 : ℤ)) y (-(v.order 1 : ℤ))
theorem seedQuad_eq (s : Shape) (v : RectArgs) (d a : ℕ) (ha : v.Fits (a+d)) :
    (seedQuad s v d).eval a = 2*(v.slots (a+d) : ℤ) := by
  have h₀ : (a+d)*v.order 0 ≤ v.U 0 + 1 := ha.1.trans (Nat.le_succ _)
  have h₁ : (a+d)*v.order 1 ≤ v.U 1 + 1 := ha.2.trans (Nat.le_succ _)
  simp only [seedQuad, Quad.eval_ofLines, RectArgs.slots, KoalaRect.rectSlots, Nat.cast_mul,
    Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_add, Nat.cast_one]
  ring
def scaledDebit (v : RectArgs) (N P h : ℕ) : ℤ :=
  240*(KoalaRect.rectDebit h N P v.U : ℤ)
def width (s : Shape) (h q j t : ℕ) : ℤ :=
  (s.m*agreement : ℕ)+(j : ℤ)-(131071-(h : ℤ))*q-2*(h : ℤ)*t
def surplus (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) : ℤ :=
  (rectGain agreement h b.shape E v.U v.order : ℤ) - (rectDebit h b.nodeRows b.poleMoment v.U : ℤ)
def colEnd (s : Shape) (h t : ℕ) : ℕ :=
  linearEnd (2*h*t) (131071-h) (s.m*agreement) (s.B+1)
def edgeShift (s : Shape) (h t : ℕ) : ℕ :=
  2*h*t + (131071-h)*colEnd s h t + 1 - s.m*agreement
def innerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  min (t+1-edgeShift s h t)
    (linearEnd (yStart E d t) (E-1) (colEnd s h t+1) (seedEnd s v d R))
def widthOrigin (s : Shape) (h t : ℕ) : ℤ :=
  (s.m*agreement : ℕ) + (t : ℤ) - 2*(h : ℤ)*t
def innerQuad (s : Shape) (h E d t : ℕ) : Quad :=
  let D : ℤ := (131071-h : ℕ)
  let k : ℤ := colEnd s h t
  let l : ℤ := yStart E d t
  let p : ℤ := (E-1 : ℕ)
  P1_7_6.Quad.ofLines (k-l) (-p) (2*widthOrigin s h t-D*(l+k-1)) (-2-D*p)
def outerQuad (s : Shape) (h t : ℕ) : Quad :=
  ⟨2*(widthOrigin s h t-((131071-h : ℕ) : ℤ)*colEnd s h t), -2, 0⟩
def phaseBlock (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let c := seedQuad s v d
  intervalProduct c (innerQuad s h E d t) L (innerEnd s h E v d t R) +
    if colEnd s h t < s.B+1 then
      intervalProduct c (outerQuad s h t) L (outerEnd s h E v d t R)
    else 0
def blockSurplus (s : Shape) (N P h E : ℕ) (v : RectArgs) : ℤ :=
  (∑ t ∈ range (s.J+orderEnd s E v), (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) -
    scaledDebit v N P h
def BlockChecks (s : Shape) (N P h E : ℕ) (v : RectArgs) : Prop :=
  0 < blockSurplus s N P h E v ∧ blockSurplus s N P h E v ≤ blockSurplus s N P (h+1) E v
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
open P1_7_6 (rise_of_convex)
theorem width_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    (↑(s.m * agreement + j - q * (131071-h) - 2*h*t : ℕ) : ℤ) =
      max 0 (width s h q j t) := by
  rw [Nat.sub_sub]
  have hd : (↑(131071-h : ℕ) : ℤ) = 131071 - h := Nat.cast_sub hh
  have he : (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(q*(131071-h)+2*h*t : ℕ) : ℤ) =
      width s h q j t := by
    simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd]
    ring
  generalize s.m*agreement+j = x at *
  generalize q*(131071-h)+2*h*t = y at *
  by_cases hxy : y ≤ x
  · rw [Int.ofNat_sub hxy, he, max_eq_right (by omega)]
  · have hz : x-y = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz, Int.ofNat_zero, max_eq_left (by omega)]
private theorem width_convex (s : Shape) (h q j t : ℕ) :
    max 0 (width s (h+1) q j t) + max 0 (width s (h+1) q j t) ≤
      max 0 (width s h q j t) + max 0 (width s (h+2) q j t) := by
  have hlin : width s (h+1) q j t + width s (h+1) q j t =
      width s h q j t + width s (h+2) q j t := by
    simp only [width, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  by_cases hn : width s (h+1) q j t ≤ 0
  · rw [max_eq_left hn, zero_add]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · rw [max_eq_right (le_of_not_ge hn), hlin]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
private theorem weighted_convex (s : Shape) (h q j t c : ℕ) (hh : h+2 ≤ 131071) :
    let f := fun h => (↑(c * (s.m * agreement + j - q*(131071-h) - 2*h*t) : ℕ) : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  dsimp only
  simp only [Nat.cast_mul, width_cast s h q j t (by omega),
    width_cast s (h+1) q j t (by omega), width_cast s (h+2) q j t hh, ← mul_add]
  exact mul_le_mul_of_nonneg_left (width_convex s h q j t) (Int.natCast_nonneg c)
private theorem gain_convex (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    let f := fun h => (rectGain agreement h s E v.U v.order : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  simp only [rectGain, shapeSum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  let g := (q-j)/E
  let raw := fun k a => s.m*agreement+j-q*(131071-k)-2*k*(j+a)
  let A := fun k => (↑(∑ a ∈ range g, (v.slots a - v.slots (a+1))*raw k a : ℕ) : ℤ)
  let B := fun k => (↑(v.slots g*raw k g : ℕ) : ℤ)
  simp only [Nat.cast_add]
  change A (h+1) + B (h+1) + (A (h+1) + B (h+1)) ≤ A h + B h + (A (h+2) + B (h+2))
  rw [add_add_add_comm (A (h+1)), add_add_add_comm (A h)]
  apply add_le_add
  · simp only [A, Nat.cast_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    exact weighted_convex s h q j (j+a) (v.slots a - v.slots (a+1)) hh
  · exact weighted_convex s h q j (j+(q-j)/E) (v.slots ((q-j)/E)) hh
private theorem debit_affine (h : ℕ) (b : Bank) (v : RectArgs) :
    (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) =
      (rectDebit h b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+2) b.nodeRows b.poleMoment v.U : ℤ) := by
  simp only [rectDebit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring
private theorem surplus_convex (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    surplus (h+1) b E v + surplus (h+1) b E v ≤
      surplus h b E v + surplus (h+2) b E v := by
  have hg := gain_convex b.shape h E v hh
  have hd := debit_affine h b v
  dsimp only at hg
  unfold surplus
  omega
theorem strict_of_first_difference {lo h : ℕ} {b : Bank} {E : ℕ} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071)
    (hpos : 0 < surplus lo b E v) (hrise : surplus lo b E v ≤ surplus (lo+1) b E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  have hmon := rise_of_convex (f := fun h => surplus h b E v)
    (fun n hn => surplus_convex n b E v (by omega)) hl hrise
  have hsur := hpos.trans_le hmon.1
  unfold surplus at hsur
  omega
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)
def phase (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ t ∈ range (s.J + orderEnd s E v), ∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
    (v.slots (a+d) : ℤ) *
      ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)
private theorem position_phases (s : Shape) (h E : ℕ) (v : RectArgs) (q j : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => v.slots a
    let x := s.m*agreement+j-q*(131071-h)
    let g := (q-j)/E
    let f := fun d a => (c (a+d) : ℤ)*max 0 (width s h q j (j+a))
    (↑((∑ a ∈ range g, (c a - c (a+1))*(x-2*h*(j+a))) + c g*(x-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+0) ≤ q then f 0 a else 0) -
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+1) ≤ q then f 1 a else 0) := by
  dsimp only
  let g := (q-j)/E
  let f := fun d a => (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a))
  have step (a : ℕ) : v.slots (a+1) ≤ v.slots a :=
    rectSlots_antitone v.U v.order (by omega)
  have hdiff :
      (↑((∑ a ∈ range g, (v.slots a - v.slots (a+1)) *
          (s.m*agreement+j-q*(131071-h)-2*h*(j+a))) +
        v.slots g*(s.m*agreement+j-q*(131071-h)-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (g+1), f 0 a) - ∑ a ∈ range g, f 1 a := by
    rw [sum_range_succ, Nat.cast_add, Nat.cast_sum]
    rw [show (∑ a ∈ range g, f 0 a) + f 0 g - (∑ a ∈ range g, f 1 a) =
        ((∑ a ∈ range g, f 0 a) - (∑ a ∈ range g, f 1 a)) + f 0 g by ring,
      ← sum_sub_distrib]
    simp only [Nat.cast_mul, width_cast s h _ _ _ hh, f, Nat.add_zero]
    have hs (a : ℕ) :
        (↑(v.slots a - v.slots (a+1) : ℕ) : ℤ) =
          (v.slots a : ℤ) - v.slots (a+1) := Int.ofNat_sub (step a)
    simp only [hs, sub_mul]
  rw [hdiff]
  have hz (d a : ℕ) (ha : orderEnd s E v ≤ a) (hg : a+d ≤ g) : f d a = 0 := by
    have hcap : g ≤ s.B/E := Nat.div_le_div_right (by omega)
    have hab : a < s.B/E+1 := by omega
    have hfit : ¬ v.Fits (a+d) := by
      intro h
      have hmono (i : Fin 2) : (a+0)*v.order i ≤ (a+d)*v.order i :=
        Nat.mul_le_mul_right _ (by omega)
      have hf : v.Fits (a+0) := ⟨(hmono 0).trans h.1, (hmono 1).trans h.2⟩
      exact (not_lt_of_ge ha) ((lt_rectEnd s v 0 (s.B/E+1) a).mpr ⟨hab,hf⟩)
    simp [f, slots_eq_zero v _ hfit]
  have hdiv (a d : ℕ) : j+E*(a+d) ≤ q ↔ a+d ≤ g := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm (a+d) E]
    omega
  rw [sum_range_guard (g+1) _ (fun a ha hb => hz 0 a ha (by omega)),
    sum_range_guard g _ (fun a ha hb => hz 1 a ha (by omega))]
  have hzero (a : ℕ) : j+E*a ≤ q ↔ a ≤ g := by simpa using hdiv a 0
  simp only [hzero, Nat.add_zero, Nat.lt_succ_iff, Nat.add_one_le_iff, f]
private def phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
    if j + E*(a+d) ≤ q then
      (v.slots (a+d) : ℤ) * max 0 (width s h q j (j+a)) else 0
private theorem phaseQ_expand (s : Shape) (h E : ℕ) (v : RectArgs) (d q : ℕ) :
    (∑ j ∈ range (min q s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0) =
    ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0 := by
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hnot
  apply sum_eq_zero
  intro a _
  rw [ite_eq_right (by omega)]
private theorem gain_eq_phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phaseQ s h E v 0 - phaseQ s h E v 1 := by
  unfold rectGain shapeSum phaseQ
  push_cast only [Nat.cast_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← phaseQ_expand s h E v 0 q, ← phaseQ_expand s h E v 1 q, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range, Nat.lt_succ_iff] at hq hj
  exact position_phases s h E v q j hh he hq (hj.trans (min_le_left _ _))
private theorem phaseQ_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : phaseQ s h E v d = phase s h E v d := by
  have hR : orderEnd s E v-1+1 = orderEnd s E v := by
    exact Nat.sub_add_cancel (orderEnd_pos s E v)
  unfold phaseQ phase
  rw [sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  conv_lhs =>
    rw [← hR]
    rw [diagonal]
  rw [Nat.add_assoc, hR]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro a ha
  have hta : t-a+a = t := Nat.sub_add_cancel (by have := (mem_Ico.mp ha).2; omega)
  rw [mul_sum, ← sum_filter]
  have hf : (range (s.B+1)).filter (fun q => t-a+E*(a+d) ≤ q) =
      Ico (t-a+E*(a+d)) (s.B+1) := by
    ext q
    simp only [mem_range, mem_filter, mem_Ico]
    tauto
  rw [hf, hta]
theorem gain_eq_phases (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phase s h E v 0 - phase s h E v 1 := by
  rw [gain_eq_phaseQ s h E v hh he, phaseQ_eq, phaseQ_eq]
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)
private theorem width_eq_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    width s h q j t = (↑(s.m*agreement+j : ℕ) : ℤ) -
      (↑(2*h*t+(131071-h)*q : ℕ) : ℤ) := by
  simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
theorem width_sum (s : Shape) (h t j l : ℕ) (hh : h ≤ 131071) (hj : j ≤ 131071-h) :
    (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
      (∑ q ∈ Ico l (colEnd s h t), width s h q j t) +
        if colEnd s h t < s.B+1 ∧ l ≤ colEnd s h t ∧ edgeShift s h t ≤ j then
          width s h (colEnd s h t) j t else 0 := by
  let k := colEnd s h t
  let D := 131071-h
  have hk (q : ℕ) : q < k ↔ q < s.B+1 ∧ 2*h*t + D*q < s.m*agreement :=
    lt_linearEnd _ _ _ _ _
  have hkB : k ≤ s.B+1 := by
    by_contra! h
    exact (Nat.lt_irrefl _) ((hk (s.B+1)).mp h).1
  have hpos (q : ℕ) (hq : q < k) : 0 ≤ width s h q j t := by
    have hp := ((hk q).mp hq).2
    rw [width_eq_cast s h q j t hh]
    change 2*h*t+D*q < s.m*agreement at hp
    change 0 ≤ (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ)
    omega
  have hsum : (∑ q ∈ Ico l k, max 0 (width s h q j t)) = ∑ q ∈ Ico l k, width s h q j t := by
    apply sum_congr rfl
    intro q hq
    exact max_eq_right (hpos q (mem_Ico.mp hq).2)
  by_cases hb : k < s.B+1
  · have hbase : s.m*agreement ≤ 2*h*t + D*k := by
      by_contra! he
      exact (Nat.lt_irrefl _) ((hk k).mpr ⟨hb,he⟩)
    have hzero (q : ℕ) (hq : k < q) : max 0 (width s h q j t) = 0 := by
      have hm : D*(k+1) ≤ D*q := Nat.mul_le_mul_left D (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      apply max_eq_left
      rw [width_eq_cast s h q j t hh]
      change j ≤ D at hj
      change (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ) ≤ 0
      omega
    have hrestrict :
        (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
          ∑ q ∈ Ico l (k+1), max 0 (width s h q j t) := by
      symm
      apply sum_subset
      · intro q hq
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact mem_Ico.mpr ⟨ha,by omega⟩
      · intro q hq hn
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact hzero q (by
          by_contra! hle
          exact hn (mem_Ico.mpr ⟨ha,by omega⟩))
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [hrestrict]
    by_cases hl : l ≤ k
    · rw [sum_Ico_succ_top hl, hsum]
      simp only [hb, hl, true_and]
      congr 1
      have hsign : 0 < width s h k j t ↔ edgeShift s h t ≤ j := by
        rw [width_eq_cast s h k j t hh]
        change (0 : ℤ) < (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*k : ℕ) : ℤ) ↔
          2*h*t+D*k+1-s.m*agreement ≤ j
        omega
      by_cases hw : edgeShift s h t ≤ j
      · rw [ite_eq_left hw, max_eq_right ((hsign.mpr hw).le)]
      · rw [ite_eq_right hw, max_eq_left (by have := mt hsign.mp hw; omega)]
    · have he : Ico l (k+1) = ∅ := Ico_eq_empty_of_le (by omega)
      have hf : Ico l k = ∅ := Ico_eq_empty_of_le (by omega)
      simp [he,hf,hl]
  · have he : k = s.B+1 := by omega
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [← he, hsum]
    simp
theorem twice_width_interval (s : Shape) (h t j l k : ℕ) (hh : h ≤ 131071)
    (hl : l ≤ k) :
    2 * (∑ q ∈ Ico l k, width s h q j t) =
      ((k : ℤ)-l) * (2*((s.m*agreement : ℕ)+(j : ℤ)-2*(h : ℤ)*t) -
        ((131071-h : ℕ) : ℤ)*((l : ℤ)+k-1)) := by
  rw [sum_Ico_eq_sum_range]
  have hf (a : ℕ) : width s h (l+a) j t =
      width s h l j t + (-((131071-h : ℕ) : ℤ))*(a : ℤ) := by
    simp only [width, Nat.cast_add, Nat.cast_sub hh, Nat.cast_ofNat]
    ring
  simp_rw [hf]
  rw [twice_sum_linear]
  simp only [Nat.cast_sub hl, width, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
private theorem widthOrigin_eq (s : Shape) (h t a q : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    width s h q (t-a) t = widthOrigin s h t - a - ((131071-h : ℕ) : ℤ)*q := by
  simp only [width, widthOrigin, Nat.cast_sub hh, Nat.cast_sub ha, Nat.cast_ofNat]
  ring
private theorem innerQuad_eq (s : Shape) (h E d t a : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (ha : a ≤ t) (hl : t-a+E*(a+d) ≤ colEnd s h t) :
    2*(∑ q ∈ Ico (t-a+E*(a+d)) (colEnd s h t), width s h q (t-a) t) =
      (innerQuad s h E d t).eval a := by
  rw [twice_width_interval s h t (t-a) _ _ hh hl, innerQuad, P1_7_6.Quad.eval_ofLines,
    yStart_eq E d t a he ha]
  simp only [widthOrigin, Nat.cast_sub ha, Nat.cast_add, Nat.cast_mul]
  ring
private theorem outerQuad_eq (s : Shape) (h t a : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    2*width s h (colEnd s h t) (t-a) t = (outerQuad s h t).eval a := by
  rw [widthOrigin_eq s h t a _ hh ha]
  simp only [outerQuad, P1_7_6.Quad.eval]
  ring
theorem phaseBlock_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ)
    (hh : h ≤ 131071) (hj : s.J ≤ 131071-h) (he : 0 < E) :
    240*(∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
      (v.slots (a+d) : ℤ) *
        ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)) =
      phaseBlock s h E v d t := by
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let k := colEnd s h t
  let l := fun a => t-a+E*(a+d)
  let c := fun a => (v.slots (a+d) : ℤ)
  let inner := fun a => ∑ q ∈ Ico (l a) k, width s h q (t-a) t
  let outer := fun a =>
    if k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a then width s h k (t-a) t else 0
  let R₁ := innerEnd s h E v d t R
  let R₂ := outerEnd s h E v d t R
  have ht (a : ℕ) (ha : a < R) : a ≤ t :=
    (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
  have hcore (a : ℕ) : a < R₁ ↔ a < R ∧ v.Fits (a+d) ∧ l a < k := by
    simp only [R₁, innerEnd, lt_linearEnd, lt_rectEnd]
    constructor
    · rintro ⟨⟨ha,hv⟩,hk⟩
      exact ⟨ha,hv,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
    · rintro ⟨ha,hv,hk⟩
      exact ⟨⟨ha,hv⟩,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
  have hedge (a : ℕ) :
      a < R₂ ↔ a < R ∧ v.Fits (a+d) ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a := by
    simp only [R₂, outerEnd, lt_min_iff, lt_linearEnd, lt_rectEnd]
    constructor
    · rintro ⟨hs,⟨ha,hv⟩,hk⟩
      refine ⟨ha,hv,?_,by omega⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
    · rintro ⟨ha,hv,hk,hs⟩
      refine ⟨by have := ht a ha; omega,⟨ha,hv⟩,?_⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
  have hw (a : ℕ) (ha : a ∈ Ico L R) :
      (∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) = inner a + outer a := by
    obtain ⟨ha₀,_⟩ := mem_Ico.mp ha
    exact width_sum s h t (t-a) (l a) hh ((by dsimp [L] at ha₀; omega : t-a ≤ s.J).trans hj)
  have hsplit :
      (∑ a ∈ Ico L R, c a * ∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) =
        (∑ a ∈ Ico L R, c a * inner a) + (∑ a ∈ Ico L R, c a * outer a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a ha => by rw [hw a ha, mul_add])
  have normalize (x y : ℤ) : 4*(x*y) = (2*x)*(2*y) := by ring
  have hi :
      4*(∑ a ∈ Ico L R, c a * inner a) =
        ∑ a ∈ Ico L R₁, (seedQuad s v d).eval a * (innerQuad s h E d t).eval a := by
    rw [mul_sum]
    apply sum_clipped (fun a ha => ((hcore a).mp ha).1)
    · intro a ha hn
      have haR := (mem_Ico.mp ha).2
      by_cases hv : v.Fits (a+d)
      · have hl : k ≤ l a := by
          by_contra! hl
          exact (Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
        simp [inner, Ico_eq_empty_of_le hl]
      · simp [c, slots_eq_zero v _ hv]
    · intro a ha
      obtain ⟨haR,hv,hl⟩ := (hcore a).mp (mem_Ico.mp ha).2
      rw [normalize, seedQuad_eq s v d a hv, ← innerQuad_eq s h E d t a hh he (ht a haR) hl.le]
  have ho :
      240*(∑ a ∈ Ico L R, c a * outer a) =
        if k < s.B+1 then intervalProduct (seedQuad s v d) (outerQuad s h t) L R₂ else 0 := by
    by_cases hk : k < s.B+1
    · rw [ite_eq_left hk, ← intervalProduct_eq, show (240 : ℤ) = 60*4 by decide, mul_assoc, mul_sum]
      congr 1
      apply sum_clipped (fun a ha => ((hedge a).mp ha).1)
      · intro a ha hn
        have haR := (mem_Ico.mp ha).2
        by_cases hv : v.Fits (a+d)
        · have hbound : ¬(k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a) :=
            fun ⟨_,hl,hs⟩ => (Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
          simp only [outer, ite_eq_right hbound, mul_zero]
        · simp [c, slots_eq_zero v _ hv]
      · intro a ha
        obtain ⟨haR,hv,hl,hs⟩ := (hedge a).mp (mem_Ico.mp ha).2
        rw [normalize, seedQuad_eq s v d a hv, ← outerQuad_eq s h t a hh (ht a haR)]
        simp only [outer, hk, hl, hs, and_self, ite_true]
        rfl
    · simp [outer, hk]
  change _ = intervalProduct _ _ L R₁ + if k < s.B+1 then intervalProduct _ _ L R₂ else 0
  rw [hsplit, mul_add, ho, ← intervalProduct_eq (seedQuad s v d) (innerQuad s h E d t), ← hi]
  ring
theorem blockSurplus_eq (b : HighCore82258.Bank) (h E : ℕ) (v : RectArgs)
    (hh : h ≤ 131071) (hj : b.shape.J ≤ 131071-h) (he : 0 < E) :
    blockSurplus b.shape b.nodeRows b.poleMoment h E v = 240*surplus h b E v := by
  unfold blockSurplus scaledDebit surplus
  rw [gain_eq_phases b.shape h E v hh he, mul_sub]
  congr 1
  unfold phase
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [phaseBlock_eq _ _ _ _ _ _ hh hj he, phaseBlock_eq _ _ _ _ _ _ hh hj he]
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
def bankCore (s : Shape) (h E : ℕ) (v : RectArgs) (d k : ℕ) : Core :=
  let D : ℤ := (131071-h : ℕ)
  let p : ℤ := (E-1 : ℕ)
  let w : ℤ := (E*d : ℕ)
  ⟨k,E*d,E-1,seedEnd s v d (orderEnd s E v),seedQuad s v d,
    ⟨(k : ℤ)-w,-p⟩, ⟨2*(s.m*agreement : ℕ)-D*(w+k-1),-2-D*p⟩,
    2-4*(h : ℤ)-D⟩
def outerPart (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  if colEnd s h t < s.B+1 then
    intervalProduct (seedQuad s v d) (outerQuad s h t) (t-s.J)
      (outerEnd s h E v d t (min t (orderEnd s E v-1)+1))
  else 0
private theorem diagonal_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t k : ℕ) (hk : colEnd s h t = k) :
    phaseBlock s h E v d t = 60*diagonalCore (bankCore s h E v d k) s.J t + outerPart s h E v d t := by
  let C := bankCore s h E v d k
  let R := min t (orderEnd s E v-1)+1
  change intervalProduct (seedQuad s v d) (innerQuad s h E d t) (t-s.J)
      (innerEnd s h E v d t R) + outerPart s h E v d t =
    60*diagonalCore C s.J t + outerPart s h E v d t
  rw [← intervalProduct_eq, diagonalCore, ← sum_filter]
  congr 2
  have hmem : Ico (t-s.J) (innerEnd s h E v d t R) =
      (range C.cap).filter (fun a => a ≤ t ∧ t < a+(s.J+1) ∧ t+(C.offset+C.step*a) < C.column) := by
    have hend := orderEnd_pos s E v
    have hp (a : ℕ) : a < R ↔ a ≤ t ∧ a < orderEnd s E v := by
      dsimp [R]
      omega
    ext a
    simp only [mem_Ico, mem_filter, mem_range, C, bankCore, innerEnd, lt_linearEnd, lt_rectEnd,
      hk, yStart]
    rw [hp]
    constructor
    · rintro ⟨hla,⟨⟨hat,haord⟩,hfit⟩,hcol⟩
      exact ⟨⟨haord,hfit⟩,hat,by omega,by omega⟩
    · rintro ⟨⟨haord,hfit⟩,hat,htj,hcol⟩
      exact ⟨by omega,⟨⟨hat,haord⟩,hfit⟩,by omega⟩
  apply sum_congr hmem
  intro a _
  have ht : (innerQuad s h E d t).eval a = C.term a t := by
    simp only [C, bankCore, Core.term, P1_7_6_4.Line.at, innerQuad, hk, P1_7_6.Quad.eval_ofLines,
      widthOrigin, yStart, Nat.cast_add]
    ring
  rw [ht]
  rfl
private theorem colEnd_lt (s : Shape) (h t q : ℕ) :
    q < colEnd s h t ↔ q < s.B+1 ∧ 2*h*t+(131071-h)*q < s.m*agreement :=
  lt_linearEnd _ _ _ _ _
private theorem outer_sum (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    (∑ t ∈ Ico l r, outerPart s h E v d t) = if l < r then outerPart s h E v d l else 0 := by
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    have hkl := hk l (mem_Ico.mpr ⟨le_rfl,hl⟩)
    apply sum_eq_single l
    · intro t ht hne
      have hat : l+1 ≤ t := by have := (mem_Ico.mp ht).1; omega
      have hkt := hk t ht
      unfold outerPart
      rw [hkt]
      split
      next hb =>
        have htop : s.m*agreement ≤ 2*h*l+(131071-h)*k := by
          by_contra! hpos
          exact (Nat.lt_irrefl _) (hkl ▸ (colEnd_lt s h l k).mpr ⟨hb,hpos⟩)
        have hstep := Nat.mul_le_mul_left (2*h) hat
        rw [Nat.mul_add, Nat.mul_one] at hstep
        have he : s.J < edgeShift s h t := by unfold edgeShift; rw [hkt]; omega
        have hz : outerEnd s h E v d t (min t (orderEnd s E v-1)+1) ≤ t-s.J :=
          (min_le_left _ _).trans (by omega)
        exact ite_eq_right (not_lt_of_ge hz)
      next => rfl
    · exact fun h => (h (mem_Ico.mpr ⟨le_rfl,hl⟩)).elim
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
def groupValue (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) : ℤ :=
  if l < r then
    let C := bankCore s h E v d k
    corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l
  else 0
theorem groupValue_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    groupValue s h E v d l r k = 6*(∑ t ∈ Ico l r, phaseBlock s h E v d t) := by
  unfold groupValue
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    let C := bankCore s h E v d k
    change corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l = _
    have hs : (∑ t ∈ Ico l r, phaseBlock s h E v d t) =
        ∑ t ∈ Ico l r, (60*diagonalCore C s.J t + outerPart s h E v d t) :=
      sum_congr rfl fun t ht => diagonal_eq s h E v d t k (hk t ht)
    rw [hs, sum_add_distrib, ← mul_sum, outer_sum s h E v d l r k hJ hk, ite_eq_left hl]
    simp only [corePrefix, Core.prefix_eq, diagonalCore]
    rw [sum_Ico_eq_sub _ hl.le]
    ring
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)
def boundary (s : Shape) (h n i : ℕ) : ℕ :=
  if i = 0 then 0
  else linearEnd ((131071-h)*(s.B+1-i)) (2*h) (s.m*agreement) n
private theorem lt_boundary (s : Shape) (h n i t : ℕ) (hi : 0 < i) (hB : i ≤ s.B+1) :
    t < boundary s h n i ↔ t < n ∧ s.B+1-i < colEnd s h t := by
  have hb : s.B+1-i < s.B+1 := by omega
  simp only [boundary, ite_eq_right (Nat.ne_of_gt hi), colEnd, lt_linearEnd, hb, true_and, add_comm]
private theorem boundary_step (s : Shape) (h n i : ℕ) (hi : i+1 ≤ s.B+1) :
    boundary s h n i ≤ boundary s h n (i+1) := by
  by_cases hz : i = 0
  · simp [hz,boundary]
  by_contra! hn
  let t := boundary s h n (i+1)
  obtain ⟨ht,hk⟩ := (lt_boundary s h n i t (by omega) (by omega)).mp hn
  exact (Nat.lt_irrefl _) ((lt_boundary s h n (i+1) t (by omega) hi).mpr ⟨ht,by omega⟩)
private theorem group_column (s : Shape) (h n i t : ℕ) (hi : i+1 ≤ s.B+1)
    (ht : t ∈ Ico (boundary s h n i) (boundary s h n (i+1))) :
    colEnd s h t = s.B+1-i := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  obtain ⟨htn,hq⟩ := (lt_boundary s h n (i+1) t (by omega) hi).mp hr
  have hu : colEnd s h t ≤ s.B+1-i := by
    by_contra! hh
    by_cases hz : i = 0
    · subst i
      have he : s.B+1 < colEnd s h t := by simpa using hh
      exact (Nat.lt_irrefl _) ((lt_linearEnd _ _ _ _ _).mp he).1
    · exact (not_lt_of_ge hl) ((lt_boundary s h n i t (by omega) (by omega)).mpr ⟨htn,hh⟩)
  omega
private theorem sum_groups (s : Shape) (h n count : ℕ) (hc : count ≤ s.B+1) (f : ℕ → ℤ) :
    (∑ i ∈ range count, ∑ t ∈ Ico (boundary s h n i) (boundary s h n (i+1)), f t) =
      ∑ t ∈ range (boundary s h n count), f t := by
  induction count with
  | zero => simp [boundary]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega : i ≤ s.B+1), sum_range_add_sum_Ico f (boundary_step s h n i hc)]
def runValue (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : ℤ :=
  let l := boundary s h n i
  let r := boundary s h n (i+1)
  let k := s.B+1-i
  groupValue s h E v 0 l r k - groupValue s h E v 1 l r k
def runRow (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : Row :=
  ⟨true,runValue s h E v n i,runValue s (h+1) E v n i⟩
private theorem run_sum (s : Shape) (h E : ℕ) (v : RectArgs) (n count : ℕ) (hc : count ≤ s.B+1)
    (hJ : s.J < 2*h) (hb : boundary s h n count = n) :
    (∑ i ∈ range count, runValue s h E v n i) =
      6*(∑ t ∈ range n, (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) := by
  conv_rhs => rw [← hb, ← sum_groups s h n count hc, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hc' : i+1 ≤ s.B+1 := Nat.le_trans (mem_range.mp hi) hc
  have hk := fun t ht => group_column s h n i t hc' ht
  rw [runValue, groupValue_eq _ _ _ _ _ _ _ _ hJ hk,
    groupValue_eq _ _ _ _ _ _ _ _ hJ hk, sum_sub_distrib]
  ring
theorem checks_of_runs (s : Shape) (N P h E : ℕ) (v : RectArgs) (n count : ℕ) (left next cost costNext : ℤ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : scan (runRow s h E v n) 0 count = ⟨true,left,next⟩)
    (hl : 6*scaledDebit v N P h = cost) (hr : 6*scaledDebit v N P (h+1) = costNext)
    (hp : cost < left) (hd : left+costNext ≤ next+cost) :
    BlockChecks s N P h E v := by
  have hbase := scan_sum (runRow s h E v n) 0 count false
  have hnext := scan_sum (runRow s h E v n) 0 count true
  rw [hs] at hbase hnext
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, runRow] at hbase hnext
  rw [run_sum s h E v n count hc hJ hb] at hbase
  rw [run_sum s (h+1) E v n count hc (by omega) hbNext] at hnext
  unfold BlockChecks blockSurplus
  rw [hn]
  omega
end Lower6960.Mid6971TerminalArithmetic
end
section
namespace Lower6960.Mid6971TerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan joinRows)











end Lower6960.Mid6971TerminalArithmetic
end
namespace Lower6960.Mid6971TerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectGain rectDebit)
theorem strict_of_checks {lo h E : ℕ} {b : Bank} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071) (hf : lo+1 ≤ 131071)
    (hj : b.shape.J ≤ 131071 - (lo+1)) (he : 0 < E)
    (hc : BlockChecks b.shape b.nodeRows b.poleMoment lo E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  unfold BlockChecks at hc
  rw [blockSurplus_eq b lo E v (by omega) (by omega) he,
    blockSurplus_eq b (lo+1) E v hf hj he] at hc
  exact strict_of_first_difference hl hh (by omega) (by omega)
end Lower6960.Mid6971TerminalArithmetic
end Z6969Source2531

-- Source: Research6969.FarTerminalChecks
section Z6969Source2532
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.Mid6971Terminal
open Mid6971TerminalArithmetic
abbrev terminalBank:=TerminalReceipts.terminalBank
theorem bank_checked:P3_7_1.BankOK terminalBank:=TerminalReceipts.bank_checked
def witness : ℕ → RectArgs
  | 1 => ⟨![669401,79377],![0,1118]⟩
  | 2 => ⟨![669685,79093],![0,1114]⟩
  | 3 => ⟨![668931,79847],![0,1109]⟩
  | 4 => ⟨![669291,79487],![0,1104]⟩
  | 5 => ⟨![668552,80226],![0,1099]⟩
  | 6 => ⟨![668917,79861],![0,1094]⟩
  | 7 => ⟨![668193,80585],![0,1089]⟩
  | 8 => ⟨![668563,80215],![0,1084]⟩
  | 9 => ⟨![667854,80924],![0,1079]⟩
  | 10 => ⟨![668304,80474],![0,1073]⟩
  | 11 => ⟨![667611,81167],![0,1068]⟩
  | 12 => ⟨![666928,81850],![0,1063]⟩
  | 13 => ⟨![667390,81388],![0,1057]⟩
  | 14 => ⟨![666723,82055],![0,1052]⟩
  | 15 => ⟨![666145,82633],![0,1046]⟩
  | 16 => ⟨![666619,82159],![0,1040]⟩
  | 17 => ⟨![666059,82719],![0,1034]⟩
  | 18 => ⟨![665511,83267],![0,1028]⟩
  | 19 => ⟨![664975,83803],![0,1022]⟩
  | 20 => ⟨![665388,83390],![0,1016]⟩
  | 21 => ⟨![664949,83829],![0,1010]⟩
  | 22 => ⟨![664443,84335],![0,1004]⟩
  | 23 => ⟨![664034,84744],![0,997]⟩
  | 24 => ⟨![663639,85139],![0,990]⟩
  | 25 => ⟨![663171,85607],![0,984]⟩
  | 26 => ⟨![662803,85975],![0,977]⟩
  | 27 => ⟨![661569,87209],![0,969]⟩
  | 28 => ⟨![661237,87541],![0,962]⟩
  | 29 => ⟨![661011,87767],![0,954]⟩
  | 30 => ⟨![659761,89017],![0,947]⟩
  | 31 => ⟨![659430,89348],![0,939]⟩
  | 32 => ⟨![658569,90209],![0,930]⟩
  | 33 => ⟨![657600,91178],![0,921]⟩
  | 34 => ⟨![656667,92111],![0,912]⟩
  | 35 => ⟨![654867,93911],![0,903]⟩
  | 36 => ⟨![653228,95550],![0,893]⟩
  | 37 => ⟨![651759,97019],![0,882]⟩
  | 38 => ⟨![648729,100049],![0,870]⟩
  | 39 => ⟨![645082,103696],![0,857]⟩
  | 40 => ⟨![636085,112693],![0,841]⟩
  | 41 => ⟨![570818,177960],![0,808]⟩
  | 42 => ⟨![510070,238708],![0,733]⟩
  | 43 => ⟨![467308,281470],![0,627]⟩
  | 44 => ⟨![435126,313652],![0,495]⟩
  | 45 => ⟨![409774,339004],![0,340]⟩
  | 46 => ⟨![389312,359466],![0,166]⟩
  | 47 => ⟨![374389,374389],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩

private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 1 (witness 1) := by
  apply checks_of_runs _ _ _ _ _ _ 1400 50 206224643079741871259656750080 206225844583047405072227331840 206224632394628598492103756800 206224677730312314026619052800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 2 (witness 2) := by
  apply checks_of_runs _ _ _ _ _ _ 1400 50 205574428320146250652831749120 205575626203044225540312533760 205574347004156498411219635200 205574392339840213945734931200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 3 (witness 3) := by
  apply checks_of_runs _ _ _ _ _ _ 1401 50 207299501232907231771531032960 207300708778522506170988159360 207299434321581380642079820800 207299479657265096176595116800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 4 (witness 4) := by
  apply checks_of_runs _ _ _ _ _ _ 1401 50 206476391508097375312435906560 206477594432381497941513308160 206476335385663532971656268800 206476380721347248506171564800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 5 (witness 5) := by
  apply checks_of_runs _ _ _ _ _ _ 1402 50 208164939304782204447406462080 208166151690374690432969475840 208164888188027965890954316800 208164933523711681425469612800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 6 (witness 6) := by
  apply checks_of_runs _ _ _ _ _ _ 1402 50 207331474549221900639397946880 207332682259559571906900157440 207331423414799055883404364800 207331468750482771417919660800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 7 (witness 7) := by
  apply checks_of_runs _ _ _ _ _ _ 1403 50 208983701645509077230233593600 208984918617712245237184581120 208983643985994997730863795200 208983689321678713265379091200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 8 (witness 8) := by
  apply checks_of_runs _ _ _ _ _ _ 1403 50 208139853654695574912861849600 208141065897561024972970936320 208139785175955609539537587200 208139830511639325074052883200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 9 (witness 9) := by
  apply checks_of_runs _ _ _ _ _ _ 1404 50 209755957443115655317338403200 209757178750314656067588072000 209755868817880665250346880000 209755914153564380784862176000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 10 (witness 10) := by
  apply checks_of_runs _ _ _ _ _ _ 1404 50 208730612196909564322946774400 208731827724216096882421224000 208730597857069660802398080000 208730643192753376336913376000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 11 (witness 11) := by
  apply checks_of_runs _ _ _ _ _ _ 1405 50 210308911741571959854466030080 210310136126911845988774525440 210308861936236884246463564800 210308907271920599780978860800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 12 (witness 12) := by
  apply checks_of_runs _ _ _ _ _ _ 1406 50 211860793463300697457244759040 211862026559101744883805834240 211860706234106689870326451200 211860751569790405404841747200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 13 (witness 13) := by
  apply checks_of_runs _ _ _ _ _ _ 1406 50 210811429594368459160312458240 210812656785022171177390794240 210811392077540645925513907200 210811437413224361460029203200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 14 (witness 14) := by
  apply checks_of_runs _ _ _ _ _ _ 1407 50 212325874685006106102688465920 212327110383345675500883010560 212325780621105055470938803200 212325825956788771005454099200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 15 (witness 15) := by
  apply checks_of_runs _ _ _ _ _ _ 1408 50 213635366042230146624144537600 213636609063126056550527665920 213635308044045561756347059200 213635353379729277290862355200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 16 (witness 16) := by
  apply checks_of_runs _ _ _ _ _ _ 1408 50 212561628575688527335649280000 212562865564031251904933376000 212561596146051217510381440000 212561641481734933044896736000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 17 (witness 17) := by
  apply checks_of_runs _ _ _ _ _ _ 1409 50 213829947363361069997295494400 213831191451375814599977760000 213829929724729512002336640000 213829975060413227536851936000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 18 (witness 18) := by
  apply checks_of_runs _ _ _ _ _ _ 1410 50 215068740160281129153871073280 215069991185217304451985776640 215068729529355500340446284800 215068774865039215874961580800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 19 (witness 19) := by
  apply checks_of_runs _ _ _ _ _ _ 1411 50 216278161486466456995347824640 216279419287007272411116195840 216278148605245406960118451200 216278193940929122494633747200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 20 (witness 20) := by
  apply checks_of_runs _ _ _ _ _ _ 1412 50 215346487252198785550612732800 215347739831262871083178303680 215346461174243066271984307200 215346506509926781806499603200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 21 (witness 21) := by
  apply checks_of_runs _ _ _ _ _ _ 1412 50 216336812296388828252345280000 216338070432788606962614240000 216336757777662953321412480000 216336803113346668855927776000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 22 (witness 22) := by
  apply checks_of_runs _ _ _ _ _ _ 1413 50 217476433538821556497833177600 217477698073862594365918609920 217476338275852662771247795200 217476383611536378305763091200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 23 (witness 23) := by
  apply checks_of_runs _ _ _ _ _ _ 1414 50 218396057371656423268462675200 218397327037421783819099328000 218396010028157141012461440000 218396055363840856546976736000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 24 (witness 24) := by
  apply checks_of_runs _ _ _ _ _ _ 1415 50 219282983038393735144514688000 219284257656711510469413504000 219282969717244202335090560000 219283015052927917869605856000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 25 (witness 25) := by
  apply checks_of_runs _ _ _ _ _ _ 1416 50 220332380033990089927758274560 220333660561446030094164572160 220332281918851827354633292800 220332327254535542889148588800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 26 (witness 26) := by
  apply checks_of_runs _ _ _ _ _ _ 1417 50 221156285185905773900335758720 221157570324626282595857304960 221156188780125153411164851200 221156234115808868945680147200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 27 (witness 27) := by
  apply checks_of_runs _ _ _ _ _ _ 1419 50 223911306672673749268075372800 223912607212542020827227264000 223911295373080835438163840000 223911340708764550972679136000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 28 (witness 28) := by
  apply checks_of_runs _ _ _ _ _ _ 1420 50 224650574019785792997369838080 224651878711802499276139242240 224650522931158639300641868800 224650568266842354835157164800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 29 (witness 29) := by
  apply checks_of_runs _ _ _ _ _ _ 1421 50 225153248736994771776506415360 225154556221651146906224175360 225153242893494438570820684800 225153288229178154105335980800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 30 (witness 30) := by
  apply checks_of_runs _ _ _ _ _ _ 1423 50 227926712064047926074986678400 227928035119013466783924401280 227926617114413934553924684800 227926662450097650088439980800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 31 (witness 31) := by
  apply checks_of_runs _ _ _ _ _ _ 1425 51 228659080068139149558814809600 228660407222773514128071566400 228658976744531738118286003200 228659022080215453652801299200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 32 (witness 32) := by
  apply checks_of_runs _ _ _ _ _ _ 1426 51 230560054927486913836679472000 230561392701374548987817952000 230560015862587634005587840000 230560061198271349540103136000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 33 (witness 33) := by
  apply checks_of_runs _ _ _ _ _ _ 1428 51 232692644444144586951747355200 232693994147846436859257011520 232692634537373313574595251200 232692679873057029109110547200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 34 (witness 34) := by
  apply checks_of_runs _ _ _ _ _ _ 1430 51 234739162149002878449399552000 234740523315449506573033574400 234739139458223584532825164800 234739184793907300067340460800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 35 (witness 35) := by
  apply checks_of_runs _ _ _ _ _ _ 1433 51 238668388409889581305256035200 238669771607967788651912186880 238668298672511831453795404800 238668344008195546988310700800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 36 (witness 36) := by
  apply checks_of_runs _ _ _ _ _ _ 1436 51 242224260374070837363211727040 242225663490100845121748754240 242224153002747472716196531200 242224198338431188250711827200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 37 (witness 37) := by
  apply checks_of_runs _ _ _ _ _ _ 1439 51 245393569549584635279085619200 245394990401998302647099136000 245393478144342345587898240000 245393523480026061122413536000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 38 (witness 38) := by
  apply checks_of_runs _ _ _ _ _ _ 1444 51 251877808159534856958361056000 251879265313163876261944800000 251877738920522781383210880000 251877784256206496917726176000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 39 (witness 39) := by
  apply checks_of_runs _ _ _ _ _ _ 1450 52 259588026003920773992763920480 259589526335501990266846524960 259587937251937119143003212800 259587982587620834677518508800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 40 (witness 40) := by
  apply checks_of_runs _ _ _ _ _ _ 1463 52 278167492193448694568957438400 278169096546321799600761661440 278167426982424757256546995200 278167472318108472791062291200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 41 (witness 41) := by
  apply checks_of_runs _ _ _ _ _ _ 1483 53 394147914518618219065057480800 394150168243529402395190891040 394147834642172728033634995200 394147879977856443568150291200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 42 (witness 42) := by
  apply checks_of_runs _ _ _ _ _ _ 1479 53 472404432780138458500764570720 472407124585990088478950233920 472404425591492601833024179200 472404470927176317367539475200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 43 (witness 43) := by
  apply checks_of_runs _ _ _ _ _ _ 1476 53 510322094596050180230728781280 510324998652384427935484896960 510322058993565684810345139200 510322104329249400344860435200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 44 (witness 44) := by
  apply checks_of_runs _ _ _ _ _ _ 1472 52 529503035194554551638952320800 529506046587120585619307711040 529502983764829862684329036800 529503029100513578218844332800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 45 (witness 45) := by
  apply checks_of_runs _ _ _ _ _ _ 1469 52 538955395405093583762984280000 538958459643827677008312240000 538955382052974772732049280000 538955427388658488266564576000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 46 (witness 46) := by
  apply checks_of_runs _ _ _ _ _ _ 1466 52 542948335428722878010403103680 542951421967081081239950783520 542948315951836285819487308800 542948361287520001354002604800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    2580 47 (witness 47) := by
  apply checks_of_runs _ _ _ _ _ _ 1463 52 543813442810447320149521104000 543816534654982395520314048000 543812128017826234514290560000 543812173353509950048805856000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · apply P0_10_5.Row.eq_of_check; decide +kernel
  all_goals decide +kernel

theorem checked (i : Fin 48) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 2580 i.val (witness i.val) := by
  fin_cases i
  · change 0 < 0 at pos; omega
  · exact receipt1
  · exact receipt2
  · exact receipt3
  · exact receipt4
  · exact receipt5
  · exact receipt6
  · exact receipt7
  · exact receipt8
  · exact receipt9
  · exact receipt10
  · exact receipt11
  · exact receipt12
  · exact receipt13
  · exact receipt14
  · exact receipt15
  · exact receipt16
  · exact receipt17
  · exact receipt18
  · exact receipt19
  · exact receipt20
  · exact receipt21
  · exact receipt22
  · exact receipt23
  · exact receipt24
  · exact receipt25
  · exact receipt26
  · exact receipt27
  · exact receipt28
  · exact receipt29
  · exact receipt30
  · exact receipt31
  · exact receipt32
  · exact receipt33
  · exact receipt34
  · exact receipt35
  · exact receipt36
  · exact receipt37
  · exact receipt38
  · exact receipt39
  · exact receipt40
  · exact receipt41
  · exact receipt42
  · exact receipt43
  · exact receipt44
  · exact receipt45
  · exact receipt46
  · exact receipt47
theorem positive {h : ℕ} (lo : 2580 ≤ h) (hi : h ≤ 33775) (i : Fin 48) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain 179720 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.Mid6971Terminal
end Z6969Source2532

end PackedOriginalSource

end Merged_CP_Batch_MidJoinRescue_b822a36c669ac42e
