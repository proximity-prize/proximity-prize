import ProximityPrize.SubmissionLower.DdA3
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin

/-! A full-box scalar packetRank certificate without explicit null-vector tables.
The jet set is definitionally the order-two packetRank of #829 (DdCP.lean, i4).
The entry formula is deliberately a parameter: only its triangular support is required. -/

namespace Koala6978.FullPrefix
open Finset
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option Elab.async false

abbrev Jet := Sigma fun _ : ℕ => Sigma fun _ : ℕ => ℕ
def Jet.a (j : Jet) : ℕ := j.2.2
def Jet.b (j : Jet) : ℕ := j.2.1
def Jet.c (j : Jet) : ℕ := j.1
def Jet.q (j : Jet) : ℕ := j.a + j.b + j.c
def Jet.v (j : Jet) : ℕ := j.b + 2*j.c
def box (B J C : ℕ) : Finset Jet :=
  (range (C+1)).sigma fun c => (range (J - 2*c + 1)).sigma fun b => range (B-(b+c)+1)
def rows (m q : ℕ) (g : ℤ) : Finset Jet :=
  ((range (q+1)).sigma fun c => (range (q-c+1)).sigma fun b => {q-(b+c)}).filter fun j : Jet =>
    0 ≤ g + (j.v : ℤ) + 3*(j.a : ℤ) ∧ g + (j.v : ℤ) + 3*(j.a : ℤ) < (m : ℤ)
def cols (B J C q : ℕ) (g : ℤ) : Finset Jet :=
  (box B J C).filter fun j => j.q = q ∧ 0 ≤ g + (j.v : ℤ)

def s (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => s f n + f n

theorem sum_eq (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ range n, f i) = s f n := by
  induction n with
  | zero => simp [s]
  | succ n ih => rw [sum_range_succ, ih, s]

def rowN (m J q u h : ℕ) := min (q + 1 - h) (m+J-q-u-2*h)
def colN (J q u c : ℕ) := min (q+1-c) (J+1-2*c) - (J-u-2*c)
def nominal (m J C q u : ℕ) :=
  min (s (rowN m J q u) (q+1)) (s (colN J q u) (C+1))
def pivot (m J C q u : ℕ) := min (m+J-2-q-3*u) C
def mn (m J C q u : ℕ) :=
  let t := pivot m J C q u
  min (nominal m J C q u)
    (s (fun a => rowN m J q u a - t) (q+1) + s (colN J q u) t)
def grade (m J C q : ℕ) := s (mn m J C q) (m+J-q)
def cost (m B J C : ℕ) := s (grade m J C) (B+1)

theorem sigma_card {n : ℕ} (f : ℕ → ℕ) :
    Fintype.card ((i : Fin n) × Fin (f i)) = s f n := by
  rw [← sum_eq]
  simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem row_spec (m J q u c b a : ℕ) (h : (⟨c,b,a⟩ : Jet) ∈ rows m q (u-J : ℤ)) :
    a < q+1 ∧ c < rowN m J q u a ∧ b = q-(a+c) := by
  simp only [rows, mem_filter, mem_sigma, mem_range, mem_singleton, Jet.a, Jet.b, Jet.c, Jet.v,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  unfold rowN
  omega

private theorem col_spec {B J C : ℕ} (hc : 2*C ≤ J) (_hb : J ≤ B)
    (q u c b a : ℕ) (h : (⟨c,b,a⟩ : Jet) ∈ cols B J C q (u-J : ℤ)) :
    c < C+1 ∧ b - (J-u-2*c) < colN J q u c ∧ J-u-2*c ≤ b ∧ a = q-(b+c) := by
  simp only [cols, box, mem_filter, mem_sigma, mem_range, Jet.a, Jet.b, Jet.c, Jet.v, Jet.q,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  unfold colN
  omega

theorem row_count (m J q u : ℕ) :
    Fintype.card ↥(rows m q (u-J : ℤ)) ≤ s (rowN m J q u) (q+1) := by
  rw [← sigma_card]
  let toPair : ↥(rows m q (u-J : ℤ)) → (i : Fin (q+1)) × Fin (rowN m J q u i)
    | ⟨⟨c,b,a⟩, h⟩ =>
      let H := row_spec m J q u c b a h
      ⟨⟨a,H.1⟩, ⟨c,H.2.1⟩⟩
  let restore (p : (i : Fin (q+1)) × Fin (rowN m J q u i)) : Jet :=
    ⟨p.2.val,q-(p.1.val+p.2.val),p.1.val⟩
  have hs (r : ↥(rows m q (u-J : ℤ))) : restore (toPair r) = r.val := by
    rcases r with ⟨⟨c,b,a⟩, h⟩
    change (⟨c,q-(a+c),a⟩ : Jet) = ⟨c,b,a⟩
    rw [← (row_spec m J q u c b a h).2.2]
  exact Fintype.card_le_of_injective toPair fun x y h =>
    Subtype.ext ((hs x).symm.trans ((congrArg restore h).trans (hs y)))

theorem col_count {B J C : ℕ} (hc : 2*C ≤ J) (hb : J ≤ B) (q u : ℕ) :
    Fintype.card ↥(cols B J C q (u-J : ℤ)) ≤ s (colN J q u) (C+1) := by
  rw [← sigma_card]
  let toPair : ↥(cols B J C q (u-J : ℤ)) → (i : Fin (C+1)) × Fin (colN J q u i)
    | ⟨⟨c,b,a⟩, h⟩ =>
      let H := col_spec hc hb q u c b a h
      ⟨⟨c,H.1⟩, ⟨b-(J-u-2*c),H.2.1⟩⟩
  let restore (p : (i : Fin (C+1)) × Fin (colN J q u i)) : Jet :=
    let c := p.1.val
    let b := J-u-2*c+p.2.val
    ⟨c,b,q-(b+c)⟩
  have hs (r : ↥(cols B J C q (u-J : ℤ))) : restore (toPair r) = r.val := by
    rcases r with ⟨⟨c,b,a⟩, h⟩
    change (⟨c,J-u-2*c+(b-(J-u-2*c)),q-(J-u-2*c+(b-(J-u-2*c))+c)⟩ : Jet) = ⟨c,b,a⟩
    obtain ⟨_,_,hlo,ha⟩ := col_spec hc hb q u c b a h
    rw [Nat.add_sub_of_le hlo, ← ha]
  exact Fintype.card_le_of_injective toPair fun x y h =>
    Subtype.ext ((hs x).symm.trans ((congrArg restore h).trans (hs y)))

private theorem rank_cut {F M N : Type*} [Field F] [Fintype M] [Fintype N]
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

private theorem hall_rows (m J q u t : ℕ) :
    Fintype.card {x : ↥(rows m q (u-J : ℤ)) // t ≤ x.val.c} ≤
      s (fun a => rowN m J q u a - t) (q+1) := by
  rw [← sigma_card]
  let pair : {x : ↥(rows m q (u-J : ℤ)) // t ≤ x.val.c} →
      (i : Fin (q+1)) × Fin (rowN m J q u i - t)
    | ⟨⟨⟨c,b,a⟩, h⟩, ht⟩ =>
      let H := row_spec m J q u c b a h
      ⟨⟨a,H.1⟩, ⟨c-t,by
        have h₀ := H.2.1
        change t ≤ c at ht
        change c - t < rowN m J q u a - t
        omega⟩⟩
  let restore (x : (i : Fin (q+1)) × Fin (rowN m J q u i - t)) : Jet :=
    ⟨t+x.2.val,q-(x.1.val+(t+x.2.val)),x.1.val⟩
  have hs (r : {x : ↥(rows m q (u-J : ℤ)) // t ≤ x.val.c}) : restore (pair r) = r.val.val := by
    rcases r with ⟨⟨⟨c,b,a⟩,h⟩, ht⟩
    change (⟨t+(c-t),q-(a+(t+(c-t))),a⟩ : Jet) = ⟨c,b,a⟩
    change t ≤ c at ht
    rw [Nat.add_sub_of_le ht, ← (row_spec m J q u c b a h).2.2]
  exact Fintype.card_le_of_injective pair fun x y h =>
    Subtype.ext (Subtype.ext ((hs x).symm.trans ((congrArg restore h).trans (hs y))))

private theorem hall_cols {B J C : ℕ} (hc : 2*C ≤ J) (hb : J ≤ B) (q u t : ℕ) :
    Fintype.card {x : ↥(cols B J C q (u-J : ℤ)) // x.val.c < t} ≤ s (colN J q u) t := by
  rw [← sigma_card]
  let pair : {x : ↥(cols B J C q (u-J : ℤ)) // x.val.c < t} →
      (i : Fin t) × Fin (colN J q u i)
    | ⟨⟨⟨c,b,a⟩,h⟩, ht⟩ =>
      let H := col_spec hc hb q u c b a h
      ⟨⟨c,ht⟩, ⟨b-(J-u-2*c),H.2.1⟩⟩
  let restore (p : (i : Fin t) × Fin (colN J q u i)) : Jet :=
    let c := p.1.val
    let b := J-u-2*c+p.2.val
    ⟨c,b,q-(b+c)⟩
  have hs (r : {x : ↥(cols B J C q (u-J : ℤ)) // x.val.c < t}) : restore (pair r) = r.val.val := by
    rcases r with ⟨⟨⟨c,b,a⟩,h⟩, _⟩
    change (⟨c,J-u-2*c+(b-(J-u-2*c)),q-(J-u-2*c+(b-(J-u-2*c))+c)⟩ : Jet) = ⟨c,b,a⟩
    obtain ⟨_,_,hlo,ha⟩ := col_spec hc hb q u c b a h
    rw [Nat.add_sub_of_le hlo, ← ha]
  exact Fintype.card_le_of_injective pair fun x y h =>
    Subtype.ext (Subtype.ext ((hs x).symm.trans ((congrArg restore h).trans (hs y))))

variable {K : Type} [Field K]
noncomputable def packetRank (m B J C : ℕ) (entry : Jet → Jet → K) :=
  ∑ q ∈ range (B+1), ∑ u ∈ range (m+J-q),
    Matrix.rank (fun r c => entry r.val c.val :
      Matrix ↥(rows m q (u-J : ℤ)) ↥(cols B J C q (u-J : ℤ)) K)

theorem rank_le (m B J C : ℕ) (hc : 2*C ≤ J) (hb : J ≤ B) (entry : Jet → Jet → K)
    (hzero : ∀ i j : Jet, ¬ j.c ≤ i.c → entry i j = 0) :
    packetRank m B J C entry ≤ cost m B J C := by
  unfold packetRank cost
  rw [← sum_eq]
  refine sum_le_sum fun q _ => ?_
  rw [grade, ← sum_eq]
  refine sum_le_sum fun u _ => le_min (le_min ?_ ?_) ?_
  · exact (Matrix.rank_le_card_height _).trans (row_count m J q u)
  · exact (Matrix.rank_le_card_width _).trans (col_count hc hb q u)


  · let t := pivot m J C q u
    apply (rank_cut _ (fun r => t ≤ r.val.c) (fun s => s.val.c < t) ?_).trans
      (Nat.add_le_add (hall_rows m J q u t) (hall_cols hc hb q u t))
    intro i j hi hj
    exact hzero _ _ (by omega)

def tri2 (n : ℕ) := n*(n+1)

private theorem tri2_step (n : ℕ) : tri2 n = tri2 (n-1) + 2*n := by
  cases n with
  | zero => rfl
  | succ k => simp only [Nat.succ_sub_one, tri2]; ring

private theorem descending (p n : ℕ) :
    2*s (fun i => p-i) n + tri2 (p-n) = tri2 p := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [s, Nat.mul_add, show p-(n+1) = p-n-1 by omega]
    have h := tri2_step (p-n)
    omega

private theorem add_s (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, g i ≤ f i) :
    s (fun i => f i - g i) n + s g n = s f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have ht := h n n.lt_succ_self
    rw [s,s,s]
    omega

def width2 (k j i : ℕ) := min (k-i) (j-2*i)
def depth (k j n : ℕ) := min n (min k ((j+1)/2))
def rect (k j n : ℕ) : ℕ :=
  let h := depth k j n
  (2*(h*(j+1)) + tri2 (j-k-h) - (2*(h*h)+tri2 (j-k)))/2

private theorem clipped (k j n : ℕ) :
    s (width2 k j) n = s (width2 k j) (depth k j n) := by
  induction n with
  | zero => simp [depth]
  | succ n ih =>
    by_cases h : n < min k ((j+1)/2)
    · rw [depth, min_eq_left h]
    · have hw : width2 k j n = 0 := by unfold width2; omega
      rw [s, hw, Nat.add_zero, ih]
      congr 1
      unfold depth
      omega

private theorem rectangle_sum (k j n : ℕ) (hn : n ≤ k) (hj : 2*n ≤ j+1) :
    s (width2 k j) n + s (fun i => j-k-i) n + n*n = n*(j+1) := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    have hi := ih (by omega) (by omega)
    have hv : width2 k j n + (j-k-n) + (2*n+1) = j+1 := by unfold width2; omega
    rw [s,s]
    calc
      _ = (s (width2 k j) n + s (fun i => j-k-i) n + n*n) +
          (width2 k j n + (j-k-n) + (2*n+1)) := by ring
      _ = _ := by rw [hi,hv]; ring

theorem rect_eq (k j n : ℕ) : s (width2 k j) n = rect k j n := by
  rw [clipped]
  let h := depth k j n
  have hs := rectangle_sum k j h (by unfold h depth; omega) (by unfold h depth; omega)
  have hd := descending (j-k) h
  change s (width2 k j) h = (2*(h*(j+1)) + tri2 (j-k-h) - (2*(h*h)+tri2 (j-k)))/2
  omega

def plain (m J C q u : ℕ) : ℕ :=
  min (rect (q+1) (m+J-q-u) (q+1))
    (rect (q+1) (J+1) (C+1) - rect (q+1) (J-u) (C+1))

theorem nominal_eq (m J C : ℕ) : nominal m J C = plain m J C := by
  funext q u
  unfold nominal plain
  rw [← rect_eq, ← rect_eq, ← rect_eq]
  have he : colN J q u = fun i => width2 (q+1) (J+1) i - width2 (q+1) (J-u) i := by
    funext i
    unfold colN width2
    omega
  rw [he]
  have ha := add_s (width2 (q+1) (J+1)) (width2 (q+1) (J-u)) (C+1)
    (by intros i _; unfold width2; omega)
  have hb : rowN m J q u = width2 (q+1) (m+J-q-u) := rfl
  rw [hb, ← ha, Nat.add_sub_cancel]

def cheap (m J C q u : ℕ) : ℕ :=
  let t := pivot m J C q u
  min (plain m J C q u)
    (rect (q+1-t) (m+J-q-u-t) (q+1) +
      (rect (q+1) (J+1) t - rect (q+1) (J-u) t))

theorem hall_eq (m J C : ℕ) : mn m J C = cheap m J C := by
  funext q u
  let t := pivot m J C q u
  have he : colN J q u = fun i => width2 (q+1) (J+1) i - width2 (q+1) (J-u) i := by
    funext i
    unfold colN width2
    omega
  have ha := add_s (width2 (q+1) (J+1)) (width2 (q+1) (J-u)) t
    (by intros i _; unfold width2; omega)
  have hb : (fun a => rowN m J q u a - t) = width2 (q+1-t) (m+J-q-u-t) := by
    funext i
    unfold rowN width2
    omega
  change min (nominal m J C q u) (s (fun a => rowN m J q u a - t) (q+1) + s (colN J q u) t)
      = min (plain m J C q u) (rect (q+1-t) (m+J-q-u-t) (q+1) +
        (rect (q+1) (J+1) t - rect (q+1) (J-u) t))
  rw [nominal_eq, hb, he, ← rect_eq, ← rect_eq, ← rect_eq, ← ha, Nat.add_sub_cancel]

def quickGrade (m J C q : ℕ) := s (cheap m J C q) (m+J-q)
theorem quickGrade_eq (m J C : ℕ) : grade m J C = quickGrade m J C := by
  funext q
  rw [grade,quickGrade,hall_eq]

def lengthAt (B c b : ℕ) := B-(b+c)+1

theorem card_eq (B J C : ℕ) :
    (box B J C).card = s (fun c => s (lengthAt B c) (J-2*c+1)) (C+1) := by
  simp only [box, card_sigma, card_range, sum_eq]
  rfl

theorem total_eq (B J C : ℕ) :
    (∑ j ∈ box B J C, j.q) = s (fun c => s
      (fun b => lengthAt B c b * (lengthAt B c b - 1) / 2 + lengthAt B c b * (b+c))
      (J-2*c+1)) (C+1) := by
  simp only [box, sum_sigma, Jet.q, Jet.a, Jet.b, Jet.c, lengthAt, ← sum_eq]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
  simp only [Nat.add_assoc, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, Nat.mul_add]

theorem index_eq (B J C : ℕ) :
    (∑ j ∈ box B J C, j.v) = s (fun c =>
      s (fun b => lengthAt B c b * (b+2*c)) (J-2*c+1)) (C+1) := by
  simp only [box, sum_sigma, Jet.v, Jet.b, Jet.c, lengthAt, sum_const,
    card_range, smul_eq_mul, sum_eq]

def good (m B J C A gap : ℕ) (entry : Jet → Jet → K) : Prop :=
    262144 * packetRank m B J C entry + 131071 * (∑ j ∈ box B J C, j.q) + gap ≤
      m * A * (box B J C).card + ∑ j ∈ box B J C, j.v

theorem certificate {m B J C A gap R : ℕ} (hc : 2*C ≤ J) (hb : J ≤ B)
    (hR : cost m B J C = R)
    (hg : 262144 * R + 131071 * (∑ j ∈ box B J C, j.q) + gap ≤
      m * A * (box B J C).card + ∑ j ∈ box B J C, j.v)
    (entry : Jet → Jet → K) (hzero : ∀ i j : Jet, ¬ j.c ≤ i.c → entry i j = 0) : good m B J C A gap entry :=
    (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 262144 ((rank_le m B J C hc hb entry hzero).trans_eq hR))
      le_rfl) le_rfl).trans hg
private theorem part_82_0 : s (quickGrade 82 35 16) 5 = 2765 := by
  decide +kernel
private theorem part_82_5 : s (quickGrade 82 35 16) 10 = 16555 := by
  rw [s, s, s, s, s, part_82_0]
  decide +kernel
private theorem part_82_10 : s (quickGrade 82 35 16) 15 = 48620 := by
  rw [s, s, s, s, s, part_82_5]
  decide +kernel
private theorem part_82_15 : s (quickGrade 82 35 16) 20 = 103701 := by
  rw [s, s, s, s, s, part_82_10]
  decide +kernel
private theorem part_82_20 : s (quickGrade 82 35 16) 25 = 177971 := by
  rw [s, s, s, s, s, part_82_15]
  decide +kernel
private theorem part_82_25 : s (quickGrade 82 35 16) 30 = 261216 := by
  rw [s, s, s, s, s, part_82_20]
  decide +kernel
private theorem part_82_30 : s (quickGrade 82 35 16) 35 = 344436 := by
  rw [s, s, s, s, s, part_82_25]
  decide +kernel
private theorem part_82_35 : s (quickGrade 82 35 16) 40 = 420941 := by
  rw [s, s, s, s, s, part_82_30]
  decide +kernel
private theorem part_82_40 : s (quickGrade 82 35 16) 45 = 488946 := by
  rw [s, s, s, s, s, part_82_35]
  decide +kernel
private theorem part_82_45 : s (quickGrade 82 35 16) 50 = 548455 := by
  rw [s, s, s, s, s, part_82_40]
  decide +kernel
private theorem part_82_50 : s (quickGrade 82 35 16) 55 = 599586 := by
  rw [s, s, s, s, s, part_82_45]
  decide +kernel
private theorem part_82_55 : s (quickGrade 82 35 16) 60 = 642670 := by
  rw [s, s, s, s, s, part_82_50]
  decide +kernel
private theorem part_82_60 : s (quickGrade 82 35 16) 65 = 678203 := by
  rw [s, s, s, s, s, part_82_55]
  decide +kernel
private theorem part_82_65 : s (quickGrade 82 35 16) 70 = 706807 := by
  rw [s, s, s, s, s, part_82_60]
  decide +kernel
private theorem part_82_70 : s (quickGrade 82 35 16) 75 = 729187 := by
  rw [s, s, s, s, s, part_82_65]
  decide +kernel
private theorem part_82_75 : s (quickGrade 82 35 16) 80 = 746109 := by
  rw [s, s, s, s, s, part_82_70]
  decide +kernel
private theorem part_82_80 : s (quickGrade 82 35 16) 85 = 758361 := by
  rw [s, s, s, s, s, part_82_75]
  decide +kernel
private theorem part_82_85 : s (quickGrade 82 35 16) 90 = 766732 := by
  rw [s, s, s, s, s, part_82_80]
  decide +kernel
private theorem part_82_90 : s (quickGrade 82 35 16) 95 = 772002 := by
  rw [s, s, s, s, s, part_82_85]
  decide +kernel
private theorem part_82_95 : s (quickGrade 82 35 16) 100 = 774948 := by
  rw [s, s, s, s, s, part_82_90]
  decide +kernel
private theorem part_82_100 : s (quickGrade 82 35 16) 105 = 776327 := by
  rw [s, s, s, s, s, part_82_95]
  decide +kernel
private theorem part_82_105 : s (quickGrade 82 35 16) 110 = 776817 := by
  rw [s, s, s, s, s, part_82_100]
  decide +kernel
private theorem part_82_110 : s (quickGrade 82 35 16) 113 = 776901 := by
  rw [s, s, s, part_82_105]
  decide +kernel
theorem cost_82 : cost 82 112 35 16 = 776901 := by rw [cost, quickGrade_eq]; exact part_82_110

theorem bound82 (entry : Jet → Jet → K) (hzero : ∀ i j : Jet, ¬ j.c ≤ i.c → entry i j = 0) :
    good 82 112 35 16 179516 17043788 entry := by
  refine certificate (by decide) (by decide) cost_82 ?_ entry hzero
  rw [total_eq, card_eq, index_eq]
  decide +kernel
end Koala6978.FullPrefix

namespace Koala6978.ScalarSource
open Finset
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option Elab.async false

def small6978 : i4.Source := ⟨82, 112, 35, 16, i4.aH1 112 35 16⟩

theorem small6978_shape : i4.Rz small6978 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rintro ⟨c,b,a⟩ h
    simp only [small6978, i4.aH1, mem_sigma, mem_range] at h
    simp only [small6978, i4.Jet.q, i4.Jet.v, i4.Jet.a, i4.Jet.b, i4.Jet.c]
    omega
  · rintro ⟨c,b,a⟩ h ha
    simp only [small6978, i4.aH1, mem_sigma, mem_range, i4.Jet.a, i4.Jet.b, i4.Jet.c] at *
    omega


private theorem to_i4 (m B J C A gap : ℕ) (z : i4.Source) (cut : ℕ)
    (hs : z = ⟨m,B,J,C,i4.aH1 B J C⟩) (hc : cut = B+1)
    (h : Koala6978.FullPrefix.good m B J C A gap i4.alu) :
    i4.n * i4.aWw z cut + i4.N * (∑ j ∈ z.E, j.q) + gap ≤
      z.m * A * z.E.card + ∑ j ∈ z.E, j.v := by
  subst z cut
  exact h

private theorem rankGap {a b c d : ℕ} (ha : a ≤ b)
    (hb : b + d + 17043788 ≤ c + d) : a < c := by omega

theorem small_equation (w : i4.Node → i4.K) :
    ∃ Q : P5_8.Equation, i4.ato small6978 Q ∧
      ∀ f ∈ i4.close 179516 w, PolynomialDifferential.differentialSpecialization Q f = 0 := by
  have hs : i4.Rz small6978 := small6978_shape
  have hw : small6978.m ≤ small6978.m * 179516 - i4.N * small6978.B := by decide
  have silent : i4.axY small6978 113 := by
    intro x hx hq
    have hb : x.q ≤ 112 := (small6978_shape.support x hx).1
    omega
  have hrank := a9M.proof 179516 small6978 113 hs hw le_rfl silent
  have hr := (cw9.proof 179516 small6978 hs hw w).trans (Nat.mul_le_mul_left i4.n hrank)
  have hdim := i4.cqa 179516 small6978 hs hw
  have surplus : i4.n * i4.aWw small6978 113 +
      i4.N * (∑ j ∈ small6978.E, j.q) + 17043788 ≤
      small6978.m * 179516 * small6978.E.card + ∑ j ∈ small6978.E, j.v :=
    to_i4 82 112 35 16 179516 17043788 small6978 113 rfl rfl (Koala6978.FullPrefix.bound82 i4.alu (by
      intro i j h
      change ¬ i4.Jet.c j ≤ i4.Jet.c i at h
      simp [i4.alu, h]))
  rw [← hdim] at surplus
  have hlt : i4.Vv 179516 small6978 w < Fintype.card (i4.apU 179516 small6978) :=
    rankGap hr surplus
  obtain ⟨Q, hQ, hwt, hlocal⟩ := i4.interpolant hs hw w hlt
  exact ⟨Q, hQ, i4.specializes (A := 179516) (s := small6978) (w := w) hwt hlocal⟩

#print axioms small_equation
end Koala6978.ScalarSource
