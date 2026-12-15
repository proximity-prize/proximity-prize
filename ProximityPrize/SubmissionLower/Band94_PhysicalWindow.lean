import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000

/-! # Agreement-generic physical source tests

`Research6969.PhysicalWindow` (Z6969Pack0558) and its fast checker and compact covers
(Z6969Pack0642) hard-wire `agreement = 179604`. They sit inside the Link08 closure
(Seal10Price → Z6969Pack0589 → Z6969Pack0642 → Z6969Pack0558), so they cannot move in place.
This module copies the agreement-dependent part with `A` as a parameter. It reuses the A-free
`Request`, `Cover` and `Fast` helpers unchanged. The Band78A1 window at `A = 179594` is meant to
consume these copies. The definitions and proofs follow the originals line by line, with
`agreement` replaced by `A`. -/

namespace Research6969.PhysicalWindowA
open K1_14 (Shape shapeSum triangle)
open _root_.Research6966
open HelperAvoidance (debitAt triSlots rectSlots)
open HelperWindowIntervals (bound cutoff slotLimit box axis)
open HelperWindowPrefix (volume)
open Finset
open scoped BigOperators
open Research6969.PhysicalWindow (Request Cover)

abbrev top (A : ℕ) (b : Request) (h : ℕ) : ℕ := cutoff b.shape A h b.reserve

def Triangular (A : ℕ) (b : Request) (lo hi : ℕ) : Prop :=
  triangle b.shape.U*b.bank.nodeRows+hi*(2*(b.shape.U+1))*b.bank.poleMoment+
    bound b.shape A b.reserve lo hi b.jet b.slope b.weight (b.limit b.shape.U) (triSlots b.shape.U b.seed) <
  triangle b.shape.U*volume (top A b hi) b.shape.B b.shape.J (131071-lo)

instance (A : ℕ) (b : Request) (lo hi : ℕ) : Decidable (Triangular A b lo hi) := by
  unfold Triangular; infer_instance

def Rectangle (A : ℕ) (b : Request) (width lo hi : ℕ) : Prop :=
  let U:=box b.shape.U width
  KoalaRect.area U*b.bank.nodeRows+hi*(U 0+U 1+2)*b.bank.poleMoment+
    bound b.shape A b.reserve lo hi b.jet b.slope b.weight (b.limit width) (rectSlots U (axis b.seed)) <
  KoalaRect.area U*volume (top A b hi) b.shape.B b.shape.J (131071-lo)

instance (A : ℕ) (b : Request) (width lo hi : ℕ) : Decidable (Rectangle A b width lo hi) := by
  unfold Rectangle; infer_instance

private theorem slope_tail {s:Shape} {a b k:ℕ} {slots:ℕ→ℕ} (positive:0<b)
    (h:slots k=0 ∨ s.B<k*a ∨ s.J<k*1) : slots k=0 ∨ s.B<k*a ∨ s.J<k*b := by
  exact h.imp_right (fun h=>h.imp_right fun h=>h.trans_le (Nat.mul_le_mul_left k positive))

theorem triangle_positive (A : ℕ) (b:Request) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Triangular A b lo hi) :
    P1_7.debit h b.bank+
      (∑ W∈range (top A b h), debitAt b.shape h (top A b h) W b.jet b.slope b.weight (triSlots b.shape.U b.seed)) <
    triangle b.shape.U * shapeSum b.shape (fun q j=>top A b h+j-q*(131071-h)) := by
  have tail:=HelperWindowIntervals.triangle_tail b.shape b.jet b.shape.U b.seed
  have pos:=HelperWindowIntervals.positive b.shape A b.reserve lo hi h b.jet b.slope b.weight (b.limit b.shape.U)
    (triangle b.shape.U) (2*(b.shape.U+1)) b.bank.nodeRows b.bank.poleMoment _ hh low high narrow
    (fun k large=>slope_tail slope (tail k large)) checked
  simpa only [P1_7.debit,Nat.mul_left_comm h 2,Nat.mul_assoc] using pos

theorem rectangle_positive (A : ℕ) (b:Request) (width:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (slope:0<b.slope) (checked:Rectangle A b width lo hi) :
    KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment (box b.shape.U width)+
      (∑ W∈range (top A b h),debitAt b.shape h (top A b h) W b.jet b.slope b.weight
        (rectSlots (box b.shape.U width) (axis b.seed))) <
    KoalaRect.area (box b.shape.U width)*shapeSum b.shape (fun q j=>top A b h+j-q*(131071-h)) := by
  have tail:=HelperWindowIntervals.rectangle_tail b.shape b.jet b.shape.U width b.seed
  exact HelperWindowIntervals.positive b.shape A b.reserve lo hi h b.jet b.slope b.weight (b.limit width)
    _ _ b.bank.nodeRows b.bank.poleMoment _ hh low high narrow (fun k large=>slope_tail slope (tail k large)) checked

end Research6969.PhysicalWindowA

namespace Research6969.PhysicalWindowA.Fast
open Research6969.PhysicalWindow.Fast
open _root_.Research6966.HelperWindowIntervals (bound cutoff slotLimit)

/-- `boundG` with the agreement as a parameter. -/
def boundGA (A : ℕ) (sl : ℕ → ℕ) (m B J reserve lo hi a b wt limit : ℕ) : ℕ :=
  let w := Nat.sub 131071 hi
  let c := Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termG sl B J reserve lo hi a b wt c w k)) limit

theorem boundGA_eq (A : ℕ) (s : K1_14.Shape) (sl : ℕ → ℕ) (slots : ℕ → ℕ)
    (hs : ∀ j, sl (j+1) = slots (j+1)) (reserve lo hi a b wt limit : ℕ) :
    boundGA A sl s.m s.B s.J reserve lo hi a b wt limit =
      bound s A reserve lo hi a b wt limit slots := by
  unfold boundGA Research6966.HelperWindowIntervals.bound
  apply rec_eq
  intro k
  unfold termG Research6966.HelperWindowIntervals.layerBound
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Research6966.HelperWindowIntervals.cutoff, volF_eq,
    hs]
  by_cases h1 : (k+1)*a ≤ s.B <;> by_cases h2 : (k+1)*b ≤ s.J <;>
    simp [h1, h2, Nat.ble_eq]

def TFA (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (boundGA A (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed)))
    (Nat.mul (triF U)
      (volF (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

/-- Rectangle certificate; `v` is the width. -/
def RFA (A m B J U v rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1)) rows)
        (Nat.mul (Nat.mul hi (Nat.add (Nat.add (Nat.sub U v) v) 2)) pole))
      (boundGA A (slotR U v seed) m B J reserve lo hi jet slope weight (limF J v seed)))
    (Nat.mul (Nat.mul (Nat.add (Nat.sub U v) 1) (Nat.add v 1))
      (volF (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

/-- Branch-free triangular evaluator (as `TFB`). -/
def TFBA (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.mul (triF U) rows) (Nat.mul (Nat.mul hi (Nat.mul 2 (Nat.add U 1))) pole))
      (lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope)))
    (Nat.mul (triF U)
      (volA (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) reserve)) B J (Nat.sub 131071 lo)))

theorem TFBA_eq (A m B J U rows pole reserve jet slope weight seed lo hi : ℕ) :
    TFBA A m B J U rows pole reserve jet slope weight seed lo hi =
      TFA A m B J U rows pole reserve jet slope weight seed lo hi := by
  have key : lp (termB U seed B J lo hi jet slope weight
          (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 lo) reserve)) (Nat.sub 131071 hi))
        (capL (limF J U seed) B J jet slope) =
      boundGA A (slotT U seed) m B J reserve lo hi jet slope weight (limF J U seed) := by
    unfold boundGA
    show lp _ _ = lp (fun k => termG (slotT U seed) B J reserve lo hi jet slope weight _ _ k) _
    refine Eq.trans ?_ (lp_trunc _ (capL (limF J U seed) B J jet slope) (limF J U seed)
      (capL_le _ _ _ _ _) (fun k h1 h2 => termG_zero _ _ _ _ _ _ _ _ _ _ _ _ _
        (capL_ge (limF J U seed) B J jet slope k h1 h2))).symm
    apply lp_congr
    intro k hk
    obtain ⟨c1, c2⟩ := capL_lt _ _ _ _ _ _ hk
    exact termB_eq _ _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 (limF_slot _ _ _ _ (lt_of_lt_of_le hk (capL_le _ _ _ _ _)))
  unfold TFBA TFA
  rw [key, volA_eq]

end Research6969.PhysicalWindowA.Fast

namespace Research6969.PhysicalWindowA
open Research6969.PhysicalWindow (Request Cover)

/-- Kernel-fast certificate for `Triangular A`. -/
theorem triangular_of_fast (A : ℕ) (b : Request) (lo hi : ℕ)
    (h : Fast.TFBA A b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Triangular A b lo hi := by
  rw [Fast.TFBA_eq] at h
  unfold Fast.TFA at h
  rw [Nat.blt_eq] at h
  unfold Triangular
  rw [Fast.boundGA_eq A b.shape _ (Research6966.HelperAvoidance.triSlots b.shape.U b.seed)
    (fun j => PhysicalWindow.Fast.slotT_eq _ _ _), PhysicalWindow.Fast.limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, PhysicalWindow.Fast.nat_div_eq,
    PhysicalWindow.Fast.volF_eq, PhysicalWindow.Fast.triF] at h
  simp only [top, PhysicalWindow.Request.limit, PhysicalWindow.Request.shape] at *
  simpa [K1_14.triangle, Research6966.HelperWindowIntervals.cutoff, Nat.mul_assoc] using h

/-- Kernel-fast certificate for `Rectangle A`. -/
theorem rectangle_of_fast (A : ℕ) (b : Request) (width lo hi : ℕ)
    (h : Fast.RFA A b.shape.m b.shape.B b.shape.J b.shape.U width b.bank.nodeRows b.bank.poleMoment
      b.reserve b.jet b.slope b.weight b.seed lo hi = true) : Rectangle A b width lo hi := by
  unfold Fast.RFA at h
  rw [Nat.blt_eq] at h
  unfold Rectangle
  rw [Fast.boundGA_eq A b.shape _ _ (fun j => PhysicalWindow.Fast.slotR_eq _ _ _ _),
    PhysicalWindow.Fast.limF_eq] at h
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, PhysicalWindow.Fast.nat_div_eq,
    PhysicalWindow.Fast.volF_eq] at h
  simp only [top, PhysicalWindow.Request.limit, PhysicalWindow.Request.shape,
    Research6966.HelperWindowIntervals.box, KoalaRect.area] at *
  simpa [Research6966.HelperWindowIntervals.cutoff, Nat.mul_assoc] using h

end Research6969.PhysicalWindowA

namespace Research6969.PhysicalWindowA.Compact
open Research6969.PhysicalWindow (Request Cover)
open Research6969.PhysicalWindow.Compact (check)

private theorem sound (fast : ℕ → ℕ → Bool) (test : ℕ → ℕ → Prop)
    (hs : ∀ lo hi, fast lo hi = true → test lo hi) (last first : ℕ) (ends : List ℕ)
    (h : check fast last first ends = true) : Cover test last first ends := by
  induction ends generalizing first with
  | nil =>
    change first = last+1
    exact beq_iff_eq.mp h
  | cons hi ends ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, hs _ _ h.1.2, ih _ h.2⟩

def triCheck (A : ℕ) (b : Request) (lo hi : ℕ) : Bool :=
  Fast.TFBA A b.shape.m b.shape.B b.shape.J b.shape.U b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

def rectCheck (A : ℕ) (b : Request) (width lo hi : ℕ) : Bool :=
  Fast.RFA A b.shape.m b.shape.B b.shape.J b.shape.U width b.bank.nodeRows b.bank.poleMoment
    b.reserve b.jet b.slope b.weight b.seed lo hi

theorem triangleCover {A : ℕ} {b : Request} {last first : ℕ} {ends : List ℕ}
    (h : check (triCheck A b) last first ends = true) : Cover (Triangular A b) last first ends :=
  sound (triCheck A b) (Triangular A b) (triangular_of_fast A b) last first ends h

theorem rectangleCover {A : ℕ} {b : Request} {width last first : ℕ} {ends : List ℕ}
    (h : check (rectCheck A b width) last first ends = true) : Cover (Rectangle A b width) last first ends :=
  sound (rectCheck A b width) (Rectangle A b width) (rectangle_of_fast A b width) last first ends h

/-- Sanity anchor: at `A = 179604` the copies reduce to the originals definitionally. -/
theorem triangular_agrees (b : Request) (lo hi : ℕ) :
    Triangular 179604 b lo hi ↔ Research6969.PhysicalWindow.Triangular b lo hi := Iff.rfl

theorem rectangle_agrees (b : Request) (width lo hi : ℕ) :
    Rectangle 179604 b width lo hi ↔ Research6969.PhysicalWindow.Rectangle b width lo hi := Iff.rfl

end Research6969.PhysicalWindowA.Compact
