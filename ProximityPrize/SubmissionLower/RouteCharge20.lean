import ProximityPrize.SubmissionLower.RoadPay20
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
namespace ahk.Certificate.a9e.a9c.aAy.kRX

/-- Stop reading lots once their nonnegative payments cover the remainder. -/
-- Evaluate the lot arithmetic of NearSettle20.lean in the Cash20 checker.
-- The original definitions are identified by amount_eq20 and cap_eq20.
private def topN20Route20 (a b : ℕ) := Nat.add b (Nat.sub a b)
private def lowN20Route20 (a b : ℕ) := Nat.sub a (Nat.sub a b)

private def plainN20Route20 (s b r u : ℕ) :=
  topN20Route20 (Nat.mul r S) (Nat.add (Nat.mul b s) (Nat.mul u S))

private def stepsN20Route20 (x : Quote) (a : Lot) (k : ℕ) :=
  lowN20Route20 a.steps (Nat.div (Nat.sub (Nat.mul (x.one k)
    (Nat.mul (Nat.add a.steps 1) (Nat.sub a.stop x.time))) 1) a.denom)

private def sliceN20Route20 (w d m j s r : ℕ) :=
  topN20Route20 (Nat.div (Nat.mul (Nat.mul w s) j) m)
    (Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul w (Nat.add m 1)) r) S) j)
      (Nat.mul (Nat.mul (Nat.add j 1) d) m))

private def clipN20Route20 (w d t s b r u : ℕ) :=
  let z := Nat.sub 100 t
  let p := Nat.mul z d
  let q := Nat.mul 100 b
  let v := Nat.mul w s
  cond (Nat.blt p q) (topN20Route20 v (Nat.div (Nat.mul (Nat.mul w r) S) d))
    (cond (Nat.blt (Nat.mul t d) q)
      (topN20Route20 (Nat.div (Nat.mul w (plainN20Route20 s b r u)) d)
        (lowN20Route20 v (Nat.div (Nat.mul (Nat.mul (Nat.mul w u) S) z) (Nat.sub p q)))) 0)

private def forSlot20Route20 (x : Quote) (l : ℕ → ℕ) (a : Lot) (k : ℕ) :=
  let δ := Nat.sub a.stop x.time
  let b := Nat.mul δ (x.one k)
  let r := Nat.mul δ (x.rate k)
  let u := Nat.mul δ (l k)
  cond (Nat.ble 100 a.steps)
    (clipN20Route20 a.weight a.denom (Nat.sub a.steps 100) x.size b r u)
    (cond (Nat.beq a.steps 0)
      (Nat.div (Nat.mul a.weight (plainN20Route20 x.size b r u)) 10000000000000000)
      (sliceN20Route20 a.weight a.denom a.steps (stepsN20Route20 x a k) x.size r))

private def amountN20Route20 (x : Quote) (l : ℕ → ℕ) (a : Lot) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) a.anp (forSlot20Route20 x l a 0) (fun j => forSlot20Route20 x l a (Nat.succ j))

private def capN20Route20 (x : Quote) : List Lot → ℕ :=
  List.rec (motive := fun _ => ℕ) x.size fun a _ v =>
    topN20Route20 (Nat.div (Nat.mul (Nat.mul (Nat.sub a.stop x.time) (x.rate a.anp)) S) a.denom) v


private theorem top_eq20Route20 (a b : Nat) : topN20Route20 a b = max a b := by
  change b + (a - b) = max a b
  rcases Nat.le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, max_eq_right h]
  · rw [Nat.add_comm b, Nat.sub_add_cancel h, max_eq_left h]

private theorem low_eq20Route20 (a b : Nat) : lowN20Route20 a b = min a b := by
  change a - (a - b) = min a b
  rcases Nat.le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero, min_eq_left h]
  · rw [Nat.sub_sub_self h, min_eq_right h]

private theorem amount_eq20Route20 (x : Quote) (l : ℕ → ℕ) (a : Lot) :
    amountN20Route20 x l a = aas x l a := by
  have reduce : amountN20Route20 x l a = forSlot20Route20 x l a a.anp := by
    unfold amountN20Route20
    generalize a.anp = k
    cases k <;> rfl
  rw [reduce]
  simp only [forSlot20Route20, sliceN20Route20, clipN20Route20, plainN20Route20, stepsN20Route20, top_eq20Route20,
    low_eq20Route20, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]
  unfold aas
  by_cases h : 100 ≤ a.steps
  · rw [if_pos h, if_neg (show a.steps ≠ 0 from fun he => Nat.not_succ_le_zero 99 (he ▸ h)), if_neg (Nat.not_lt.mpr h)]
    rfl
  simp only [if_neg h, if_pos (Nat.lt_of_not_ge h)] <;> rfl

private theorem cap_eq20Route20 (x : Quote) (L : List Lot) : capN20Route20 x L = cap x L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change topN20Route20 (test x a) (capN20Route20 x L) = _
    rw [cap,ih,top_eq20Route20]


/- The original stopping condition with natural-number lot arithmetic. -/
private def bySlot20Route20 (a : Lot) (k : ℕ) : Quote → (ℕ → ℕ) → ℕ :=
  cond (Nat.ble 100 a.steps)
    (fun x l =>
      let δ := Nat.sub a.stop x.time
      clipN20Route20 a.weight a.denom (Nat.sub a.steps 100) x.size (Nat.mul δ (x.one k))
        (Nat.mul δ (x.rate k)) (Nat.mul δ (l k)))
    (cond (Nat.beq a.steps 0)
      (fun x l =>
        let δ := Nat.sub a.stop x.time
        Nat.div (Nat.mul a.weight (plainN20Route20 x.size (Nat.mul δ (x.one k))
          (Nat.mul δ (x.rate k)) (Nat.mul δ (l k)))) 10000000000000000)
      (fun x _ => sliceN20Route20 a.weight a.denom a.steps (stepsN20Route20 x a k) x.size
        (Nat.mul (Nat.sub a.stop x.time) (x.rate k))))

private theorem cond_app20Route20 {α β : Type} (b : Bool) (f g : α → β) (v : α) :
    (cond b f g) v = cond b (f v) (g v) := by
  cases b <;> rfl

private theorem bySlot_eq20Route20 (a : Lot) (k : ℕ) (x : Quote) (l : ℕ → ℕ) :
    bySlot20Route20 a k x l = forSlot20Route20 x l a k := by
  simp only [bySlot20Route20, cond_app20Route20, forSlot20Route20]

private def byLot20Route20 (a : Lot) : Quote → (ℕ → ℕ) → ℕ :=
  Nat.casesOn (motive := fun _ => Quote → (ℕ → ℕ) → ℕ) a.anp
    (bySlot20Route20 a 0) (fun j => bySlot20Route20 a (Nat.succ j))

private theorem byLot_eq20Route20 (a : Lot) (x : Quote) (l : ℕ → ℕ) :
    byLot20Route20 a x l = amountN20Route20 x l a := by
  unfold byLot20Route20 amountN20Route20
  cases a.anp with
  | zero => exact bySlot_eq20Route20 a 0 x l
  | succ j => exact bySlot_eq20Route20 a (Nat.succ j) x l


private def scan20Route20 : List Lot → Quote → (Nat → Nat) → Nat → Bool :=
  List.rec (motive := fun _ => Quote → (Nat → Nat) → Nat → Bool)
    (fun _ _ n => Nat.beq n 0)
    (fun a _ adu x l n =>
      cond (Nat.beq n 0) true (adu x l (Nat.sub n (byLot20Route20 a x l))))

private theorem scan_eq20Route20 (as : List Lot) (x : Quote) (l : Nat → Nat) (n : Nat) :
    scan20Route20 as x l n = covered n (amountN20Route20 x l) as := by
  induction as generalizing n with
  | nil =>
    change Nat.beq n 0 = _
    cases n <;> rfl
  | cons a as ih =>
    change cond (Nat.beq n 0) true (scan20Route20 as x l (Nat.sub n (byLot20Route20 a x l))) = _
    rw [byLot_eq20Route20,ih]
    cases n <;> rfl


def enoughRoute20 (L : List Lot) (s : Scheme) (x : Quote) (l : Nat → Nat) : Bool :=
  scan20Route20 s.fE9 {x with size := capN20Route20 x L} l (10000000000000000 - s.main*x.q)

private theorem amounts_eq20Route20 : amountN20Route20 = aas := by
  funext x l a
  exact amount_eq20Route20 x l a

theorem enough_eqRoute20 (L : List Lot) (s : Scheme) (x : Quote) (l : Nat → Nat) :
    enoughRoute20 L s x l = decide (10000000000000000 ≤ score L s x l) := by
  apply Bool.eq_iff_iff.mpr
  change (_ = true) ↔ (_ = true)
  simp only [enoughRoute20, scan_eq20Route20, s9w, amounts_eq20Route20, cap_eq20Route20, score_eq_pay20, Nat.sub_le_iff_le_add]
  rw [Nat.add_comm]
  exact ⟨decide_eq_true, of_decide_eq_true⟩

end ahk.Certificate.a9e.a9c.aAy.kRX

namespace ahk.Certificate.a9e.a9c.aAy.fE4

/-- Normalize a natural index or opcode before it is used several times. -/
private def roadNumeral20Route20 {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n 1) (f 0) f

private theorem roadNumeral_eq20Route20 {α : Type} (n : Nat) (f : Nat → α) :
    roadNumeral20Route20 n f = f n := rfl

open ahk.Dual

private def possible20Route20 (a : Bounds) (w : Span) : Bool :=
  bif Nat.beq a.mode 3 then Nat.ble a.G w.G && Nat.ble a.H w.H && Nat.ble a.J w.J
  else bif Nat.beq a.mode 2 then Nat.ble a.G w.g && Nat.ble a.H w.h && Nat.ble a.J w.C
  else bif Nat.beq a.mode 1 then Nat.ble a.H w.J && Nat.ble a.J w.C
  else Nat.ble a.H w.C && Nat.ble a.J w.C

private theorem possible20_eqRoute20 (a : Bounds) (w : Span) : possible20Route20 a w = a.possible w := by
  simp only [possible20Route20, Bounds.possible, Bool.cond_eq_ite, Nat.beq_eq]
  split_ifs <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq, Bool.and_eq_true, Nat.ble_eq, and_assoc]

private def allowed20Route20 (p : af2) (w : Span) (a : Bounds) (v : ℕ) : Bool :=
  roadNumeral20Route20 (Nat.mod v 16) fun i =>
  Nat.beq i 0 || (Nat.ble i 10 &&
    Nat.ble (Nat.pow a.first 2) (Nat.mul (Nat.mul 4 (p.tax.A 0)) a.z) &&
    Nat.ble (Nat.pow (Nat.div v 16) 2) (Nat.mul (Nat.mul 4 (p.tax.A i)) a.z) &&
    Nat.ble (Nat.mul w.r a.tick) p.tax.C)

private theorem allowed20_eqRoute20 (p : af2) (w : Span) (a : Bounds) (v : ℕ) :
    allowed20Route20 p w a v = allowed p w a v := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowed20Route20, allowed, roadNumeral_eq20Route20, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.beq_eq, decide_eq_true_eq, and_assoc]
  rfl

private def reach20Route20 (B mode tag : Nat) (w : Span) : Bool :=
  let a := aay B tag
  possible20Route20 a w &&
    roadNumeral20Route20 (flags B tag) fun f =>
      let lo := f / 16
      Nat.ble lo w.time &&
      (!f.testBit 1 || Nat.ble a.J w.J) &&
      (!f.testBit 2 || Nat.ble a.H w.J) &&
      (!(Nat.beq mode 1 || Nat.beq mode 2) || !(eligible tag) ||
        ((!Nat.beq mode 1 || (Nat.ble w.start cut && Nat.ble lo cut) || Nat.ble hLi w.time) &&
         (!Nat.beq mode 2 || Nat.blt cut w.time)))

private theorem reach20_eqRoute20 (B mode tag : Nat) (w : Span) :
    reach20Route20 B mode tag w = rQH B mode tag w := by
  apply Bool.eq_iff_iff.mpr
  have neg20 (x : Bool) : (!x) = true ↔ ¬(x = true) := by cases x <;> decide
  have un20 (p : Prop) [Decidable p] : decide p = true ↔ p := ⟨of_decide_eq_true,decide_eq_true⟩
  simp only [reach20Route20, rQH, age, possible20_eqRoute20, roadNumeral_eq20Route20, Bool.and_eq_true,
    Bool.or_eq_true, neg20, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
  erw [un20]
  tauto

private def price20Route20 (p : af2) (w : Span) (a : Bounds) (i rt : Nat) : bGG :=
  let r := w.r
  let f := p.tax
  let C := f.C
  let t := times a.root r
  let b := bif Nat.ble (Nat.mul (Nat.mul a.z C) C) (Nat.mul (Nat.mul (Nat.mul 52152 r) r) unit) &&
        Nat.ble (Nat.mul 28 r) C then
      kRX.topN20Route20 t (Nat.add («over» (times (Nat.mul 52152 r) r) C) (times a.z (Nat.sub C (Nat.mul 28 r)))) else t
  let u := bif Nat.ble f.L 68998 && Nat.ble C 1960000000 then
      kRX.lowN20Route20 f.ajE (Nat.sub 2090000000 (Nat.mul 280 r)) else f.ajE
  let y := bif Nat.beq i 0 then 0 else kRX.lowN20Route20 (p.gb8 a r 0 a.first) (p.gb8 a r i rt)
  let aas := bif Nat.beq a.z 0 then 0 else times f.axis (kRX.topN20Route20 y (Nat.sub b (gch u r)))
  let q := bif Nat.beq r 0 then 0 else kRX.lowN20Route20 (p.eta r) (kRX.topN20Route20 (p.ga9 r) aas)
  let v := Nat.mul p.hi 500000
  let g := kRX.topN20Route20 a.g («over» (times a.G q) v)
  let h := kRX.topN20Route20 (kRX.topN20Route20 a.h («over» (times a.H q) v)) (times f.s q)
  let j := kRX.topN20Route20 a.j («over» (times a.J q) v)
  ⟨w.time, q, cond (Nat.ble 2 a.mode) g 0,cond (Nat.beq a.mode 0) 0 h,h,j,
    cond (Nat.ble 2 a.mode) a.G 0,cond (Nat.beq a.mode 0) 0 a.H,a.fee,
    cond (Nat.beq a.mode 2) w.g w.G,cond (Nat.beq a.mode 2) w.h (cond (Nat.beq a.mode 1) w.J w.H)⟩

private theorem price20_eqRoute20 (p : af2) (w : Span) (a : Bounds) (i rt : Nat) :
    price20Route20 p w a i rt = p.ga8 w a i rt := by
  simp only [price20Route20, af2.ga8,af2.pay, kRX.top_eq20Route20, kRX.low_eq20Route20, Bool.cond_eq_ite,
    Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  rfl

private def size20Route20 (f : bGG) (hi : Nat) : Nat :=
  kRX.topN20Route20 (kRX.topN20Route20 (aos 100000000 f.fee) (aos f.q (Nat.mul hi 500000)))
      (kRX.topN20Route20 (aos f.g f.first) (aos f.h f.second))

private theorem size20_eqRoute20 (f : bGG) (hi : Nat) : size20Route20 f hi = f.size hi := by
  simp only [size20Route20, bGG.size, kRX.top_eq20Route20]
  rfl

private def charge20Route20 (p : af2) (w : Span) (a : Bounds) (v : Nat) : Quote :=
  let f := price20Route20 p w a (Nat.mod v 16) (Nat.div v 16)
  let r := kRX.topN20Route20 a.g («over» (times a.G f.q) (Nat.mul p.hi 500000))
  { time := w.time, q := f.q,
    rate := fun k => cond (Nat.beq k 4) r (f.quote p.hi |>.rate k),
    one := vgQ a f, size := size20Route20 f p.hi }

private theorem charge20_eqRoute20 (p : af2) (w : Span) (a : Bounds) (v : Nat) :
    charge20Route20 p w a v = charge p w a v := by
  simp only [charge20Route20, charge, hHR.extend, ratio, size20_eqRoute20, kRX.top_eq20Route20, price20_eqRoute20,
    Bool.cond_eq_ite, Nat.beq_eq]
  rfl

private def point20Route20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (x y z : Nat)
    (v : Nat) : Bool :=
  let a := aay B z
  let w := {m.row y with start := m.tick x, time := m.tick y}
  !reach20Route20 B mode z w ||
    (allowed20Route20 m.law w a v && kRX.enoughRoute20 L nXL (charge20Route20 m.law w a v) (fun _ => 0))

def payLeafRoute20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (p : Part)
    (v : Nat) : Bool :=
  point20Route20 B mode m L nXL p.i p.j p.tag v

private def position20Route20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script) :
    Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => false)
    (fun _ descend x y z i =>
      roadNumeral20Route20 (s.op i) fun c =>
      let t := c%4
      bif Nat.beq t 0 then point20Route20 B mode m L nXL x y z (s.root (Nat.div c 4))
      else
        let low := c >>> 18
        let high := (c >>> 2) % 65536
        bif Nat.beq t 2 then
          roadNumeral20Route20 (left z) fun l =>
          (!Nat.beq l 0) && descend x y l low &&
            roadNumeral20Route20 (right z) (fun r => descend x y r high)
        else
          (t == 1 || decide (x ≤ 0 ∧ 0 ≤ y)) &&
          roadNumeral20Route20 (cond (Nat.beq t 1) ((x+y)/2) 0)
            (fun b => descend x b z low && descend b y z high))

def payRunRoute20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script) :
    Nat → Part → Nat → Bool :=
  fun n p i => position20Route20 B mode m L nXL s n p.i p.j p.tag i

@[simp] private theorem pzero20Route20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script)
    (p : Part) (i : Nat) : payRunRoute20 B mode m L nXL s 0 p i = false := rfl

private theorem tNeZero20Route20 (i : Nat) : (!Nat.beq i 0) = decide (i ≠ 0) := by
  cases i <;> rfl

private theorem psucc20Route20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script)
    (n : Nat) (p : Part) (i : Nat) : payRunRoute20 B mode m L nXL s (n+1) p i =
    (roadNumeral20Route20 (s.op i) fun c =>
      let t := c%4
      bif Nat.beq t 0 then payLeafRoute20 B mode m L nXL p (s.root (Nat.div c 4))
      else
        let low := c >>> 18
        let high := (c >>> 2) % 65536
        bif Nat.beq t 2 then
          roadNumeral20Route20 (left p.tag) fun l =>
          (!Nat.beq l 0) && payRunRoute20 B mode m L nXL s n {p with tag := l} low &&
            roadNumeral20Route20 (right p.tag) (fun r => payRunRoute20 B mode m L nXL s n {p with tag := r} high)
        else
          (t == 1 || decide (p.i ≤ 0 ∧ 0 ≤ p.j)) &&
          roadNumeral20Route20 (cond (Nat.beq t 1) ((p.i+p.j)/2) 0)
            (fun b => payRunRoute20 B mode m L nXL s n {p with j := b} low && payRunRoute20 B mode m L nXL s n {p with i := b} high)) := rfl

theorem payRun_eqRoute20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script)
    (n : Nat) (p : Part) (i : Nat) :
    payRunRoute20 B mode m L nXL s n p i = run B mode m (kRX.score L nXL) s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    rw [psucc20Route20]
    simp only [run, roadNumeral_eq20Route20, Bool.cond_eq_ite, tNeZero20Route20, Nat.beq_eq, ih, payLeafRoute20, point20Route20, leaf, avX.aEe,
      charge20_eqRoute20, allowed20_eqRoute20, reach20_eqRoute20, kRX.enough_eqRoute20, s9C, move]
    split_ifs <;> first | contradiction | rfl | simp only [Bool.and_assoc]

def payFitsRoute20 (B mode : Nat) (m : avX) (L : List Lot) (nXL : Scheme) (s : Script)
    (fuel : Nat) : Bool :=
  decide (4≤s.kind ∧ s.kind≤7 ∧ s.first = nVC s.kind) &&
  payRunRoute20 B mode m L nXL s fuel (m.hHU s) 0

theorem payFits_soundRoute20 {B mode : Nat} {m : avX} {L : List Lot} {nXL : Scheme} {s : Script}
    {fuel : Nat} (h : payFitsRoute20 B mode m L nXL s fuel = true) :
    fits B mode m (kRX.score L nXL) s fuel = true := by
  simpa only [payFitsRoute20, payRun_eqRoute20, fits] using h

end ahk.Certificate.a9e.a9c.aAy.fE4
