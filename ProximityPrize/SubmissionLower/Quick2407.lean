import ProximityPrize.SubmissionLower.Band78_CaseI2Core
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Koala6980.Quick
open Koala6978.Band78.CaseI2Core
abbrev Tier := Option (Fin 7)

structure Cell where
  a : Nat
  l : Nat
  s : Nat
  direct : Nat
  fee : Tier → Box

abbrev Domain := List (List Cell)
def atD {α : Type} (l : List α) (i : Nat) (z : α) := (l[i]?).getD z

structure Plan (P : Type) where
  who : P
  bad : Nat
  marked : Nat
  bills : List Box

inductive Tree (P : Type) where
  | leaf (t : Tier) (plans : List (Plan P)) (edges : List (Nat × Nat))
  | fork (i cut : Nat) (left right : Tree P)

def fits (p : FastProf) (x : Box) (books : List BookS2) : Bool :=
  fitsAnyBookS2 books p.pc p.dc p.wc p.oC p.sC (p.affFee + x.f) x.e x.v

def add (x y : Box) : Box := ⟨x.f+y.f,x.e+y.e,x.v+y.v⟩
def zero : Box := ⟨0,0,0⟩
def total (b : List Box) : Box := b.foldr add zero

def live (part : List Nat) (prof : FastProf) (i : Nat) : Bool :=
  !(Nat.beq (Nat.land (atD part i 0) (31-prof.km)) 0)

def feeAt {P : Type} (p : Plan P) (t : Tier) (i : Nat) (c : Cell) : Box :=
  if p.marked.testBit i then c.fee (if p.bad.testBit i then none else t)
  else ⟨c.direct,0,0⟩

def bound (a b : Box) : Bool := Nat.ble a.f b.f && Nat.ble a.e b.e && Nat.ble a.v b.v

structure Input (P : Type) where
  books : List BookS2
  part : List Nat
  allowed : P → Bool
  prof : P → FastProf
  seed : Fin 7 → Nat → Nat

variable {P : Type}

def planOk (d : Input P) (z : Domain) (t : Tier) (p : Plan P) : Bool :=
  let prof := d.prof p.who
  d.allowed p.who && Nat.beq p.bills.length d.part.length &&
  fits prof (total p.bills) d.books &&
  (List.range d.part.length).all fun i =>
    !(live d.part prof i) || (atD z i []).all fun c =>
      bound (feeAt p t i c) (atD p.bills i zero)

def edge (d : Input P) (t : Tier) (x y : Cell) : Bool :=
  match t with
  | none => false
  | some u => Nat.ble (d.seed u (x.a+y.a)) (x.l+y.l)

def edgeOk (d : Input P) (z : Domain) (t : Tier) (ij : Nat × Nat) : Bool :=
  let i := ij.1
  let j := ij.2
  Nat.blt i d.part.length && Nat.blt j d.part.length && !(Nat.beq i j) &&
    (atD z i []).all (fun a => (atD z j []).all (edge d t a))

def covers (n : Nat) (ps : List (Plan P)) (es : List (Nat × Nat)) (bad : Nat) : Bool :=
  ps.any (fun p => (List.range n).all fun i => !(bad.testBit i) || p.bad.testBit i) ||
    es.any (fun ij => bad.testBit ij.1 && bad.testBit ij.2)

def under (cut : Nat) (x : Cell) : Bool := Nat.ble (x.s + 5*x.a) cut

def side (z : Domain) (i cut : Nat) (b : Bool) : Domain :=
  z.set i ((atD z i []).filter (fun c => (under cut c == b)))

def check (d : Input P) : Tree P → Domain → Bool
  | .leaf t ps es, z =>
    ps.all (planOk d z t) && es.all (edgeOk d z t) &&
      (List.range (2^d.part.length)).all (covers d.part.length ps es)
  | .fork i cut l r, z =>
    check d l (side z i cut true) && check d r (side z i cut false)

def Selected (n : Nat) (z : Domain) (x : Nat → Cell) : Prop :=
  z.length = n ∧ ∀ i, i < n → x i ∈ atD z i []

def Independent (d : Input P) (x : Nat → Cell) (bad : Tier → Nat) : Prop :=
  ∀ t, bad t < 2^d.part.length ∧
    ∀ i j, i < d.part.length → j < d.part.length → i ≠ j →
    (bad t).testBit i = true → (bad t).testBit j = true → edge d t (x i) (x j) = false

def Pays (d : Input P) (x : Nat → Cell) (bad : Tier → Nat) (t : Tier) (p : Plan P) : Prop :=
  d.allowed p.who = true ∧ p.bills.length = d.part.length ∧
  fits (d.prof p.who) (total p.bills) d.books = true ∧
  ∀ i, i < d.part.length → live d.part (d.prof p.who) i = true →
    ((bad t).testBit i = true → p.bad.testBit i = true) ∧
    BoxLe (feeAt p t i (x i)) (atD p.bills i zero)

theorem selected_side {n : Nat} {z : Domain} {x : Nat → Cell} (hx : Selected n z x) (i cut : Nat) :
    Selected n (side z i cut (under cut (x i))) x := by
  refine ⟨by simp [side, hx.1], ?_⟩
  intro j hj
  have hm := hx.2 j hj
  by_cases he : j = i
  · subst j
    have hi : i < z.length := hx.1.symm ▸ hj
    simpa only [side, atD, List.getElem?_set, hi, ↓reduceIte, Option.getD_some, List.mem_filter,
      beq_self_eq_true, and_true] using hm
  · simpa [side, atD, List.getElem?_set, he, Ne.symm he] using hm

theorem sound {d : Input P} {z : Domain} {x : Nat → Cell} {bad : Tier → Nat}
    {tr : Tree P} (verified : check d tr z = true)
    (hx : Selected d.part.length z x) (indep : Independent d x bad) :
    ∃ t p, Pays d x bad t p := by
  induction tr generalizing z with
  | fork i cut l r ihl ihr =>
    rw [check, Bool.and_eq_true] at verified
    have h := selected_side hx i cut
    cases he : under cut (x i) <;> rw [he] at h
    · exact ihr verified.2 h
    · exact ihl verified.1 h
  | leaf t ps es =>
    rw [check, Bool.and_eq_true, Bool.and_eq_true] at verified
    obtain ⟨⟨pv,ev⟩,cv⟩ := verified
    obtain ⟨lt, no⟩ := indep t
    have hv := List.all_eq_true.mp cv (bad t) (List.mem_range.mpr lt)
    rw [covers, Bool.or_eq_true] at hv
    rcases hv with hp|he
    · obtain ⟨p,mem,inc⟩ := List.any_eq_true.mp hp
      have ok := List.all_eq_true.mp pv p mem
      simp only [planOk, Bool.and_eq_true, Nat.beq_eq] at ok
      obtain ⟨⟨⟨allow,len⟩,fit⟩,rooms⟩ := ok
      refine ⟨t,p,allow,len,fit,?_⟩
      intro i hi usable
      have h := List.all_eq_true.mp rooms i (List.mem_range.mpr hi)
      have ex := List.all_eq_true.mp inc i (List.mem_range.mpr hi)
      rw [usable, Bool.not_true, Bool.false_or] at h
      refine ⟨fun hbad => ?_, ?_⟩
      · simpa [hbad] using ex
      · have xx := List.all_eq_true.mp h _ (hx.2 i hi)
        simp only [bound, Bool.and_eq_true, Nat.ble_eq] at xx
        exact ⟨xx.1.1,xx.1.2,xx.2⟩
    · obtain ⟨⟨i,j⟩,mem,h⟩ := List.any_eq_true.mp he
      have ok := List.all_eq_true.mp ev (i,j) mem
      simp only [edgeOk, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨hi,hj⟩,hne⟩,all⟩ := ok
      have eq := List.all_eq_true.mp (List.all_eq_true.mp all _ (hx.2 i hi)) _ (hx.2 j hj)
      rw [Bool.and_eq_true] at h
      have ne : i ≠ j := fun he => by subst j; simp at hne
      rw [no i j hi hj ne h.1 h.2] at eq
      contradiction

#print axioms sound
end Koala6980.Quick
