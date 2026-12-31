import ProximityPrize.SubmissionLower.WideCore7117
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 45000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Peak.Tape
open Iris71.Dual

def improve (u x : Nat) := Nat.shiftRight (Nat.add x (Nat.div u x)) 1
def lower (u : Nat) :=
  let a := Nat.shiftLeft 1 (Nat.add 1 (Nat.shiftRight (Nat.log2 u) 1))
  let x := improve u (improve u (improve u (improve u (improve u (improve u (improve u a))))))
  match Nat.ble (Nat.mul x x) u with
  | true => x
  | false => Nat.sub x 1
def upper (u : Nat) :=
  match Nat.beq u 0 with
  | true => 0
  | false => Nat.add 1 (lower (Nat.sub u 1))

def right (s : Sheet) (p : Part) (d : Nat) :=
  let n := reciprocalN (s.law.tax.L₂*d)
  match Nat.beq n 0 with
  | true => 0
  | false =>
    let x := overUp (timesUp (timesUp d d) ((s.window p).J-p.lo/2)) n
    upper (upper (Nat.mul (Nat.pow x 3) 100000000))

def level (s : Sheet) (p : Part) (k i : Nat) :=
  match Nat.ble 13 k with
  | true =>
    let d := s.top p k
    (upper (Nat.mul (Nat.add 100000000 (timesUp 119700000 d)) 100000000),
      match Nat.beq k 14 with
      | false => 0
      | true => right s p d)
  | false =>
    match Nat.beq i 0 with
    | true => (0,0)
    | false =>
      let v := lower (Nat.mul 4 (Nat.mul (s.law.tax.A i) (s.book p.tag).z))
      (Nat.add i (Nat.shiftLeft v 4),0)

def allowed (m : Program) (p : Part) (k t : Nat) :=
  decide (t=1 ∨ 9 ≤ k ∨ 3 < k ∧ (m.sheet.book p.tag).l ≠ 0)

def walk (m : Program) (k : Nat) : Nat → Part → Nat → Nat
  | 0,_,_ => 0
  | d+1,p,n =>
    let t := Nat.mod n 4
    let q := Nat.shiftRight n 2
    match Nat.beq t 0 || Nat.beq t 3 with
    | true =>
      let u := Nat.beq t 3
      let b := level m.sheet p k (if u then Nat.mod q 16 else 0)
      match QuickWide.leaf m p k b.1 b.2 with
      | false => 0
      | true => if u then Nat.shiftRight q 4 else q
    | false =>
      match allowed m p k t with
      | false => 0
      | true =>
        let a := walk m k d (m.sheet.child p k t false) q
        match Nat.beq a 0 with
        | true => 0
        | false => walk m k d (m.sheet.child p k t true) a

def test (m : Program) (k first data : Nat) :=
  Nat.beq (walk m k 30 (m.sheet.beginAt ⟨k,first,fun _ => 0,fun _ => 0⟩) data) 1
variable {m : Program} {p : Part} {k first i d : Nat}

/-- On a binary tree of depth d the pre-order program occupies at most
    2^d-1 addresses. Store the right child at the midpoint of the free interval. -/
private def Built (m : Program) (p : Part) (k first d i : Nat) : Prop :=
  ∃ a b : Nat → Nat, ∀ f g : Nat → Nat,
    (∀ j, i ≤ j → j+1 < i+2^d → f j = a j ∧ g j = b j) →
    m.wideRun ⟨k,first,f,g⟩ d p i = true

private theorem tip {v y : Nat} (h : QuickWide.leaf m p k v y = true) :
    Built m p k first (d+1) i := by
  refine ⟨fun _ => 4*v,fun _ => y,?_⟩
  intro f g fg
  obtain ⟨hf,hg⟩ := fg i (Nat.le_refl _) (by have : 0 < 2^d := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega)
  change f i = 4*v at hf
  change g i = y at hg
  rw [QuickWide.leaf_eq] at h
  simpa only [Program.wideRun,hf,hg,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide : 0<4),
    if_true] using h

private theorem join {t : Nat} (ht : t=1 ∨ t=2) (hw : allowed m p k t = true)
    (hl : Built m (m.sheet.child p k t false) k first d (i+1))
    (hr : Built m (m.sheet.child p k t true) k first d (i+2^d)) :
    Built m p k first (d+1) i := by
  obtain ⟨a,b,h₁⟩ := hl
  obtain ⟨c,e,h₂⟩ := hr
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  let op (j : Nat) := if j = i then 4*2^d+t else if j < i+2^d then a j else c j
  let root (j : Nat) := if j < i+2^d then b j else e j
  refine ⟨op,root,?_⟩
  intro f g hg
  have hq (j) (hj : i ≤ j) (hu : j+1 < i+2^d*2) := hg j hj (by rw [Nat.pow_succ];omega)
  have f₀ : f i = 4*2^d+t := by simpa only [op,if_true] using (hq i (Nat.le_refl _) (by omega)).1
  have fl := h₁ f g (by
    intro j hj hu
    simpa only [op,root,if_neg (show j ≠ i by omega),if_pos (show j < i+2^d by omega)] using
      hq j (by omega) (by omega))
  have fr := h₂ f g (by
    intro j hj hu
    simpa only [op,root,if_neg (show j ≠ i by omega),if_neg (Nat.not_lt_of_ge hj)] using
      hq j (by omega) (by omega))
  have hp' := of_decide_eq_true hw
  have hmod : f i % 4 = t := by omega
  have hdiv : f i / 4 = 2^d := by omega
  rw [Program.wideRun]
  simp only [hmod,hdiv,if_neg (show t ≠ 0 by omega),decide_eq_true hp',fl,fr]
  rfl

private theorem build {n : Nat} (h : walk m k d p n ≠ 0) : Built m p k first d i := by
  induction d generalizing p n i with
  | zero => exact (h rfl).elim
  | succ d ih =>
    rw [walk] at h
    dsimp only at h
    split at h
    · split at h
      · exact (h rfl).elim
      · exact tip (by assumption)
    · split at h
      · exact (h rfl).elim
      · split at h
        · exact (h rfl).elim
        · rename_i _ ht _ hw _ hl
          have hn : n%4 = 1 ∨ n%4 = 2 := by
            have hne : n%4 ≠ 0 := fun e => by change ((n%4).beq 0 || (n%4).beq 3) = false at ht;rw [e] at ht; contradiction
            have hne' : n%4 ≠ 3 := fun e => by change ((n%4).beq 0 || (n%4).beq 3) = false at ht; rw [e] at ht; contradiction
            omega
          apply join hn hw
          · apply ih (n:=n >>> 2)
            intro he
            change (walk m k d (m.sheet.child p k (n%4) false) (n >>> 2)).beq 0 = false at hl
            rw [he] at hl
            contradiction
          exact ih h

private theorem synthesis (m : Program) (k first data : Nat) :
    ∃ f g : Nat → Nat, test m k first data = true → m.wideFits ⟨k,first,f,g⟩ = true := by
  by_cases h : test m k first data = true
  · have hw : walk m k 30 (m.sheet.beginAt ⟨k,first,fun _ => 0,fun _ => 0⟩) data ≠ 0 := by
      have h₁ := Nat.eq_of_beq_eq_true h
      omega
    obtain ⟨a,b,hab⟩ := build (first:=first) (i:=0) hw
    exact ⟨a,b,fun _ => hab a b (fun _ _ _ => ⟨rfl,rfl⟩)⟩
  exact ⟨fun _ => 0,fun _ => 0,fun e => (h e).elim⟩

noncomputable def script (m : Program) (k first data : Nat) : Script :=
  ⟨k,first,(synthesis m k first data).choose, (synthesis m k first data).choose_spec.choose⟩

theorem sound (m : Program) (k first data : Nat) (h : test m k first data = true) :
    m.wideFits (script m k first data) = true :=
  (synthesis m k first data).choose_spec.choose_spec h
end Iris71.Certificate.Corridor.Auction.Peak.Tape
