import ProximityPrize.SubmissionBinaryLower.Mask71
set_option linter.all false
set_option Elab.async false

/-! Faster kernel evaluation of the `IntSum67` certificate checkers.

`IntSum67.valid` and `IntSum67.M71.check` evaluate integer linear forms through
`|·|`, `^` and the order instances of `ℤ`; the kernel unfolds these through the
algebraic hierarchy for every packet of a certificate.  The checkers below read
exactly the same certificates (the same `RArray Formula` and `Proof` terms) but
accumulate the positional codes as triples of natural numbers, so every packet
costs a few primitive `Nat` operations, and they look a fact up only after its
address has become a numeral, so repeated citations of a fact are answered by
the kernel's cache instead of a new walk through the store.  Each checker is proved to imply the
original one, and the `sumFalse` lemmas simply forward to the original ones. -/
namespace ProximityPrize.SubmissionBinaryLower.FastSum72
open Int.Internal.Linear
open Lean (RArray)
open IntSum67 (Code Formula Store Proof pick project follow direct68 present)

/-- `|a|` computed without type classes. -/
def iabs : Int → Int
 | .ofNat n => .ofNat n
 | .negSucc n => .ofNat (n+1)

theorem iabs_eq (a : Int) : iabs a = |a| := by
 cases a with
 | ofNat n => simp [iabs]
 | negSucc n =>
   show Int.ofNat (n+1) = |Int.negSucc n|
   rw [abs_of_neg (Int.negSucc_lt_zero n), Int.negSucc_eq, Int.ofNat_eq_coe]
   push_cast; ring

theorem hadd (a b : Int) : Int.add a b = a + b := rfl
theorem hsub (a b : Int) : Int.sub a b = a - b := rfl
theorem hmul (a b : Int) : Int.mul a b = a * b := rfl
theorem hneg (a : Int) : Int.neg a = -a := rfl
theorem hbase : IntSum67.base67 = 33554432 := rfl

/-- `IntSum67.encode` with core arithmetic only. -/
def encode : Expr → Code
 | .num k => ⟨k, iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (25*(i+1))), 1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val, (encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val, Int.mul (iabs k) (encode a).rad⟩

theorem encode_eq (e : Expr) : encode e = IntSum67.encode e := by
 induction e with
 | num k => simp only [encode, IntSum67.encode, IntSum67.atom, iabs_eq]
 | var i =>
   have h : (Int.ofNat (1 <<< (25*(i+1))) : Int) = (33554432:Int)^(i+1) := by
     rw [Nat.shiftLeft_eq, one_mul, Int.ofNat_eq_coe, Nat.cast_pow, pow_mul]; norm_num
   simp only [encode, IntSum67.encode, IntSum67.coeff, hbase, h]
 | add a b iha ihb => simp only [encode, IntSum67.encode, IntSum67.inc, iha, ihb, hadd]
 | sub a b iha ihb => simp only [encode, IntSum67.encode, IntSum67.diff, iha, ihb, hsub, hadd]
 | neg a ih =>
   simp only [encode, IntSum67.encode, IntSum67.mul, ih, hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode, IntSum67.encode, IntSum67.mul, ih, iabs_eq, hmul]
 | mulR a k ih => simp only [encode, IntSum67.encode, IntSum67.mul, ih, iabs_eq, hmul]

theorem rad_nonneg (e : Expr) : 0 ≤ (IntSum67.encode e).rad := by
 induction e with
 | num k => simp [IntSum67.encode, IntSum67.atom]
 | var i => simp [IntSum67.encode, IntSum67.coeff]
 | add a b iha ihb => simp only [IntSum67.encode, IntSum67.inc]; omega
 | sub a b iha ihb => simp only [IntSum67.encode, IntSum67.diff]; omega
 | neg a ih => simp only [IntSum67.encode, IntSum67.mul]; simpa using ih
 | mulL k a ih => simp only [IntSum67.encode, IntSum67.mul]; exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [IntSum67.encode, IntSum67.mul]; exact mul_nonneg (abs_nonneg _) ih

/-- Codes as natural-number triples: value `p - n`, radius `r`. -/
structure Acc where
 p : Nat
 n : Nat
 r : Nat

def toCode (x : Acc) : Code := ⟨(x.p : Int) - x.n, x.r⟩

def ofCode (c : Code) : Acc := ⟨c.val.toNat, (Int.neg c.val).toNat, c.rad.toNat⟩

def rowF : Formula → Code
 | .le a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .lt a b => ⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
              Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _ => ⟨0, 0⟩

def rowN (f : Formula) : Acc := ofCode (rowF f)

theorem rowF_eq (f : Formula) : rowF f = IntSum67.row f := by
 cases f with
 | le a b => simp only [rowF, IntSum67.row, IntSum67.diff, encode_eq, hsub, hadd]
 | lt a b =>
   simp only [rowF, IntSum67.row, IntSum67.diff, IntSum67.inc, IntSum67.atom, encode_eq, hsub, hadd]
   simp
 | alt l r => simp [rowF, IntSum67.row, IntSum67.atom]
 | both l r => simp [rowF, IntSum67.row, IntSum67.atom]

theorem row_rad (f : Formula) : 0 ≤ (IntSum67.row f).rad := by
 cases f with
 | le a b => simp only [IntSum67.row, IntSum67.diff]; have := rad_nonneg a; have := rad_nonneg b; omega
 | lt a b =>
   simp only [IntSum67.row, IntSum67.diff, IntSum67.inc, IntSum67.atom]
   have := rad_nonneg a; have := rad_nonneg b; simp; omega
 | alt l r => simp [IntSum67.row, IntSum67.atom]
 | both l r => simp [IntSum67.row, IntSum67.atom]

theorem rowN_eq (f : Formula) : toCode (rowN f) = IntSum67.row f := by
 have h := row_rad f
 rw [← rowF_eq] at h ⊢
 simp only [rowN, ofCode, toCode]
 congr 1
 · exact Int.toNat_sub_toNat_neg _
 · exact Int.toNat_of_nonneg h

/-- Row of a projected fact.  The match exposes the evaluated fact, so the
kernel meets the same closed term `rowN f` for every packet citing `f`. -/
def rowS (s : Bool) : Formula → Acc
 | .le a b => rowN (.le a b)
 | .lt a b => rowN (.lt a b)
 | .alt _ _ => ⟨0,0,0⟩
 | .both p q => bif s then rowN q else rowN p

theorem rowS_eq (s : Bool) (f : Formula) : rowS s f = rowN (project s f) := by
 cases f <;> cases s <;> rfl

/-- `g a`, but the kernel first turns `a` into a numeral (the `Nat.rec` step
exposes it), so every packet citing the same fact meets the same closed term
and the kernel's cache answers it. -/
def atN {α : Type} (g : Nat → α) (a : Nat) : α :=
 Nat.rec (motive := fun _ => α) (g 0) (fun m _ => g (Nat.succ m)) a

theorem atN_eq {α : Type} (g : Nat → α) (a : Nat) : atN g a = g a := by
 cases a <;> rfl

/-- One packet: add `a` times the row `c`. -/
def addN (x : Acc) (a : Nat) (c : Acc) : Acc :=
 ⟨Nat.add x.p (Nat.mul a c.p), Nat.add x.n (Nat.mul a c.n), Nat.add x.r (Nat.mul a c.r)⟩

theorem addN_eq (x : Acc) (a : Nat) (c : Acc) :
  toCode (addN x a c) = IntSum67.inc (IntSum67.mul (Int.ofNat a) (toCode c)) (toCode x) := by
 simp only [addN, toCode, IntSum67.inc, IntSum67.mul, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring

def overN (x : Acc) : Bool := Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 33554432 x.n)

theorem overN_sound (x : Acc) (h : overN x = true) : IntSum67.over (toCode x) = true := by
 simp only [overN, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int) + ((x.p:Int) - x.n) < IntSum67.base67)) = true
 rw [hbase]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 omega

/-! ### The original checker -/

def rowAt (initial g : Store) (a : Nat) (s : Bool) : Acc :=
 bif Nat.ble 512 a then atN (fun j => rowS s (initial j)) (a - 512) else atN (fun j => rowS s (g j)) a

def pickRow (initial g : Store) (a : Nat) (s : Bool) : Acc :=
 bif s then rowAt initial g a true else rowAt initial g a false

theorem pickRow_eq (initial g : Store) (a : Nat) (s : Bool) :
  pickRow initial g a s = rowN (project s (direct68 initial g a)) := by
 have h : rowAt initial g a s = rowN (project s (direct68 initial g a)) := by
  unfold rowAt direct68
  cases Nat.ble 512 a <;> simp only [cond, atN_eq, rowS_eq]
 cases s <;> exact h

def payN (initial g : Store) (bits n k : Nat) : Acc :=
 Nat.rec (motive := fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
   let z := k >>> (i*bits)
   addN acc ((z % (1 <<< bits)) / 2048) (pickRow initial g (z/2 % 1024) (Nat.beq (z%2) 1))) n

theorem payN_eq (initial g : Store) (bits n k : Nat) :
  toCode (payN initial g bits n k) = IntSum67.payment (direct68 initial g) bits n k := by
 induction n with
 | zero => simp [payN, IntSum67.payment, toCode, IntSum67.atom]
 | succ n ih =>
   change toCode (addN (payN initial g bits n k) _ _) = IntSum67.inc (IntSum67.packetTerm68 (direct68 initial g) bits k n) (IntSum67.payment (direct68 initial g) bits n k)
   rw [addN_eq, ih, pickRow_eq, rowN_eq]
   rfl

def validN (initial g : Store) : Proof → Bool
 | .sum b n k => overN (payN initial g b n k)
 | .step i p q => validN initial (follow g i false) p && validN initial (follow g i true) q

theorem validN_sound (initial : Store) (p : Proof) :
  ∀ g, validN initial g p = true → IntSum67.valid initial g p = true := by
 induction p with
 | sum b n k =>
   intro g h
   simp only [validN] at h
   simp only [IntSum67.valid, ← payN_eq]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   intro g h
   simp only [validN, Bool.and_eq_true] at h
   simp only [IntSum67.valid, Bool.and_eq_true]
   exact ⟨ihp _ h.1, ihq _ h.2⟩

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validN t.get t.get p = true) : False :=
 IntSum67.sumFalse c t p h (validN_sound _ p _ cert)

/-! ### The `M71` checker -/
namespace M
open IntSum67.M71 (get addr required)

def rowAtM (g : Store) (a : Nat) (s : Bool) : Acc := atN (fun j => rowS s (get g j)) a

def pickRowM (g : Store) (a : Nat) (s : Bool) : Acc :=
 bif s then rowAtM g a true else rowAtM g a false

theorem pickRowM_eq (g : Store) (a : Nat) (s : Bool) :
  pickRowM g a s = rowN (project s (get g a)) := by
 cases s <;> simp only [pickRowM, rowAtM, cond, atN_eq, rowS_eq]

def payM (g : Store) (b n k : Nat) : Acc :=
 Nat.rec (motive := fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
   let z := k >>> (i*b)
   addN acc ((z % (1 <<< b)) / 4096) (pickRowM g (addr z) (Nat.beq (z%2) 1))) n

theorem payM_eq (g : Store) (b n k : Nat) :
  toCode (payM g b n k) = IntSum67.M71.amount g b n k := by
 induction n with
 | zero => simp [payM, IntSum67.M71.amount, toCode, IntSum67.atom]
 | succ n ih =>
   change toCode (addN (payM g b n k) _ _) = IntSum67.inc (IntSum67.M71.item g b (k >>> (n*b))) (IntSum67.M71.amount g b n k)
   rw [addN_eq, ih, pickRowM_eq, rowN_eq]
   rfl

def checkM (g : Store) : Proof → Bool
 | .step _ p q => checkM g p && checkM g q
 | .sum b n k => overN (payM g b n k)

theorem checkM_sound (g : Store) (p : Proof) (h : checkM g p = true) :
  IntSum67.M71.check g p = true := by
 induction p with
 | sum b n k =>
   simp only [checkM] at h
   simp only [IntSum67.M71.check, ← payM_eq]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   simp only [checkM, Bool.and_eq_true] at h
   simp only [IntSum67.M71.check, Bool.and_eq_true]
   exact ⟨ihp h.1, ihq h.2⟩

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : (checkM t.get p && Nat.beq (required p) 0) = true) : False := by
 rw [Bool.and_eq_true] at cert
 exact IntSum67.M71.sumFalse c t p h (by rw [Bool.and_eq_true]; exact ⟨checkM_sound _ _ cert.1, cert.2⟩)
end M
end ProximityPrize.SubmissionBinaryLower.FastSum72
