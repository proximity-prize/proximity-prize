import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.all false
set_option Elab.async false
/-! Bounded positional representation of integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.IntSum69
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 536870912
abbrev Vec := ℕ → ℤ
abbrev LinearForm := Vec → ℤ
def tail67 (x : Vec) : Vec := fun i => x (i+1)

inductive Fits : ℤ → ℤ → LinearForm → Prop
 | done {r : ℤ} (h : 0 ≤ r) : Fits 0 r (fun _ => 0)
 | put {p r : ℤ} {f : LinearForm} (a : ℤ) (ha : |a| ≤ r) (h : Fits p r f) :
   Fits (a + base67*p) r (fun x => a*x 0 + f (tail67 x))

theorem Fits.nonnegative {p r f} (u : Fits p r f) : 0 ≤ r := by
 cases u with
 | done h => exact h
 | put a ha => exact (abs_nonneg _).trans ha

theorem Fits.weaken {p r s f} (u : Fits p r f) (h : r ≤ s) : Fits p s f := by
 induction u with
 | done hn => exact .done (hn.trans h)
 | put a ha _ ih => exact .put a (ha.trans h) (ih h)

theorem Fits.total {p q r t f g} (u : Fits p r f) (v : Fits q t g) :
 Fits (p+q) (r+t) (fun x => f x + g x) := by
 induction u generalizing q g t with
 | done h =>
   simp only [zero_add]
   exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih =>
   cases v with
   | done ht =>
     simp only [add_zero]
     exact (Fits.put a ha u).weaken (le_add_of_nonneg_right ht)
   | @put q t g b hb v =>
     have h := Fits.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
     rw [show a+base67*p+(b+base67*q)=a+b+base67*(p+q) by ring]
     convert h using 1
     funext x
     ring

theorem Fits.scale {p r f} (k : ℤ) (u : Fits p r f) :
 Fits (k*p) (|k| *r) (fun x => k*f x) := by
 induction u with
 | done h =>
   simp only [mul_zero]
   exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih =>
   have h := Fits.put (k*a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
   rw [show k*(a+base67*p)=k*a+base67*(k*p) by ring]
   convert h using 1
   funext x
   ring

theorem Fits.zero {p r f} (u : Fits p r f) (bound : r < base67) (balance : p = 0)
 (x : Vec) : f x = 0 := by
 induction u generalizing x with
 | done => rfl
 | @put p r f a ha _ ih =>
   have t := abs_lt.mp (lt_of_le_of_lt ha bound)
   have z : a = 0 ∧ p = 0 := by unfold base67 at *;omega
   simp only [z.1, zero_mul, zero_add]
   exact ih bound z.2 _

structure Code where
 val : ℤ
 rad : ℤ

def coeff (i : ℕ) : Code := ⟨base67 ^ i,1⟩
def inc (u v : Code) : Code := ⟨u.val + v.val,u.rad + v.rad⟩
def mul (a : ℤ) (u : Code) : Code := ⟨a * u.val, |a| * u.rad⟩
def atom (n : ℤ) : Code := ⟨n,|n|⟩
def diff (u v : Code) : Code := ⟨u.val - v.val,u.rad + v.rad⟩

abbrev HasCode (q : Code) (f : LinearForm) := Fits q.val q.rad f

theorem coeff_ok (i : ℕ) : HasCode (coeff i) (fun x => x i) := by
 induction i with
 | zero =>
   have a := Fits.put 1 (show |(1:ℤ)| ≤ 1 by decide) (.done (by decide))
   simpa [HasCode,coeff] using a
 | succ i ih =>
   have a := Fits.put 0 (show |(0:ℤ)| ≤ (coeff i).rad by simp [coeff]) ih
   simpa [HasCode,coeff,tail67,pow_succ',base67] using a

theorem atom_ok (n : ℤ) : HasCode (atom n) (fun x => n*x 0) := by
 have h := Fits.put n le_rfl (.done (abs_nonneg _))
 simpa [HasCode,atom] using h

theorem diff_ok {u v f g} (a : HasCode u f) (b : HasCode v g) :
 HasCode (diff u v) (fun x => f x - g x) := by
 simpa [diff,HasCode,sub_eq_add_neg] using a.total (b.scale (-1))

def encode : Expr → Code
 | .num k => atom k
 | .var i => coeff (i+1)
 | .add a b => inc (encode a) (encode b)
 | .sub a b => diff (encode a) (encode b)
 | .neg a => mul (-1) (encode a)
 | .mulL k a | .mulR a k => mul k (encode a)

def eval : Expr → LinearForm
 | .num k => fun x => k * x 0
 | .var i => fun x => x (i+1)
 | .add a b => fun x => eval a x + eval b x
 | .sub a b => fun x => eval a x - eval b x
 | .neg a => fun x => -eval a x
 | .mulL k a | .mulR a k => fun x => k * eval a x

theorem enc_ok (e : Expr) : HasCode (encode e) (eval e) := by
 induction e with
 | num k => exact atom_ok k
 | var i => exact coeff_ok _
 | add _ _ a b => exact a.total b
 | sub _ _ a b => exact diff_ok a b
 | neg _ a => simpa [HasCode,eval,encode,mul] using a.scale (-1)
 | mulL k _ a | mulR _ k a => exact a.scale k

def inputs (c : Context) : Vec
 | 0 => 1
 | i+1 => c.get i

theorem eval_ok (c : Context) (e : Expr) : eval e (inputs c) = e.denote c := by
 induction e <;> simp [eval,inputs,Expr.denote,Var.denote, *,mul_comm]
inductive Formula where
 | le (a b : Expr)
 | lt (a b : Expr)
 | alt (l r : Formula)
 | both (l r : Formula)

def seen (c : Context) : Formula → Prop
 | .le a b => a.denote c ≤ b.denote c
 | .lt a b => a.denote c < b.denote c
 | .alt p q => seen c p ∨ seen c q
 | .both p q => seen c p ∧ seen c q

def pick (s : Bool) : Formula → Formula
 | .alt p q => bif s then q else p
 | p => p
def project (s : Bool) : Formula → Formula
 | .both p q => bif s then q else p
 | p => p

def row : Formula → Code
 | .le a b => diff (encode a) (encode b)
 | .lt a b => diff (inc (encode a) (atom 1)) (encode b)
 | _ => atom 0

def Can (c : Context) (q : Code) := ∃ f, HasCode q f ∧ f (inputs c) ≤ 0
theorem zero_ok (c : Context) : Can c (atom 0) :=
 ⟨_, atom_ok 0, by simp⟩

abbrev Store := Nat → Formula
def known (c : Context) (g : Store) : Prop := ∀ i, seen c (g i)
def follow (g : Store) (i : Nat) (s : Bool) : Store :=
 fun j => bif Nat.beq j i then pick s (g i) else g j

theorem choose {c : Context} {g : Store} (h : known c g) (i : Nat) :
  known c (follow g i false) ∨ known c (follow g i true) := by
 have step (s : Bool) (hs : seen c (pick s (g i))) : known c (follow g i s) := by
  intro j
  by_cases e : j = i
  ·simpa [follow,e] using hs
  ·simpa [follow,e] using h j
 have split : seen c (pick false (g i)) ∨ seen c (pick true (g i)) := by
  have u := h i
  cases eq : g i <;> rw [eq] at u <;> simp_all only [pick, seen, Bool.cond_false, Bool.cond_true, or_self]
  tauto
 exact split.imp (step false) (step true)

theorem extract {c : Context} {u : Formula} (h : seen c u) (s : Bool) :
 Can c (row (project s u)) := by
 have a : seen c (project s u) := by
  cases u <;> cases s <;> simp [project,seen] at * <;> tauto
 generalize project s u = v at a ⊢
 cases v with
 | le x y =>
   refine ⟨_,diff_ok (enc_ok x) (enc_ok y),?_⟩
   simp only [eval_ok]
   exact sub_nonpos.mpr a
 | lt x y =>
   have step : HasCode (inc (encode x) (atom 1)) (fun v => eval x v + 1 * v 0) :=
    (enc_ok x).total (atom_ok 1)
   refine ⟨_,diff_ok step (enc_ok y),?_⟩
   simp only [eval_ok,inputs,one_mul]
   exact sub_nonpos.mpr (Int.add_one_le_of_lt a)
 | alt | both => exact zero_ok _

theorem combine {c : Context} {x y : Code} (m : ℕ) (p : Can c x) (q : Can c y) :
 Can c (inc (mul m x) y) := by
 obtain ⟨f,a,u⟩ := p
 obtain ⟨g,b,v⟩ := q
 exact ⟨_,(a.scale (m:ℤ)).total b,
   add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) u) v⟩

def over (x : Code) : Bool :=
 decide (0 < x.val) && decide (x.rad + x.val < base67)

theorem excess {c : Context} {x : Code} (p : Can c x) (b : over x) : False := by
 obtain ⟨f,a,u⟩ := p
 simp only [over,Bool.and_eq_true, decide_eq_true_eq] at b
 have d := diff_ok a (atom_ok x.val)
 have small : (diff x (atom x.val)).rad < base67 := by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq := d.zero small (sub_self _) (inputs c)
 simp only [inputs,mul_one,sub_eq_zero] at eq
 exact b.1.not_ge (eq ▸ u)

/-- The low eleven bits in a slot select a hypothesis and projection.
The remaining bits give the multiplier. The soundness proof works for
every packet and does not assume any property of the encoding. -/
def packetTerm68 (g : Store) (bits packet i : Nat) : Code :=
 let z := packet >>> (i * bits)
 let a := (z % (1 <<< bits)) / 2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z / 2 % 1024))))

noncomputable def payment (g : Store) (bits n packet : Nat) : Code :=
 Nat.rec (motive := fun _ => Code) (atom 0)
  (fun i acc => inc (packetTerm68 g bits packet i) acc) n

theorem nonpos {c : Context} {g : Store} (h : known c g) (b n k : Nat) :
 Can c (payment g b n k) := by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change Can c (inc (packetTerm68 g b k n) (payment g b n k))
   unfold packetTerm68
   exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i : Nat) (l r : Proof)
 | sum (bits n k : Nat)
/-- A proof can also cite an original assumption directly. The first 512
positions of the initial context have a second address, starting at 512.
Both contexts contain true formulas, so soundness is independent of the
choice of address. -/
def direct68 (initial g : Store) : Store :=
 fun i => bif Nat.ble 512 i then initial (i-512) else g i

theorem direct68_known {c : Context} {initial g : Store}
 (h₀ : known c initial) (h : known c g) :
 known c (direct68 initial g) := by
 intro i
 unfold direct68
 cases Nat.ble 512 i
 ·exact h i
 ·exact h₀ (i-512)

noncomputable def valid (initial g : Store) : Proof → Bool
 | .sum b n k => over (payment (direct68 initial g) b n k)
 | .step i p q => valid initial (follow g i false) p && valid initial (follow g i true) q

theorem impossible {c : Context} {initial g : Store} (h₀ : known c initial)
 (t : Proof) (h : known c g) (check : valid initial g t) : False := by
 induction t generalizing g with
 | sum b n k =>
   exact excess (nonpos (direct68_known h₀ h) b n k) check
 | step i p q ih jh =>
   rw [valid, Bool.and_eq_true] at check
   exact (choose h i).elim (fun l => ih l check.1) (fun r => jh r check.2)

def present (c : Context) : RArray Formula → Prop
 | .leaf f => seen c f
 | .branch _ a b => present c a ∧ present c b

theorem load {c : Context} {t : RArray Formula} (h : present c t) :
 known c t.get := by
 intro i
 induction t with
 | leaf f => exact h
 | branch n a b l r =>
   change present c a ∧ present c b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   ·rw [← RArray.get_eq_getImpl]; exact l h.1
   ·rw [← RArray.get_eq_getImpl]; exact r h.2

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : valid t.get t.get p) : False :=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.IntSum69

namespace ProximityPrize.SubmissionBinaryLower.ContextRows69
open ProximityPrize.SubmissionBinaryLower.IntSum69
private abbrev E := Int.Internal.Linear.Expr
private abbrev F := Formula
private abbrev A := Lean.RArray Formula
abbrev Xa:E:=(.num 0)
abbrev Xb:E:=(.var 7)
abbrev Xo:E:=(.var 8)
abbrev XE:E:=(.var 16)
abbrev Xl:E:=(.num 1)
abbrev XA:E:=(.var 11)
abbrev Xg:E:=(.var 3)
abbrev Xn:E:=(.var 6)
abbrev Xm:E:=(.var 17)
abbrev Xf:E:=(.var 5)
abbrev XF:E:=(.mulL 2 Xf)
abbrev Xd:E:=(.var 15)
abbrev Xp:E:=(.mulL 4 Xd)
abbrev Xe:E:=(.var 0)
abbrev XM:E:=(.sub (.add Xe (.mulL 2 Xb)) Xm)
abbrev Xu:E:=(.var 4)
abbrev XH:E:=(.mulL 2 Xu)
abbrev Xc:E:=(.var 9)
abbrev Xr:E:=(.var 1)
abbrev Xt:E:=(.var 2)
abbrev XB:E:=(.var 12)
abbrev Xs:E:=(.var 10)
abbrev Xq:E:=(.num 2)
abbrev Xw:E:=(.mulL 2 Xg)
abbrev XL:E:=(.mulL 4 Xs)
abbrev Xi:E:=(.var 19)
abbrev XK:E:=(.mulL 2 Xd)
abbrev XG:E:=(.var 22)
abbrev XN:E:=(.mulL 2 Xs)
abbrev Xv:E:=(.var 13)
abbrev XO:E:=(.mulL 6 Xu)
abbrev Xz:E:=(.mulL 4 Xc)
abbrev Xx:E:=(.mulL 2 Xn)
abbrev Xk:E:=(.var 23)
abbrev Xj:E:=(.var 26)
abbrev XD:E:=(.num 4)
abbrev XC:E:=(.neg XD)
abbrev Xy:E:=(.mulL 4 Xk)
abbrev XI:E:=(.neg (.num 8))
abbrev XQ:E:=(.sub Xu (.mulL 1 Xd))
abbrev XJ:E:=(.add (.sub (.mulL 4 Xu) (.mulL 1 Xs)) XB)
abbrev XP:E:=(.sub Xi (.mulL 1 XG))
abbrev Ya(x y:E):E:=.sub x y
abbrev Yb(x y:E):E:=.add x y
abbrev Yc(x y:E):F:=.le x y
abbrev Yd(x:F):A:=.leaf x
abbrev Ye(x y:F):F:=.alt x y
end ProximityPrize.SubmissionBinaryLower.ContextRows69

namespace ProximityPrize.SubmissionBinaryLower.IntSum69.Proof
/-- A weighted sum uses seven bits each for the slot width and the count. -/
instance (u:Nat) : OfNat ProximityPrize.SubmissionBinaryLower.IntSum69.Proof u where
 ofNat := .sum ((u / 128) % 128) (u % 128) (u / 16384)
abbrev d := ProximityPrize.SubmissionBinaryLower.IntSum69.Proof.step
end ProximityPrize.SubmissionBinaryLower.IntSum69.Proof

/- Natural-number evaluation for this positional base. The soundness
proof transports every successful check to the original certificate. -/
namespace ProximityPrize.SubmissionBinaryLower.FastIntSum69
open Int.Internal.Linear
open Lean (RArray)
open IntSum69 (Code Formula Store Proof pick project follow direct68 present)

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
theorem hbase : IntSum69.base67 = 536870912 := rfl

/-- `IntSum69.encode` with core arithmetic only. -/
def encode : Expr → Code
 | .num k => ⟨k, iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (29*(i+1))), 1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val, (encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val, Int.mul (iabs k) (encode a).rad⟩

theorem encode_eq (e : Expr) : encode e = IntSum69.encode e := by
 induction e with
 | num k => simp only [encode, IntSum69.encode, IntSum69.atom, iabs_eq]
 | var i =>
   have h : (Int.ofNat (1 <<< (29*(i+1))) : Int) = (536870912:Int)^(i+1) := by
     rw [Nat.shiftLeft_eq, one_mul, Int.ofNat_eq_coe, Nat.cast_pow, pow_mul]; norm_num
   simp only [encode, IntSum69.encode, IntSum69.coeff, hbase, h]
 | add a b iha ihb => simp only [encode, IntSum69.encode, IntSum69.inc, iha, ihb, hadd]
 | sub a b iha ihb => simp only [encode, IntSum69.encode, IntSum69.diff, iha, ihb, hsub, hadd]
 | neg a ih =>
   simp only [encode, IntSum69.encode, IntSum69.mul, ih, hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode, IntSum69.encode, IntSum69.mul, ih, iabs_eq, hmul]
 | mulR a k ih => simp only [encode, IntSum69.encode, IntSum69.mul, ih, iabs_eq, hmul]

theorem rad_nonneg (e : Expr) : 0 ≤ (IntSum69.encode e).rad := by
 induction e with
 | num k => simp [IntSum69.encode, IntSum69.atom]
 | var i => simp [IntSum69.encode, IntSum69.coeff]
 | add a b iha ihb => simp only [IntSum69.encode, IntSum69.inc]; omega
 | sub a b iha ihb => simp only [IntSum69.encode, IntSum69.diff]; omega
 | neg a ih => simp only [IntSum69.encode, IntSum69.mul]; simpa using ih
 | mulL k a ih => simp only [IntSum69.encode, IntSum69.mul]; exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [IntSum69.encode, IntSum69.mul]; exact mul_nonneg (abs_nonneg _) ih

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

theorem rowF_eq (f : Formula) : rowF f = IntSum69.row f := by
 cases f with
 | le a b => simp only [rowF, IntSum69.row, IntSum69.diff, encode_eq, hsub, hadd]
 | lt a b =>
   simp only [rowF, IntSum69.row, IntSum69.diff, IntSum69.inc, IntSum69.atom, encode_eq, hsub, hadd]
   simp
 | alt l r => simp [rowF, IntSum69.row, IntSum69.atom]
 | both l r => simp [rowF, IntSum69.row, IntSum69.atom]

theorem row_rad (f : Formula) : 0 ≤ (IntSum69.row f).rad := by
 cases f with
 | le a b => simp only [IntSum69.row, IntSum69.diff]; have := rad_nonneg a; have := rad_nonneg b; omega
 | lt a b =>
   simp only [IntSum69.row, IntSum69.diff, IntSum69.inc, IntSum69.atom]
   have := rad_nonneg a; have := rad_nonneg b; simp; omega
 | alt l r => simp [IntSum69.row, IntSum69.atom]
 | both l r => simp [IntSum69.row, IntSum69.atom]

theorem rowN_eq (f : Formula) : toCode (rowN f) = IntSum69.row f := by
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
  toCode (addN x a c) = IntSum69.inc (IntSum69.mul (Int.ofNat a) (toCode c)) (toCode x) := by
 simp only [addN, toCode, IntSum69.inc, IntSum69.mul, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring

def overN (x : Acc) : Bool := Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 536870912 x.n)

theorem overN_sound (x : Acc) (h : overN x = true) : IntSum69.over (toCode x) = true := by
 simp only [overN, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int) + ((x.p:Int) - x.n) < IntSum69.base67)) = true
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
  toCode (payN initial g bits n k) = IntSum69.payment (direct68 initial g) bits n k := by
 induction n with
 | zero => simp [payN, IntSum69.payment, toCode, IntSum69.atom]
 | succ n ih =>
   change toCode (addN (payN initial g bits n k) _ _) = IntSum69.inc (IntSum69.packetTerm68 (direct68 initial g) bits k n) (IntSum69.payment (direct68 initial g) bits n k)
   rw [addN_eq, ih, pickRow_eq, rowN_eq]
   rfl

def validN (initial g : Store) : Proof → Bool
 | .sum b n k => overN (payN initial g b n k)
 | .step i p q => validN initial (follow g i false) p && validN initial (follow g i true) q

theorem validN_sound (initial : Store) (p : Proof) :
  ∀ g, validN initial g p = true → IntSum69.valid initial g p = true := by
 induction p with
 | sum b n k =>
   intro g h
   simp only [validN] at h
   simp only [IntSum69.valid, ← payN_eq]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   intro g h
   simp only [validN, Bool.and_eq_true] at h
   simp only [IntSum69.valid, Bool.and_eq_true]
   exact ⟨ihp _ h.1, ihq _ h.2⟩

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validN t.get t.get p = true) : False :=
 IntSum69.sumFalse c t p h (validN_sound _ p _ cert)
end ProximityPrize.SubmissionBinaryLower.FastIntSum69
