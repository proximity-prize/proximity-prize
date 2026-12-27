import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.all false

/-! The companion inequalities use larger coefficients than IntSum67. The radix below reserves 47 bits to separate coordinates of the resulting integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.IntSum72
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 140737488355328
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
end ProximityPrize.SubmissionBinaryLower.IntSum72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.IntSum72.M71
open Int.Internal.Linear
open Lean (RArray)

def right (u : Formula) : Nat → Formula
 | 0 => u
 | n+1 => pick true (right u n)
def get (g : Store) (i : Nat) : Formula :=
 let j := i/128
 let u := right (g (i%128)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u

def mark (i : Nat) : Nat := bif Nat.ble 128 i then 1 <<< i else 0
def erase (x i : Nat) : Nat := x ^^^ (x &&& (1 <<< i))
def holds (c : Context) (g : Store) (x : Nat) : Prop :=
 ∀ i, x.testBit i → seen c (get g i)

variable {c : Context} {g : Store} {x y : Nat}
theorem union (h : holds c g (x ||| y)) : holds c g x ∧ holds c g y :=
 ⟨fun i e => h i (by simp [e]),fun i e => h i (by simp [e])⟩

theorem restore {i : Nat} (h : holds c g (erase x i)) (s : seen c (get g i)) :
 holds c g x := by
 intro j hj
 by_cases e : i=j
 · exact e ▸ s
 apply h
 have hi : (1 <<< i : Nat).testBit j = false := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase, hi, hj]

theorem obtain_one (a : known c g) (i : Nat) (h : holds c g (mark i)) :
 seen c (get g i) := by
 by_cases b : 128 ≤ i
 · apply h
   simp [mark, b, Nat.shiftLeft_eq]
 have u : i / 128 = 0 := by omega
 have v : i % 128 = i := by omega
 simpa [get,u,v,right] using a i

def node (i : Nat) := (i%128) + 256*(i/128)
theorem choose_one (i : Nat) (s : seen c (get g (node i))) :
 seen c (get g (node i + 128)) ∨ seen c (get g (node i + 256)) := by
 have h₀ : node i%128 = i%128 := by unfold node;omega
 have h₁ : (node i+128)%128 = i%128 := by unfold node;omega
 have h₂ : (node i+256)%128 = i%128 := by unfold node;omega
 have h₃ : node i/128 = 2*(i/128) := by unfold node;omega
 have h₄ : (node i+128)/128 = 2*(i/128)+1 := by unfold node;omega
 have h₅ : (node i+256)/128 = 2*(i/128)+2 := by unfold node;omega
 have h₆ : (2*(i/128)+1)%2 = 1 := by omega
 have h₇ : (2*(i/128)+1)/2 = i/128 := by omega
 have h₈ : (2*(i/128)+2)/2 = i/128+1 := by omega
 have h₉ : (2*(i/128)+2)%2 = 0 := by omega
 have hₐ : 2*(i/128)%2 = 0 := by omega
 have h_b : 2*(i/128)/2 = i/128 := by omega
 simp only [get,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hₐ,h_b,right] at s ⊢
 change seen c (right (g (i%128)) (i/128)) at s
 change seen c (pick false (right (g (i%128)) (i/128))) ∨
    seen c (pick true (right (g (i%128)) (i/128)))
 generalize right (g (i%128)) (i/128) = u at *
 cases u <;> simp [pick,seen] at * <;> exact s

def addr (z : Nat) : Nat := z / 2 % 2048
def item (g : Store) (b z : Nat) : Code :=
 mul (Int.ofNat ((z % (1 <<< b)) / 4096))
   (row (project (Nat.beq (z%2) 1) (get g (addr z))))
noncomputable def amount (g : Store) (b n k : Nat) : Code :=
 Nat.rec (motive := fun _ => Code) (atom 0)
  (fun i acc => inc (item g b (k >>> (i*b))) acc) n
def need (b n k : Nat) : Nat :=
 Nat.rec (motive := fun _ => Nat) 0
  (fun i acc => mark (addr (k >>> (i*b))) ||| acc) n

theorem avail (a : known c g) (b n k : Nat) (h : holds c g (need b n k)) :
 Can c (amount g b n k) := by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change holds c g (mark (addr (k >>> (n*b))) ||| need b n k) at h
   obtain ⟨u,v⟩:=union h
   change Can c (inc (item g b (k >>> (n*b))) (amount g b n k))
   exact combine _ (extract (obtain_one a _ u) _) (ih v)
def required : Proof → Nat
 | .step i p q => mark (node i) ||| (erase (required p) (node i+128) ||| erase (required q) (node i+256))
 | .sum b n k => need b n k
noncomputable def check (g : Store) : Proof → Bool
 | .step _ p q => check g p && check g q
 | .sum b n k => over (amount g b n k)
theorem no (a : known c g) (p : Proof) (h : holds c g (required p)) (ok : check g p) : False := by
 induction p with
 | sum b n k => exact excess (avail a b n k h) ok
 | step i p q hp hq =>
   rw [check, Bool.and_eq_true] at ok
   rw [required] at h
   obtain ⟨u,v⟩:=union h
   obtain ⟨l,r⟩:=union v
   exact (choose_one i (obtain_one a _ u)).elim
    (fun t => hp (restore l t) ok.1) (fun t => hq (restore r t) ok.2)

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : check t.get p && Nat.beq (required p) 0) : False := by
 rw [Bool.and_eq_true] at cert
 apply no (load h) p _ cert.1
 have e : required p = 0 := by simpa using cert.2
 simp [e,holds]
end ProximityPrize.SubmissionBinaryLower.IntSum72.M71

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.IntSum72.M72
open Int.Internal.Linear
open Lean (RArray)

def right (u : Formula) : Nat → Formula
 | 0 => u
 | n+1 => pick true (right u n)
def get (g : Store) (i : Nat) : Formula :=
 let j := i/256
 let u := right (g (i%256)) (j/2)
 bif Nat.beq (j%2) 0 then u else pick false u

def mark (i : Nat) : Nat := bif Nat.ble 256 i then 1 <<< i else 0
def erase (x i : Nat) : Nat := x ^^^ (x &&& (1 <<< i))
def holds (c : Context) (g : Store) (x : Nat) : Prop :=
 ∀ i, x.testBit i → seen c (get g i)

variable {c : Context} {g : Store} {x y : Nat}
theorem union (h : holds c g (x ||| y)) : holds c g x ∧ holds c g y :=
 ⟨fun i e => h i (by simp [e]),fun i e => h i (by simp [e])⟩

theorem restore {i : Nat} (h : holds c g (erase x i)) (s : seen c (get g i)) :
 holds c g x := by
 intro j hj
 by_cases e : i=j
 · exact e ▸ s
 apply h
 have hi : (1 <<< i : Nat).testBit j = false := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e]
 simp [erase, hi, hj]

theorem obtain_one (a : known c g) (i : Nat) (h : holds c g (mark i)) :
 seen c (get g i) := by
 by_cases b : 256 ≤ i
 · apply h
   simp [mark, b, Nat.shiftLeft_eq]
 have u : i / 256 = 0 := by omega
 have v : i % 256 = i := by omega
 simpa [get,u,v,right] using a i

def node (i : Nat) := (i%256) + 512*(i/256)
theorem choose_one (i : Nat) (s : seen c (get g (node i))) :
 seen c (get g (node i + 256)) ∨ seen c (get g (node i + 512)) := by
 have h₀ : node i%256 = i%256 := by unfold node;omega
 have h₁ : (node i+256)%256 = i%256 := by unfold node;omega
 have h₂ : (node i+512)%256 = i%256 := by unfold node;omega
 have h₃ : node i/256 = 2*(i/256) := by unfold node;omega
 have h₄ : (node i+256)/256 = 2*(i/256)+1 := by unfold node;omega
 have h₅ : (node i+512)/256 = 2*(i/256)+2 := by unfold node;omega
 have h₆ : (2*(i/256)+1)%2 = 1 := by omega
 have h₇ : (2*(i/256)+1)/2 = i/256 := by omega
 have h₈ : (2*(i/256)+2)/2 = i/256+1 := by omega
 have h₉ : (2*(i/256)+2)%2 = 0 := by omega
 have hₐ : 2*(i/256)%2 = 0 := by omega
 have h_b : 2*(i/256)/2 = i/256 := by omega
 simp only [get,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hₐ,h_b,right] at s ⊢
 change seen c (right (g (i%256)) (i/256)) at s
 change seen c (pick false (right (g (i%256)) (i/256))) ∨
    seen c (pick true (right (g (i%256)) (i/256)))
 generalize right (g (i%256)) (i/256) = u at *
 cases u <;> simp [pick,seen] at * <;> exact s

def addr (z : Nat) : Nat := z / 2 % 8192
def item (g : Store) (b z : Nat) : Code :=
 mul (Int.ofNat ((z % (1 <<< b)) / 16384))
   (row (project (Nat.beq (z%2) 1) (get g (addr z))))
noncomputable def amount (g : Store) (b n k : Nat) : Code :=
 Nat.rec (motive := fun _ => Code) (atom 0)
  (fun i acc => inc (item g b (k >>> (i*b))) acc) n
def need (b n k : Nat) : Nat :=
 Nat.rec (motive := fun _ => Nat) 0
  (fun i acc => mark (addr (k >>> (i*b))) ||| acc) n

theorem avail (a : known c g) (b n k : Nat) (h : holds c g (need b n k)) :
 Can c (amount g b n k) := by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change holds c g (mark (addr (k >>> (n*b))) ||| need b n k) at h
   obtain ⟨u,v⟩:=union h
   change Can c (inc (item g b (k >>> (n*b))) (amount g b n k))
   exact combine _ (extract (obtain_one a _ u) _) (ih v)
def required : Proof → Nat
 | .step i p q => mark (node i) ||| (erase (required p) (node i+256) ||| erase (required q) (node i+512))
 | .sum b n k => need b n k
noncomputable def check (g : Store) : Proof → Bool
 | .step _ p q => check g p && check g q
 | .sum b n k => over (amount g b n k)
theorem no (a : known c g) (p : Proof) (h : holds c g (required p)) (ok : check g p) : False := by
 induction p with
 | sum b n k => exact excess (avail a b n k h) ok
 | step i p q hp hq =>
   rw [check, Bool.and_eq_true] at ok
   rw [required] at h
   obtain ⟨u,v⟩:=union h
   obtain ⟨l,r⟩:=union v
   exact (choose_one i (obtain_one a _ u)).elim
    (fun t => hp (restore l t) ok.1) (fun t => hq (restore r t) ok.2)

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : check t.get p && Nat.beq (required p) 0) : False := by
 rw [Bool.and_eq_true] at cert
 apply no (load h) p _ cert.1
 have e : required p = 0 := by simpa using cert.2
 simp [e,holds]
end ProximityPrize.SubmissionBinaryLower.IntSum72.M72
