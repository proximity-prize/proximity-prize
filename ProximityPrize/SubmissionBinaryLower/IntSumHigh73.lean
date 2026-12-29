import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubP
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 1208925819614629174706176
abbrev Vec := ℕ -> ℤ
abbrev LinearForm := Vec -> ℤ
def tail67 (x : Vec) : Vec := fun i => x (i+1)
inductive Fits : ℤ -> ℤ -> LinearForm -> Prop
 | done {r : ℤ} (h : 0 <= r) : Fits 0 r (fun _ => 0)
 | put {p r : ℤ} {f : LinearForm} (a : ℤ) (ha : |a| <= r) (h : Fits p r f) :
   Fits (a + base67*p) r (fun x => a*x 0 + f (tail67 x))
theorem Fits.nonnegative {p r f} (u : Fits p r f) : 0 <= r := by
 cases u with
 | done h => exact h
 | put a ha => exact (abs_nonneg _).trans ha
theorem Fits.weaken {p r s f} (u : Fits p r f) (h : r <= s) : Fits p s f := by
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
   have z : a = 0 /\ p = 0 := by unfold base67 at *;omega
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
   have a := Fits.put 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
   simpa [HasCode,coeff] using a
 | succ i ih =>
   have a := Fits.put 0 (show |(0:ℤ)| <= (coeff i).rad by simp [coeff]) ih
   simpa [HasCode,coeff,tail67,pow_succ',base67] using a
theorem atom_ok (n : ℤ) : HasCode (atom n) (fun x => n*x 0) := by
 have h := Fits.put n le_rfl (.done (abs_nonneg _))
 simpa [HasCode,atom] using h
theorem diff_ok {u v f g} (a : HasCode u f) (b : HasCode v g) :
 HasCode (diff u v) (fun x => f x - g x) := by
 simpa [diff,HasCode,sub_eq_add_neg] using a.total (b.scale (-1))
def encode : Expr -> Code
 | .num k => atom k
 | .var i => coeff (i+1)
 | .add a b => inc (encode a) (encode b)
 | .sub a b => diff (encode a) (encode b)
 | .neg a => mul (-1) (encode a)
 | .mulL k a | .mulR a k => mul k (encode a)
def eval : Expr -> LinearForm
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
def seen (c : Context) : Formula -> Prop
 | .le a b => a.denote c <= b.denote c
 | .lt a b => a.denote c < b.denote c
 | .alt p q => seen c p \/ seen c q
 | .both p q => seen c p /\ seen c q
def pick (s : Bool) : Formula -> Formula
 | .alt p q => bif s then q else p
 | p => p
def project (s : Bool) : Formula -> Formula
 | .both p q => bif s then q else p
 | p => p
def row : Formula -> Code
 | .le a b => diff (encode a) (encode b)
 | .lt a b => diff (inc (encode a) (atom 1)) (encode b)
 | _ => atom 0
def Can (c : Context) (q : Code) := ∃ f, HasCode q f /\ f (inputs c) <= 0
theorem zero_ok (c : Context) : Can c (atom 0) :=
 ⟨_, atom_ok 0, by simp⟩
abbrev Store := Nat -> Formula
def known (c : Context) (g : Store) : Prop := ∀ i, seen c (g i)
def follow (g : Store) (i : Nat) (s : Bool) : Store :=
 fun j => bif Nat.beq j i then pick s (g i) else g j
theorem choose {c : Context} {g : Store} (h : known c g) (i : Nat) :
  known c (follow g i false) \/ known c (follow g i true) := by
 have step (s : Bool) (hs : seen c (pick s (g i))) : known c (follow g i s) := by
  intro j
  by_cases e : j = i
  .simpa [follow,e] using hs
  .simpa [follow,e] using h j
 have split : seen c (pick false (g i)) \/ seen c (pick true (g i)) := by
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
def uzV (x : Code) : Bool :=
 decide (0 < x.val) && decide (x.rad + x.val < base67)
theorem excess {c : Context} {x : Code} (p : Can c x) (b : uzV x) : False := by
 obtain ⟨f,a,u⟩ := p
 simp only [uzV,Bool.and_eq_true, decide_eq_true_eq] at b
 have d := diff_ok a (atom_ok x.val)
 have small : (diff x (atom x.val)).rad < base67 := by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq := d.zero small (sub_self _) (inputs c)
 simp only [inputs,mul_one,sub_eq_zero] at eq
 exact b.1.not_ge (eq ▸ u)
def uq0 (g : Store) (bits packet i : Nat) : Code :=
 let z := packet >>> (i * bits)
 let a := (z % (1 <<< bits)) / 2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z / 2 % 1024))))
noncomputable def payment (g : Store) (bits n packet : Nat) : Code :=
 Nat.rec (motive := fun _ => Code) (atom 0)
  (fun i acc => inc (uq0 g bits packet i) acc) n
theorem nonpos {c : Context} {g : Store} (h : known c g) (b n k : Nat) :
 Can c (payment g b n k) := by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change Can c (inc (uq0 g b k n) (payment g b n k))
   unfold uq0
   exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i : Nat) (l r : Proof)
 | sum (bits n k : Nat)
def uqs (initial g : Store) : Store :=
 fun i => bif Nat.ble 512 i then initial (i-512) else g i
theorem u1y {c : Context} {initial g : Store}
 (h₀ : known c initial) (h : known c g) :
 known c (uqs initial g) := by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 .exact h i
 .exact h₀ (i-512)
noncomputable def valid (initial g : Store) : Proof -> Bool
 | .sum b n k => uzV (payment (uqs initial g) b n k)
 | .step i p q => valid initial (follow g i false) p && valid initial (follow g i true) q
theorem impossible {c : Context} {initial g : Store} (h₀ : known c initial)
 (t : Proof) (h : known c g) (check : valid initial g t) : False := by
 induction t generalizing g with
 | sum b n k =>
   exact excess (nonpos (u1y h₀ h) b n k) check
 | step i p q ih jh =>
   rw [valid, Bool.and_eq_true] at check
   exact (choose h i).elim (fun l => ih l check.1) (fun r => jh r check.2)
def present (c : Context) : RArray Formula -> Prop
 | .leaf f => seen c f
 | .branch _ a b => present c a /\ present c b
theorem load {c : Context} {t : RArray Formula} (h : present c t) :
 known c t.get := by
 intro i
 induction t with
 | leaf f => exact h
 | branch n a b l r =>
   change present c a /\ present c b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   .rw [<- RArray.get_eq_getImpl]; exact l h.1
   .rw [<- RArray.get_eq_getImpl]; exact r h.2
theorem sumFalse0 (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : valid t.get t.get p) : False :=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.FastSumHigh73
open Int.Internal.Linear
open Lean (RArray)
open ubP (Code Formula Store Proof pick project follow uqs present)
def iabs : Int -> Int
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
theorem hbase : ubP.base67 = 1208925819614629174706176 := rfl
def encode : Expr -> Code
 | .num k => ⟨k, iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (80*(i+1))), 1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val, (encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val, Int.mul (iabs k) (encode a).rad⟩
theorem encode_eq (e : Expr) : encode e = ubP.encode e := by
 induction e with
 | num k => simp only [encode, ubP.encode, ubP.atom, iabs_eq]
 | var i =>
   have h : (Int.ofNat (1 <<< (80*(i+1))) : Int) = (1208925819614629174706176:Int)^(i+1) := by
     rw [Nat.shiftLeft_eq, one_mul, Int.ofNat_eq_coe, Nat.cast_pow, pow_mul]; norm_num
   simp only [encode, ubP.encode, ubP.coeff, hbase, h]
 | add a b iha ihb => simp only [encode, ubP.encode, ubP.inc, iha, ihb, hadd]
 | sub a b iha ihb => simp only [encode, ubP.encode, ubP.diff, iha, ihb, hsub, hadd]
 | neg a ih =>
   simp only [encode, ubP.encode, ubP.mul, ih, hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode, ubP.encode, ubP.mul, ih, iabs_eq, hmul]
 | mulR a k ih => simp only [encode, ubP.encode, ubP.mul, ih, iabs_eq, hmul]
theorem rad_nonneg (e : Expr) : 0 <= (ubP.encode e).rad := by
 induction e with
 | num k => simp [ubP.encode, ubP.atom]
 | var i => simp [ubP.encode, ubP.coeff]
 | add a b iha ihb => simp only [ubP.encode, ubP.inc]; omega
 | sub a b iha ihb => simp only [ubP.encode, ubP.diff]; omega
 | neg a ih => simp only [ubP.encode, ubP.mul]; simpa using ih
 | mulL k a ih => simp only [ubP.encode, ubP.mul]; exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [ubP.encode, ubP.mul]; exact mul_nonneg (abs_nonneg _) ih
structure Acc where
 p : Nat
 n : Nat
 r : Nat
def toCode (x : Acc) : Code := ⟨(x.p : Int) - x.n, x.r⟩
def ofCode (c : Code) : Acc := ⟨c.val.toNat, (Int.neg c.val).toNat, c.rad.toNat⟩
def rowF : Formula -> Code
 | .le a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .lt a b => ⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
              Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _ => ⟨0, 0⟩
def rowN (f : Formula) : Acc := ofCode (rowF f)
theorem rowF_eq (f : Formula) : rowF f = ubP.row f := by
 cases f with
 | le a b => simp only [rowF, ubP.row, ubP.diff, encode_eq, hsub, hadd]
 | lt a b =>
   simp only [rowF, ubP.row, ubP.diff, ubP.inc, ubP.atom, encode_eq, hsub, hadd]
   simp
 | alt l r => simp [rowF, ubP.row, ubP.atom]
 | both l r => simp [rowF, ubP.row, ubP.atom]
def rowS (s : Bool) : Formula -> Acc
 | .le a b => rowN (.le a b)
 | .lt a b => rowN (.lt a b)
 | .alt _ _ => ⟨0,0,0⟩
 | .both p q => bif s then rowN q else rowN p
def atN {α : Type} (g : Nat -> α) (a : Nat) : α :=
 Nat.rec (motive := fun _ => α) (g 0) (fun m _ => g (Nat.succ m)) a
def addN (x : Acc) (a : Nat) (c : Acc) : Acc :=
 ⟨Nat.add x.p (Nat.mul a c.p), Nat.add x.n (Nat.mul a c.n), Nat.add x.r (Nat.mul a c.r)⟩
theorem addN_eq (x : Acc) (a : Nat) (c : Acc) :
  toCode (addN x a c) = ubP.inc (ubP.mul (Int.ofNat a) (toCode c)) (toCode x) := by
 simp only [addN, toCode, ubP.inc, ubP.mul, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring
def overN (x : Acc) : Bool := Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 1208925819614629174706176 x.n)
theorem overN_sound (x : Acc) (h : overN x = true) : ubP.uzV (toCode x) = true := by
 simp only [overN, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int) + ((x.p:Int) - x.n) < ubP.base67)) = true
 rw [hbase]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 omega
def rowAt (initial g : Store) (a : Nat) (s : Bool) : Acc :=
 bif Nat.ble 512 a then atN (fun j => rowS s (initial j)) (a - 512) else atN (fun j => rowS s (g j)) a
def pickRow (initial g : Store) (a : Nat) (s : Bool) : Acc :=
 bif s then rowAt initial g a true else rowAt initial g a false
def payN (initial g : Store) (bits n k : Nat) : Acc :=
 Nat.rec (motive := fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
   let z := k >>> (i*bits)
   addN acc ((z % (1 <<< bits)) / 2048) (pickRow initial g (z/2 % 1024) (Nat.beq (z%2) 1))) n
open ubP (Can HasCode zero_ok seen)
structure N3 where
 p : Nat
 n : Nat
 r : Nat
structure NCode where
 neg : Bool
 mag : Nat
 rad : Nat
inductive EncF where
 | atom (v : NCode)
 | alt (l r : EncF)
 | both (l r : EncF)
def B80 : Nat := 1208925819614629174706176
def HALF80 : Nat := 604462909807314587353088
def M80 : Nat := 1208925819614629174706175
noncomputable def encExpr (e : Expr) : N3 :=
 @Expr.rec (fun _ => N3)
  (fun k => @Int.casesOn (fun _ => N3) k
   (fun m => ⟨m, 0, m⟩)
   (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
  (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 80 (Nat.succ i)), 0, 1⟩)
  (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
   @N3.casesOn (fun _ => N3) b fun bp bn br =>
    ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩)
  (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun ap an ar =>
   @N3.casesOn (fun _ => N3) b fun bp bn br =>
    ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩)
  (fun _ a => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨an, ap, ar⟩)
  (fun k _ a => @Int.casesOn (fun _ => N3) k
   (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
   (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
  (fun _ k a => @Int.casesOn (fun _ => N3) k
   (fun m => @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
   (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
  e
def normN3 (p n r : Nat) : NCode :=
 @Bool.casesOn (fun _ => NCode) (Nat.ble n p)
  ⟨true, Nat.sub n p, r⟩
  ⟨false, Nat.sub p n, r⟩
noncomputable def encFormula (f : Formula) : EncF :=
 @Formula.rec (fun _ => EncF)
  (fun a b =>
   @N3.casesOn (fun _ => EncF) (encExpr a) fun ap an ar =>
   @N3.casesOn (fun _ => EncF) (encExpr b) fun bp bn br =>
    .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
  (fun a b =>
   @N3.casesOn (fun _ => EncF) (encExpr a) fun ap an ar =>
   @N3.casesOn (fun _ => EncF) (encExpr b) fun bp bn br =>
    .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
  (fun _ _ l r => .alt l r)
  (fun _ _ l r => .both l r)
  f
noncomputable def encTree (t : RArray Formula) : RArray EncF :=
 @RArray.rec Formula (fun _ => RArray EncF)
  (fun f => .leaf (encFormula f))
  (fun mid _ _ l r => .branch mid l r) t
noncomputable def rget (t : RArray EncF) (i : Nat) : EncF :=
 @RArray.rec EncF (fun _ => EncF)
  (fun x => x)
  (fun mid _ _ l r => @Bool.casesOn (fun _ => EncF) (Nat.blt i mid) r l) t
noncomputable def rgetC (t : RArray EncF) (i : Nat) : EncF :=
 @Nat.casesOn (fun _ => EncF) i (rget t 0) (fun j => rget t (Nat.succ j))
noncomputable def rset (t : RArray EncF) (i : Nat) (v : EncF) : RArray EncF :=
 @RArray.rec EncF (fun _ => RArray EncF)
  (fun _ => .leaf v)
  (fun mid a b l r => @Bool.casesOn (fun _ => RArray EncF) (Nat.blt i mid)
   (.branch mid a r) (.branch mid l b)) t
def pickEnc (s : Bool) (ef : EncF) : EncF :=
 @EncF.casesOn (fun _ => EncF) ef
  (fun v => .atom v)
  (fun l r => @Bool.casesOn (fun _ => EncF) s l r)
  (fun l r => .both l r)
def projEnc (s : Bool) (ef : EncF) : NCode :=
 @EncF.casesOn (fun _ => NCode) ef
  (fun v => v)
  (fun _ _ => ⟨false, 0, 0⟩)
  (fun l r =>
   @Bool.casesOn (fun _ => NCode) s
    (@EncF.casesOn (fun _ => NCode) l (fun v => v) (fun _ _ => ⟨false, 0, 0⟩) (fun _ _ => ⟨false, 0, 0⟩))
    (@EncF.casesOn (fun _ => NCode) r (fun v => v) (fun _ _ => ⟨false, 0, 0⟩) (fun _ _ => ⟨false, 0, 0⟩)))
noncomputable def fetchAtom (init cur : RArray EncF) (j : Nat) : NCode :=
 let s := Nat.beq (Nat.land j 1) 1
 let idx := Nat.land (Nat.shiftRight j 1) 511
 let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur) idx
 projEnc s ef
def overNat80 (p neg r : Nat) : Bool :=
 Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg M80)
noncomputable def payLoop80 (init cur : RArray EncF) (b mask : Nat) :
  Nat -> Nat -> Nat -> Nat -> Nat -> Bool :=
 @Nat.rec (fun _ => Nat -> Nat -> Nat -> Nat -> Bool)
  (fun _ p neg r => overNat80 p neg r)
  (fun _ ih rem p neg r =>
   let a := Nat.shiftRight (Nat.land rem mask) 11
   @NCode.casesOn (fun _ => Bool) (fetchAtom init cur (Nat.land rem 2047)) fun vn vm vr =>
    @Bool.casesOn (fun _ => Bool) vn
     (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
def extractTag80 (neg : Bool) (u v : Nat) : Nat :=
 let sh := Nat.mul 80 (Nat.add v 1)
 let borrow := Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
 let d := Nat.add (Nat.land (Nat.shiftRight u sh) M80) borrow
 @Bool.casesOn (fun _ => Nat) (Nat.beq d B80)
  (@Bool.casesOn (fun _ => Nat) (Nat.blt d HALF80)
   (Nat.add (Nat.shiftLeft (Nat.sub B80 d) 1) (@Bool.casesOn (fun _ => Nat) neg 1 0))
   (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) neg 0 1)))
  0
def peelMult80 (p neg : Nat) (rn : Bool) (rm v : Nat) : Nat :=
 let accNeg := Nat.blt p neg
 let accU := @Bool.casesOn (fun _ => Nat) accNeg (Nat.sub p neg) (Nat.sub neg p)
 let ta := extractTag80 accNeg accU v
 let tr := extractTag80 rn rm v
 let rmg := Nat.shiftRight tr 1
 @Bool.casesOn (fun _ => Nat) (Nat.beq rmg 0)
  (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
   (Nat.div (Nat.shiftRight ta 1) rmg)
   0)
  0
def withWt80 (k : Nat) (f : Nat -> Nat -> Bool) : Bool :=
 @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land k 1) 0)
  (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land k 3) 1)
   (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land k 7) 3)
    (let bl := Nat.land (Nat.shiftRight k 3) 127
     let rem := Nat.shiftRight k 10
     f (Nat.land rem (Nat.sub (Nat.shiftLeft 1 bl) 1)) (Nat.shiftRight rem bl))
    (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
   (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
  (f 1 (Nat.shiftRight k 1))
def decodeSlot80 (mode x : Nat) : Nat :=
 let ev := Nat.beq (Nat.land mode 1) 1
 let hi := Nat.shiftRight mode 1
 @Bool.casesOn (fun _ => Nat) (Nat.beq hi 0)
  (@Bool.casesOn (fun _ => Nat) (Nat.beq hi 1)
   (@Bool.casesOn (fun _ => Nat) ev x (Nat.add (Nat.shiftLeft (Nat.land x 1) 10) (Nat.shiftLeft (Nat.shiftRight x 1) 1)))
   (Nat.add 1024 (@Bool.casesOn (fun _ => Nat) ev x (Nat.shiftLeft x 1))))
  (@Bool.casesOn (fun _ => Nat) ev x (Nat.shiftLeft x 1))
noncomputable def peelLoop80 (init cur : RArray EncF) (mode sb smask vb vmask : Nat) :
  Nat -> Nat -> Nat -> Nat -> Nat -> Bool :=
 @Nat.rec (fun _ => Nat -> Nat -> Nat -> Nat -> Bool)
  (fun _ p neg r => overNat80 p neg r)
  (fun _ ih k p neg r =>
   let x := Nat.land k smask
   let k1 := Nat.shiftRight k sb
   let v := Nat.land k1 vmask
   let k2 := Nat.shiftRight k1 vb
   let j := decodeSlot80 mode x
   @NCode.casesOn (fun _ => Bool) (fetchAtom init cur j) fun vn vm vr =>
    let a := peelMult80 p neg vn vm v
    @Bool.casesOn (fun _ => Bool) vn
     (ih k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (ih k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def seedLoop80 (init cur : RArray EncF) (mode ts mts sb smask vb vmask pcnt : Nat) :
  Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool :=
 @Nat.rec (fun _ => Nat -> Nat -> Nat -> Nat -> Nat -> Bool)
  (fun _ k p neg r => peelLoop80 init cur mode sb smask vb vmask pcnt k p neg r)
  (fun _ ih pos k p neg r =>
   let g := Nat.land k mts
   let isEsc := Nat.beq g mts
   let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) smask)
   let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts sb))
   let j := decodeSlot80 mode x
   withWt80 k1 fun a k2 =>
    @NCode.casesOn (fun _ => Bool) (fetchAtom init cur j) fun vn vm vr =>
     @Bool.casesOn (fun _ => Bool) vn
      (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def payPeel80 (init cur : RArray EncF) (pack : Nat) : Bool :=
 let mode := Nat.land pack 7
 let sb := Nat.land (Nat.shiftRight pack 3) 15
 let vb := Nat.land (Nat.shiftRight pack 7) 7
 let tsBit := Nat.beq (Nat.land (Nat.shiftRight pack 10) 1) 1
 let ts := @Bool.casesOn (fun _ => Nat) tsBit 2 3
 let mts := @Bool.casesOn (fun _ => Nat) tsBit 3 7
 let scnt := Nat.land (Nat.shiftRight pack 11) 31
 let pcnt := Nat.land (Nat.shiftRight pack 16) 31
 seedLoop80 init cur mode ts mts sb (Nat.sub (Nat.shiftLeft 1 sb) 1) vb (Nat.sub (Nat.shiftLeft 1 vb) 1) pcnt scnt 0 (Nat.shiftRight pack 21) 0 0 0
noncomputable def validEnc80 (init : RArray EncF) (p : Proof) (cur : RArray EncF) : Bool :=
 @Proof.rec (fun _ => RArray EncF -> Bool)
  (fun i _ _ ihl ihr cur =>
   let ef := rgetC cur i
   ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
  (fun b n k cur =>
   @Bool.casesOn (fun _ => Bool) (Nat.beq n 0)
    (payLoop80 init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (payPeel80 init cur k))
  p cur
noncomputable def validFast (t : RArray Formula) (p : Proof) : Bool :=
 let et := encTree t
 validEnc80 et p et
def ncodeToCode (v : NCode) : Code :=
 ⟨if v.neg then -(v.mag : Int) else (v.mag : Int), (v.rad : Int)⟩
theorem normN3_spec (p n r : Nat) :
  ncodeToCode (normN3 p n r) = ⟨(p : Int) - (n : Int), (r : Int)⟩ := by
 unfold normN3 ncodeToCode
 cases hb : Nat.ble n p with
 | true =>
  have h : n <= p := Nat.ble_eq.mp hb
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
  congr 1; omega
 | false =>
  have h : ¬ n <= p := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb
  dsimp only
  simp only [↓reduceIte, Nat.sub_eq]
  congr 1; omega
def seenEnc (c : Context) : EncF -> Prop
 | .atom v => Can c (ncodeToCode v)
 | .alt l r => seenEnc c l \/ seenEnc c r
 | .both l r => seenEnc c l /\ seenEnc c r
def presentEnc (c : Context) : RArray EncF -> Prop
 | .leaf ef => seenEnc c ef
 | .branch _ l r => presentEnc c l /\ presentEnc c r
theorem encExpr_spec : ∀ (e : Expr),
  ((encExpr e).p : Int) - ((encExpr e).n : Int) = (ubP.encode e).val /\ ((encExpr e).r : Int) = (ubP.encode e).rad
 | .num k => by
  cases k with
  | ofNat m => simp [encExpr, ubP.encode, ubP.atom]
  | negSucc m =>
   simp only [encExpr, ubP.encode, ubP.atom, Nat.cast_zero, zero_sub]
   rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
   exact ⟨by push_cast; ring, by push_cast; ring⟩
 | .var i => by
  simp only [encExpr, ubP.encode, ubP.coeff, Nat.cast_zero, sub_zero]
  refine ⟨?_, rfl⟩
  change ((1 <<< (80 * (i + 1)) : Nat) : Int) = ubP.base67 ^ (i + 1)
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, pow_mul]
  norm_num [ubP.base67]
 | .add a b => by
  have ha := encExpr_spec a; have hb := encExpr_spec b
  have hEq : encExpr (.add a b) =
   @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar =>
    @N3.casesOn (fun _ => N3) (encExpr b) fun bp bn br =>
     ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) := rfl
  rw [hEq]
  cases h1 : encExpr a; cases h2 : encExpr b
  rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
  simp only [ubP.encode, ubP.inc, Nat.add_eq, Nat.cast_add]
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
 | .sub a b => by
  have ha := encExpr_spec a; have hb := encExpr_spec b
  have hEq : encExpr (.sub a b) =
   @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar =>
    @N3.casesOn (fun _ => N3) (encExpr b) fun bp bn br =>
     ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) := rfl
  rw [hEq]
  cases h1 : encExpr a; cases h2 : encExpr b
  rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
  simp only [ubP.encode, ubP.diff, Nat.add_eq, Nat.cast_add]
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
 | .neg a => by
  have ha := encExpr_spec a
  have hEq : encExpr (.neg a) =
   @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar => ⟨an, ap, ar⟩) := rfl
  rw [hEq]
  cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha ⊢
  simp only [ubP.encode, ubP.mul, abs_neg, abs_one, one_mul, neg_one_mul]
  exact ⟨by linarith [ha.1], ha.2⟩
 | .mulL k a => by
  have ha := encExpr_spec a
  have hEq : encExpr (.mulL k a) =
   @Int.casesOn (fun _ => N3) k
    (fun m => @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
    (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl
  rw [hEq]
  cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha
  cases k with
  | ofNat m =>
   dsimp only
   simp only [ubP.encode, ubP.mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe, abs_of_nonneg (Int.natCast_nonneg m)]
   exact ⟨by rw [<- ha.1]; ring, by rw [<- ha.2]⟩
  | negSucc m =>
   dsimp only
   simp only [ubP.encode, ubP.mul, Nat.mul_eq, Nat.cast_mul]
   rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
   exact ⟨by rw [<- ha.1]; push_cast; ring, by rw [<- ha.2]; push_cast; ring⟩
 | .mulR a k => by
  have ha := encExpr_spec a
  have hEq : encExpr (.mulR a k) =
   @Int.casesOn (fun _ => N3) k
    (fun m => @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
    (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl
  rw [hEq]
  cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha
  cases k with
  | ofNat m =>
   dsimp only
   simp only [ubP.encode, ubP.mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe, abs_of_nonneg (Int.natCast_nonneg m)]
   exact ⟨by rw [<- ha.1]; ring, by rw [<- ha.2]⟩
  | negSucc m =>
   dsimp only
   simp only [ubP.encode, ubP.mul, Nat.mul_eq, Nat.cast_mul]
   rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
   exact ⟨by rw [<- ha.1]; push_cast; ring, by rw [<- ha.2]; push_cast; ring⟩
theorem encFormula_sound {c : Context} : ∀ {f : Formula}, seen c f -> seenEnc c (encFormula f)
 | .le a b, h => by
  have ha := encExpr_spec a; have hb := encExpr_spec b
  have hex : Can c (ubP.row (.le a b)) := ubP.extract h false
  show seenEnc c (@N3.casesOn (fun _ => EncF) (encExpr a) fun ap an ar =>
   @N3.casesOn (fun _ => EncF) (encExpr b) fun bp bn br =>
    .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
  cases h1 : encExpr a with
  | mk ap an ar =>
   cases h2 : encExpr b with
   | mk bp bn br =>
    rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
    change Can c (ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    rw [normN3_spec]
    convert hex using 1
    simp only [ubP.row, ubP.diff, Nat.add_eq, Nat.cast_add]
    congr 1 <;> linarith [ha.1, hb.1, ha.2, hb.2]
 | .lt a b, h => by
  have ha := encExpr_spec a; have hb := encExpr_spec b
  have hex : Can c (ubP.row (.lt a b)) := ubP.extract h false
  show seenEnc c (@N3.casesOn (fun _ => EncF) (encExpr a) fun ap an ar =>
   @N3.casesOn (fun _ => EncF) (encExpr b) fun bp bn br =>
    .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
  cases h1 : encExpr a with
  | mk ap an ar =>
   cases h2 : encExpr b with
   | mk bp bn br =>
    rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
    change Can c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    rw [normN3_spec]
    convert hex using 1
    simp only [ubP.row, ubP.diff, ubP.inc, ubP.atom, Nat.add_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    congr 1
    . linarith [ha.1, hb.1]
    . simp only [abs_one]; linarith [ha.2, hb.2]
 | .alt l r, h => h.imp encFormula_sound encFormula_sound
 | .both l r, h => ⟨encFormula_sound h.1, encFormula_sound h.2⟩
theorem encTree_present {c : Context} : ∀ {t : RArray Formula}, present c t -> presentEnc c (encTree t)
 | .leaf _, h => encFormula_sound h
 | .branch _ _ _, h => ⟨encTree_present h.1, encTree_present h.2⟩
theorem rget_present {c : Context} : ∀ {t : RArray EncF}, presentEnc c t -> ∀ i, seenEnc c (rget t i)
 | .leaf _, h, _ => h
 | .branch mid _ _, h, i => by
  change seenEnc c (@Bool.casesOn (fun _ => EncF) (Nat.blt i mid) (rget _ i) (rget _ i))
  cases Nat.blt i mid
  . exact rget_present h.2 i
  . exact rget_present h.1 i
theorem rgetC_present {c : Context} {t : RArray EncF} (h : presentEnc c t) (i : Nat) :
  seenEnc c (rgetC t i) := by
 cases i <;> exact rget_present h _
theorem rset_present {c : Context} : ∀ {t : RArray EncF}, presentEnc c t -> ∀ i {v},
  seenEnc c v -> presentEnc c (rset t i v)
 | .leaf _, _, _, _, hv => hv
 | .branch mid _ _, h, i, v, hv => by
  change presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i mid)
   (.branch mid _ (rset _ i v)) (.branch mid (rset _ i v) _))
  cases Nat.blt i mid
  . exact ⟨h.1, rset_present h.2 i hv⟩
  . exact ⟨rset_present h.1 i hv, h.2⟩
theorem pickEnc_sound {c : Context} : ∀ {ef : EncF}, seenEnc c ef ->
  seenEnc c (pickEnc false ef) \/ seenEnc c (pickEnc true ef)
 | .atom _, h => Or.inl h
 | .alt _ _, h => h
 | .both _ _, h => Or.inl h
theorem projEnc_sound {c : Context} : ∀ {ef : EncF}, seenEnc c ef -> ∀ s,
  Can c (ncodeToCode (projEnc s ef))
 | .atom _, h, _ => h
 | .alt _ _, _, _ => zero_ok c
 | .both l r, h, s => by
  cases s with
  | false => cases l with | atom _ => exact h.1 | alt _ _ => exact zero_ok c | both _ _ => exact zero_ok c
  | true  => cases r with | atom _ => exact h.2 | alt _ _ => exact zero_ok c | both _ _ => exact zero_ok c
theorem fetchAtom_sound {c : Context} {init cur : RArray EncF}
  (h0 : presentEnc c init) (h1 : presentEnc c cur) (j : Nat) :
  Can c (ncodeToCode (fetchAtom init cur j)) := by
 unfold fetchAtom
 have ht : presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur) := by
  cases Nat.beq (Nat.land j 1024) 0
  . exact h0
  . exact h1
 exact projEnc_sound (rgetC_present ht _) _
theorem overNat80_sound {c : Context} {p neg r : Nat} (hc : Can c ⟨(p : Int) - neg, r⟩)
  (ho : overNat80 p neg r = true) : False := by
 unfold overNat80 M80 at ho
 simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at ho
 apply ubP.excess hc
 show (decide (0 < (p : Int) - neg) && decide ((r : Int) + ((p : Int) - neg) < ubP.base67)) = true
 rw [hbase]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 omega
theorem combine_ncode80 {c : Context} {p neg r a : Nat} {v : NCode}
  (hc : Can c ⟨(p : Int) - neg, r⟩) (hv : Can c (ncodeToCode v)) :
  (v.neg = false -> Can c ⟨((Nat.add p (Nat.mul a v.mag) : Nat) : Int) - neg, (Nat.add r (Nat.mul a v.rad) : Nat)⟩) /\
  (v.neg = true -> Can c ⟨(p : Int) - (Nat.add neg (Nat.mul a v.mag) : Nat), (Nat.add r (Nat.mul a v.rad) : Nat)⟩) := by
 have hcomb := ubP.combine a hv hc
 constructor
 . intro hf
   convert hcomb using 1
   simp only [ubP.inc, ubP.mul, ncodeToCode, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
    Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
   congr 1 <;> ring
 . intro ht
   convert hcomb using 1
   simp only [ubP.inc, ubP.mul, ncodeToCode, ht, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
    Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
   congr 1 <;> ring
theorem payLoop80_sound {c : Context} {init cur : RArray EncF}
  (h0 : presentEnc c init) (h1 : presentEnc c cur) (b mask : Nat) :
  ∀ (n rem p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ ->
   payLoop80 init cur b mask n rem p neg r = true -> False
 | 0, _, p, neg, r, hc, h => overNat80_sound hc h
 | n + 1, rem, p, neg, r, hc, h => by
  have hEq : payLoop80 init cur b mask (n + 1) rem p neg r =
   let a := Nat.shiftRight (Nat.land rem mask) 11
   @NCode.casesOn (fun _ => Bool) (fetchAtom init cur (Nat.land rem 2047)) (fun vn vm vr =>
    @Bool.casesOn (fun _ => Bool) vn
     (payLoop80 init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (payLoop80 init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl
  rw [hEq] at h
  dsimp only at h
  have hf := fetchAtom_sound h0 h1 (Nat.land rem 2047)
  have hcomb := @combine_ncode80 c p neg r (Nat.shiftRight (Nat.land rem mask) 11) (fetchAtom init cur (Nat.land rem 2047)) hc hf
  cases hv : fetchAtom init cur (Nat.land rem 2047) with
  | mk vn vm vr =>
   rw [hv] at h hcomb
   cases vn with
   | false => exact payLoop80_sound h0 h1 b mask n _ _ _ _ (hcomb.1 rfl) h
   | true  => exact payLoop80_sound h0 h1 b mask n _ _ _ _ (hcomb.2 rfl) h
theorem withWt80_sound (k : Nat) (f : Nat -> Nat -> Bool)
  (hf : ∀ a k', f a k' = true -> False) (h : withWt80 k f = true) : False := by
 unfold withWt80 at h
 cases h1 : Nat.beq (Nat.land k 1) 0 with
 | false =>
  rw [h1] at h; dsimp only at h
  cases h2 : Nat.beq (Nat.land k 3) 1 with
  | false =>
   rw [h2] at h; dsimp only at h
   cases h3 : Nat.beq (Nat.land k 7) 3 with
   | false => rw [h3] at h; exact hf _ _ h
   | true  => rw [h3] at h; exact hf _ _ h
  | true => rw [h2] at h; exact hf _ _ h
 | true => rw [h1] at h; exact hf _ _ h
theorem peelLoop80_sound {c : Context} {init cur : RArray EncF}
  (h0 : presentEnc c init) (h1 : presentEnc c cur) (mode sb smask vb vmask : Nat) :
  ∀ (n k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ ->
   peelLoop80 init cur mode sb smask vb vmask n k p neg r = true -> False
 | 0, _, p, neg, r, hc, h => overNat80_sound hc h
 | n + 1, k, p, neg, r, hc, h => by
  have hEq : peelLoop80 init cur mode sb smask vb vmask (n + 1) k p neg r =
   let x := Nat.land k smask
   let k1 := Nat.shiftRight k sb
   let v := Nat.land k1 vmask
   let k2 := Nat.shiftRight k1 vb
   let j := decodeSlot80 mode x
   @NCode.casesOn (fun _ => Bool) (fetchAtom init cur j) (fun vn vm vr =>
    let a := peelMult80 p neg vn vm v
    @Bool.casesOn (fun _ => Bool) vn
     (peelLoop80 init cur mode sb smask vb vmask n k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (peelLoop80 init cur mode sb smask vb vmask n k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl
  rw [hEq] at h
  dsimp only at h
  have hf := fetchAtom_sound h0 h1 (decodeSlot80 mode (Nat.land k smask))
  cases hv : fetchAtom init cur (decodeSlot80 mode (Nat.land k smask)) with
  | mk vn vm vr =>
   rw [hv] at h hf
   have hcomb := @combine_ncode80 c p neg r (peelMult80 p neg vn vm (Nat.land (Nat.shiftRight k sb) vmask)) ⟨vn, vm, vr⟩ hc hf
   cases vn with
   | false => exact peelLoop80_sound h0 h1 mode sb smask vb vmask n _ _ _ _ (hcomb.1 rfl) h
   | true  => exact peelLoop80_sound h0 h1 mode sb smask vb vmask n _ _ _ _ (hcomb.2 rfl) h
theorem seedLoop80_sound {c : Context} {init cur : RArray EncF}
  (h0 : presentEnc c init) (h1 : presentEnc c cur) (mode ts mts sb smask vb vmask pcnt : Nat) :
  ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ ->
   seedLoop80 init cur mode ts mts sb smask vb vmask pcnt n pos k p neg r = true -> False
 | 0, _, k, p, neg, r, hc, h => peelLoop80_sound h0 h1 mode sb smask vb vmask pcnt k p neg r hc h
 | n + 1, pos, k, p, neg, r, hc, h => by
  have hEq : seedLoop80 init cur mode ts mts sb smask vb vmask pcnt (n + 1) pos k p neg r =
   let g := Nat.land k mts
   let isEsc := Nat.beq g mts
   let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) smask)
   let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts sb))
   let j := decodeSlot80 mode x
   withWt80 k1 (fun a k2 =>
    @NCode.casesOn (fun _ => Bool) (fetchAtom init cur j) (fun vn vm vr =>
     @Bool.casesOn (fun _ => Bool) vn
      (seedLoop80 init cur mode ts mts sb smask vb vmask pcnt n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (seedLoop80 init cur mode ts mts sb smask vb vmask pcnt n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))) := rfl
  rw [hEq] at h
  dsimp only at h
  refine withWt80_sound _ _ (fun a k2 hk => ?_) h
  have hf := fetchAtom_sound h0 h1 (decodeSlot80 mode (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k mts) mts) (Nat.add pos (Nat.land k mts)) (Nat.land (Nat.shiftRight k ts) smask)))
  cases hv : fetchAtom init cur (decodeSlot80 mode (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k mts) mts) (Nat.add pos (Nat.land k mts)) (Nat.land (Nat.shiftRight k ts) smask))) with
  | mk vn vm vr =>
   rw [hv] at hk hf
   have hcomb := @combine_ncode80 c p neg r a ⟨vn, vm, vr⟩ hc hf
   cases vn with
   | false => exact seedLoop80_sound h0 h1 mode ts mts sb smask vb vmask pcnt n _ _ _ _ _ (hcomb.1 rfl) hk
   | true  => exact seedLoop80_sound h0 h1 mode ts mts sb smask vb vmask pcnt n _ _ _ _ _ (hcomb.2 rfl) hk
theorem payPeel80_sound {c : Context} {init cur : RArray EncF}
  (h0 : presentEnc c init) (h1 : presentEnc c cur) (k : Nat)
  (h : payPeel80 init cur k = true) : False :=
 seedLoop80_sound h0 h1 _ _ _ _ _ _ _ _ _ 0 _ 0 0 0 (zero_ok c) h
theorem validEnc80_sound {c : Context} {init : RArray EncF} (h0 : presentEnc c init) :
  ∀ (p : Proof) (cur : RArray EncF), presentEnc c cur -> validEnc80 init p cur = true -> False
 | .step i l r, cur, h1, h => by
  change (validEnc80 init l (rset cur i (pickEnc false (rgetC cur i))) &&
   validEnc80 init r (rset cur i (pickEnc true (rgetC cur i)))) = true at h
  rw [Bool.and_eq_true] at h
  have hold : seenEnc c (rgetC cur i) := rgetC_present h1 i
  rcases pickEnc_sound hold with hl | hr
  . exact validEnc80_sound h0 l _ (rset_present h1 i hl) h.1
  . exact validEnc80_sound h0 r _ (rset_present h1 i hr) h.2
 | .sum b n k, cur, h1, h => by
  change (@Bool.casesOn (fun _ => Bool) (Nat.beq n 0)
   (payLoop80 init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
   (payPeel80 init cur k)) = true at h
  cases hb : Nat.beq n 0 with
  | false => rw [hb] at h; exact payLoop80_sound h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (zero_ok c) h
  | true  => rw [hb] at h; exact payPeel80_sound h0 h1 k h
theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
  (h : present c t) (cert : validFast t p = true) : False :=
 validEnc80_sound (encTree_present h) p (encTree t) (encTree_present h) cert
end ProximityPrize.SubmissionBinaryLower.FastSumHigh73
namespace ProximityPrize.SubmissionBinaryLower.ubP
theorem sumFalse (c : Int.Internal.Linear.Context) (t : Lean.RArray Formula) (p : Proof)
 (h : present c t) (cert : FastSumHigh73.validFast t p = true) : False :=
 FastSumHigh73.sumFalse c t p h cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
abbrev jI (h k:Nat) : Proof :=
 Proof.sum (11 + (h >>> 17) + 1) (h%128) (uAWu 11 h k)
abbrev jP0 (k:Nat) : Proof :=
 Proof.sum 0 0 k
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
noncomputable section
open Lean (RArray)
open Int.Internal.Linear
private abbrev B {α : Type} := @RArray.branch α
private abbrev L {α : Type} := @RArray.leaf α
private abbrev V := Expr.var
private abbrev K := Expr.num
private abbrev M := Expr.mulL
private abbrev A := Expr.add
private abbrev S := Expr.sub
private abbrev N := Expr.neg
private abbrev F := Formula.le
private abbrev T := Formula.lt
private abbrev O := Formula.alt
private abbrev P := Formula.both
private abbrev Q := Formula.le (.num 0)
private abbrev H (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev C (t:ℤ) (i:ℕ) := Expr.mulL t (.var i)
private abbrev D (i:ℕ) := Expr.neg (.var i)
abbrev jSm:=(L (Q (V 7)))
abbrev jSv:=(L (Q (V 8)))
abbrev jSO:=(V 15)
abbrev jSA2:=(L (Q (A (D 7) jSO)))
abbrev jSB:=(K 1)
abbrev jSZ:=(L (Q (S jSB jSO)))
abbrev jSn:=(L (Q (V 11)))
abbrev jSAK:=(L (Q (S (S jSB (V 7)) (V 11))))
abbrev jSA3:=(L (Q (A (D 11) jSO)))
abbrev jSD:=(V 3)
abbrev jSA4:=(L (Q jSD))
abbrev jSAL:=(S jSD (V 6))
abbrev jSf:=(L (Q jSAL))
abbrev jSB2:=(B 7 jSA3 (B 8 jSA4 jSf))
abbrev jSo:=(L (Q (V 6)))
abbrev jSa:=(L (Q (S jSB (V 6))))
abbrev jSI:=(V 16)
abbrev jSp:=(L (Q jSI))
abbrev jSL:=(C 2 5)
abbrev jSb:=(L (Q (S (A jSL (C 4 14)) jSI)))
abbrev jSF:=(V 0)
abbrev jSW:=(C 2 7)
abbrev jSc:=(L (Q (S (A jSF jSW) jSI)))
abbrev jSAM:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jSg:=(C 2 4)
abbrev jSh:=(L (Q (S (A jSB jSg) (V 5))))
abbrev jSz:=(L (Q (V 22)))
abbrev jSq:=(L (Q (S jSB (V 22))))
abbrev jSB3:=(B 16 jSh (B 17 jSz jSq))
abbrev jSC:=(V 23)
abbrev jSw:=(L (Q jSC))
abbrev jSAN:=(L (Q (A (A (A (D 3) jSL) (V 7)) (V 22))))
abbrev jSX:=(V 14)
abbrev jSi:=(L (Q jSX))
abbrev jS0:=(L (Q (V 24)))
abbrev jSj:=(L (Q (V 9)))
abbrev jSB4:=(B 23 jSj (L (Q (A (D 4) (V 25)))))
abbrev jSH:=(V 10)
abbrev jSE:=(K 2)
abbrev jSY:=(C 2 3)
abbrev jSV:=(C 4 10)
abbrev jSB5:=(O (Q (A (S (A (V 7) jSH) jSX) (V 25))) (Q (A (S (S (A (A (S (A jSE jSY) jSL) jSW) jSV) jSI) (C 2 22)) (C 4 25))))
abbrev jSM:=(V 12)
abbrev jSt:=(L (Q (A (A jSF (C 3 7)) jSM)))
abbrev jSB6:=(B 25 (L (Q (A (V 4) (V 25)))) (B 26 (L jSB5) jSt))
abbrev jSk:=(L (Q (A (A jSB (C 4 12)) (V 17))))
abbrev jSB7:=(Q (S (A (S (C 4 7) jSO) (C 4 16)) (V 17)))
abbrev jSAO:=(O (Q (S (A (A jSD (C 3 7)) (C 2 16)) (V 17))) jSB7)
abbrev jSAP:=(L (Q (A (A (C (-2) 1) (C 4 7)) (C 3 16))))
abbrev jSd:=(L (Q (A (A (A jSY jSW) jSV) jSI)))
abbrev jSBc:=(O (Q (D 2)) (O (Q (S (S (D 2) jSH) (V 24))) (Q (S (S (D 2) jSM) jSC))))
abbrev jSr:=(C 2 23)
abbrev jSAQ:=(O (Q (A (S (A (S (A jSD (V 4)) (V 5)) jSH) jSX) jSr)) (Q (A (S (S (A (A (S (A (A jSE jSY) (C 4 4)) jSL) jSW) jSV) (C 2 15)) jSI) (C 8 23))))
abbrev jSAR:=(O (Q (D 14)) (Q (A (S (A (S (A jSD jSg) (V 7)) jSO) jSI) (C 4 23))))
abbrev jSx:=(C 2 18)
abbrev jSAS:=(L (Q (A (S (A (A (D 0) jSY) jSV) (C 4 11)) jSx)))
abbrev jSAT:=(L (Q (S (A (S (S jSF jSY) jSV) (C 4 11)) jSx)))
abbrev jSS:=(C 2 14)
abbrev jSAU:=(L (Q (A (S (A (S (A (V 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev jSG:=(C 2 10)
abbrev jSAV:=(L (Q (A (S (S (A (S jSD (V 5)) jSG) jSM) jSS) (V 20))))
abbrev jSA5:=(L (Q (S (A (A (S (A (D 3) (V 5)) jSG) jSM) jSS) (V 20))))
abbrev jSQ:=(V 21)
abbrev jSAW:=(L (Q (A (S (A (S (S jSD (V 5)) (V 9)) jSH) jSX) jSQ)))
abbrev jSAX:=(L (Q (S (A (S (A (A (D 3) (V 5)) (V 9)) jSH) jSX) jSQ)))
abbrev jSAY:=(O (Q (S (V 18) (V 19))) (Q (V 18)))
abbrev jSAZ:=(O (Q (S (V 19) (V 20))) (Q (S (V 19) jSQ)))
abbrev jSBd:=(L (Q (A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) jSD) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))))
abbrev jSAa:=(L (Q (V 26)))
abbrev jSAb:=(L (Q (S jSB (V 26))))
abbrev jSAc:=(L (Q (V 27)))
abbrev jSAd:=(L (Q (S jSB (V 27))))
abbrev jSJ:=(N jSE)
abbrev jSAe:=(O (Q (A (S jSJ (V 20)) (V 27))) (Q (S (V 20) (V 27))))
abbrev jSN:=(N jSB)
abbrev jSAf:=(O (Q (D 14)) (Q (A jSN jSX)))
abbrev jSAg:=(O (Q (D 11)) (Q (A jSN (V 11))))
abbrev jSA6:=(O (Q (D 26)) (Q (A jSN (V 26))))
abbrev jSAh:=(O (Q (S (D 0) jSW)) (Q (A (A jSJ jSF) jSW)))
abbrev jSBe:=(O (Q (S (S (S (S (S (D 4) jSG) (C 2 12)) jSx) (C 2 20)) (V 25))) (Q (A (A (A (A (A (A jSJ (V 4)) jSG) (C 2 12)) jSx) (C 2 20)) (V 25))))
abbrev jSe:=(N (K 4))
abbrev jSAi:=(O (Q (S (S (S (D 0) jSL) (C 4 7)) jSG)) (Q (A (A (A (A jSe jSF) jSL) (C 4 7)) jSG)))
abbrev jSAj:=(O (Q (S (A (S (S (S (D 0) jSL) (C 2 9)) jSG) jSS) (C 2 26))) (Q (A (S (A (A (A (A jSe jSF) jSL) (C 2 9)) jSG) jSS) (C 2 26))))
abbrev jSBf:=(O (Q (A (A (D 0) (V 18)) (C 5 20))) (Q (S (S (A jSJ jSF) (V 18)) (C 5 20))))
abbrev jSAk:=(O (Q (S (S (S jSF jSY) (C 4 23)) (C 2 27))) (Q (A (A (A (S jSe jSF) jSY) (C 4 23)) (C 2 27))))
abbrev jSAl:=(O (Q (A (A (A (D 0) jSg) (V 18)) (V 27))) (Q (S (S (S (A jSJ jSF) jSg) (V 18)) (V 27))))
abbrev jSB8:=(Q (S (S (A jSD jSO) (V 7)) jSI))
abbrev jSB9:=(S (A (A (S (A jSF jSW) jSI) (V 6)) jSO) (V 7))
abbrev jSA:=(K 0)
abbrev jSAm:=(O jSB8 (O (Q (D 16)) (O (Q (S jSB9 jSE)) (Q (S jSA jSB9)))))
abbrev jSA7:=(L (Q (S jSB (V 7))))
abbrev jSAn:=(Q (D 15))
abbrev jSA8:=(O jSAn (O (Q (D 14)) (Q (S (V 22) jSB))))
abbrev jSA9:=(S (V 5) jSg)
abbrev jSBg:=(Q (S jSA9 jSB))
abbrev jS1:=(O jSAn (O (Q (D 23)) jSBg))
abbrev jS2:=(O jSAn (O (Q (S jSC jSB)) (Q (A (D 5) jSg))))
abbrev jSAo:=(O (Q (A (D 19) jSA)) (Q (S (V 19) jSB)))
abbrev jSBh:=(O (Q (A (D 2) jSA)) (Q (S (V 2) jSB)))
abbrev jSBA:=(O (Q (A (N jSAL) jSE)) (Q (S jSAL (K 4))))
abbrev jSs:=(S (V 25) (V 4))
abbrev jSBi:=(O (Q (S jSs jSS)) (Q (S jSs jSr)))
abbrev jSy:=(S jSH jSM)
abbrev jSR:=(K 16)
abbrev jSAp:=(O (Q (S jSA jSy)) (Q (S jSy jSR)))
abbrev jSAq:=(O (Q (S jSA (A jSG jSr))) (Q (S (A jSG jSr) jSE)))
abbrev jSBB:=(A (A (S (V 9) (C 1 14)) jSC) (V 26))
abbrev jSBC:=(O (Q (S jSJ jSBB)) (Q (S jSBB jSA)))
abbrev jSCA:=(A (S jSF (C 1 18)) (V 27))
abbrev jSBD:=(O (Q (S (K 4) jSCA)) (Q (S jSCA (K 6))))
abbrev jSCB:=(S (A (C (-2) 4) (C 2 21)) (C 2 25))
abbrev jSBj:=(O (Q (S jSA jSCB)) (Q (S jSCB jSE)))
abbrev jSBE:=(O (Q (S jSe jSBB)) (Q (S jSBB jSJ)))
abbrev jSCC:=(A (A (C (-1) 18) (C 2 25)) (V 27))
abbrev jSBk:=(O (Q (S (K 6) jSCC)) (Q (S jSCC (K 8))))
abbrev jSBl:=(O (Q (S jSA jSs)) (Q (S jSs jSE)))
abbrev jSBF:=(Q (S jSA jSC))
abbrev jSAr:=(O jSBF (Q (S jSC jSE)))
abbrev jSBG:=(O (Q (D 3)) (O (Q (S jSD jSE)) (Q (S (V 6) jSB))))
abbrev jSBH:=(O (Q (S jSB jSD)) (O (Q (S jSD (K 3))) (Q (D 6))))
abbrev jSAs:=(O (Q (S (A jSL (C 4 14)) (C 3 16))) (P (Q (S (S (S (S (A (V 5) jSS) jSI) (V 7)) jSD) jSG)) (Q (A (A (A (A (S (D 5) jSS) jSI) (V 7)) jSD) jSG))))
abbrev jSAt:=(O (Q (D 14)) (Q (D 9)))
abbrev jS3:=(L (Q (S jSO (V 7))))
abbrev jS4:=(L (Q (S (A jSF jSW) (C 2 29))))
abbrev jS5:=(L (Q (S (C 2 29) jSI)))
abbrev jSBI:=(L (Q jSA9))
abbrev jS6:=(L (Q (A (S (A jSL jSB) jSD) (V 7))))
abbrev jS7:=(L (Q (A (S (A jSL (V 22)) jSD) (V 7))))
abbrev jS8:=(L (Q (A (S (S (V 17) (C 4 16)) (C 4 7)) jSO)))
abbrev jSBJ:=(L (Q (A (A (S jSB jSO) jSV) (V 17))))
abbrev jSBK:=(O (Q (D 2)) (Q (S (A (V 17) jSB) (C 4 2))))
abbrev jSBL:=(O (Q (D 2)) (O (Q (S (S (V 17) (C 4 24)) (C 4 2))) (Q (S (S (A (D 5) jSg) (C 4 12)) (C 4 2)))))
abbrev jSBM:=(O (Q (S (S (A (A (S jSB jSO) (V 7)) (V 5)) jSg) jSB)) (O (Q (S jSD jSI)) (Q (S (S (A jSL (V 22)) jSD) (C 2 16)))))
abbrev jSCD:=(O jSB8 (Q (S (A (S (S jSI jSD) jSO) (V 7)) jSE)))
abbrev jSAu:=(L (Q (S (S jSB (V 11)) (V 7))))
abbrev jS9:=(L (Q (S jSO (V 11))))
abbrev jSCE:=(S (S (A jSF (C 4 11)) jSY) jSV)
abbrev jSAv:=(P (F jSx jSCE) (F jSCE jSx))
abbrev jSCF:=(S (S (A (A (V 5) jSS) jSM) jSD) jSG)
abbrev jSAA:=(P (F (V 20) jSCF) (F jSCF (V 20)))
abbrev jSCG:=(S (S (S (A (V 5) jSS) (V 1)) jSY) jSV)
abbrev jSAB:=(P (F (C 2 19) jSCG) (F jSCG (C 2 19)))
abbrev jSCH:=(S (S (A (A (V 5) jSX) (V 9)) jSD) jSH)
abbrev jSAC:=(P (F jSQ jSCH) (F jSCH jSQ))
abbrev jSBN:=(O (Q (D 18)) (Q (D 19)))
abbrev jSAD:=(O (Q (S (V 19) (V 18))) (Q (V 19)))
abbrev jSAw:=(O (Q (S (V 20) jSQ)) (Q (S (V 20) (V 19))))
abbrev jSAE:=(O jSAn (O (Q (S jSX jSB)) (Q (D 22))))
abbrev jSAF:=(O (Q (S jSW (V 1))) (Q (S (A (S (S (C 2 16) (V 5)) jSS) jSW) (V 1))))
abbrev jSAG:=(L (Q (S (A (C 3 16) (C 4 7)) (C 2 1))))
abbrev jSAx:=(L (Q (S (V 7) (V 8))))
abbrev jSBO:=(L (Q jSs))
abbrev jSAy:=(A (V 25) (V 4))
abbrev jSAz:=(L (Q (V 31)))
abbrev jSBm:=(Q (S (K 32) (V 31)))
abbrev jSCI:=(A (A (S (V 30) jSH) jSM) (V 31))
abbrev jST:=(S jSy (V 31))
abbrev jSA0:=(L (Q (S jST (V 30))))
abbrev jSBP:=(O (Q (S (V 30) jSA)) (Q (A (S (N (K 32)) jSH) jSM)))
abbrev jSCJ:=(O (Q (S (V 30) (K 64))) (Q (A (S (K 32) jSH) jSM)))
abbrev jSCK:=(O (Q (S (V 30) (K 128))) (Q (A (S (K 96) jSH) jSM)))
abbrev jSBQ:=(O (Q (S jSA (V 31))) (Q (S (V 31) (K 32))))
abbrev jSA1:=(O (Q (S jSN (V 4))) (Q (S (V 4) jSA)))
abbrev jSBn:=(L (O (Q (S jSJ (A jSAy jSG))) (Q (S (A jSAy jSG) jSA))))
abbrev jSBo:=(L (O (Q (S jSA jSO)) (Q (S jSO jSB))))
abbrev jSBp:=(Q (S jSR jSC))
abbrev jSBR:=(O (Q (S jSN jSH)) (Q (S jSH jSA)))
abbrev jSBS:=(L (Q (S (A (S (A (S (D 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev jSBT:=(O (Q (S (A (A jSD jSG) (V 7)) (V 29))) (Q (A (S (S (A (A jSD jSG) (V 7)) (V 5)) jSS) jSI)))
abbrev jSBU:=(O (Q (S jSQ (V 20))) (Q (S jSQ (V 19))))
abbrev jSK:=(V 32)
abbrev jSCL:=(L (T (A (A (S (S (A (A (S (C 1 0) (C 1 1)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 4 7)) (C 3 32)) jSA))
abbrev jSBq:=(O (Q (S jSA jST)) (Q (S jST (K 64))))
abbrev jSCM:=(B 1 jSm (B 2 jSv jSA2))
abbrev jSP:=(S (A (A jSF (M 2 jSA9)) jSG) jSr)
abbrev jSCN:=(Q (A (S (A jSB jSV) jSO) (V 17)))
abbrev jSCO:=(S (A (A jSN jSF) jSW) jSI)
abbrev jSCP:=(L (O (Q (D 8)) (O (Q (D 16)) (Q jSCO))))
abbrev jSCQ:=(L (O (Q (D 8)) (O (Q (D 3)) (O (Q (A jSJ jSD)) (O (Q (A jSB jSF)) (Q jSH))))))
abbrev jSBV:=(S (A (A jSB (V 9)) (V 13)) jSX)
abbrev jSCR:=(B 24 (B 12 (B 6 (B 3 jSCM (B 4 jSZ (B 5 jSn jSAK))) (B 9 jSB2 (B 10 jSo (B 11 jSa jSp)))) (B 18 (B 15 (B 13 jSb (B 14 jSc jSAM)) jSB3) (B 21 (B 19 jSw (B 20 jSAN jSi)) (B 22 jS0 jSB4)))) (B 36 (B 30 (B 27 jSB6 (B 28 (L jSCN) (B 29 jSk (L jSAO)))) (B 33 (B 31 jSAP (B 32 jSd jSCP)) (B 34 jSCQ (B 35 (L jSBc) (L jSAQ))))) (B 42 (B 39 (B 37 (L jSAR) (B 38 jSAS jSAT)) (B 40 jSAU (B 41 jSBS jSAV))) (B 45 (B 43 jSA5 (B 44 jSAW jSAX)) (B 47 (B 46 (L jSAY) (L jSAZ)) (B 48 (L (Q jSBV)) (L (Q (A jSBV jSQ)))))))))
abbrev jSBr:=(S (A (V 9) (V 13)) jSX)
abbrev jSCS:=(Q (A (A jSBr jSQ) (V 27)))
abbrev jSCT:=(B 55 (B 52 (B 50 jSBd (B 51 jSAa jSAb)) (B 53 (L (Q (A jSBr (V 26)))) (B 54 jSAc jSAd))) (B 58 (B 56 (L jSCS) (B 57 (L jSAe) (L jSAf))) (B 59 (L jSAg) (B 60 (L jSA6) (L jSAh)))))
abbrev jSCU:=(B 62 (L jSBe) (B 63 (L jSAi) (L jSAj)))
abbrev jSCV:=(B 65 (L jSBf) (B 66 (L jSAk) (L jSAl)))
abbrev jSCW:=(B 68 (L jSAm) (B 69 jSA7 (L (Q (S jSB (V 8))))))
abbrev jSBs:=(Q (S (V 7) jSB))
abbrev jSBt:=(L (O (Q (D 8)) jSBs))
abbrev jSCX:=(B 75 (L jSAo) (B 76 (L jSBh) (L jSBA)))
abbrev jSCY:=(B 78 (L jSBi) (B 79 (L jSAp) (L jSAq)))
abbrev jSCZ:=(B 81 (L jSBC) (B 82 (L jSBD) (L jSBj)))
abbrev jSCa:=(B 84 (L jSBE) (B 85 (L jSBk) (L jSBl)))
abbrev jSCb:=(L (O jSAn (O jSBs (O (Q (D 3)) (O (Q (S jSD jSE)) (O (Q (S jSB jSI)) (O (Q (D 22)) (O jSBg (Q (S (V 5) jSI))))))))))
abbrev jSCc:=(B 87 (L jSAr) (B 88 jSCb (L jSBG)))
abbrev jSCd:=(B 90 (L jSBH) (B 91 (L jSAs) (L jSAt)))
abbrev jSCe:=(A (S (A (S (A (S (A (A (A (S (S (C 74 0) (C 8 1)) (C 92 2)) (C 24 3)) (C 38 4)) (C 6 5)) (C 24 6)) (C 265 7)) (C 56 8)) (C 50 9)) (C 3 10)) (C 25 13))
abbrev jSCf:=(A (S (A (A (S (A (S (A (A (S (S (C 21 0) (C 4 1)) (C 24 2)) (C 4 3)) (C 11 4)) (C 4 6)) (C 74 7)) (C 8 8)) (C 8 9)) (C 3 25)) jSG) (C 4 13))
abbrev jSBu:=(A (S (A (A (S (A (S (S (A (A (S (S (C 38 0) (C 6 1)) (C 44 2)) (C 10 3)) (C 22 4)) (C 4 5)) (C 10 6)) (C 131 7)) (C 15 8)) (C 8 9)) (C 6 25)) (C 1 10)) (C 4 13))
abbrev jSCg:=(A (A (S (A (A (S (A (S (A (A (A (S (S (C 3 0) (C 1 1)) (C 4 2)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 18 7)) (C 7 8)) (C 2 9)) (C 2 25)) (C 1 10)) (C 5 11)) (C 1 13))
abbrev jSCh:=(A (A (S (A (A (S (A (S (S (A (A (S (S (C 67 0) (C 11 1)) (C 77 2)) (C 18 3)) (C 38 4)) (C 8 5)) (C 18 6)) (C 234 7)) (C 54 8)) (C 10 9)) (C 12 25)) (C 1 10)) (C 58 11)) (C 5 13))
abbrev jSCi:=(B 96 (L (Q jSCg)) (L (Q jSCh)))
abbrev jSBv:=(A (A (A (S (A (S (S (A (A (S (S (C 70 0) (C 13 1)) (C 76 2)) (C 19 3)) (C 38 4)) (C 11 5)) (C 19 6)) (C 242 7)) (C 31 8)) (C 4 9)) (C 12 25)) (C 2 13))
abbrev jSBw:=(O (Q (S (A jSD (C 3 7)) (V 17))) (O jSB7 (Q (S (S (S (A (A (C 2 16) jSY) jSW) jSL) (V 22)) (V 17)))))
abbrev jSBx:=(L (O (Q (D 8)) (O (Q (A jSN jSD)) (Q jSCO))))
abbrev jSBW:=(A (V 2) (C 3 10))
abbrev jSCj:=(O (Q (S jSN jSBW)) (Q (S jSBW jSA)))
abbrev jSu:=(S jST (C 3 32))
abbrev jSBX:=(S (A (A jSF jSL) jSG) jSr)
abbrev jSCk:=(O (Q (S jSe jSBX)) (Q (S jSBX jSA)))
abbrev jSCl:=(O (Q (S jSe jSP)) (Q (S jSP jSA)))
abbrev jSBy:=(L (O (Q (S jSA (V 4))) (Q (S (V 4) jSB))))
abbrev jSBz:=(L (O (Q (S jSA (V 7))) jSBs))
abbrev jSU:=(S (A (V 2) jSM) jSH)
abbrev jSCm:=(O (Q (S jSB jSU)) (Q (S jSU jSE)))
abbrev jSBY:=(S jSF (C 2 25))
abbrev jSCn:=(O (Q (S jSJ jSBY)) (Q (S jSBY jSA)))
abbrev jSCo:=(O (Q (S jSA (S jSF (C 4 23)))) (Q (S (S jSF (C 4 23)) jSE)))
abbrev jSCp:=(O (Q (S jSA jSBW)) (Q (S jSBW jSB)))
abbrev jSCq:=(O (Q (S jSA jSA9)) jSBg)
abbrev jSCr:=(O (Q (S jSA jSP)) (Q (S jSP (K 4))))
abbrev jSBZ:=(A jSH jSX)
abbrev jSCs:=(O (Q (S jSN jSBZ)) (Q (S jSBZ jSA)))
abbrev jSBa:=(S jSS jSr)
abbrev jSCt:=(O (Q (S jSJ jSBa)) (Q (S jSBa jSA)))
abbrev jSCu:=(O (Q (S jSN (S (C 2 1) (C 3 0)))) (Q (S (S (C 2 1) (C 3 0)) jSA)))
abbrev jSCv:=(O (Q (S jSA jSBX)) (Q (S jSBX (K 4))))
abbrev jSB0:=(L (O (Q (S jSA (A jSF jSM))) (Q (S (A jSF jSM) jSB))))
abbrev jSB1:=(L (O (Q (S jSA (S jSs jSr))) (Q (S (S jSs jSr) jSE))))
abbrev jSCw:=(B 93 (L (Q jSCe)) (L (Q jSCf)))
abbrev jSl:=(S (S jSX (V 9)) (V 26))
abbrev jSAH:=(S (V 2) (C 3 14))
abbrev jSCx:=(O (Q (S jSA jSAH)) (Q (S jSAH jSB)))
abbrev jSAI:=(S (S (V 18) (C 4 23)) (V 27))
abbrev jSCy:=(O (Q (S jSJ jSAI)) (Q (S jSAI jSA)))
abbrev jSBb:=(S (S jSF (C 2 6)) jSx)
abbrev jSCz:=(O (Q (S jSA jSAI)) (Q (S jSAI jSE)))
abbrev jSAJ:=(A (S jSL (C 2 1)) (C 6 25))
abbrev jSC0:=(A (A jSF jSL) (C 2 12))
abbrev jSC1:=(S (S (A (V 5) jSM) (V 27)) (V 6))
abbrev jHA:=(B 72 (B 36 (B 18 (B 9 (B 4 (B 2 (B 1 jSm jSv) (B 3 jSA2 jSZ)) (B 6 (B 5 jSn jSAK) jSB2)) (B 13 (B 11 (B 10 jSo jSa) (B 12 jSp jSb)) (B 15 (B 14 jSc jSAM) jSB3))) (B 27 (B 22 (B 20 (B 19 jSw jSAN) (B 21 jSi jS0)) (B 24 jSB4 jSB6)) (B 31 (B 29 (B 28 jSk (L jSAO)) (B 30 jSAP jSd)) (B 33 (B 32 (L jSBc) (L jSAQ)) (B 34 (L jSAR) (B 35 jSAS jSAT)))))) (B 54 (B 45 (B 40 (B 38 (B 37 jSAU jSAV) (B 39 jSA5 jSAW)) (B 42 (B 41 jSAX (L jSAY)) (B 43 (L jSAZ) (B 44 jSBd jSAa)))) (B 49 (B 47 (B 46 jSAb jSAc) (B 48 jSAd (L jSAe))) (B 51 (B 50 (L jSAf) (L jSAg)) (B 52 (L jSA6) (B 53 (L jSAh) (L jSBe)))))) (B 63 (B 58 (B 56 (B 55 (L jSAi) (L jSAj)) (B 57 (L jSBf) (L jSAk))) (B 60 (B 59 (L jSAl) (L jSAm)) (B 61 jSA7 (B 62 (L jSA8) (L jS1))))) (B 67 (B 65 (B 64 (L jS2) (L jSAo)) (B 66 (L jSBh) (L jSBA))) (B 69 (B 68 (L jSBi) (L jSAp)) (B 70 (L jSAq) (B 71 (L jSBC) (L jSBD)))))))) (B 108 (B 90 (B 81 (B 76 (B 74 (B 73 (L jSBj) (L jSBE)) (B 75 (L jSBk) (L jSBl))) (B 78 (B 77 (L jSAr) (L jSBG)) (B 79 (L jSBH) (B 80 (L jSAs) (L jSAt))))) (B 85 (B 83 (B 82 jSm jS3) (B 84 jSZ jSf)) (B 87 (B 86 jSo jSa) (B 88 jSp (B 89 jSb jSc))))) (B 99 (B 94 (B 92 (B 91 jS4 jS5) (B 93 jSBI jSh)) (B 96 (B 95 jS6 jS7) (B 97 jS8 (B 98 (L (Q (V 2))) jSt)))) (B 103 (B 101 (B 100 jSk jSBJ) (B 102 jSz jSq)) (B 105 (B 104 jSd (L jSBK)) (B 106 (L jSBL) (B 107 jS0 jSw)))))) (B 126 (B 117 (B 112 (B 110 (B 109 (L jSBM) (L jSCD)) (B 111 jSn jSAu)) (B 114 (B 113 jS9 (L jSAv)) (B 115 (L jSAA) (B 116 (L jSAB) (L jSAC))))) (B 121 (B 119 (B 118 (L jSBN) (L jSAD)) (B 120 (L jSAw) (L jSAE))) (B 123 (B 122 jSj (L jSAF)) (B 124 jSAG (B 125 jSv jSAx))))) (B 135 (B 130 (B 128 (B 127 jSBO (L (Q jSAy))) (B 129 jSAz (L jSBm))) (B 132 (B 131 (L (Q jSCI)) jSA0) (B 133 (L jSBP) (B 134 (L jSCJ) (L jSCK))))) (B 139 (B 137 (B 136 (L (T (A (A (A (A (S (A (A (S (C 3 0) (C 4 2)) (C 3 3)) (C 3 4)) (C 3 6)) (C 14 7)) (C 3 25)) (C 2 12)) (C 1 30)) jSA)) (L jSBQ)) (B 138 (L (O jSBF (Q (S jSC jSR)))) (L jSA1))) (B 141 (B 140 (L (O (Q (S jSN (A jSI jSM))) (Q (S (A jSI jSM) jSA)))) jSBn) (B 142 jSBo (B 143 (L (O jSBp (Q (S jSC (K 32))))) (L jSBR)))))))))
abbrev jHB:=(B 45 (B 22 (B 11 (B 5 (B 2 (B 1 jSm jSA2) (B 3 jSZ (B 4 jSn jSAK))) (B 8 (B 6 jSA3 (B 7 jSA4 jSf)) (B 9 jSo (B 10 jSa jSp)))) (B 16 (B 13 (B 12 jSb jSc) (B 14 jSAM (B 15 jSh jSq))) (B 19 (B 17 jSAN (B 18 jSi jSj)) (B 20 jSt (B 21 jSk (L jSAO)))))) (B 33 (B 27 (B 24 (B 23 jSAP jSd) (B 25 (L jSAQ) (B 26 (L jSAR) jSAS))) (B 30 (B 28 jSAT (B 29 jSAU jSBS)) (B 31 jSAV (B 32 jSAW jSAX)))) (B 39 (B 36 (B 34 (L jSAY) (B 35 (L jSAZ) jSAa)) (B 37 jSAb (B 38 jSAc jSAd))) (B 42 (B 40 (L jSAe) (B 41 (L jSAf) (L jSAg))) (B 43 (L jSAh) (B 44 (L jSAi) (L jSAj))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L jSAk) (L jSAl)) (B 48 (L jSAm) (B 49 (L jS1) (L jS2)))) (B 53 (B 51 (L jSAo) (B 52 (L jSAp) (L jSAq))) (B 54 (L jSAr) (B 55 (L jSAs) (L jSAt))))) (B 62 (B 59 (B 57 jS3 (B 58 jSZ jSf)) (B 60 jSa (B 61 jSb jSc))) (B 65 (B 63 jS4 (B 64 jS5 jSh)) (B 66 jS6 (B 67 jS7 jS8))))) (B 79 (B 73 (B 70 (B 69 jSi (L jSBT)) (B 71 jSd (B 72 jS9 (L jSAA)))) (B 76 (B 74 (L jSAB) (B 75 (L jSAC) (L jSAD))) (B 77 (L jSBU) (B 78 (L jSAE) jSj)))) (B 85 (B 82 (B 80 (L jSAF) (B 81 jSAG jSAz)) (B 83 jSA0 (B 84 (L jSBP) (L (Q (S (A jSK jSE) jSC)))))) (B 88 (B 86 (L (Q jSK)) (B 87 jSCL (L jSBq))) (B 89 (L jSBQ) (B 90 (L jSBR) (L jSA1))))))))
abbrev jHC:=(B 56 (B 28 (B 14 (B 7 (B 3 jSCM (B 5 (B 4 jSZ jSn) (B 6 jSAK jSA3))) (B 10 (B 8 jSA4 (B 9 jSf jSo)) (B 12 (B 11 jSa jSp) (B 13 jSb jSc)))) (B 21 (B 17 (B 15 jSAM (B 16 jSh jSq)) (B 19 (B 18 jSAN jSi) (B 20 jSj jSt))) (B 24 (B 22 jSk (B 23 (L jSAO) jSAP)) (B 26 (B 25 jSd (L jSAQ)) (B 27 (L jSAR) jSAS))))) (B 42 (B 35 (B 31 (B 29 jSAT (B 30 jSAU jSBS)) (B 33 (B 32 jSAV jSA5) (B 34 jSAW jSAX))) (B 38 (B 36 (L jSAY) (B 37 (L jSAZ) jSAa)) (B 40 (B 39 jSAb jSAc) (B 41 jSAd (L jSAe))))) (B 49 (B 45 (B 43 (L jSAf) (B 44 (L jSAg) (L jSA6))) (B 47 (B 46 (L jSAh) (L jSAi)) (B 48 (L jSAj) (L jSAk)))) (B 52 (B 50 (L jSAl) (B 51 (L jSAm) jSA7)) (B 54 (B 53 (L jS1) (L jS2)) (B 55 (L jSAo) (L jSBA))))))) (B 84 (B 70 (B 63 (B 59 (B 57 (L jSAp) (B 58 (L jSAq) (L jSBC))) (B 61 (B 60 (L jSBD) (L jSBE)) (B 62 (L jSAr) (L jSBG)))) (B 66 (B 64 (L jSBH) (B 65 (L jSAs) (L jSAt))) (B 68 (B 67 jSm jS3) (B 69 jSZ jSf)))) (B 77 (B 73 (B 71 jSa (B 72 jSb jSc)) (B 75 (B 74 jS4 jS5) (B 76 jSh jS6))) (B 80 (B 78 jS7 (B 79 jS8 jSi)) (B 82 (B 81 jSk jSq) (B 83 (L jSBT) jSd))))) (B 98 (B 91 (B 87 (B 85 jSAu (B 86 jS9 (L jSAv))) (B 89 (B 88 (L jSAA) (L jSAB)) (B 90 (L jSAC) (L jSAD)))) (B 94 (B 92 (L jSBU) (B 93 (L jSAw) (L jSAE))) (B 96 (B 95 jSj (L jSAF)) (B 97 jSAG jSAx)))) (B 105 (B 101 (B 99 jSAz (B 100 (L jSBm) jSA0)) (B 103 (B 102 (L jSBP) (L (Q (S (A jSK (K 4)) jSC)))) (B 104 (L (Q jSK)) jSCL))) (B 108 (B 106 (L (O (Q (S jSA jSK)) (Q (S jSK (K 8))))) (B 107 (L jSBq) (L jSBQ))) (B 110 (B 109 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L jSBR)) (B 111 (L (O jSBF (Q (S jSC (K 4))))) (L jSA1))))))))
abbrev jHD:=(B 99 (B 49 jSCR (B 74 (B 61 jSCT (B 67 (B 64 jSCU jSCV) (B 70 jSCW (B 72 (B 71 jSBt (L jSA8)) (B 73 (L jS1) (L jS2)))))) (B 86 (B 80 (B 77 jSCX jSCY) (B 83 jSCZ jSCa)) (B 92 (B 89 jSCc jSCd) (B 95 (B 93 (L (Q jSCe)) (B 94 (L (Q jSCf)) (L (Q jSBu)))) (B 97 jSCi (B 98 (L (Q jSBv)) jSm))))))) (B 149 (B 124 (B 111 (B 105 (B 102 (B 100 jS3 (B 101 jSZ jSf)) (B 103 jSo (B 104 jSa jSp))) (B 108 (B 106 jSb (B 107 jSc jS4)) (B 109 jS5 (B 110 jSBI jSh)))) (B 117 (B 114 (B 112 jS6 (B 113 jS7 jS8)) (B 115 jSi (B 116 jSt jSk))) (B 120 (B 118 jSBJ (B 119 (L jSBw) jSz)) (B 122 (B 121 jSq jSd) (B 123 (L jSBK) (L jSBL)))))) (B 136 (B 130 (B 127 (B 125 jS0 (B 126 jSw (L jSBM))) (B 128 (L jSCD) (B 129 jSn jSAu))) (B 133 (B 131 jS9 (B 132 (L jSAv) (L jSAA))) (B 134 (L jSAB) (B 135 (L jSAC) (L jSBN))))) (B 142 (B 139 (B 137 (L jSAD) (B 138 (L jSBU) (L jSAw))) (B 140 (L jSAE) (B 141 jSj (L jSAF)))) (B 145 (B 143 jSAG (B 144 jSv jSAx)) (B 147 (B 146 jSBx jSBO) (B 148 jSAz (L jSBm))))))) (B 174 (B 161 (B 155 (B 152 (B 150 jSA0 (B 151 (L jSBP) (L jSCJ))) (B 153 (L jSCK) (B 154 (L (Q (S jSC jSK))) (L (Q (S (A jSK (K 8)) jSC)))))) (B 158 (B 156 (L (Q jSK)) (B 157 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 1089 0) (C 265 1)) (C 1086 2)) (C 269 3)) (C 618 4)) (C 155 5)) (C 269 6)) (C 3789 7)) (C 431 8)) (C 166 9)) (C 137 25)) (C 71 10)) (C 3 11)) (C 83 13)) (C 68 32)) jSA)) (L jSBq))) (B 159 (L jSBQ) (B 160 (L (O (Q (S jSA jSK)) (Q (S jSK jSR)))) (L jSCj))))) (B 167 (B 164 (B 162 (L (O jSBp (Q (S jSC (K 24))))) (B 163 (L (O (Q (S (K 64) jST)) (Q (S jST (K 128))))) (L (O (Q (S jSR jSu)) (Q (S jSu (K 32))))))) (B 165 (L (O (Q (S (K 32) jSK)) (Q (S jSK (K 48))))) (B 166 (L (O (Q (S jSA jSu)) (Q (S jSu jSR)))) (L (O (Q (S (K 128) jST)) (Q (S jST (K 192)))))))) (B 170 (B 168 (L (O (Q (S (K 48) jSK)) (Q (S jSK (K 64))))) (B 169 (L (O (Q (S (K 192) jST)) (Q (S jST (K 256))))) (L (O (Q (S (K 80) jSC)) (Q (S jSC (K 88))))))) (B 172 (B 171 (L (O (Q (S (K 256) jST)) (Q (S jST (K 320))))) (L (O (Q (S (N jSR) jSu)) (Q (S jSu jSA))))) (B 173 (L (O (Q (S jSR jSK)) (Q (S jSK (K 32))))) (L (O (Q (S (K 48) jSC)) (Q (S jSC (K 56)))))))))) (B 186 (B 180 (B 177 (B 175 (L (O (Q (S (K 64) jSK)) (Q (S jSK (K 80))))) (B 176 (L (O (Q (S (N (K 32)) jSu)) (Q (S jSu (N jSR))))) (L jSCk))) (B 178 (L jSA1) (B 179 (L (O (Q (S (N (K 8)) (S jST (C 3 23)))) (Q (S (S jST (C 3 23)) jSA)))) (L jSCl)))) (B 183 (B 181 jSBn (B 182 jSBy jSBz)) (B 184 (L jSCm) (B 185 jSBo (L jSCn))))) (B 192 (B 189 (B 187 (L jSCo) (B 188 (L jSCp) (L jSCq))) (B 190 (L jSCr) (B 191 (L jSCs) (L (O (Q (S jSA (A jSs jSG))) (Q (S (A jSs jSG) jSE))))))) (B 195 (B 193 (L jSCt) (B 194 (L jSCu) (L jSCv))) (B 197 (B 196 jSB0 (L (O jSBF (Q (S jSC (K 8)))))) (B 198 jSB1 (L (O (Q (S jSA (V 8))) (Q (S (V 8) jSB))))))))))))
abbrev jHE:=(B 98 (B 49 jSCR (B 73 (B 61 jSCT (B 67 (B 64 jSCU jSCV) (B 70 jSCW (B 71 jSBt (B 72 (L jSA8) (L jS1)))))) (B 85 (B 79 (B 76 (B 74 (L jS2) (B 75 (L jSAo) (L jSBh))) (B 77 (L jSBA) (B 78 (L jSBi) (L jSAp)))) (B 82 (B 80 (L jSAq) (B 81 (L jSBC) (L jSBD))) (B 83 (L jSBj) (B 84 (L jSBE) (L jSBk))))) (B 91 (B 88 (B 86 (L jSBl) (B 87 (L jSAr) jSCb)) (B 89 (L jSBG) (B 90 (L jSBH) (L jSAs)))) (B 94 (B 92 (L jSAt) jSCw) (B 96 (B 95 (L (Q jSBu)) (L (Q jSCg))) (B 97 (L (Q jSCh)) (L (Q jSBv))))))))) (B 147 (B 122 (B 110 (B 104 (B 101 (B 99 jSm (B 100 jS3 jSZ)) (B 102 jSf (B 103 jSo jSa))) (B 107 (B 105 jSp (B 106 jSb jSc)) (B 108 jS4 (B 109 jS5 jSBI)))) (B 116 (B 113 (B 111 jSh (B 112 jS6 jS7)) (B 114 jS8 (B 115 jSi (L (Q (V 2)))))) (B 119 (B 117 jSt (B 118 jSk jSBJ)) (B 120 (L jSBw) (B 121 jSz jSq))))) (B 134 (B 128 (B 125 (B 123 (L jSBT) (B 124 jSd (L jSBK))) (B 126 (L jSBL) (B 127 jSw (L jSBM)))) (B 131 (B 129 jSn (B 130 jSAu jS9)) (B 132 (L jSAv) (B 133 (L jSAA) (L jSAB))))) (B 140 (B 137 (B 135 (L jSAC) (B 136 (L jSBN) (L jSAD))) (B 138 (L jSAw) (B 139 (L jSAE) jSj))) (B 143 (B 141 (L jSAF) (B 142 jSAG jSv)) (B 145 (B 144 jSAx jSBx) (B 146 jSBO (L (Q jSAy)))))))) (B 171 (B 159 (B 153 (B 150 (B 148 jSAz (B 149 (L (Q (S jSR (V 31)))) (L (Q jSCI)))) (B 151 jSA0 (B 152 (L (O (Q (S (V 30) jSA)) (Q (A (S (N jSR) jSH) jSM)))) (L (O (Q (S (V 30) (K 32))) (Q (A (S jSR jSH) jSM))))))) (B 156 (B 154 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 597 0) (C 107 1)) (C 607 2)) (C 159 3)) (C 307 4)) (C 85 5)) (C 159 6)) (C 2076 7)) (C 290 8)) (C 38 9)) (C 99 25)) (C 1 10)) (C 45 12)) (C 19 13)) (C 20 30)) jSA)) (B 155 (L jSCj) (L (O (Q (S (K 4) jSC)) (Q (S jSC (K 6))))))) (B 157 jSBy (B 158 (L jSCp) (L jSCq))))) (B 165 (B 162 (B 160 (L jSCr) (B 161 (L jSCs) (L jSCn))) (B 163 (L jSCo) (B 164 (L (O (Q (S jSA jSBY)) (Q (S jSBY jSE)))) (L (O (Q (S jSA (V 13))) (Q (S (V 13) jSB))))))) (B 168 (B 166 (L (O (Q (S jSA jSBZ)) (Q (S jSBZ jSB)))) (B 167 jSBo (L (O (Q (S jSJ jSl)) (Q (S jSl jSA)))))) (B 169 (L (O (Q (S jSA jSBa)) (Q (S jSBa jSE)))) (B 170 jSB1 (L (O (Q (S jSE jSC)) (Q (S jSC (K 4)))))))))) (B 183 (B 177 (B 174 (B 172 (L (O (Q (S jSA jSl)) (Q (S jSl jSE)))) (B 173 (L jSBR) (L jSCx))) (B 175 (L jSCy) (B 176 (L (O (Q (S jSe jSBb)) (Q (S jSBb jSA)))) (L jSCz)))) (B 180 (B 178 (L (O (Q (S jSJ jSH)) (Q (S jSH jSN)))) (B 179 (L (O (Q (S (K 4) jSP)) (Q (S jSP (K 8))))) jSBz)) (B 181 (L (O (Q (S jSB (V 4))) (Q (S (V 4) jSE)))) (B 182 (L (O (Q (S jSA (S (C 4 2) (C 3 0)))) (Q (S (S (C 4 2) (C 3 0)) jSB)))) (L jSCm))))) (B 189 (B 186 (B 184 (L jSA1) (B 185 jSBn (L jSCt))) (B 187 (L jSCv) (B 188 (L (O (Q (S jSA (S jSL jSD))) (Q (S (S jSL jSD) jSB)))) jSB0))) (B 192 (B 190 (L (O (Q (S jSe jSAJ)) (Q (S jSAJ jSJ)))) (B 191 (L jSCu) (L jSCk))) (B 194 (B 193 (L jSCl) (L (O (Q (S jSE jSl)) (Q (S jSl (K 4)))))) (B 195 (L (O (Q (S jSA jSAJ)) (Q (S jSAJ jSE)))) (L (O (Q (S jSJ jSAJ)) (Q (S jSAJ jSA))))))))))))
abbrev jHF:=(B 92 (B 46 (B 23 (B 11 (B 5 (B 2 (B 1 jSm jSv) (B 3 jSA2 (B 4 jSZ jSn))) (B 8 (B 6 jSAK (B 7 jSA3 jSA4)) (B 9 jSf (B 10 jSo jSa)))) (B 17 (B 14 (B 12 jSp (B 13 jSb jSc)) (B 15 jSAM (B 16 jSh jSz))) (B 20 (B 18 jSq (B 19 jSw jSAN)) (B 21 jSi (B 22 jS0 jSj))))) (B 34 (B 28 (B 25 (B 24 (L (Q (A (D 4) (V 25)))) (L (Q (A (V 4) (V 25))))) (B 26 (L jSB5) (B 27 jSt (L jSCN)))) (B 31 (B 29 jSk (B 30 (L jSAO) jSAP)) (B 32 jSd (B 33 jSCP jSCQ)))) (B 40 (B 37 (B 35 (L jSBc) (B 36 (L jSAQ) (L jSAR))) (B 38 jSAS (B 39 jSAT jSAU))) (B 43 (B 41 jSBS (B 42 jSAV jSA5)) (B 44 jSAW (B 45 jSAX (L jSAY))))))) (B 69 (B 57 (B 51 (B 48 (B 47 (L jSAZ) (L (Q jSBV))) (B 49 (L (Q (A jSBV jSQ))) (B 50 jSBd jSAa))) (B 54 (B 52 jSAb (B 53 (L (Q (A jSBr (V 26)))) jSAc)) (B 55 jSAd (B 56 (L jSCS) (L jSAe))))) (B 63 (B 60 (B 58 (L jSAf) (B 59 (L jSAg) (L jSA6))) (B 61 (L jSAh) (B 62 (L jSBe) (L jSAi)))) (B 66 (B 64 (L jSAj) (B 65 (L jSBf) (L jSAk))) (B 67 (L jSAl) (B 68 (L jSAm) jSA7))))) (B 80 (B 74 (B 71 (B 70 (L (Q (S jSB (V 8)))) jSBt) (B 72 (L jSA8) (B 73 (L jS1) (L jS2)))) (B 77 jSCX jSCY)) (B 86 (B 83 jSCZ jSCa) (B 89 jSCc jSCd))))) (B 138 (B 115 (B 103 (B 97 (B 94 jSCw (B 95 (L (Q jSBu)) jSCi)) (B 100 (B 98 (L (Q jSBv)) (B 99 jSm jS3)) (B 101 jSZ (B 102 jSf jSo)))) (B 109 (B 106 (B 104 jSa (B 105 jSp jSb)) (B 107 jSc (B 108 jS4 jS5))) (B 112 (B 110 jSBI (B 111 jSh jS6)) (B 113 jS7 (B 114 jS8 jSi))))) (B 126 (B 120 (B 117 (B 116 (L (Q (V 2))) jSt) (B 118 jSk (B 119 jSBJ (L jSBw)))) (B 123 (B 121 jSz (B 122 jSq (L jSBT))) (B 124 jSd (B 125 (L jSBK) (L jSBL))))) (B 132 (B 129 (B 127 jS0 (B 128 jSw (L jSBM))) (B 130 jSn (B 131 jSAu jS9))) (B 135 (B 133 (L jSAv) (B 134 (L jSAA) (L jSAB))) (B 136 (L jSAC) (B 137 (L jSBN) (L jSAD))))))) (B 161 (B 149 (B 143 (B 140 (B 139 (L jSBU) (L jSAw)) (B 141 (L jSAE) (B 142 jSj (L jSAF)))) (B 146 (B 144 jSAG (B 145 jSv jSAx)) (B 147 jSBx (B 148 jSBO (L (Q jSAy)))))) (B 155 (B 152 (B 150 (L (T (A (S (A (A (S (A (S (S (A (A (S (S (C 14293454964 0) (C 2250752174 1)) (C 17382068852 2)) (C 4456381378 3)) (C 8691034426 4)) (C 1992819472 5)) (C 4456381378 6)) (C 50321516179 7)) (C 7066027454 8)) (C 640372456 9)) (C 4065023026 25)) (C 148966949 10)) (C 320186228 13)) jSA)) (B 151 (L (O (Q (S jSA jSy)) (Q (S jSy (K 64))))) (L (O (Q (S jSA jSU)) (Q (S jSU jSB)))))) (B 153 (L jSCy) (B 154 (L jSCz) (L (O (Q (S jSA jSC0)) (Q (S jSC0 (K 4)))))))) (B 158 (B 156 (L (O (Q (S jSA jSH)) (Q (S jSH jSB)))) (B 157 (L jSCx) (L (O (Q (S jSe jSAI)) (Q (S jSAI jSJ)))))) (B 159 (L (O (Q (S (N (K 6)) jSU)) (Q (S jSU (N (K 5)))))) (B 160 jSBz (L (O (Q (S (K 12) jSC)) (Q (S jSC (K 14)))))))))) (B 173 (B 167 (B 164 (B 162 jSB0 (B 163 (L (O (Q (S jSN jSAH)) (Q (S jSAH jSA)))) (L (O (Q (S (N (K 5)) jSU)) (Q (S jSU jSe)))))) (B 165 (L (O (Q (S (K 14) jSC)) (Q (S jSC jSR)))) (B 166 (L (O (Q (S jSJ jSAH)) (Q (S jSAH jSN)))) (L (O (Q (S jSe jSU)) (Q (S jSU (N (K 3))))))))) (B 170 (B 168 (L (O (Q (S jSR jSP)) (Q (S jSP (K 20))))) (B 169 (L (O (Q (S (K 64) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 20) jSP)) (Q (S jSP (K 24))))))) (B 171 (L (O (Q (S (N (K 3)) jSU)) (Q (S jSU jSJ)))) (B 172 (L (O jSBp (Q (S jSC (K 18))))) (L (O (Q (S jSJ jSU)) (Q (S jSU jSN)))))))) (B 179 (B 176 (B 174 (L (O (Q (S (K 8) jSP)) (Q (S jSP (K 12))))) (B 175 (L (O (Q (S (K 12) jSP)) (Q (S jSP jSR)))) (L (O (Q (S (K 4) (S jSBb jSV))) (Q (S (S jSBb jSV) (K 8))))))) (B 177 (L (O (Q (S jSN (A jSAL jSG))) (Q (S (A jSAL jSG) jSA)))) (B 178 jSB1 (L (O (Q (S (K 18) jSC)) (Q (S jSC (K 20)))))))) (B 182 (B 180 jSBy (B 181 (L (O (Q (S jSA jSC1)) (Q (S jSC1 jSE)))) (L (O (Q (S jSN jSQ)) (Q (S jSQ jSA)))))) (B 183 (L (O (Q (S (K 6) jSl)) (Q (S jSl (K 8))))) (B 184 (L (O (Q (S (K 4) jSl)) (Q (S jSl (K 6))))) (L (O (Q (S jSA jSQ)) (Q (S jSQ jSB))))))))))))
end
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
abbrev mA:=Proof.sum 12 2
abbrev mF:=Proof.sum 12 3
abbrev mK:=jI 398989
abbrev mL:=Proof.sum 12 4
abbrev mM:=jI 264072
abbrev mQ:=Proof.sum 13 3
abbrev mS:=jI 263815
abbrev mAB:=jI 534159
abbrev mAD:=jI 657172
abbrev mAE:=Proof.sum 14 8
abbrev mAF:=jI 1746586
abbrev mAG:=jI 2422423
abbrev mAH:=jI 263816
abbrev mAI:=jI 264074
abbrev mAJ:=jI 398990
abbrev mAK:=jI 399241
abbrev mAO:=jI 2282908
abbrev mAP:=jI 2827927
abbrev mAQ:=jI 398988
abbrev mAT:=jI 525968
abbrev mAV:=jI 788244
abbrev mAW:=jI 939797
abbrev mAX:=jI 1070866
abbrev mAY:=jI 1074965
abbrev mAZ:=jI 132744
abbrev mAa:=jI 1611546
abbrev mAb:=jI 1750171
abbrev mAc:=jI 1881627
abbrev mAd:=jI 1881752
abbrev mAe:=jI 2012570
abbrev mAf:=jI 2016409
abbrev mAg:=jI 2151962
abbrev mAh:=jI 2283163
abbrev mAi:=jI 2422424
abbrev mAj:=jI 263307
abbrev mAk:=jI 2692760
abbrev mAl:=jI 2827928
abbrev mAm:=jI 2958997
abbrev mAn:=jI 2963097
abbrev mAo:=jI 3094165
abbrev mAp:=jI 394894
abbrev mAy:=jI 525964
abbrev mA0:=jI 534162
abbrev mA1:=jI 657042
abbrev mA2:=jI 657044
abbrev mA3:=jI 669067
abbrev mA4:=jI 669327
abbrev mA5:=jI 800399
abbrev mA6:=jI 800405
abbrev mA7:=jI 800530
abbrev mA8:=jI 804497
abbrev mA9:=jI 1050389
abbrev mBA:=jI 1607321
abbrev mBB:=jI 1746583
abbrev mBC:=jI 1750682
abbrev mBD:=jI 1750683
abbrev mBE:=jI 1881626
abbrev mBF:=jI 2020762
abbrev mBG:=jI 2147609
abbrev mBH:=jI 2152090
abbrev mBI:=jI 2287003
abbrev mBJ:=jI 2287004
abbrev mBK:=jI 2287255
abbrev mBL:=jI 2291353
abbrev mBM:=jI 2417818
abbrev mBN:=jI 2422171
abbrev mBO:=jI 2422422
abbrev mBP:=jI 2426521
abbrev mBQ:=jI 2553497
abbrev mBR:=jI 263308
abbrev mBS:=jI 263819
abbrev mBT:=jI 2688666
abbrev mBU:=jI 2692633
abbrev mBV:=jI 2692759
abbrev mBW:=jI 2692761
abbrev mBX:=jI 2696856
abbrev mBY:=jI 2827802
abbrev mBZ:=jI 2827931
abbrev mBa:=jI 2962970
abbrev mBb:=jI 3098010
abbrev mBc:=jI 3098264
abbrev mBd:=jI 3503768
abbrev mBe:=jI 394380
abbrev mBf:=jI 394893
abbrev mBg:=jI 395146
abbrev mBh:=jI 398477
abbrev mBi:=jI 398985
abbrev mBv:=jI 525966
abbrev mBx:=jI 530063
abbrev mBy:=jI 533905
abbrev mBz:=jI 534160
abbrev mB7:=jI 665106
abbrev mB8:=jI 665363
abbrev mB9:=jI 669328
abbrev mCA:=jI 669458
abbrev mCB:=jI 800529
abbrev mCC:=jI 800531
abbrev mCD:=jI 800532
abbrev mCE:=jI 800533
abbrev mCF:=jI 804242
abbrev mCG:=jI 804244
abbrev mCH:=jI 1066895
abbrev mCI:=jI 1070614
abbrev mCJ:=jI 1070742
abbrev mCK:=jI 1070869
abbrev mCL:=jI 1209746
abbrev mCM:=jI 1476246
abbrev mCN:=jI 1476375
abbrev mCO:=jI 1607323
abbrev mCP:=jI 1611287
abbrev mCQ:=jI 1611413
abbrev mCR:=jI 1742484
abbrev mCS:=jI 1746327
abbrev mCT:=jI 1746585
abbrev mCU:=jI 1750299
abbrev mCV:=jI 1873561
abbrev mCW:=jI 1877659
abbrev mCX:=jI 1881494
abbrev mCY:=jI 1881749
abbrev mCZ:=jI 1881751
abbrev mCa:=jI 1881753
abbrev mCb:=jI 1881754
abbrev mCc:=jI 1881880
abbrev mCd:=jI 1885851
abbrev mCe:=jI 2008472
abbrev mCf:=jI 2012315
abbrev mCg:=jI 2012441
abbrev mCh:=jI 2012826
abbrev mCi:=jI 2016411
abbrev mCj:=jI 2016667
abbrev mCk:=jI 2016921
abbrev mCl:=jI 2016922
abbrev mCm:=jI 2016923
abbrev mCn:=jI 2021015
abbrev mCo:=jI 2021016
abbrev mCp:=jI 2021018
abbrev mCq:=jI 2147867
abbrev mCr:=jI 2147992
abbrev mCs:=jI 2151578
abbrev mCt:=jI 2151707
abbrev mCu:=jI 2151835
abbrev mCv:=jI 2282907
abbrev mCw:=jI 2287002
abbrev mCx:=jI 2287253
abbrev mCy:=jI 2287258
abbrev mCz:=jI 2414232
abbrev mC0:=jI 2422421
abbrev mC1:=jI 2557338
abbrev mC2:=jI 2557590
abbrev mC3:=jI 2557593
abbrev mC4:=jI 2557721
abbrev mC5:=jI 2561687
abbrev mC6:=jI 2561689
abbrev mC7:=jI 2688538
abbrev mC8:=jI 2692507
abbrev mC9:=jI 2692889
abbrev mDA:=jI 2823832
abbrev mDB:=jI 2823834
abbrev mDC:=jI 2827803
abbrev mDD:=jI 2828056
abbrev mDE:=jI 2962841
abbrev mDF:=jI 2963096
abbrev mDG:=jI 3094297
abbrev mDH:=jI 3229337
abbrev mDI:=jI 3233177
abbrev mDJ:=jI 3233434
abbrev mDK:=jI 3368347
abbrev mDL:=jI 3368601
abbrev mDM:=jI 3622681
end ProximityPrize.SubmissionBinaryLower.ubP
