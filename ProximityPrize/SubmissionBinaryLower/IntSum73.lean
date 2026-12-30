import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 4503599627370496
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
-- AG_BIN6_FASTPEEL73_V3
inductive Proof where
 | step (i : Nat) (l r : Proof)
 | sum (bits n k : Nat)
 | c (h k : Nat)
def uqs (initial g : Store) : Store :=
 fun i => bif Nat.ble 512 i then initial (i-512) else g i
theorem u1y {c : Context} {initial g : Store}
 (h₀ : known c initial) (h : known c g) :
 known c (uqs initial g) := by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 ·exact h i
 ·exact h₀ (i-512)
noncomputable def valid (initial g : Store) : Proof → Bool
 | .sum b n k => over (payment (uqs initial g) b n k)
 | .c h k => over (payment (uqs initial g) (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k))
 | .step i p q => valid initial (follow g i false) p && valid initial (follow g i true) q
theorem impossible {c : Context} {initial g : Store} (h₀ : known c initial)
 (t : Proof) (h : known c g) (check : valid initial g t) : False := by
 induction t generalizing g with
 | sum b n k =>
   exact excess (nonpos (u1y h₀ h) b n k) check
 | c h k =>
   exact excess (nonpos (u1y h₀ h) _ _ _) check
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
theorem sumFalse0 (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : valid t.get t.get p) : False :=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ugQ

namespace ProximityPrize.SubmissionBinaryLower.FastSum73
open Int.Internal.Linear
open Lean (RArray)
open ugQ (Code Formula Proof Can seen present encode atom coeff inc diff mul row extract combine excess over zero_ok base67)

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

noncomputable def encExpr (e : Expr) : N3 :=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)), 0, 1⟩)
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

def overNat (p neg r : Nat) : Bool :=
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg 4503599627370495)

noncomputable def payLoop (init cur : RArray EncF) (b mask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ p neg r => overNat p neg r)
    (fun _ ih rem p neg r =>
      let a := Nat.shiftRight (Nat.land rem mask) 11
      let s := Nat.beq (Nat.land rem 1) 1
      let idx := Nat.land (Nat.shiftRight rem 1) 511
      let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur) idx
      @NCode.casesOn (fun _ => Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

def ncodeToCode (v : NCode) : Code :=
  ⟨if v.neg then -(v.mag : Int) else (v.mag : Int), (v.rad : Int)⟩

theorem normN3_spec (p n r : Nat) :
    ncodeToCode (normN3 p n r) = ⟨(p : Int) - (n : Int), (r : Int)⟩ := by
  unfold normN3 ncodeToCode
  by_cases h : n ≤ p
  · rw [Nat.ble_eq.mpr h]; simp; omega
  · have hb : Nat.ble n p = false := by
      cases hc : Nat.ble n p with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hc) h
    rw [hb]; simp; omega

def seenEnc (c : Context) : EncF → Prop
  | .atom v => Can c (ncodeToCode v)
  | .alt l r => seenEnc c l ∨ seenEnc c r
  | .both l r => seenEnc c l ∧ seenEnc c r

def presentEnc (c : Context) : RArray EncF → Prop
  | .leaf ef => seenEnc c ef
  | .branch _ l r => presentEnc c l ∧ presentEnc c r

theorem encExpr_num (k : Int) : encExpr (.num k) =
    @Int.casesOn (fun _ => N3) k (fun m => ⟨m, 0, m⟩) (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩) := rfl
theorem encExpr_var (i : Nat) : encExpr (.var i) = ⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)), 0, 1⟩ := rfl
theorem encExpr_add (a b : Expr) : encExpr (.add a b) =
    @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr b) fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) := rfl
theorem encExpr_sub (a b : Expr) : encExpr (.sub a b) =
    @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) := rfl
theorem encExpr_neg (a : Expr) : encExpr (.neg a) =
    @N3.casesOn (fun _ => N3) (encExpr a) (fun ap an ar => ⟨an, ap, ar⟩) := rfl
theorem encExpr_mulL (k : Int) (a : Expr) : encExpr (.mulL k a) =
    @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl
theorem encExpr_mulR (a : Expr) (k : Int) : encExpr (.mulR a k) =
    @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) (encExpr a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl

theorem encExpr_spec : ∀ (e : Expr),
    ((encExpr e).p : Int) - ((encExpr e).n : Int) = (encode e).val ∧ ((encExpr e).r : Int) = (encode e).rad
  | .num k => by
    rw [encExpr_num]
    cases k with
    | ofNat m => simp [encode, atom]
    | negSucc m =>
      simp only [encode, atom, Nat.cast_zero, zero_sub]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      exact ⟨by push_cast; ring, by push_cast; ring⟩
  | .var i => by
    rw [encExpr_var]
    simp only [encode, coeff, Nat.cast_zero, sub_zero]
    refine ⟨?_, rfl⟩
    change ((1 <<< (52 * (i + 1)) : Nat) : Int) = base67 ^ (i + 1)
    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, pow_mul]
    norm_num [base67]
  | .add a b => by
    have ha := encExpr_spec a; have hb := encExpr_spec b
    rw [encExpr_add]
    cases h1 : encExpr a; cases h2 : encExpr b
    rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
    simp only [encode, inc, Nat.add_eq, Nat.cast_add]
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  | .sub a b => by
    have ha := encExpr_spec a; have hb := encExpr_spec b
    rw [encExpr_sub]
    cases h1 : encExpr a; cases h2 : encExpr b
    rw [h1] at ha; rw [h2] at hb; dsimp only at ha hb ⊢
    simp only [encode, diff, Nat.add_eq, Nat.cast_add]
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  | .neg a => by
    have ha := encExpr_spec a
    rw [encExpr_neg]
    cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha ⊢
    simp only [encode, mul, abs_neg, abs_one, one_mul, neg_one_mul]
    exact ⟨by linarith [ha.1], ha.2⟩
  | .mulL k a => by
    have ha := encExpr_spec a
    rw [encExpr_mulL]
    cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha
    cases k with
    | ofNat m =>
      dsimp only
      simp only [encode, mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe, abs_of_nonneg (Int.natCast_nonneg m)]
      exact ⟨by rw [← ha.1]; ring, by rw [← ha.2]⟩
    | negSucc m =>
      dsimp only
      simp only [encode, mul, Nat.mul_eq, Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      exact ⟨by rw [← ha.1]; push_cast; ring, by rw [← ha.2]; push_cast; ring⟩
  | .mulR a k => by
    have ha := encExpr_spec a
    rw [encExpr_mulR]
    cases h1 : encExpr a; rw [h1] at ha; dsimp only at ha
    cases k with
    | ofNat m =>
      dsimp only
      simp only [encode, mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe, abs_of_nonneg (Int.natCast_nonneg m)]
      exact ⟨by rw [← ha.1]; ring, by rw [← ha.2]⟩
    | negSucc m =>
      dsimp only
      simp only [encode, mul, Nat.mul_eq, Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      exact ⟨by rw [← ha.1]; push_cast; ring, by rw [← ha.2]; push_cast; ring⟩

theorem encFormula_sound {c : Context} : ∀ {f : Formula}, seen c f → seenEnc c (encFormula f)
  | .le a b, h => by
    have ha := encExpr_spec a; have hb := encExpr_spec b
    have hex : Can c (row (.le a b)) := extract h false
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
        simp only [row, diff, Nat.add_eq, Nat.cast_add]
        congr 1 <;> linarith [ha.1, hb.1, ha.2, hb.2]
  | .lt a b, h => by
    have ha := encExpr_spec a; have hb := encExpr_spec b
    have hex : Can c (row (.lt a b)) := extract h false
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
        simp only [row, diff, inc, atom, Nat.add_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
        congr 1
        · linarith [ha.1, hb.1]
        · have : |(1 : Int)| = 1 := by decide
          linarith [ha.2, hb.2, this]
  | .alt l r, h => h.imp encFormula_sound encFormula_sound
  | .both l r, h => ⟨encFormula_sound h.1, encFormula_sound h.2⟩

theorem encTree_present {c : Context} : ∀ {t : RArray Formula}, present c t → presentEnc c (encTree t)
  | .leaf _, h => encFormula_sound h
  | .branch _ _ _, h => ⟨encTree_present h.1, encTree_present h.2⟩

theorem rget_present {c : Context} : ∀ {t : RArray EncF}, presentEnc c t → ∀ i, seenEnc c (rget t i)
  | .leaf _, h, _ => h
  | .branch mid _ _, h, i => by
    change seenEnc c (@Bool.casesOn (fun _ => EncF) (Nat.blt i mid) (rget _ i) (rget _ i))
    cases Nat.blt i mid
    · exact rget_present h.2 i
    · exact rget_present h.1 i

theorem rgetC_present {c : Context} {t : RArray EncF} (h : presentEnc c t) (i : Nat) :
    seenEnc c (rgetC t i) := by
  have heq : rgetC t i = rget t i := by cases i <;> rfl
  rw [heq]; exact rget_present h i

theorem rset_present {c : Context} : ∀ {t : RArray EncF}, presentEnc c t → ∀ i {v},
    seenEnc c v → presentEnc c (rset t i v)
  | .leaf _, _, _, _, hv => hv
  | .branch mid _ _, h, i, v, hv => by
    change presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i mid)
      (.branch mid _ (rset _ i v)) (.branch mid (rset _ i v) _))
    cases Nat.blt i mid
    · exact ⟨h.1, rset_present h.2 i hv⟩
    · exact ⟨rset_present h.1 i hv, h.2⟩

theorem pickEnc_sound {c : Context} : ∀ {ef : EncF}, seenEnc c ef →
    seenEnc c (pickEnc false ef) ∨ seenEnc c (pickEnc true ef)
  | .atom _, h => Or.inl h
  | .alt _ _, h => h
  | .both _ _, h => Or.inl h

theorem projEnc_sound {c : Context} : ∀ {ef : EncF}, seenEnc c ef → ∀ s,
    Can c (ncodeToCode (projEnc s ef))
  | .atom _, h, _ => h
  | .alt _ _, _, _ => zero_ok c
  | .both l r, h, s => by
    cases s with
    | false =>
      cases l with
      | atom v => exact h.1
      | alt _ _ => exact zero_ok c
      | both _ _ => exact zero_ok c
    | true =>
      cases r with
      | atom v => exact h.2
      | alt _ _ => exact zero_ok c
      | both _ _ => exact zero_ok c

theorem overNat_sound {c : Context} {p neg r : Nat} (hc : Can c ⟨(p : Int) - neg, r⟩)
    (ho : overNat p neg r = true) : False := by
  unfold overNat at ho
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at ho
  apply excess hc
  simp only [over, Bool.and_eq_true, decide_eq_true_eq, base67]
  omega

theorem combine_ncode {c : Context} {p neg r a : Nat} {v : NCode}
    (hc : Can c ⟨(p : Int) - neg, r⟩) (hv : Can c (ncodeToCode v)) :
    (v.neg = false → Can c ⟨((Nat.add p (Nat.mul a v.mag) : Nat) : Int) - neg, (Nat.add r (Nat.mul a v.rad) : Nat)⟩) ∧
    (v.neg = true → Can c ⟨(p : Int) - (Nat.add neg (Nat.mul a v.mag) : Nat), (Nat.add r (Nat.mul a v.rad) : Nat)⟩) := by
  have hcomb := combine a hv hc
  constructor
  · intro hf
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro ht
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, ht, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring

theorem payLoop_sound {c : Context} {init cur : RArray EncF}
    (h0 : presentEnc c init) (h1 : presentEnc c cur) (b mask : Nat) :
    ∀ (n rem p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      payLoop init cur b mask n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hc h
  | n + 1, rem, p, neg, r, hc, h => by
    change (let a := Nat.shiftRight (Nat.land rem mask) 11
      let s := Nat.beq (Nat.land rem 1) 1
      let idx := Nat.land (Nat.shiftRight rem 1) 511
      let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur) idx
      @NCode.casesOn (fun _ => Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payLoop init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoop init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true at h
    dsimp only at h
    set trSel := @Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur
    have htree : presentEnc c trSel := by
      show presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur)
      cases Nat.beq (Nat.land rem 1024) 0
      · exact h0
      · exact h1
    have hp := projEnc_sound (rgetC_present htree (Nat.land (Nat.shiftRight rem 1) 511)) (Nat.beq (Nat.land rem 1) 1)
    have hcomb := @combine_ncode c p neg r (Nat.shiftRight (Nat.land rem mask) 11)
      (projEnc (Nat.beq (Nat.land rem 1) 1) (rgetC trSel (Nat.land (Nat.shiftRight rem 1) 511))) hc hp
    cases hv : projEnc (Nat.beq (Nat.land rem 1) 1) (rgetC trSel (Nat.land (Nat.shiftRight rem 1) 511)) with
    | mk vn vm vr =>
      rw [hv] at h hcomb
      cases vn with
      | false => exact payLoop_sound h0 h1 b mask n _ _ _ _ (hcomb.1 rfl) h
      | true => exact payLoop_sound h0 h1 b mask n _ _ _ _ (hcomb.2 rfl) h

noncomputable def payLoopCOO (init cur : RArray EncF) (w mw q mq t mt mt1 tr stride step : Nat) (q0 : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ p neg r => overNat p neg r)
    (fun _ ih pos k p neg r =>
      let g := Nat.land k mt
      let large := Nat.beq (Nat.add g 1) mt1
      let gap := @Bool.casesOn (fun _ => Nat) large g (Nat.land (Nat.shiftRight k t) 2047)
      let rem := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) large t tr)
      let wid := @Bool.casesOn (fun _ => Nat) q0
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
      let wmask := @Bool.casesOn (fun _ => Nat) q0
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
      let u := @Bool.casesOn (fun _ => Nat) q0 (Nat.shiftRight rem 1) rem
      let j := Nat.add pos (Nat.shiftLeft gap stride)
      let a := Nat.add (Nat.land u wmask) 1
      let s := Nat.beq (Nat.land j 1) 1
      let idx := Nat.land (Nat.shiftRight j 1) 511
      let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur) idx
      let pos' := Nat.add j step
      let k' := Nat.shiftRight u wid
      @NCode.casesOn (fun _ => Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (ih pos' k' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih pos' k' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

theorem payLoopCOO_sound {c : Context} {init cur : RArray EncF}
    (h0 : presentEnc c init) (h1 : presentEnc c cur)
    (w mw q mq t mt mt1 tr stride step : Nat) (q0 : Bool) :
    ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      payLoopCOO init cur w mw q mq t mt mt1 tr stride step q0 n pos k p neg r = true → False
  | 0, _, _, p, neg, r, hc, h => overNat_sound hc h
  | n + 1, pos, k, p, neg, r, hc, h => by
    change (let g := Nat.land k mt
      let large := Nat.beq (Nat.add g 1) mt1
      let gap := @Bool.casesOn (fun _ => Nat) large g (Nat.land (Nat.shiftRight k t) 2047)
      let rem := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) large t tr)
      let wid := @Bool.casesOn (fun _ => Nat) q0
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
      let wmask := @Bool.casesOn (fun _ => Nat) q0
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
      let u := @Bool.casesOn (fun _ => Nat) q0 (Nat.shiftRight rem 1) rem
      let j := Nat.add pos (Nat.shiftLeft gap stride)
      let a := Nat.add (Nat.land u wmask) 1
      let s := Nat.beq (Nat.land j 1) 1
      let idx := Nat.land (Nat.shiftRight j 1) 511
      let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur) idx
      let pos' := Nat.add j step
      let k' := Nat.shiftRight u wid
      @NCode.casesOn (fun _ => Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payLoopCOO init cur w mw q mq t mt mt1 tr stride step q0 n pos' k' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoopCOO init cur w mw q mq t mt mt1 tr stride step q0 n pos' k' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true at h
    dsimp only at h
    set g := Nat.land k mt
    set large := Nat.beq (Nat.add g 1) mt1
    set gap := @Bool.casesOn (fun _ => Nat) large g (Nat.land (Nat.shiftRight k t) 2047)
    set rem := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) large t tr)
    set wid := @Bool.casesOn (fun _ => Nat) q0 (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
    set wmask := @Bool.casesOn (fun _ => Nat) q0 (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
    set u := @Bool.casesOn (fun _ => Nat) q0 (Nat.shiftRight rem 1) rem
    set j := Nat.add pos (Nat.shiftLeft gap stride)
    set a := Nat.add (Nat.land u wmask) 1
    set s := Nat.beq (Nat.land j 1) 1
    set idx := Nat.land (Nat.shiftRight j 1) 511
    set trSel := @Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur
    have htree : presentEnc c trSel := by
      show presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land j 1024) 0) init cur)
      cases Nat.beq (Nat.land j 1024) 0
      · exact h0
      · exact h1
    have hp := projEnc_sound (rgetC_present htree idx) s
    have hcomb := @combine_ncode c p neg r a (projEnc s (rgetC trSel idx)) hc hp
    cases hv : projEnc s (rgetC trSel idx) with
    | mk vn vm vr =>
      rw [hv] at h hcomb
      cases vn with
      | false => exact payLoopCOO_sound h0 h1 w mw q mq t mt mt1 tr stride step q0 n _ _ _ _ _ (hcomb.1 rfl) h
      | true => exact payLoopCOO_sound h0 h1 w mw q mq t mt mt1 tr stride step q0 n _ _ _ _ _ (hcomb.2 rfl) h

noncomputable def validEnc (init : RArray EncF) (p : Proof) (cur : RArray EncF) : Bool :=
  @Proof.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur =>
      let ef := rgetC cur i
      ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
    (fun b n k cur => payLoop init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (fun h k cur =>
      let w := Nat.shiftRight h 17
      let q := Nat.land (Nat.shiftRight h 12) 31
      let t := Nat.land (Nat.shiftRight h 8) 15
      let stride := Nat.land (Nat.shiftRight h 7) 1
      let n := Nat.land h 127
      let mt1 := Nat.shiftLeft 1 t
      payLoopCOO init cur w (Nat.sub (Nat.shiftLeft 1 w) 1) q (Nat.sub (Nat.shiftLeft 1 q) 1)
        t (Nat.sub mt1 1) mt1 (Nat.add t 11) stride (Nat.shiftLeft 1 stride) (Nat.beq q 0) n 0 k 0 0 0)
    p cur

noncomputable def validFastAux (et : RArray EncF) (p : Proof) : Bool :=
  validEnc et p et

noncomputable def validFast (t : RArray Formula) (p : Proof) : Bool :=
  validFastAux (encTree t) p

theorem validEnc_sound {c : Context} {init : RArray EncF} (h0 : presentEnc c init) :
    ∀ (p : Proof) (cur : RArray EncF), presentEnc c cur → validEnc init p cur = true → False
  | .step i l r, cur, h1, h => by
    change (validEnc init l (rset cur i (pickEnc false (rgetC cur i))) &&
      validEnc init r (rset cur i (pickEnc true (rgetC cur i)))) = true at h
    rw [Bool.and_eq_true] at h
    have hold : seenEnc c (rgetC cur i) := rgetC_present h1 i
    rcases pickEnc_sound hold with hl | hr
    · exact validEnc_sound h0 l _ (rset_present h1 i hl) h.1
    · exact validEnc_sound h0 r _ (rset_present h1 i hr) h.2
  | .sum b n k, cur, h1, h =>
    payLoop_sound h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (zero_ok c) h
  | .c h k, cur, h1, hok =>
    payLoopCOO_sound h0 h1 _ _ _ _ _ _ _ _ _ _ _ _ 0 k 0 0 0 (zero_ok c) hok

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validFast t p = true) : False :=
 validEnc_sound (encTree_present h) p (encTree t) (encTree_present h) cert

inductive PeelTree where
  | step (i : Nat) (l r : PeelTree)
  | chunk (cfg depth k : Nat)

def extractTag (neg : Bool) (u v : Nat) : Nat :=
  let sh := Nat.mul 52 (Nat.add v 1)
  let borrow := Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d := Nat.add (Nat.land (Nat.shiftRight u sh) 4503599627370495) borrow
  @Bool.casesOn (fun _ => Nat) (Nat.beq d 4503599627370496)
    (@Bool.casesOn (fun _ => Nat) (Nat.blt d 2251799813685248)
      (Nat.add (Nat.shiftLeft (Nat.sub 4503599627370496 d) 1) (@Bool.casesOn (fun _ => Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) neg 0 1)))
    0

def peelMultNat (p neg : Nat) (rn : Bool) (rm v : Nat) : Nat :=
  let accNeg := Nat.blt p neg
  let accU := @Bool.casesOn (fun _ => Nat) accNeg (Nat.sub p neg) (Nat.sub neg p)
  let ta := extractTag accNeg accU v
  let tr := extractTag rn rm v
  let rmg := Nat.shiftRight tr 1
  @Bool.casesOn (fun _ => Nat) (Nat.beq rmg 0)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
      (Nat.div (Nat.shiftRight ta 1) rmg)
      0)
    0

def withWt (k : Nat) (f : Nat → Nat → Nat) : Nat :=
  @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 3) 1)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 7) 3)
        (let bl := Nat.land (Nat.shiftRight k 3) 63
         let rem := Nat.shiftRight k 9
         f (Nat.land rem (Nat.sub (Nat.shiftLeft 1 bl) 1)) (Nat.shiftRight rem bl))
        (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
      (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
    (f 1 (Nat.shiftRight k 1))

noncomputable def peelLoop (cur : RArray EncF) (oddMode : Bool) (xb xmask vb vmask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun k p neg r => @Bool.casesOn (fun _ => Nat) (overNat p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r =>
      let x := Nat.land k xmask
      let k1 := Nat.shiftRight k xb
      let v := Nat.land k1 vmask
      let k2 := Nat.shiftRight k1 vb
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
        let a := peelMultNat p neg vn vm v
        @Bool.casesOn (fun _ => Nat) vn
          (ih k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def seedLoop (cur : RArray EncF) (oddMode : Bool) (ts mts xb xmask vb vmask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat)
    (fun _ k p neg r =>
      let pcnt := Nat.land k 31
      peelLoop cur oddMode xb xmask vb vmask pcnt (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r =>
      let g := Nat.land k mts
      let isEsc := Nat.beq g mts
      let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
      let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts xb))
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      withWt k1 fun a k2 =>
        @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
          @Bool.casesOn (fun _ => Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def validPStream (ib imask xbE xmaskE xbO xmaskO vb vmask : Nat) :
    Nat → RArray EncF → Nat → Nat :=
  @Nat.rec (fun _ => RArray EncF → Nat → Nat)
    (fun _ _ => 0)
    (fun _ ih cur k =>
      let k1 := Nat.shiftRight k 1
      @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
        (let oddMode := Nat.beq (Nat.land k1 1) 1
         let scnt := Nat.land (Nat.shiftRight k1 1) 15
         let bts := Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts := @Bool.casesOn (fun _ => Nat) bts 2 3
         let mts := @Bool.casesOn (fun _ => Nat) bts 3 7
         let xb := @Bool.casesOn (fun _ => Nat) oddMode xbE xbO
         let xmask := @Bool.casesOn (fun _ => Nat) oddMode xmaskE xmaskO
         seedLoop cur oddMode ts mts xb xmask vb vmask scnt 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx := Nat.land k1 imask
         let ef := rgetC cur idx
         let resL := ih (rset cur idx (pickEnc false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _ => Nat) resL 0 fun k2 =>
           ih (rset cur idx (pickEnc true ef)) k2))

noncomputable def validPeelTree (p : PeelTree) (cur : RArray EncF) : Bool :=
  @PeelTree.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur =>
      let ef := rgetC cur i
      ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
    (fun cfg depth k cur =>
      let ib := Nat.land cfg 15
      let xbE := Nat.land (Nat.shiftRight cfg 4) 15
      let xbO := Nat.land (Nat.shiftRight cfg 8) 15
      let vb := Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (validPStream ib (Nat.sub (Nat.shiftLeft 1 ib) 1)
        xbE (Nat.sub (Nat.shiftLeft 1 xbE) 1)
        xbO (Nat.sub (Nat.shiftLeft 1 xbO) 1)
        vb (Nat.sub (Nat.shiftLeft 1 vb) 1) depth cur k))
    p cur

noncomputable def validPeel (t : RArray Formula) (p : PeelTree) : Bool :=
  validPeelTree p (encTree t)

theorem withWt_sound {k : Nat} {f : Nat → Nat → Nat}
    (hf : ∀ w k', f w k' ≠ 0 → False) (h : withWt k f ≠ 0) : False := by
  unfold withWt at h
  cases h1 : Nat.beq (Nat.land k 1) 0
  · rw [h1] at h; dsimp only at h
    cases h2 : Nat.beq (Nat.land k 3) 1
    · rw [h2] at h; dsimp only at h
      cases h3 : Nat.beq (Nat.land k 7) 3
      · rw [h3] at h; dsimp only at h; exact hf _ _ h
      · rw [h3] at h; dsimp only at h; exact hf _ _ h
    · rw [h2] at h; dsimp only at h; exact hf _ _ h
  · rw [h1] at h; dsimp only at h; exact hf _ _ h

theorem peelLoop_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    (oddMode : Bool) (xb xmask vb vmask : Nat) :
    ∀ (n k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      peelLoop cur oddMode xb xmask vb vmask n k p neg r ≠ 0 → False
  | 0, k, p, neg, r, hc, h => by
    change (@Bool.casesOn (fun _ => Nat) (overNat p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho : overNat p neg r with
    | false => rw [ho] at h; exact h rfl
    | true => exact overNat_sound hc ho
  | n + 1, k, p, neg, r, hc, h => by
    change (let x := Nat.land k xmask
      let k1 := Nat.shiftRight k xb
      let v := Nat.land k1 vmask
      let k2 := Nat.shiftRight k1 vb
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
        let a := peelMultNat p neg vn vm v
        @Bool.casesOn (fun _ => Nat) vn
          (peelLoop cur oddMode xb xmask vb vmask n k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (peelLoop cur oddMode xb xmask vb vmask n k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set x := Nat.land k xmask
    set idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
    set s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
    have hp := projEnc_sound (rgetC_present hcur idx) s
    cases hv : projEnc s (rgetC cur idx) with
    | mk vn vm vr =>
      rw [hv] at h hp
      have hcomb := @combine_ncode c p neg r (peelMultNat p neg vn vm (Nat.land (Nat.shiftRight k xb) vmask)) ⟨vn, vm, vr⟩ hc hp
      cases vn with
      | false => exact peelLoop_sound hcur oddMode xb xmask vb vmask n _ _ _ _ (hcomb.1 rfl) h
      | true => exact peelLoop_sound hcur oddMode xb xmask vb vmask n _ _ _ _ (hcomb.2 rfl) h

theorem seedLoop_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    (oddMode : Bool) (ts mts xb xmask vb vmask : Nat) :
    ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      seedLoop cur oddMode ts mts xb xmask vb vmask n pos k p neg r ≠ 0 → False
  | 0, _, k, p, neg, r, hc, h =>
    peelLoop_sound hcur oddMode xb xmask vb vmask (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n + 1, pos, k, p, neg, r, hc, h => by
    change (let g := Nat.land k mts
      let isEsc := Nat.beq g mts
      let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
      let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts xb))
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      withWt k1 fun a k2 =>
        @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
          @Bool.casesOn (fun _ => Nat) vn
            (seedLoop cur oddMode ts mts xb xmask vb vmask n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (seedLoop cur oddMode ts mts xb xmask vb vmask n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g := Nat.land k mts
    set isEsc := Nat.beq g mts
    set x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
    set idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
    set s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
    have hp := projEnc_sound (rgetC_present hcur idx) s
    refine withWt_sound (fun a k2 ha => ?_) h
    cases hv : projEnc s (rgetC cur idx) with
    | mk vn vm vr =>
      rw [hv] at ha hp
      have hcomb := @combine_ncode c p neg r a ⟨vn, vm, vr⟩ hc hp
      cases vn with
      | false => exact seedLoop_sound hcur oddMode ts mts xb xmask vb vmask n _ _ _ _ _ (hcomb.1 rfl) ha
      | true => exact seedLoop_sound hcur oddMode ts mts xb xmask vb vmask n _ _ _ _ _ (hcomb.2 rfl) ha

theorem validPStream_sound {c : Context} (ib imask xbE xmaskE xbO xmaskO vb vmask : Nat) :
    ∀ (depth : Nat) (cur : RArray EncF) (k : Nat),
      presentEnc c cur →
      validPStream ib imask xbE xmaskE xbO xmaskO vb vmask depth cur k ≠ 0 → False
  | 0, _, _, _, h => h rfl
  | depth + 1, cur, k, hcur, h => by
    change (let k1 := Nat.shiftRight k 1
      @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
        (let oddMode := Nat.beq (Nat.land k1 1) 1
         let scnt := Nat.land (Nat.shiftRight k1 1) 15
         let bts := Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts := @Bool.casesOn (fun _ => Nat) bts 2 3
         let mts := @Bool.casesOn (fun _ => Nat) bts 3 7
         let xb := @Bool.casesOn (fun _ => Nat) oddMode xbE xbO
         let xmask := @Bool.casesOn (fun _ => Nat) oddMode xmaskE xmaskO
         seedLoop cur oddMode ts mts xb xmask vb vmask scnt 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx := Nat.land k1 imask
         let ef := rgetC cur idx
         let resL := validPStream ib imask xbE xmaskE xbO xmaskO vb vmask depth (rset cur idx (pickEnc false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _ => Nat) resL 0 fun k2 =>
           validPStream ib imask xbE xmaskE xbO xmaskO vb vmask depth (rset cur idx (pickEnc true ef)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag : Nat.beq (Nat.land k 1) 0 with
    | false =>
      rw [htag] at h; dsimp only at h
      exact seedLoop_sound hcur _ _ _ _ _ _ _ _ 0 _ 0 0 0 (zero_ok c) h
    | true =>
      rw [htag] at h; dsimp only at h
      set idx := Nat.land (Nat.shiftRight k 1) imask
      have hold : seenEnc c (rgetC cur idx) := rgetC_present hcur idx
      cases hres : validPStream ib imask xbE xmaskE xbO xmaskO vb vmask depth
          (rset cur idx (pickEnc false (rgetC cur idx))) (Nat.shiftRight (Nat.shiftRight k 1) ib) with
      | zero => rw [hres] at h; exact h rfl
      | succ k2 =>
        rw [hres] at h; dsimp only at h
        rcases pickEnc_sound hold with hl | hr
        · exact validPStream_sound ib imask xbE xmaskE xbO xmaskO vb vmask depth _ _
            (rset_present hcur idx hl) (by rw [hres]; exact Nat.succ_ne_zero k2)
        · exact validPStream_sound ib imask xbE xmaskE xbO xmaskO vb vmask depth _ _
            (rset_present hcur idx hr) h

theorem validPeelTree_sound {c : Context} : ∀ (p : PeelTree) (cur : RArray EncF),
    presentEnc c cur → validPeelTree p cur = true → False
  | .step i l r, cur, hcur, h => by
    change (validPeelTree l (rset cur i (pickEnc false (rgetC cur i))) &&
      validPeelTree r (rset cur i (pickEnc true (rgetC cur i)))) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present hcur i) with hl | hr
    · exact validPeelTree_sound l _ (rset_present hcur i hl) h.1
    · exact validPeelTree_sound r _ (rset_present hcur i hr) h.2
  | .chunk cfg depth k, cur, hcur, h => by
    change Nat.blt 0 (validPStream (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k) = true at h
    have hpos := Nat.blt_eq.mp h
    exact validPStream_sound _ _ _ _ _ _ _ _ depth cur k hcur (Nat.ne_of_gt hpos)

theorem peelFalse (c : Context) (t : RArray Formula) (p : PeelTree)
    (h : present c t) (cert : validPeel t p = true) : False :=
  validPeelTree_sound p (encTree t) (encTree_present h) cert

noncomputable def applyStepBPE (cur : RArray EncF) (xv p neg r : Nat)
    (f : Nat → Nat → Nat → Nat) : Nat :=
  let idx := Nat.land (Nat.shiftRight xv 1) 511
  let s := Nat.beq (Nat.land xv 1) 1
  let v := Nat.shiftRight xv 10
  @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
    let a := peelMultNat p neg vn vm v
    @Bool.casesOn (fun _ => Nat) vn
      (f (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (f p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))

noncomputable def applySeq (cur : RArray EncF) (cont : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun _ p neg r => cont p neg r)
    (fun _ ih seq p neg r =>
      @Bool.casesOn (fun _ => Nat) (Nat.beq seq 0)
        (let xv := Nat.sub (Nat.land seq 32767) 1
         let idx := Nat.land (Nat.shiftRight xv 1) 511
         let s := Nat.beq (Nat.land xv 1) 1
         let v := Nat.shiftRight xv 10
         @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
           let a := peelMultNat p neg vn vm v
           @Bool.casesOn (fun _ => Nat) vn
             (ih (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (cont p neg r))

noncomputable def evalTok (cur : RArray EncF) (cbM : Nat) (tok p neg r : Nat)
    (f : Nat → Nat → Nat → Nat) : Nat :=
  @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land tok 32768) 0)
    (let seq := Nat.land (Nat.shiftRight cbM (Nat.shiftLeft (Nat.land tok 32767) 6)) 1152921504606846975
     applySeq cur f 4 seq p neg r)
    (applyStepBPE cur tok p neg r f)

noncomputable def peelLoopBPE (cur : RArray EncF) (oddMode : Bool) (cbS cbM xb xmask vb vmask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun k p neg r => @Bool.casesOn (fun _ => Nat) (overNat p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r =>
      @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 3) 1)
          (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 7) 3)
            (let k0 := Nat.shiftRight k 3
             let x := Nat.land k0 xmask
             let k1 := Nat.shiftRight k0 xb
             let v := Nat.land k1 vmask
             let k2 := Nat.shiftRight k1 vb
             let xv := Nat.add (@Bool.casesOn (fun _ => Nat) oddMode (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
             applyStepBPE cur xv p neg r (ih k2))
            (let ridx := Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
             let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
             evalTok cur cbM tok p neg r (ih (Nat.shiftRight k 10))))
          (let ridx := Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
           let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
           evalTok cur cbM tok p neg r (ih (Nat.shiftRight k 8))))
        (let ridx := Nat.land (Nat.shiftRight k 1) 15
         let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
         evalTok cur cbM tok p neg r (ih (Nat.shiftRight k 5))))

noncomputable def seedLoopBPE (cur : RArray EncF) (oddMode : Bool) (cbS cbM ts mts xb xmask vb vmask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat)
    (fun _ k p neg r =>
      let pcnt := Nat.land k 31
      peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask pcnt (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r =>
      let g := Nat.land k mts
      let isEsc := Nat.beq g mts
      let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
      let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts xb))
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      withWt k1 fun a k2 =>
        @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
          @Bool.casesOn (fun _ => Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def validPStreamBPE (cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask : Nat) :
    Nat → RArray EncF → Nat → Nat :=
  @Nat.rec (fun _ => RArray EncF → Nat → Nat)
    (fun _ _ => 0)
    (fun _ ih cur k =>
      let k1 := Nat.shiftRight k 1
      @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
        (let oddMode := Nat.beq (Nat.land k1 1) 1
         let scnt := Nat.land (Nat.shiftRight k1 1) 15
         let bts := Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts := @Bool.casesOn (fun _ => Nat) bts 2 3
         let mts := @Bool.casesOn (fun _ => Nat) bts 3 7
         let xb := @Bool.casesOn (fun _ => Nat) oddMode xbE xbO
         let xmask := @Bool.casesOn (fun _ => Nat) oddMode xmaskE xmaskO
         seedLoopBPE cur oddMode cbS cbM ts mts xb xmask vb vmask scnt 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx := Nat.land k1 imask
         let ef := rgetC cur idx
         let resL := ih (rset cur idx (pickEnc false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _ => Nat) resL 0 fun k2 =>
           ih (rset cur idx (pickEnc true ef)) k2))

noncomputable def validPeelTreeBPE (cbS cbM : Nat) (p : PeelTree) (cur : RArray EncF) : Bool :=
  @PeelTree.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur =>
      let ef := rgetC cur i
      ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
    (fun cfg depth k cur =>
      let ib := Nat.land cfg 15
      let xbE := Nat.land (Nat.shiftRight cfg 4) 15
      let xbO := Nat.land (Nat.shiftRight cfg 8) 15
      let vb := Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (validPStreamBPE cbS cbM ib (Nat.sub (Nat.shiftLeft 1 ib) 1)
        xbE (Nat.sub (Nat.shiftLeft 1 xbE) 1)
        xbO (Nat.sub (Nat.shiftLeft 1 xbO) 1)
        vb (Nat.sub (Nat.shiftLeft 1 vb) 1) depth cur k))
    p cur

noncomputable def validPeelBPE (t : RArray Formula) (cbS cbM : Nat) (p : PeelTree) : Bool :=
  validPeelTreeBPE cbS cbM p (encTree t)

theorem applyStepBPE_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    {xv p neg r : Nat} {f : Nat → Nat → Nat → Nat}
    (hc : Can c ⟨(p : Int) - neg, r⟩)
    (hf : ∀ (p' n' r' : Nat), Can c ⟨(p' : Int) - n', r'⟩ → f p' n' r' ≠ 0 → False)
    (h : applyStepBPE cur xv p neg r f ≠ 0) : False := by
  unfold applyStepBPE at h
  dsimp only at h
  set idx := Nat.land (Nat.shiftRight xv 1) 511
  set s := Nat.beq (Nat.land xv 1) 1
  have hp := projEnc_sound (rgetC_present hcur idx) s
  cases hv : projEnc s (rgetC cur idx) with
  | mk vn vm vr =>
    rw [hv] at h hp
    have hcomb := @combine_ncode c p neg r (peelMultNat p neg vn vm (Nat.shiftRight xv 10)) ⟨vn, vm, vr⟩ hc hp
    cases vn with
    | false => exact hf _ _ _ (hcomb.1 rfl) h
    | true => exact hf _ _ _ (hcomb.2 rfl) h

theorem applySeq_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    (cont : Nat → Nat → Nat → Nat)
    (hf : ∀ (p' n' r' : Nat), Can c ⟨(p' : Int) - n', r'⟩ → cont p' n' r' ≠ 0 → False) :
    ∀ (d seq p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      applySeq cur cont d seq p neg r ≠ 0 → False
  | 0, _, p, neg, r, hc, h => hf p neg r hc h
  | d + 1, seq, p, neg, r, hc, h => by
    change (@Bool.casesOn (fun _ => Nat) (Nat.beq seq 0)
      (let xv := Nat.sub (Nat.land seq 32767) 1
       let idx := Nat.land (Nat.shiftRight xv 1) 511
       let s := Nat.beq (Nat.land xv 1) 1
       let v := Nat.shiftRight xv 10
       @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
         let a := peelMultNat p neg vn vm v
         @Bool.casesOn (fun _ => Nat) vn
           (applySeq cur cont d (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
           (applySeq cur cont d (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
      (cont p neg r)) ≠ 0 at h
    cases hb : Nat.beq seq 0 with
    | true => rw [hb] at h; exact hf p neg r hc h
    | false =>
      rw [hb] at h; dsimp only at h
      set xv := Nat.sub (Nat.land seq 32767) 1
      set idx := Nat.land (Nat.shiftRight xv 1) 511
      set s := Nat.beq (Nat.land xv 1) 1
      have hp := projEnc_sound (rgetC_present hcur idx) s
      cases hv : projEnc s (rgetC cur idx) with
      | mk vn vm vr =>
        rw [hv] at h hp
        have hcomb := @combine_ncode c p neg r (peelMultNat p neg vn vm (Nat.shiftRight xv 10)) ⟨vn, vm, vr⟩ hc hp
        cases vn with
        | false => exact applySeq_sound hcur cont hf d _ _ _ _ (hcomb.1 rfl) h
        | true => exact applySeq_sound hcur cont hf d _ _ _ _ (hcomb.2 rfl) h

theorem evalTok_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur) (cbM : Nat)
    {tok p neg r : Nat} {f : Nat → Nat → Nat → Nat}
    (hc : Can c ⟨(p : Int) - neg, r⟩)
    (hf : ∀ (p' n' r' : Nat), Can c ⟨(p' : Int) - n', r'⟩ → f p' n' r' ≠ 0 → False)
    (h : evalTok cur cbM tok p neg r f ≠ 0) : False := by
  unfold evalTok at h
  cases hb : Nat.beq (Nat.land tok 32768) 0 with
  | false =>
    rw [hb] at h; dsimp only at h
    exact applySeq_sound hcur f hf 4 _ p neg r hc h
  | true =>
    rw [hb] at h; dsimp only at h
    exact applyStepBPE_sound hcur hc hf h

theorem peelLoopBPE_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    (oddMode : Bool) (cbS cbM xb xmask vb vmask : Nat) :
    ∀ (n k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask n k p neg r ≠ 0 → False
  | 0, k, p, neg, r, hc, h => by
    change (@Bool.casesOn (fun _ => Nat) (overNat p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho : overNat p neg r with
    | false => rw [ho] at h; exact h rfl
    | true => exact overNat_sound hc ho
  | n + 1, k, p, neg, r, hc, h => by
    change (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 3) 1)
        (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 7) 3)
          (let k0 := Nat.shiftRight k 3
           let x := Nat.land k0 xmask
           let k1 := Nat.shiftRight k0 xb
           let v := Nat.land k1 vmask
           let k2 := Nat.shiftRight k1 vb
           let xv := Nat.add (@Bool.casesOn (fun _ => Nat) oddMode (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
           applyStepBPE cur xv p neg r (peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask n k2))
          (let ridx := Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
           let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
           evalTok cur cbM tok p neg r (peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask n (Nat.shiftRight k 10))))
        (let ridx := Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
         let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
         evalTok cur cbM tok p neg r (peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask n (Nat.shiftRight k 8))))
      (let ridx := Nat.land (Nat.shiftRight k 1) 15
       let tok := Nat.land (Nat.shiftRight cbS (Nat.shiftLeft ridx 4)) 65535
       evalTok cur cbM tok p neg r (peelLoopBPE cur oddMode cbS cbM xb xmask vb vmask n (Nat.shiftRight k 5)))) ≠ 0 at h
    cases h1 : Nat.beq (Nat.land k 1) 0 with
    | true =>
      rw [h1] at h; dsimp only at h
      exact evalTok_sound hcur cbM hc
        (fun p' n' r' hc' h' => peelLoopBPE_sound hcur oddMode cbS cbM xb xmask vb vmask n _ p' n' r' hc' h') h
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : Nat.beq (Nat.land k 3) 1 with
      | true =>
        rw [h2] at h; dsimp only at h
        exact evalTok_sound hcur cbM hc
          (fun p' n' r' hc' h' => peelLoopBPE_sound hcur oddMode cbS cbM xb xmask vb vmask n _ p' n' r' hc' h') h
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : Nat.beq (Nat.land k 7) 3 with
        | true =>
          rw [h3] at h; dsimp only at h
          exact evalTok_sound hcur cbM hc
            (fun p' n' r' hc' h' => peelLoopBPE_sound hcur oddMode cbS cbM xb xmask vb vmask n _ p' n' r' hc' h') h
        | false =>
          rw [h3] at h; dsimp only at h
          exact applyStepBPE_sound hcur hc
            (fun p' n' r' hc' h' => peelLoopBPE_sound hcur oddMode cbS cbM xb xmask vb vmask n _ p' n' r' hc' h') h

theorem seedLoopBPE_sound {c : Context} {cur : RArray EncF} (hcur : presentEnc c cur)
    (oddMode : Bool) (cbS cbM ts mts xb xmask vb vmask : Nat) :
    ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      seedLoopBPE cur oddMode cbS cbM ts mts xb xmask vb vmask n pos k p neg r ≠ 0 → False
  | 0, _, k, p, neg, r, hc, h =>
    peelLoopBPE_sound hcur oddMode cbS cbM xb xmask vb vmask (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n + 1, pos, k, p, neg, r, hc, h => by
    change (let g := Nat.land k mts
      let isEsc := Nat.beq g mts
      let x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
      let k1 := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) isEsc ts (Nat.add ts xb))
      let idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
      let s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
      withWt k1 fun a k2 =>
        @NCode.casesOn (fun _ => Nat) (projEnc s (rgetC cur idx)) fun vn vm vr =>
          @Bool.casesOn (fun _ => Nat) vn
            (seedLoopBPE cur oddMode cbS cbM ts mts xb xmask vb vmask n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (seedLoopBPE cur oddMode cbS cbM ts mts xb xmask vb vmask n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g := Nat.land k mts
    set isEsc := Nat.beq g mts
    set x := @Bool.casesOn (fun _ => Nat) isEsc (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) xmask)
    set idx := @Bool.casesOn (fun _ => Nat) oddMode x (Nat.shiftRight x 1)
    set s := @Bool.casesOn (fun _ => Bool) oddMode false (Nat.beq (Nat.land x 1) 1)
    have hp := projEnc_sound (rgetC_present hcur idx) s
    refine withWt_sound (fun a k2 ha => ?_) h
    cases hv : projEnc s (rgetC cur idx) with
    | mk vn vm vr =>
      rw [hv] at ha hp
      have hcomb := @combine_ncode c p neg r a ⟨vn, vm, vr⟩ hc hp
      cases vn with
      | false => exact seedLoopBPE_sound hcur oddMode cbS cbM ts mts xb xmask vb vmask n _ _ _ _ _ (hcomb.1 rfl) ha
      | true => exact seedLoopBPE_sound hcur oddMode cbS cbM ts mts xb xmask vb vmask n _ _ _ _ _ (hcomb.2 rfl) ha

theorem validPStreamBPE_sound {c : Context} (cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask : Nat) :
    ∀ (depth : Nat) (cur : RArray EncF) (k : Nat),
      presentEnc c cur →
      validPStreamBPE cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth cur k ≠ 0 → False
  | 0, _, _, _, h => h rfl
  | depth + 1, cur, k, hcur, h => by
    change (let k1 := Nat.shiftRight k 1
      @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 0)
        (let oddMode := Nat.beq (Nat.land k1 1) 1
         let scnt := Nat.land (Nat.shiftRight k1 1) 15
         let bts := Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts := @Bool.casesOn (fun _ => Nat) bts 2 3
         let mts := @Bool.casesOn (fun _ => Nat) bts 3 7
         let xb := @Bool.casesOn (fun _ => Nat) oddMode xbE xbO
         let xmask := @Bool.casesOn (fun _ => Nat) oddMode xmaskE xmaskO
         seedLoopBPE cur oddMode cbS cbM ts mts xb xmask vb vmask scnt 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx := Nat.land k1 imask
         let ef := rgetC cur idx
         let resL := validPStreamBPE cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth (rset cur idx (pickEnc false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _ => Nat) resL 0 fun k2 =>
           validPStreamBPE cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth (rset cur idx (pickEnc true ef)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag : Nat.beq (Nat.land k 1) 0 with
    | false =>
      rw [htag] at h; dsimp only at h
      exact seedLoopBPE_sound hcur _ cbS cbM _ _ _ _ _ _ _ 0 _ 0 0 0 (zero_ok c) h
    | true =>
      rw [htag] at h; dsimp only at h
      set idx := Nat.land (Nat.shiftRight k 1) imask
      have hold : seenEnc c (rgetC cur idx) := rgetC_present hcur idx
      cases hres : validPStreamBPE cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth
          (rset cur idx (pickEnc false (rgetC cur idx))) (Nat.shiftRight (Nat.shiftRight k 1) ib) with
      | zero => rw [hres] at h; exact h rfl
      | succ k2 =>
        rw [hres] at h; dsimp only at h
        rcases pickEnc_sound hold with hl | hr
        · exact validPStreamBPE_sound cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth _ _
            (rset_present hcur idx hl) (by rw [hres]; exact Nat.succ_ne_zero k2)
        · exact validPStreamBPE_sound cbS cbM ib imask xbE xmaskE xbO xmaskO vb vmask depth _ _
            (rset_present hcur idx hr) h

theorem validPeelTreeBPE_sound {c : Context} (cbS cbM : Nat) : ∀ (p : PeelTree) (cur : RArray EncF),
    presentEnc c cur → validPeelTreeBPE cbS cbM p cur = true → False
  | .step i l r, cur, hcur, h => by
    change (validPeelTreeBPE cbS cbM l (rset cur i (pickEnc false (rgetC cur i))) &&
      validPeelTreeBPE cbS cbM r (rset cur i (pickEnc true (rgetC cur i)))) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present hcur i) with hl | hr
    · exact validPeelTreeBPE_sound cbS cbM l _ (rset_present hcur i hl) h.1
    · exact validPeelTreeBPE_sound cbS cbM r _ (rset_present hcur i hr) h.2
  | .chunk cfg depth k, cur, hcur, h => by
    change Nat.blt 0 (validPStreamBPE cbS cbM (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k) = true at h
    have hpos := Nat.blt_eq.mp h
    exact validPStreamBPE_sound cbS cbM _ _ _ _ _ _ _ _ depth cur k hcur (Nat.ne_of_gt hpos)

theorem peelBPEFalse (c : Context) (t : RArray Formula) (cbS cbM : Nat) (p : PeelTree)
    (h : present c t) (cert : validPeelBPE t cbS cbM p = true) : False :=
  validPeelTreeBPE_sound cbS cbM p (encTree t) (encTree_present h) cert
end ProximityPrize.SubmissionBinaryLower.FastSum73

namespace ProximityPrize.SubmissionBinaryLower.ugQ
theorem sumFalse (c : Int.Internal.Linear.Context) (t : Lean.RArray Formula) (p : Proof)
 (h : present c t) (cert : FastSum73.validFast t p = true) : False :=
 FastSum73.sumFalse c t p h cert
abbrev PeelTree := FastSum73.PeelTree
abbrev pS := FastSum73.PeelTree.step
abbrev pC := FastSum73.PeelTree.chunk
theorem peelFalse (c : Int.Internal.Linear.Context) (t : Lean.RArray Formula) (p : PeelTree)
 (h : present c t) (cert : FastSum73.validPeel t p = true) : False :=
 FastSum73.peelFalse c t p h cert
theorem peelBPEFalse (c : Int.Internal.Linear.Context) (t : Lean.RArray Formula) (cbS cbM : Nat) (p : PeelTree)
 (h : present c t) (cert : FastSum73.validPeelBPE t cbS cbM p = true) : False :=
 FastSum73.peelBPEFalse c t cbS cbM p h cert
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev jI (h k:Nat) : Proof :=
 Proof.c h k
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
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
abbrev jSBx:=(L (Q (V 7)))
abbrev jSC:=(V 15)
abbrev jSCy:=(S (K 1) jSC)
abbrev jSAC:=(L (Q jSCy))
abbrev jSBL:=(L (Q (V 11)))
abbrev jSCz:=(S (K 1) (V 7))
abbrev jSC0:=(L (Q (S jSCz (V 11))))
abbrev jSg:=(S (V 3) (V 6))
abbrev jSBi:=(L (Q jSg))
abbrev jSH:=(V 16)
abbrev jSAc:=(L (Q jSH))
abbrev jSk:=(C 2 5)
abbrev jSC1:=(A jSk (C 4 14))
abbrev jSEu:=(L (Q (S jSC1 jSH)))
abbrev jST:=(C 2 7)
abbrev jSC2:=(A (V 0) jST)
abbrev jSBj:=(S jSC2 jSH)
abbrev jSCK:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jS0:=(C 2 4)
abbrev jSBk:=(L (Q (S (A (K 1) jS0) (V 5))))
abbrev jSCL:=(L (Q (A (A (S (D 3) jS0) (C 3 5)) (V 7))))
abbrev jSL:=(V 14)
abbrev jSBM:=(L (Q jSL))
abbrev jSAd:=(L (Q (V 2)))
abbrev jSh:=(L (Q (V 9)))
abbrev jSCM:=(L (Q (S (A (D 1) (C 2 2)) (V 5))))
abbrev jSK:=(V 12)
abbrev jSBN:=(L (Q (A (A (V 0) (C 3 7)) jSK)))
abbrev jSr:=(C 4 10)
abbrev jSN:=(V 17)
abbrev jSCN:=(A (K 1) (C 4 12))
abbrev jSC3:=(L (Q (A jSCN jSN)))
abbrev jSAJ:=(C 4 7)
abbrev jSCO:=(A (C (-2) 1) jSAJ)
abbrev jSA7:=(C 3 16)
abbrev jSc:=(C 2 3)
abbrev jSCP:=(A (A jSc jST) jSr)
abbrev jSC4:=(L (Q (A jSCP jSH)))
abbrev jSl:=(C 2 10)
abbrev jSEv:=(A (A (S (V 3) (V 5)) (V 7)) jSl)
abbrev jSAK:=(C 2 14)
abbrev jSEw:=(S (S (A (D 3) (V 5)) (V 7)) jSl)
abbrev jSs:=(Q (D 2))
abbrev jSJ:=(V 10)
abbrev jSEx:=(S (S (D 2) (V 9)) jSJ)
abbrev jSEy:=(A (S (A (V 3) (V 4)) (V 5)) jSJ)
abbrev jSAU:=(C 4 4)
abbrev jSEz:=(A (A (S (A (A (K 2) jSc) jSAU) jSk) jST) jSr)
abbrev jS6:=(C 2 15)
abbrev jSCQ:=(S (A (A (D 0) jSc) jSr) (C 4 11))
abbrev jSA8:=(C 2 18)
abbrev jSCR:=(A (S (S (V 0) jSc) jSr) (C 4 11))
abbrev jSE0:=(A (S (A (V 1) jSc) (V 5)) jSr)
abbrev jSAu:=(C 2 19)
abbrev jSE1:=(A (S (A (D 3) (V 5)) jSl) jSK)
abbrev jSM:=(V 20)
abbrev jSE2:=(A (S (S (V 3) (V 5)) (V 9)) jSJ)
abbrev jSS:=(V 21)
abbrev jSC5:=(O (Q (D 18)) (Q (D 19)))
abbrev jSE3:=(Q (S jSM jSS))
abbrev jSE4:=(Q (A (D 19) jSM))
abbrev jSt:=(C 2 13)
abbrev jSCS:=(L (Q (S (A (S (A (A (A (S (C 15 0) (C 20 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 50 7)) (C 2 8))))
abbrev jSU:=(V 22)
abbrev jSA:=(N (K 1))
abbrev jSC6:=(O (Q (S jSA (V 4))) (Q (V 4)))
abbrev jSY:=(N (K 8))
abbrev jSO:=(V 18)
abbrev jSF:=(N (K 4))
abbrev jSCT:=(Q (S (S (A (V 3) jSC) (V 7)) jSH))
abbrev jSBO:=(Q (D 16))
abbrev jSHH:=(S (A (A jSBj (V 6)) jSC) (V 7))
abbrev jSBl:=(A (S (S jSH (V 3)) jSC) (V 7))
abbrev jSAV:=(Q (D 15))
abbrev jSC7:=(S (V 5) jS0)
abbrev jSCU:=(Q (S jSC7 (K 1)))
abbrev jSP:=(S jSJ jSK)
abbrev jSA9:=(Q (D 8))
abbrev jSC8:=(Q (S (V 7) (K 1)))
abbrev jSAL:=(C 2 16)
abbrev jSC9:=(O (Q (A (D 10) jSA)) (Q (S jSJ (K 0))))
abbrev jSCV:=(Q (S jSJ (K 1)))
abbrev jSCW:=(O (Q (A (D 10) (K 0))) jSCV)
abbrev jSDA:=(Q (S (V 4) (K 2)))
abbrev jSE5:=(L (O (Q (A (D 4) (K 1))) jSDA))
abbrev jSG:=(V 19)
abbrev jSDB:=(S jSG (K 2))
abbrev jSDC:=(S (V 8) (K 2))
abbrev jSE6:=(Q (S jSF jSG))
abbrev jSDD:=(Q (S jSG (K 0)))
abbrev jSHI:=(A (S jSJ (C 1 12)) jSU)
abbrev jSE7:=(Q (S (V 3) (K 2)))
abbrev jSCX:=(O (Q (D 3)) (O jSE7 (Q (S (V 6) (K 1)))))
abbrev jSDE:=(O (Q (D 14)) (Q (D 9)))
abbrev jSBy:=(L (Q (V 6)))
abbrev jSd:=(C 2 6)
abbrev jSBP:=(L (Q (S (V 7) (V 8))))
abbrev jSV:=(L (Q (V 8)))
abbrev jSAv:=(L (Q (S (K 1) (V 6))))
abbrev jSE8:=(S (A (S (V 3) (V 5)) jSl) jSK)
abbrev jSE9:=(S (A (A (D 3) (V 5)) (V 9)) jSJ)
abbrev jSDF:=(O (Q (S jSO jSG)) (Q jSO))
abbrev jSDG:=(Q (S jSG jSM))
abbrev jSDH:=(O jSDG (Q (S jSG jSS)))
abbrev jSFA:=(L (O jSs (Q (A (A (C (-2) 2) (V 1)) (V 5)))))
abbrev jSCY:=(A (D 1) jST)
abbrev jSDI:=(L (Q (S jSC (V 11))))
abbrev jSCZ:=(L (Q jSU))
abbrev jSDJ:=(O (Q (S (K 0) (V 4))) (Q (S (V 4) (K 1))))
abbrev jSHJ:=(O (Q (S jSA (S (V 0) (V 3)))) (Q (S (S (V 0) (V 3)) (K 0))))
abbrev jSQ:=(V 13)
abbrev jSDK:=(A (V 0) jSK)
abbrev jSDL:=(O (Q (S jSA jSDK)) (Q (S jSDK (K 0))))
abbrev jSDM:=(O (Q (S (K 0) jSDK)) (Q (S jSDK (K 1))))
abbrev jSAe:=(S (V 0) jSd)
abbrev jSDN:=(S jSP jSAK)
abbrev jSHK:=(O (Q (S (K 2) jSg)) (Q (S jSg (K 4))))
abbrev jSAW:=(L (Q (S (K 1) jSL)))
abbrev jSW:=(L (Q jSC))
abbrev jSFB:=(A jSk (C 4 13))
abbrev jSDO:=(S jSC2 jSC)
abbrev jSCa:=(L (Q jSQ))
abbrev jSAw:=(C 2 17)
abbrev jSHL:=(Q (A (S jSE0 jSt) jSA8))
abbrev jSHM:=(S (A (S (D 1) jSc) (V 5)) jSr)
abbrev jSHN:=(Q (S (A jSHM jSt) jSA8))
abbrev jSDP:=(L (Q (A (S jSE8 jSt) jSG)))
abbrev jSDQ:=(L (Q (S (A jSE9 jSQ) jSM)))
abbrev jSHO:=(A (S (S (A (A (S (S (C 9 0) (V 1)) (C 10 2)) jSc) jSAU) (V 5)) (C 3 6)) (C 31 7))
abbrev jSCb:=(A (D 5) jS0)
abbrev jSBA:=(S jSQ (V 9))
abbrev jSa:=(V 23)
abbrev jSHP:=(A (S jSBA jSa) (M (-2) jSBA))
abbrev jSHQ:=(A (S jSN (V 24)) (M 2 jSP))
abbrev jSDR:=(A (S jSU jSQ) (V 9))
abbrev jSHR:=(Q (A (A jSDR jSM) (V 24)))
abbrev jSHS:=(A (A (S (A jSDR jSM) jSO) jSN) (V 25))
abbrev jSBQ:=(M 4 jSP)
abbrev jSHT:=(A (S (A jSN jSG) jSBQ) (C 8 13))
abbrev jSHU:=(Q (A (S (A (K 1) jSr) jSL) jSH))
abbrev jSHV:=(O (Q (S jSFB (C 3 15))) (P (Q (A (S jSEv jSt) jSC)) (Q (S (A jSEw jSt) jSC))))
abbrev jSHW:=(O (Q (A jSEy jSQ)) (Q (S (S (A jSEz (C 8 13)) jSAK) jSC)))
abbrev jSHX:=(Q (S (A jSE1 jSt) jSG))
abbrev jSHY:=(Q (A (S jSE2 jSQ) jSM))
abbrev jSBm:=(Q (D 17))
abbrev jSHZ:=(O jSDG (Q (A (D 18) jSG)))
abbrev jSHa:=(S (S (A (V 3) jSL) (V 7)) jSC)
abbrev jSHb:=(S (A (A jSDO (V 6)) jSL) (V 7))
abbrev jSHc:=(O (Q jSHa) (O jSAV (O (Q (S jSHb (K 2))) (Q (S (K 0) jSHb)))))
abbrev jSHd:=(S (A (S (S jSC (V 3)) jSL) (V 7)) (K 0))
abbrev jSHe:=(O (Q jSHa) (O jSAV (O (Q (S jSHd (K 2))) (Q (S (K 0) jSHd)))))
abbrev jSDS:=(Q (S (K 1) (V 8)))
abbrev jSFC:=(A (A (D 16) (C 3 7)) (V 3))
abbrev jS3:=(C 4 15)
abbrev jSHf:=(S (A (A (D 16) jS3) jSAJ) jSL)
abbrev jSHg:=(O (Q jSFC) (O (Q jSHf) (Q (A (A (A (A (D 16) jS6) (V 3)) jST) (V 7)))))
abbrev jSHh:=(O (Q (S jSN jSO)) (Q jSN))
abbrev jSHi:=(O (Q (A (D 17) jSO)) (Q jSO))
abbrev jSHj:=(O (Q (S jSO jSG)) (Q (S jSO jSM)))
abbrev jSHk:=(S (S (S jS0 (V 5)) (C 4 12)) (C 4 2))
abbrev jSHl:=(O jSs (O (Q (S (S jSH (C 4 9)) (C 4 2))) (Q jSHk)))
abbrev jSHm:=(O (Q jSHf) (Q (A (S (A (A (A (D 16) jS6) jSc) jST) (C 3 5)) jS0)))
abbrev jSHn:=(A (A (A (S (A (S (S (A (A (S (S (C 15 0) (C 3 1)) (C 13 2)) (C 5 3)) (C 13 4)) (C 7 5)) (C 3 6)) (C 50 7)) (C 24 8)) (C 13 9)) (C 3 10)) (C 23 11))
abbrev jSHo:=(A (S (A (S (S (A (A (S (S (C 8 0) (C 1 1)) (C 8 2)) (C 3 3)) (C 9 4)) (C 4 5)) (C 5 6)) (C 31 7)) (C 17 8)) jSl)
abbrev jSHp:=(A (A (S (A (S (S (A (A (S (S (C 17 0) (C 3 1)) (C 16 2)) (C 5 3)) (C 10 4)) (C 5 5)) (C 6 6)) (C 59 7)) (C 16 8)) jSl) (C 7 11))
abbrev jSAx:=(L (Q jSa))
abbrev jSBR:=(L (Q (V 24)))
abbrev jSHq:=(O (Q (S jSA (S jSC (V 2)))) (Q (S (S jSC (V 2)) (K 0))))
abbrev jSHr:=(O (Q (S jSA (S (V 0) jSC))) (Q (S (S (V 0) jSC) (K 0))))
abbrev jSDT:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 2))))
abbrev jSHs:=(O (Q (S jSF (S jSP (C 2 20)))) (Q (S (S jSP (C 2 20)) (K 0))))
abbrev jSHt:=(O (Q (S jSF jSBA)) (Q (S jSBA (K 0))))
abbrev jSDU:=(Q (S (V 8) (K 1)))
abbrev jSAX:=(L (O (Q (S (K 0) (V 8))) jSDU))
abbrev jSBS:=(A (S jSAU (C 3 0)) jSd)
abbrev jSI:=(N (K 2))
abbrev jSDV:=(M 2 (A (S (V 0) (V 3)) (V 6)))
abbrev jSHu:=(O (Q (S jSF jSDV)) (Q (S jSDV (K 0))))
abbrev jSHv:=(A (S jSN (C 4 20)) jSG)
abbrev jSHw:=(O (Q (S jSI (S jSg jSAU))) (Q (S (S jSg jSAU) (K 0))))
abbrev jSHx:=(S (S (C 4 13) jSN) jSO)
abbrev jSHy:=(O (Q (S jSF jSHx)) (Q (S jSHx (K 0))))
abbrev jSHz:=(O (Q (S jSI (S jSAU (C 6 1)))) (Q (S (S jSAU (C 6 1)) (K 0))))
abbrev jSH0:=(O (Q (S jSF (S jSt jSO))) (Q (S (S jSt jSO) (K 0))))
abbrev jSH1:=(Q (A (S (V 1) (C 2 2)) (V 5)))
abbrev jSBT:=(S (V 0) jSk)
abbrev jSBz:=(A (S (V 4) jSJ) jSK)
abbrev jSB0:=(S (V 0) jSAU)
abbrev jSH2:=(O (Q (S jSA jSB0)) (Q (S jSB0 (K 0))))
abbrev jSDW:=(A (C 3 0) jSr)
abbrev jSH3:=(S (A (S (V 0) (V 2)) jSK) jSJ)
abbrev jSDX:=(A (V 0) jSl)
abbrev jSDY:=(S (C 2 0) (C 4 1))
abbrev jSDZ:=(S (V 5) (V 1))
abbrev jSFD:=(L (O (Q (S jSI jSDZ)) (Q (S jSDZ (K 0)))))
abbrev jSDa:=(S (K 0) jSP)
abbrev jSFE:=(Q (S jSP (K 8)))
abbrev jSH4:=(S (S (V 0) (C 4 20)) jSd)
abbrev jSH5:=(S (S (C 2 20) jSO) jSN)
abbrev jSAf:=(S (V 0) (C 2 2))
abbrev jSH6:=(O (Q (S jSA (V 1))) (Q (S (V 1) (K 0))))
abbrev jS7:=(L (Q (S (K 1) jSH)))
abbrev jS8:=(L (Q jSN))
abbrev jSDb:=(A jSk jS3)
abbrev jSDc:=(S jSC2 jSN)
abbrev jSH7:=(O (Q (A jSEy jSC)) (Q (S (S (A jSEz (C 8 15)) jSAL) jSN)))
abbrev jSH8:=(Q (A (S jSE0 jS6) (C 2 20)))
abbrev jSH9:=(Q (S (A jSHM jS6) (C 2 20)))
abbrev jSFF:=(A (S jSE8 jS6) jSS)
abbrev jSIA:=(Q (S (A jSE1 jS6) jSS))
abbrev jSIB:=(Q (A (S jSE2 jSC) jSU))
abbrev jSDd:=(L (Q (S (A jSE9 jSC) jSU)))
abbrev jSIC:=(O jSE3 (Q (S jSM jSU)))
abbrev jSID:=(S (A (A (K 2) (V 9)) jSQ) jSC)
abbrev jSIE:=(Q (A (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 2 1)) (C 10 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 34 7)) (C 2 8)) (C 4 9)) (V 11)) jSt))
abbrev jSIF:=(A (A (S (A (S (A (A (S (S (C 3 0) (V 1)) (C 3 2)) jSc) jS0) (C 3 6)) (C 13 7)) (V 8)) (C 6 9)) (C 3 13))
abbrev jSIG:=(A (A (S (A (S (A (A (S (C 13 0) (C 20 2)) (C 6 3)) (C 12 4)) (C 4 6)) (C 52 7)) (C 8 8)) (C 16 9)) (C 8 13))
abbrev jSDe:=(L (Q (S (K 2) jSa)))
abbrev jSIH:=(A (S (A (V 9) jSQ) jSC) jSa)
abbrev jSFG:=(Q (S (K 2) (V 24)))
abbrev jSX:=(V 26)
abbrev jSDf:=(L (Q (S (K 2) jSX)))
abbrev jSII:=(O (Q (S (D 0) jSc)) (Q (A (A jSF (V 0)) jSc)))
abbrev jSIJ:=(A (S (A jSF (V 9)) jSC) jSa)
abbrev jSIK:=(Q (S (A (D 9) jSC) jSa))
abbrev jSIL:=(O (Q (D 7)) (Q (A jSA (V 7))))
abbrev jSIM:=(Q (A (S (V 9) jSC) jSa))
abbrev jSIN:=(S (A (S jSF (V 9)) jSC) jSa)
abbrev jSAY:=(N (K 3))
abbrev jSIO:=(O (Q (S (K 1) (V 4))) (Q (A jSI (V 4))))
abbrev jSIP:=(A (A (S jSY jSJ) jSK) (C 2 22))
abbrev jSIQ:=(S (S (A (K 4) jSJ) jSK) (C 2 22))
abbrev jSFH:=(Q (S (K 5) (V 4)))
abbrev jSAM:=(N (K 6))
abbrev jSBU:=(N (K 12))
abbrev jSDg:=(S (S (A (V 3) jSH) (V 7)) jSN)
abbrev jSIR:=(S (A (A jSDc (V 6)) jSH) (V 7))
abbrev jSIS:=(O (Q jSDg) (O jSBm (O (Q (S jSIR (K 2))) (Q (S (K 0) jSIR)))))
abbrev jSDh:=(S jSG (V 30))
abbrev jSIT:=(A (S jSU (V 31)) (M (-2) (S jSC (V 9))))
abbrev jSIU:=(A (S jSS (V 29)) (C (-2) 21))
abbrev jSDi:=(S (V 30) jSX)
abbrev jSIV:=(A (S jSG (C 1 24)) (V 29))
abbrev jSIW:=(Q (A (S (A (K 1) jSr) jSH) jSO))
abbrev jSIX:=(L (O (Q (D 19)) (Q (D 20))))
abbrev jSIY:=(O (Q (S jSS jSU)) (Q (A (D 20) jSS)))
abbrev jSFI:=(A (S (S jSN (V 3)) jSH) (V 7))
abbrev jSIZ:=(O (Q jSDg) (O jSBm (O (Q (S (S jSFI (K 0)) (K 2))) (Q (S (K 0) (S jSFI (K 0)))))))
abbrev jSIa:=(L (O jSBO (O jSAV jSCU)))
abbrev jSFJ:=(A (A (D 18) (C 3 7)) (V 3))
abbrev jSIb:=(S (A (A (D 18) (C 4 17)) jSAJ) jSH)
abbrev jSIc:=(O (Q jSFJ) (O (Q jSIb) (Q (A (A (A (A (D 18) jSAw) (V 3)) jST) (V 7)))))
abbrev jSId:=(O jSs (O (Q (S (S jSO (C 4 9)) (C 4 2))) (Q jSHk)))
abbrev jSIe:=(O (Q jSIb) (Q (A (S (A (A (A (D 18) jSAw) jSc) jST) (C 3 5)) jS0)))
abbrev jSDj:=(A (S jSQ jSC) (V 9))
abbrev jSDk:=(S jSG jS3)
abbrev jSDl:=(S jSG jSX)
abbrev jSAy:=(A (A (S (A jSP jSr) jSC) (V 9)) jSa)
abbrev jSDm:=(S (M 2 jSP) (C 3 22))
abbrev jSCc:=(S (S jSC (V 9)) jSa)
abbrev jSDn:=(S jSP (M 3 jSCc))
abbrev jSBV:=(S jSAe (M 4 (S jSC (V 9))))
abbrev jSFK:=(Q (S (K 0) jSa))
abbrev jSDo:=(O jSFK (Q (S jSa (K 2))))
abbrev jSDp:=(O (Q (S (K 0) jSC7)) jSCU)
abbrev jSDq:=(S (S jSBQ (C 3 0)) jSd)
abbrev jSDr:=(S (K 0) jSX)
abbrev jSFL:=(L (O (Q (S (K 3) (V 4))) (Q (S (V 4) (K 4)))))
abbrev jSIf:=(O (Q (S (K 4) jSCc)) (Q (S jSCc (K 8))))
abbrev jSFM:=(Q (S (V 11) (K 1)))
abbrev jSCd:=(O (Q (S (K 0) (V 11))) jSFM)
abbrev jSBW:=(L (O (Q (S (K 0) jSH)) (Q (S jSH (K 1)))))
abbrev jSAF:=(L (O (Q (S (K 0) jSQ)) (Q (S jSQ (K 1)))))
abbrev jSB1:=(S (A jSG jSS) (V 24))
abbrev jSIg:=(O (Q (S (K 4) jSB1)) (Q (S jSB1 (K 8))))
abbrev jSZ:=(K 16)
abbrev jSIh:=(S (A (A jSP jSG) jSS) (V 25))
abbrev jSIi:=(O (Q (S (K 1) jSBT)) (Q (S jSBT (K 2))))
abbrev jSFN:=(Q (S jSC (V 7)))
abbrev jSIj:=(B 2 (B 1 jSBx (L jSFN)) (B 3 jSAC jSBi))
abbrev jSFO:=(B 5 jSBy jSAv)
abbrev jSDs:=(S jSC2 (C 2 28))
abbrev jSFP:=(Q (A (S (A jSk (K 1)) (V 3)) (V 7)))
abbrev jSFQ:=(Q (A (S (A jSk jSU) (V 3)) (V 7)))
abbrev jSFR:=(Q (A (S (S jSN (C 4 16)) jSAJ) jSC))
abbrev jSFS:=(A (A jSCy jSr) jSN)
abbrev jSIk:=(S (A (S jSAJ jSC) (C 4 16)) jSN)
abbrev jSFT:=(O (Q (S (A (A (V 3) (C 3 7)) jSAL) jSN)) (Q jSIk))
abbrev jSIl:=(O (Q (S (A (V 3) (C 3 7)) jSN)) (O (Q jSIk) (Q (S (S (S (A (A jSAL jSc) jST) jSk) jSU) jSN))))
abbrev jSFU:=(Q (S (K 1) jSU))
abbrev jSFV:=(L (O (Q (S (A (A (V 3) jSl) (V 7)) (V 28))) (Q (A (S (S (A (A (V 3) jSl) (V 7)) (V 5)) jSAK) jSH))))
abbrev jSDt:=(A (V 5) jSAK)
abbrev jSFW:=(L (O (Q (S (S jSDt jSH) (V 28))) (Q (S (S (S (S jSDt jSH) (V 7)) (V 3)) jSl))))
abbrev jSFX:=(O jSs (Q (S (A jSN (K 1)) (C 4 2))))
abbrev jSFY:=(L (O jSs (O (Q (S (S jSN (C 4 24)) (C 4 2))) (Q (S (S jSCb (C 4 12)) (C 4 2))))))
abbrev jSFZ:=(L (O jSs (O (Q (S (S (D 24) jSJ) (V 2))) (Q (S (S (D 23) jSK) (V 2))))))
abbrev jSFa:=(O (Q (A (A (S (S (A (V 4) (C 2 23)) (V 5)) jSL) (V 3)) jSJ)) (Q (A (A (S (S (A (A (S (A jS0 (C 4 23)) (V 5)) (V 3)) jSl) (V 28)) jSC) (V 7)) (K 1))))
abbrev jSFb:=(O (Q (D 14)) (Q (A (S (S (A (A (V 3) jS0) (C 4 23)) jSH) (V 7)) jSC)))
abbrev jSFc:=(O (Q (S (S (A (A jSCy (V 7)) (V 5)) jS0) (K 1))) (O (Q (S (V 3) jSH)) (Q (S (S (A jSk jSU) (V 3)) jSAL))))
abbrev jSFd:=(L (O jSCT (Q (S jSBl (K 2)))))
abbrev jSFe:=(S (S (K 1) (V 11)) (V 7))
abbrev jSIm:=(S (S (A (V 0) (C 4 11)) jSc) jSr)
abbrev jSFf:=(P (F jSA8 jSIm) (F jSIm jSA8))
abbrev jSIn:=(S (S (A jSDt jSK) (V 3)) jSl)
abbrev jSFg:=(P (F jSM jSIn) (F jSIn jSM))
abbrev jSIo:=(S (S (S jSDt (V 1)) jSc) jSr)
abbrev jSFh:=(P (F jSAu jSIo) (F jSIo jSAu))
abbrev jSIp:=(S (S (A (A (V 5) jSL) (V 9)) (V 3)) jSJ)
abbrev jSFi:=(P (F jSS jSIp) (F jSIp jSS))
abbrev jSFj:=(O (Q (S jSG jSO)) (Q jSG))
abbrev jSFk:=(L (O (Q (S jSS jSM)) (Q (S jSS jSG))))
abbrev jSFl:=(O jSE3 (Q (S jSM jSG)))
abbrev jSFm:=(Q (S jSa (K 1)))
abbrev jSFn:=(L (O jSAV (O jSFm (Q jSCb))))
abbrev jSFo:=(L (O jSAV (O (Q (S jSL (K 1))) (Q (D 22)))))
abbrev jSFp:=(O (Q (S jST (V 1))) (Q (S (A (S (S jSAL (V 5)) jSAK) jST) (V 1))))
abbrev jSFq:=(S (A jSA7 jSAJ) (C 2 1))
abbrev jSCe:=(S (V 25) (V 4))
abbrev jSBB:=(A (V 25) (V 4))
abbrev jSFr:=(O (Q (S jSCe jSAK)) (Q (S jSCe (C 2 23))))
abbrev jSFs:=(O (Q (A (A (S (V 25) jSL) (V 7)) jSJ)) (Q (A (S (A (A (S (A (S (C 2 25) (V 5)) (V 3)) jSU) (V 7)) jSl) (V 28)) (K 1))))
abbrev jSIq:=(P (F jSX (S jSP (V 27))) (F (S jSP (V 27)) jSX))
abbrev jSFt:=(A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) (V 3)) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))
abbrev jSFu:=(A (A (S (A (S (A (S (A (A (S (S (C 12 0) (C 4 1)) (C 10 2)) (V 3)) jSAU) (V 6)) (C 49 7)) (C 8 8)) (C 4 25)) jSl) jSK) (C 2 29))
abbrev jSFv:=(A (A (S (A (A (A (S (S (S (C 7 0) (C 3 1)) (C 6 2)) (V 4)) jSk) (C 24 7)) (C 3 25)) jSl) (C 2 11)) (C 2 29))
abbrev jSFw:=(Q (A (V 29) (V 30)))
abbrev jSFx:=(Q (S (K 1) (V 30)))
abbrev jSIr:=(A (A (S (V 29) jSS) jSG) (K 1))
abbrev jSFy:=(O (Q (A (A (V 29) jSG) (K 1))) (Q jSIr))
abbrev jSFz:=(Q (S (D 10) (K 1)))
abbrev jSF0:=(O jSFz (Q jSJ))
abbrev jSDu:=(O (Q (S (K 0) jSO)) (Q (S jSO (K 1))))
abbrev jSF1:=(L (O (Q (S jSA (V 4))) (Q (S (V 4) (K 0)))))
abbrev jSF2:=(L (O (Q (S jSA (V 29))) (Q (S (V 29) (K 0)))))
abbrev jSAN:=(S (A jSO jSM) (V 30))
abbrev jSAq:=(L (O (Q (S (K 0) (V 6))) (Q (S (V 6) (K 1)))))
abbrev jSF3:=(Q (S jSP (K 0)))
abbrev jSIs:=(O (Q (S jSI jSP)) jSF3)
abbrev jSIt:=(O (Q (S (K 0) jSAN)) (Q (S jSAN (K 2))))
abbrev jSAO:=(L (O (Q (S (K 0) jSL)) (Q (S jSL (K 1)))))
abbrev jSf:=(L (O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 1)))))
abbrev jSB2:=(S jSk (V 3))
abbrev jSIu:=(O (Q (S (K 0) jSB2)) (Q (S jSB2 (K 1))))
abbrev jSB3:=(O (Q (S (K 0) (V 3))) (Q (S (V 3) (K 1))))
abbrev jSAG:=(L (O (Q (S (K 0) jSC)) (Q (S jSC (K 1)))))
abbrev jSIv:=(O (Q (S (K 0) (V 25))) (Q (S (V 25) (K 1))))
abbrev jSIw:=(O (Q (S (K 0) jSDX)) (Q (S jSDX (K 1))))
abbrev jSF4:=(O (Q (S (K 0) jSBj)) (Q (S jSBj (K 1))))
abbrev jSIx:=(O (Q (S jSA (S (V 0) jSH))) (Q (S (S (V 0) jSH) (K 0))))
abbrev jSDv:=(A jSr (V 3))
abbrev jSF5:=(L (O (Q (S (K 0) jSU)) (Q (S jSU (K 1)))))
abbrev jSi:=(L (O (Q (S (K 0) (V 2))) (Q (S (V 2) (K 1)))))
abbrev jSBC:=(N jSZ)
abbrev jSF6:=(O (Q (S jSI (V 0))) (Q (S (V 0) (K 0))))
abbrev jSBX:=(S jSH (V 2))
abbrev jSF7:=(L (O (Q (S jSA jSBX)) (Q (S jSBX (K 0)))))
abbrev jSAP:=(A jSr jSH)
abbrev jSIy:=(O (Q (S jSA jSAP)) (Q (S jSAP (K 0))))
abbrev jSIz:=(O (Q (S (K 2) jSa)) (Q (S jSa (K 4))))
abbrev jSI0:=(O (Q (S (K 0) jSAP)) (Q (S jSAP (K 1))))
abbrev jSF8:=(L (O (Q (S (K 0) (V 7))) jSC8))
abbrev jSDw:=(Q (S (V 5) (K 1)))
abbrev jSm:=(L (O (Q (S (K 0) (V 5))) jSDw))
abbrev jSB4:=(A (V 2) jSK)
abbrev jSI1:=(O (Q (S (K 1) jSBX)) (Q (S jSBX (K 2))))
abbrev jSF9:=(L (O (Q (S (K 1) jSAP)) (Q (S jSAP (K 2)))))
abbrev jSI2:=(O (Q (S jSA jSB4)) (Q (S jSB4 (K 0))))
abbrev jSDx:=(O (Q (S (K 3) jSL)) (Q (S jSL (K 4))))
abbrev jSGA:=(L (O (Q (S jSAY jSJ)) (Q (S jSJ jSI))))
abbrev jSI3:=(O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 2))))
abbrev jSI4:=(B 7 jSAc (B 8 jSEu (L (Q jSBj))))
abbrev jSI5:=(B 11 (B 10 (L (Q jSDs)) (L (Q (S (C 2 28) jSH)))) (B 12 (L (Q jSC7)) jSBk))
abbrev jSI6:=(S (A (A jSA (V 0)) jST) jSH)
abbrev jSI7:=(A (S (A (S (A (S (A (A (S (S (C 34 0) (C 10 1)) (C 36 2)) (C 12 3)) (C 12 4)) (C 12 6)) (C 115 7)) (C 12 8)) (C 12 25)) (C 9 10)) (C 10 29))
abbrev jSDy:=(S (C 4 14) jSA7)
abbrev jSI8:=(O (Q (S jSA jSDy)) (Q (S jSDy (K 0))))
abbrev jSI9:=(O (Q (S (K 2) jSAP)) (Q (S jSAP (K 3))))
abbrev jSBD:=(N (K 10))
abbrev jSDz:=(S (V 2) jS0)
abbrev jSJA:=(O (Q (S jSF jSJ)) (Q (S jSJ jSAY)))
abbrev jSJB:=(O (Q (S (K 4) jSL)) (Q (S jSL (K 5))))
abbrev jSGB:=(L (O (Q (S (K 2) jSL)) (Q (S jSL (K 3)))))
abbrev jSB5:=(O (Q (S (K 1) jSL)) (Q (S jSL (K 2))))
abbrev jSJC:=(O (Q (S (K 5) jSL)) (Q (S jSL (K 6))))
abbrev jSJD:=(O (Q (S (N (K 5)) jSJ)) (Q (S jSJ jSF)))
abbrev jSGC:=(Q (S (K 0) jSG))
abbrev jSD0:=(O jSGC (Q (S jSG (K 1))))
abbrev jSB6:=(N (K 20))
abbrev jSD1:=(S jSFI jSk)
abbrev jSBn:=(L (Q (V 0)))
abbrev jSBY:=(L (Q (V 1)))
abbrev jSAQ:=(L (Q (S (S (K 1) (V 0)) (V 2))))
abbrev jSCf:=(B 1 jSBn (B 2 jSBY jSAQ))
abbrev jSn:=(L (Q (S (K 1) (V 5))))
abbrev jSAZ:=(L (Q (V 4)))
abbrev jSBZ:=(L (Q (A (V 3) (V 0))))
abbrev jSJE:=(B 4 jSn (B 5 jSAZ jSBZ))
abbrev jS1:=(S jSc (V 6))
abbrev jSj:=(L (Q (S (A (S jS1 (C 4 2)) (C 3 0)) (V 1))))
abbrev jSJF:=(A (S (A (V 9) (V 3)) (V 4)) (V 6))
abbrev jSb:=(L (P (F jSJ jSJF) (F jSJF jSJ)))
abbrev jS4:=(L (Q (A jSK jSO)))
abbrev jS2:=(L (Q (S (K 1) jSO)))
abbrev jSAg:=(L (Q (S (K 8) jSN)))
abbrev jSAr:=(L (P (F (V 7) (K 0)) (Q (V 7))))
abbrev jSGD:=(Q (S (A (V 4) (V 0)) (V 6)))
abbrev jSAs:=(L jSGD)
abbrev jSGE:=(O (Q (V 6)) (Q (A (V 3) (V 6))))
abbrev jSo:=(L (O jSs jSDA))
abbrev jSJG:=(O (Q (V 6)) (Q (S (A (V 3) (V 6)) (K 1))))
abbrev jSAh:=(L (O (Q (A (S (A jSK (V 3)) (V 4)) (V 6))) (Q (S (A (S jSK (V 3)) (V 4)) (V 6)))))
abbrev jSJH:=(A (A (S (S (S (A jSK jSJ) (V 9)) (V 8)) jST) (V 6)) (V 4))
abbrev jSB7:=(L (Q (A (A jSJH (V 5)) (K 1))))
abbrev jSAH:=(S (V 7) jSN)
abbrev jSD2:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 92000 0) (C 108053 2)) (C 30000 3)) (C 59300 4)) (C 29300 5)) (C 3400 6)) (C 55225 7)) (C 30000 12)) (M 2000 jSAH)))))
abbrev jSD:=(S (V 4) (V 5))
abbrev jSp:=(L (O (Q (S jSI jSD)) (Q (S jSD (K 0)))))
abbrev jSB8:=(O (Q (S (K 0) jSN)) (Q (S jSN (K 8))))
abbrev jSGF:=(L (O (Q (S jSBC jSAH)) (Q (S jSAH (K 0)))))
abbrev jS9:=(L (O (Q (S (K 0) jSD)) (Q (S jSD (K 2)))))
abbrev jSGG:=(B 4 jSn jSj)
abbrev jSGH:=(B 8 jS4 jS2)
abbrev jSBE:=(L (Q (S (V 7) (K 8))))
abbrev jSBF:=(S (V 4) (V 7))
abbrev jSAi:=(L (Q jSBF))
abbrev jSJI:=(Q (S (A (V 4) (V 0)) jST))
abbrev jSD3:=(O (Q (S (A (V 6) (V 4)) jST)) jSJI)
abbrev jSGI:=(L (Q (S (V 0) (V 1))))
abbrev jSGJ:=(B 1 jSBn jSGI)
abbrev jSBa:=(B 2 jSGJ (B 3 jSBY (B 4 jSAd jSAQ)))
abbrev jSJJ:=(B 8 jSj (B 9 jSV jSh))
abbrev jSAI:=(L (Q (A jSQ (V 0))))
abbrev jSBG:=(L (Q (A jSL (V 0))))
abbrev jSGK:=(B 14 jSAc jS7)
abbrev jSAR:=(L (P (F (V 4) (A jSL jS6)) (F (A jSL jS6) (V 4))))
abbrev jSAD:=(L (P (F (A (V 8) jSQ) (A jSAK jSH)) (F (A jSAK jSH) (A (V 8) jSQ))))
abbrev jSe:=(L (P (F (V 9) (K 0)) (Q (V 9))))
abbrev jSD4:=(S (V 4) (V 6))
abbrev jSAj:=(L (P (F (V 3) jSD4) (F jSD4 (V 3))))
abbrev jSBH:=(L (P (F jSJ (K 0)) (Q jSJ)))
abbrev jSu:=(S jSQ (V 6))
abbrev jSB9:=(O (Q (S jSI jSu)) (Q (S jSu (K 0))))
abbrev jSCg:=(O (Q (S jSF jSu)) (Q (S jSu jSI)))
abbrev jSBI:=(L (O (Q (S (K 0) jSu)) (Q (S jSu (K 2)))))
abbrev jSAA:=(L (O (Q (S (K 0) jS1)) (Q (S jS1 (K 1)))))
abbrev jSBb:=(L (O (Q (S jSA jSg)) (Q (S jSg (K 0)))))
abbrev jSBo:=(L (O (Q (S (K 2) jSD)) (Q (S jSD (K 4)))))
abbrev jSCA:=(B 1 jSBn (B 2 jSGI jSBY))
abbrev jSBp:=(L (Q (V 5)))
abbrev jSD5:=(B 6 jSBp jSn)
abbrev jSGL:=(B 8 jSj jSV)
abbrev jSGM:=(O (Q (S (K 7) (V 7))) (O (Q (S (V 7) (K 9))) (O jSFH (O (Q (S (V 4) (K 7))) (O (Q (S (K 9) (V 6))) (O (Q (S (V 6) (K 11))) (O (Q (S (K 4) (V 3))) (O (Q (S (V 3) (K 6))) (O (Q (S (V 0) (K 1))) (O (Q (S (D 0) (K 1))) (O jSDU (O (Q (S (D 8) (K 1))) (O jSDw (O (Q (S (D 5) (K 1))) (Q (S jSQ (K 3)))))))))))))))))
abbrev jSv:=(L (O jSs jSDw))
abbrev jSAk:=(L (P (F (V 6) (S (A jST (V 8)) (V 4))) (F (S (A jST (V 8)) (V 4)) (V 6))))
abbrev jSAl:=(L (Q (S (S (A jS0 (V 0)) (C 4 2)) (V 6))))
abbrev jSAm:=(L (Q (S (A (A (S (A jSAJ jSAU) jSk) (C 5 0)) (K 2)) (C 5 6))))
abbrev jSAn:=(L (O jSs jSDU))
abbrev jSGN:=(L (O (Q (S (K 0) jSAH)) (Q (S jSAH jSZ))))
abbrev jSAB:=(S (V 4) (V 3))
abbrev jSAo:=(L (O (Q (S (K 0) jSAB)) (Q (S jSAB (K 1)))))
abbrev jSAa:=(L (O (Q (S jSA jSK)) (Q (S jSK (K 0)))))
abbrev jSAp:=(S jSJ jSO)
abbrev jSD6:=(O (Q (S (K 8) jSAp)) (Q (S jSAp (K 10))))
abbrev jSGO:=(L (O (Q (S jSAM jSu)) (Q (S jSu jSF))))
abbrev jSCh:=(O (Q jSCy) (Q (S jSC (K 2))))
abbrev jSGP:=(L (O (Q (S (K 4) jSD)) (Q (S jSD (K 6)))))
abbrev jSAt:=(L (O (Q (S jSA jSAB)) (Q (S jSAB (K 0)))))
abbrev jSAS:=(L (O (Q (S jSA jS1)) (Q (S jS1 (K 0)))))
abbrev jSR:=(S (A jSK jSJ) (V 7))
abbrev jSGQ:=(L (O (Q (S jSI jSR)) (Q (S jSR jSA))))
abbrev jSAz:=(L (O (Q (S jSA jSR)) (Q (S jSR (K 0)))))
abbrev jSCB:=(O (Q (S (K 0) jSR)) (Q (S jSR (K 1))))
abbrev jSBq:=(L (O (Q (S (K 1) jSAB)) (Q (S jSAB (K 2)))))
abbrev jSBr:=(L (O (Q (S (K 1) jSR)) (Q (S jSR (K 2)))))
abbrev jSD7:=(O (Q (S jSI jSBF)) (Q (S jSBF jSA)))
abbrev jSD8:=(O (Q (S (K 10) jSD)) (Q (S jSD (K 12))))
abbrev jSGR:=(L (O (Q (S (K 30) jSAp)) (Q (S jSAp (K 32)))))
abbrev jSGS:=(L (O (Q (S jSZ jSAH)) (Q (S jSAH (K 32)))))
abbrev jSBs:=(L (O (Q (S (K 8) jSD)) (Q (S jSD (K 10)))))
abbrev jSGT:=(L (O (Q (S (K 14) jSD)) (Q (S jSD jSZ))))
abbrev jSGU:=(L (O (Q (S (K 9) jSR)) (Q (S jSR (K 10)))))
abbrev jSGV:=(L (O (Q (S (K 32) jSAH)) (Q (S jSAH (K 48)))))
abbrev jSJK:=(O (Q (S (K 24) jSD)) (Q (S jSD (K 26))))
abbrev jSGW:=(L (O (Q (S (K 5) jSR)) (Q (S jSR (K 6)))))
abbrev jSBc:=(L (O jSs (Q (D 6))))
abbrev jSA0:=(L (Q (S (K 1) jSM)))
abbrev jSBd:=(L (Q (A (S jSG jSQ) jSM)))
abbrev jSD9:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 159500 0) (C 154033 2)) (C 45750 3)) (C 77950 4)) (C 32200 5)) (C 31350 6)) (C 45750 7)) (C 45750 12)) (M 4250 jSAH)) (C 3600 19)))))
abbrev jSAT:=(S jSu jSM)
abbrev jSCi:=(O (Q (S jSI jSAT)) (Q (S jSAT (K 0))))
abbrev jSEA:=(B 1 jSBn jSBY)
abbrev jSGX:=(B 2 jSEA (B 3 jSAQ jSGG))
abbrev jSJL:=(B 8 jSb (B 9 jS4 jS2))
abbrev jSJM:=(O jSGD (Q (S (S (A (V 6) (V 4)) jST) (V 8))))
abbrev jSBe:=(L (Q (S (A jS0 (V 0)) (V 6))))
abbrev jSEB:=(O (Q (D 10)) (O jSJI (O (Q (A (S (S jSG jSQ) jSJ) (K 1))) (O (Q (A (A (A (S (S jSAu jSt) jST) (V 4)) (V 0)) (K 2))) (Q (A (A (S jSG jS0) (V 5)) (V 8)))))))
abbrev jSCC:=(O (Q (S jSI jSAB)) (Q (S jSAB jSA)))
abbrev jSGY:=(L (O (Q (S (K 6) jSD)) (Q (S jSD (K 8)))))
abbrev jSA1:=(L (Q (S (A (A (V 4) (V 0)) jSK) (V 7))))
abbrev jSJN:=(B 6 jSBp (B 7 jSn jSj))
abbrev jSEC:=(B 10 jSh jSAI)
abbrev jSJO:=(B 8 jSJN (B 9 jSV jSEC))
abbrev jSJP:=(B 15 jSAR (B 16 jSAD jSb))
abbrev jSA2:=(L (O jSs jSDS))
abbrev jSGZ:=(O (Q (S (K 2) jSC)) (Q (S jSC (K 3))))
abbrev jSB:=(S (V 3) (V 7))
abbrev jSJQ:=(O (Q (S jSI jSB)) (Q (S jSB jSA)))
abbrev jSED:=(O (Q (S jSA jSQ)) (Q (S jSQ (K 0))))
abbrev jSJR:=(O (Q (S jSA jSB)) (Q (S jSB (K 0))))
abbrev jSGa:=(O (Q (S (K 3) jSC)) (Q (S jSC (K 4))))
abbrev jSCD:=(S (V 6) (V 7))
abbrev jSCj:=(O (Q (S (K 1) jS1)) (Q (S jS1 (K 2))))
abbrev jSGb:=(O jSDS (Q jSDC))
abbrev jSJS:=(O (Q (S jSAM jSAT)) (Q (S jSAT jSF)))
abbrev jSGc:=(L (O (Q (S (K 30) jSD)) (Q (S jSD (K 32)))))
abbrev jSJT:=(O (Q (S (K 48) jSAH)) (Q (S jSAH (K 64))))
abbrev jSEE:=(O (Q (S (K 2) jS1)) (Q (S jS1 (K 3))))
abbrev jSGd:=(O (Q (S (K 5) jSC)) (Q (S jSC (K 6))))
abbrev jSGe:=(L (O (Q (S (K 4) jS1)) (Q (S jS1 (K 5)))))
abbrev jSJU:=(O (Q (S (N (K 7)) jSB)) (Q (S jSB jSAM)))
abbrev jSCk:=(O (Q (S (K 2) jSR)) (Q (S jSR (K 3))))
abbrev jSJV:=(O (Q (S (K 8) jSC)) (Q (S jSC (K 9))))
abbrev jSGf:=(B 10 jSj jSV)
abbrev jSA3:=(L (Q (A (A jSG jSC) (K 1))))
abbrev jSBJ:=(L (O (Q (A (A (S jSJH jS3) (V 5)) jSH)) (Q (S jSR jSG))))
abbrev jSBt:=(L (O (Q (S (S (S (S (A (S (S (A (A (V 9) (V 8)) jST) (V 6)) (V 4)) jS3) (V 5)) jSH) jSK) jSJ)) (Q (S (S (S (A (S (S (A (A (V 9) (V 8)) (V 7)) (V 6)) (V 4)) jS3) (V 5)) jSH) jSG))))
abbrev jSBu:=(L (O (Q (S (S (A jSG (V 7)) jSK) jSJ)) (Q (A (A (S (A (A (S (S (S jSG (V 7)) (V 9)) (V 8)) (V 6)) (V 4)) jS3) (V 5)) jSH))))
abbrev jSEF:=(L (Q (S jSA (A (S (A (A (S (S (S (A (A (S (C 1485036 0) (C 1406020 2)) (C 374585 3)) (C 846610 4)) (C 353635 5)) (C 334454 6)) (C 374585 7)) (C 374585 12)) (M 55774 jSAH)) (C 59195 13)) (C 4766 19)))))
abbrev jSJW:=(O (Q (S jSI jSAp)) (Q (S jSAp (K 0))))
abbrev jSBf:=(L (O (Q (S jSA jSG)) jSDD))
abbrev jSBv:=(L (O (Q (S jSI jSG)) jSDD))
abbrev jSGg:=(L (O (Q (S (K 2) jSu)) (Q (S jSu (K 4)))))
abbrev jSGh:=(B 4 jSAQ jSn)
abbrev jSJX:=(B 13 (B 12 jSAR jSAD) (B 14 jSb jS4))
abbrev jSJY:=(B 2 jSEA (B 3 jSAd jSAQ))
abbrev jSEG:=(B 5 jSAQ jSBp)
abbrev jSCl:=(B 3 jSCA (B 4 jSAd jSEG))
abbrev jSEH:=(B 7 jSn jSGL)
abbrev jSGi:=(B 15 jS7 jSAR)
abbrev jSJZ:=(O (Q (S jSY jSu)) (Q (S jSu jSAM)))
abbrev jSEI:=(O jSFN (Q (S (S (D 19) jSC) (K 1))))
abbrev jSJa:=(O (Q (S (K 2) jSG)) (Q (S jSG (K 4))))
abbrev jSGj:=(O jSE6 (Q (S jSG jSI)))
abbrev jSJb:=(O (Q (S jSAM jSG)) (Q (S jSG jSF)))
abbrev jSGk:=(O (Q (S (K 6) jSC)) (Q (S jSC (K 7))))
abbrev jSJc:=(O (Q (S jSC (K 8))) (O (Q (S (K 6) jSC)) jSEI))
abbrev jSJd:=(O (Q (S (K 11) jSC)) (Q (S jSC (K 12))))
abbrev jSJe:=(O (Q (S (K 7) jSL)) (Q (S jSL (K 8))))
abbrev jSGl:=(L (O (Q (S jSY jSG)) (Q (S jSG jSAM))))
abbrev jSJf:=(O (Q (S (K 6) jSL)) (Q (S jSL (K 7))))
abbrev jSJg:=(O (Q (S (K 4) jSG)) (Q (S jSG (K 6))))
abbrev jSA4:=(L (O (Q (A (S (S (V 3) (V 8)) jST) jSd)) (Q (A (S jSc (V 4)) jSd))))
abbrev jSEJ:=(L (Q (S jSA (A (S (S (A (A (S (C 800 0) (C 1452 2)) (C 400 3)) (C 800 4)) (C 400 5)) (C 775 7)) (C 400 12)))))
abbrev jSw:=(L (Q (S (V 7) jSZ)))
abbrev jSEK:=(B 2 jSGJ (B 3 jSBY jSAd))
abbrev jSGm:=(B 7 jSAZ jSGL)
abbrev jSCm:=(O (Q (S jSA (V 3))) (Q (S (V 3) (K 0))))
abbrev jSEL:=(Q (S (V 7) (K 32)))
abbrev jSBK:=(L (O (Q (S jSZ (V 7))) jSEL))
abbrev jSJh:=(B 7 jSn (B 8 jSAZ jSBZ))
abbrev jSJi:=(B 14 jSAR (B 15 jSAD jSb))
abbrev jSCn:=(O jSC8 (O (Q (S (D 7) (K 1))) (O (Q (D 4)) (O jSDA (O (Q (D 6)) (Q (S (V 6) (K 2))))))))
abbrev jSGn:=(Q (S (K 15) jSS))
abbrev jSGo:=(Q (S (K 1) jSa))
abbrev jSEM:=(L (Q (A jSM (K 8))))
abbrev jSJj:=(O (Q (S jSS (K 8))) (Q (A jSM (K 4))))
abbrev jSJk:=(A (S (S jSc (K 2)) (V 4)) jSd)
abbrev jSGp:=(L (O jSs (O (Q (A (S (V 3) (K 1)) jSd)) (Q jSJk))))
abbrev jSJl:=(O jSs (O (Q (S (S (K 1) jSd) (V 3))) (Q jSJk)))
abbrev jSEN:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 1294 0) (C 1452 2)) (C 363 3)) (C 888 4)) (C 443 5)) (C 4 6)) (C 726 7)) (C 363 12)) (C 41 13)) (C 363 20)))))
abbrev jSCo:=(A (V 5) jSJ)
abbrev jSEO:=(S jSCo (V 9))
abbrev jSAE:=(S jSEO jSS)
abbrev jSJm:=(O (Q (S jSBC jSAE)) (Q (S jSAE (K 0))))
abbrev jSx:=(S (S jSJ (V 9)) jSO)
abbrev jSJn:=(O (Q (S jSI jSx)) (Q (S jSx (K 0))))
abbrev jSCE:=(S jSS jSa)
abbrev jSJo:=(O (Q (S (K 12) jSCE)) (Q (S jSCE jSZ)))
abbrev jSJp:=(O (Q (S jSA (V 6))) (Q (S (V 6) (K 0))))
abbrev jSGq:=(Q (S (K 0) jSAE))
abbrev jSGr:=(Q (S jSAE jSZ))
abbrev jSGs:=(B 3 jSCA (B 4 jSAQ (B 5 jSBp jSn)))
abbrev jSEP:=(O (Q (A (A (S (S (V 11) (V 8)) jST) (V 6)) (V 4))) (Q (A (A (S (C 2 11) jST) (V 4)) (V 0))))
abbrev jSCp:=(L (Q jSS))
abbrev jSJq:=(A (S (S jSM (V 11)) (V 5)) jSU)
abbrev jSEQ:=(S (S (V 11) (V 7)) (V 24))
abbrev jSJr:=(S (S (A (V 11) (V 5)) (V 7)) jSU)
abbrev jSJs:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 1))))
abbrev jSq:=(S (M 3 jSD) jST)
abbrev jSCq:=(O (Q (S jSI jSq)) (Q (S jSq (K 0))))
abbrev jSBg:=(S (M 3 (S jSCo jSa)) jSAJ)
abbrev jSER:=(S (S jSEO (V 7)) jSS)
abbrev jSCr:=(O (Q (S jSF jSq)) (Q (S jSq jSI)))
abbrev jSCs:=(O (Q (S (K 0) jSq)) (Q (S jSq (K 2))))
abbrev jSCt:=(O (Q (S (K 2) jSq)) (Q (S jSq (K 4))))
abbrev jSGt:=(B 9 jSBZ jSj)
abbrev jSES:=(S (K 1) jSS)
abbrev jSET:=(L (Q (S jSA (A (A (S (S (S (A (A (S (S (C 2022304 0) (C 605536 1)) (C 1788864 2)) (C 692976 3)) (C 626336 4)) (C 251536 5)) (C 246528 6)) (C 643743 7)) (C 692976 12)) (C 159088 19)))))
abbrev jSBh:=(S jSAB jSS)
abbrev jSGu:=(L (O (Q (S (K 0) jSBh)) (Q (S jSBh (K 2)))))
abbrev jSEU:=(O (Q (S (K 0) jSD4)) (Q (S jSD4 (K 1))))
abbrev jSEV:=(O (Q (S (K 0) jSK)) (Q (S jSK (K 1))))
abbrev jSJt:=(O (Q (S (K 6) jSR)) (Q (S jSR (K 7))))
abbrev jSCF:=(O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 48))))
abbrev jSGv:=(O (Q (S (K 48) (V 7))) (Q (S (V 7) (K 64))))
abbrev jSJu:=(O (Q (S (K 40) jSD)) (Q (S jSD (K 42))))
abbrev jSGw:=(O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 80))))
abbrev jSJv:=(O (Q (S (K 80) (V 7))) (Q (S (V 7) (K 96))))
abbrev jSJw:=(O (Q (S (K 20) jSD)) (Q (S jSD (K 22))))
abbrev jSJx:=(O (Q (S (K 4) jSR)) (Q (S jSR (K 5))))
abbrev jSJy:=(O (Q (S (K 3) jSR)) (Q (S jSR (K 4))))
abbrev jSJz:=(O (Q (S (N (K 15)) jSB)) (Q (S jSB (N (K 14)))))
abbrev jSJ0:=(O (Q (S (K 13) jSR)) (Q (S jSR (K 14))))
abbrev jSJ1:=(O (Q (S jSA jSL)) (Q (S jSL (K 0))))
abbrev jSCu:=(O (Q (S jSAY jS1)) (Q (S jS1 jSI)))
abbrev jSJ2:=(O (Q (S (K 0) (V 1))) (Q (S (V 1) (K 1))))
abbrev jSEW:=(B 4 jSEK (B 6 jSEG (B 7 jSn jSAZ)))
abbrev jSA5:=(L (Q (A jSK jSQ)))
abbrev jSAb:=(L (Q (S (K 1) jSQ)))
abbrev jSJ3:=(B 19 (B 18 jSAC jSAr) (B 20 jSAs jSo))
abbrev jSJ4:=(S (S (S (V 9) (V 5)) jSJ) (K 1))
abbrev jSJ5:=(S (A (A jSO (V 5)) jSJ) (V 9))
abbrev jSJ6:=(O (Q jSEO) (Q (A (A (S (S jSO (V 5)) jSJ) (V 9)) (K 2))))
abbrev jSEX:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 55100 0) (C 54813 2)) (C 24900 3)) (C 20400 4)) (C 9100 5)) (C 4400 6)) (C 23200 7)) (C 11300 12)) (C 13600 18)))))
abbrev jSE:=(S jSEO jSC)
abbrev jSGx:=(L (O (Q (S jSF jSE)) (Q (S jSE (K 0)))))
abbrev jSy:=(S (S jSJ (V 9)) jSQ)
abbrev jSA6:=(L (O (Q (S (K 0) jSE)) (Q (S jSE (K 4)))))
abbrev jSGy:=(B 2 jSEA (B 3 jSAQ jSn))
abbrev jSJ7:=(B 6 (B 5 jSj jSV) (B 7 jSA5 jSAb))
abbrev jSBw:=(L (O (Q (D 7)) (Q (S (V 7) jSH))))
abbrev jSGz:=(S jSH (C 8 19))
abbrev jSCv:=(L (Q (A (A jSO jSG) jSC)))
abbrev jSJ8:=(B 4 jSJY (B 6 (B 5 jSBp jSn) jSGm))
abbrev jSEY:=(B 10 jSh jSb)
abbrev jSJ9:=(O jSFz (O (Q (D 11)) (Q (A (A (S jSO (V 11)) jSG) jSM))))
abbrev jSEZ:=(S (S (A (V 5) (V 11)) (V 7)) jSM)
abbrev jSKA:=(O (Q (S jSI jSEZ)) (Q (S jSEZ (K 0))))
abbrev jSKB:=(B 17 jSW (B 18 jSAC jSw))
abbrev jSG0:=(Q (S jSH jSZ))
abbrev jSEa:=(O (Q (S jSH (V 7))) (Q (S (V 7) jSAL)))
abbrev jSCG:=(S (V 7) jSA7)
abbrev jSKC:=(O (Q (S (S (S (V 7) (V 5)) jSJ) jSO)) (Q (S (S (A jSCo jSO) (V 7)) jSAu)))
abbrev jSKD:=(O (Q (S (S (S (A (V 7) jSAu) (V 5)) jSJ) jSO)) (Q (S (S (A jSCo jSO) (V 7)) (C 4 19))))
abbrev jSG1:=(L (O (Q (S (K 6) jSq)) (Q (S jSq (K 8)))))
abbrev jSG2:=(L (O (Q (S (K 4) jSq)) (Q (S jSq (K 6)))))
abbrev jSz:=(S (M 3 (S jSCo jSC)) jSAJ)
abbrev jSEb:=(O (Q (S jSF jSz)) (Q (S jSz (K 0))))
abbrev jSEc:=(O (Q (S (K 0) jSz)) (Q (S jSz (K 4))))
abbrev jSG3:=(L (O (Q (S jSBU jSz)) (Q (S jSz jSY))))
abbrev jS5:=(S (S (C 3 10) (C 3 13)) jSAJ)
abbrev jSEd:=(O (Q (S jSF jS5)) (Q (S jS5 jSI)))
abbrev jSEe:=(O (Q (S (K 0) jS5)) (Q (S jS5 (K 2))))
abbrev jSEf:=(O (Q (S jSI jS5)) (Q (S jS5 (K 0))))
abbrev jSEg:=(O (Q (S (K 4) jSz)) (Q (S jSz (K 8))))
abbrev jSCH:=(S (V 8) jSL)
abbrev jSCw:=(O (Q (S (K 0) jSCH)) (Q (S jSCH (K 2))))
abbrev jSKE:=(O (Q (S (K 12) jSE)) (Q (S jSE jSZ)))
abbrev jSEh:=(O (Q (S jSY jSz)) (Q (S jSz jSF)))
abbrev jSEi:=(S (C 3 3) jST)
abbrev jSG4:=(L (O (Q (S jSA jSEi)) (Q (S jSEi (K 0)))))
abbrev jSEj:=(O (Q (S jSAM jS5)) (Q (S jS5 jSF)))
abbrev jSKF:=(O (Q (S (K 14) jSy)) (Q (S jSy jSZ)))
abbrev jSEk:=(S (C 3 6) jSAJ)
abbrev jSG5:=(L (O (Q (S jSA jSEk)) (Q (S jSEk (K 0)))))
abbrev jSEl:=(O (Q (S (K 0) jSEk)) (Q (S jSEk (K 1))))
abbrev jSG6:=(L (O (Q (S (K 10) jSq)) (Q (S jSq (K 12)))))
abbrev jSG7:=(L (O (Q (S (K 8) jSq)) (Q (S jSq (K 10)))))
abbrev jSKG:=(O (Q (S (N (K 36)) jSz)) (Q (S jSz (N (K 32)))))
abbrev jSG8:=(L (O (Q (S (K 12) jSq)) (Q (S jSq (K 14)))))
abbrev jSKH:=(B 7 jSAZ (B 8 jSBZ jSj))
abbrev jSKI:=(B 6 jSGs (B 9 jSKH (B 11 (B 10 jSV jSb) (B 12 jSA5 jSAb))))
abbrev jSEm:=(L (Q (S jSA (A (A (S (A (S (S (S (A (A (S (S (C 18302038941 0) (C 9437893904 1)) (C 15299719616 2)) (C 4718946952 3)) (C 8136035797 4)) (C 3417088845 5)) (C 3172846107 6)) (C 4718946952 7)) (C 241933251 8)) (C 241933251 14)) (C 4718946952 12)) (C 569129893 17)))))
abbrev jSCI:=(O (Q (S jSI jSCH)) (Q (S jSCH (K 0))))
abbrev jSG9:=(B 9 jSj jSV)
abbrev jSKJ:=(B 5 jSBa (B 7 jSD5 jSJJ))
abbrev jSCx:=(B 11 jSb jSA5)
abbrev jSKK:=(B 13 jSCa (B 14 jSAb jSBM))
abbrev jSHA:=(L (O (Q (S jSH (V 7))) (O (Q jSCG) (Q (S jSN (V 7))))))
abbrev jSHB:=(Q (A (S jSN (V 7)) jSH))
abbrev jSKL:=(O (Q (S (K 0) (S (C 3 4) jST))) (Q (S (S (C 3 4) jST) (K 1))))
abbrev jSCJ:=(S (V 3) jSAL)
abbrev jSKM:=(O (Q (S jSA jSCJ)) (Q (S jSCJ (K 0))))
abbrev jSKN:=(O (Q (S (K 0) jSCG)) (Q (S jSCG jSZ)))
abbrev jSKO:=(O (Q (S (K 20) jSE)) (Q (S jSE (K 24))))
abbrev jSHC:=(L (O (Q (S (K 0) jSEi)) (Q (S jSEi (K 1)))))
abbrev jSKP:=(O (Q (S jSAY jSB)) (Q (S jSB jSI)))
abbrev jSEn:=(L (Q (A jSO jSC)))
abbrev jSEo:=(L (Q (S jSA (A (A (A (S (A (S (S (S (A (A (S (C 5831375680 0) (C 5620137451 2)) (C 2617931920 3)) (C 1993901250 4)) (C 700403130 5)) (C 1517298430 6)) (C 1272229840 7)) (C 357210430 8)) (C 357210430 14)) (C 1293498120 12)) (C 331108450 17)) (C 1324433800 18)))))
abbrev jSKQ:=(O (Q (S jSA jSO)) (Q (S jSO (K 0))))
abbrev jSEp:=(L (Q (S (K 3) jSS)))
abbrev jSHD:=(Q (A jSM jSS))
abbrev jSEq:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 29200 0) (C 36542 2)) (C 16200 3)) (C 16200 4)) (C 7400 5)) (C 2800 6)) (C 15425 7)) (C 4400 12)) (C 2200 13)) (C 11800 20)))))
abbrev jSHE:=(L (O (Q (S (K 0) jSx)) (Q (S jSx (K 2)))))
abbrev jSKR:=(O (Q (S (K 4) jSAE)) (Q (S jSAE (K 8))))
abbrev jSKS:=(O (Q (S jSA jSCD)) (Q (S jSCD (K 0))))
abbrev jSHF:=(O jSGq (Q (S jSAE (K 4))))
abbrev jSKT:=(O (Q (S (K 8) jSAE)) (Q (S jSAE (K 12))))
abbrev jSEr:=(S (A (V 5) (V 11)) jSU)
abbrev jSEs:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 88552400 0) (C 99711623 2)) (C 32565225 3)) (C 49841075 4)) (C 20724950 5)) (C 17857075 6)) (C 31702950 7)) (C 29116125 12)) (C 1074725 17)) (C 3449100 18)))))
abbrev jSHG:=(L (P (F jSH (C 4 19)) (F (C 4 19) jSH)))
abbrev jSEt:=(L (Q (S jSA (A (S (S (S (A (A (S (C 46176 0) (C 48400 2)) (C 7900 3)) (C 32100 4)) (C 14381 5)) (C 6676 6)) (C 17719 7)) (C 17719 12)))))
abbrev jNB:=(B 52 (B 26 (B 13 (B 6 (B 3 (B 1 jSV (B 2 (L (Q (A (D 7) jSL))) jSAW)) (B 4 jSBL (B 5 jSC0 (L (Q (A (D 11) jSL)))))) (B 9 (B 7 jSBi (B 8 jSBy jSAv)) (B 11 (B 10 jSW (L (Q (S jSFB jSC)))) (B 12 (L (Q jSDO)) jSCK)))) (B 19 (B 16 (B 14 jSBk (B 15 jSCL jSCa)) (B 17 jSh (B 18 jSCM jSBN))) (B 22 (B 20 (L (O (Q jSCY) (Q (A (S (A (S (D 1) (V 5)) jST) jSt) jS6)))) (B 21 (L (Q (A jSCP jSC))) (L (Q (A jSCQ jSAw))))) (B 24 (B 23 (L (Q (S jSCR jSAw))) (L jSHL)) (B 25 (L jSHN) jSDP))))) (B 39 (B 32 (B 29 (B 27 jSDQ (B 28 (L (Q (A jSHO (C 3 11)))) (L (O (Q (S (V 9) jSQ)) (Q (A (S jSF (V 9)) jSQ)))))) (B 30 (L (Q (A (A (S (A (S (S (A (A (S (C 10 0) (C 6 1)) (C 3 3)) jSAU) (C 6 5)) (C 11 6)) (C 49 7)) (C 21 8)) jSl) (C 9 11)))) (B 31 (L (O (Q (D 14)) (O (Q jSCb) (Q (S jSQ (K 1)))))) (L (Q (A (A (A (S (S (D 3) jSl) jSG) (V 5)) jSt) jSK)))))) (B 35 (B 33 (L (Q (S (S (S (A (A (V 3) jSJ) jSM) (V 5)) jSQ) (V 9)))) (B 34 (L (Q jSCz)) (L (O (Q (A (S (V 25) jSO) jSY)) (Q (S (S jSO (V 25)) (K 0))))))) (B 37 (B 36 (L (O (Q (S jSY jSHP)) (Q (S jSHP (K 0))))) (L (O (Q (S jSY jSHQ)) (Q (S jSHQ (K 0)))))) (B 38 (L (Q (S (K 4) jSa))) (L (Q (S (K 4) (V 24)))))))) (B 45 (B 42 (B 40 (L (Q (S (K 4) (V 25)))) (B 41 (L (O (Q (D 24)) (Q (S (V 24) (K 4))))) (L (Q (A jSDR jSa))))) (B 43 (L jSHR) (B 44 (L (Q jSHS)) (L (O (Q (S (K 0) (A jSAe jSAJ))) (Q (S (A jSAe jSAJ) (K 4)))))))) (B 48 (B 46 (L (O (Q (S (K 0) jSHT)) (Q (S jSHT (K 8))))) (B 47 (L jSHU) (L (Q (A jSCN jSH))))) (B 50 (B 49 (L (Q (A jSCO (C 3 15)))) (L jSHV)) (B 51 (L (O jSs (O (Q jSEx) (Q (S (S (D 2) jSK) jSQ))))) (L jSHW))))))) (B 78 (B 65 (B 58 (B 55 (B 53 (L jSHX) (B 54 (L jSHY) (L (O jSBm (Q (D 18)))))) (B 56 (L jSHZ) (B 57 jSCS (L jSHc)))) (B 61 (B 59 (L jSHe) (B 60 (L jSDS) (L (O jSA9 jSC8)))) (B 63 (B 62 (L jSHg) (L jSCW)) (B 64 jSE5 (L (O (Q jSDC) (O jSA9 (O jSAV (Q (S jSDO (K 1))))))))))) (B 71 (B 68 (B 66 (L jSCX) (B 67 jSBP jSAv)) (B 69 jSDP (B 70 jSDQ (L jSHh)))) (B 74 (B 72 (L jSHi) (B 73 (L jSHj) jSFA)) (B 76 (B 75 (L jSHl) (L (O (Q jSFC) jSHm))) (B 77 (L (Q (A (S (A (A (S (A (S (A (S (C 2 0) (C 2 1)) (C 1 2)) (C 1 3)) (C 1 4)) (C 1 6)) (C 8 7)) (C 2 9)) (C 1 10)) (C 1 22)))) (L (Q jSHn))))))) (B 91 (B 84 (B 81 (B 79 (L (Q (A jSHo (C 24 11)))) (B 80 (L (Q jSHp)) jSAx)) (B 82 jSBR (B 83 (L (Q (V 25))) (L (Q (S (K 4) (V 25))))))) (B 87 (B 85 (L (Q (A jSDR jSa))) (B 86 (L jSHR) (L (Q jSHS)))) (B 89 (B 88 (L (T (A (A (A (S (A (S (A (S (C 118 0) (C 74 1)) (C 20 3)) (C 54 5)) (C 1392 7)) (C 1180 8)) (C 1888 9)) (C 1888 11)) (C 19 22)) (K 0))) (L jSHq)) (B 90 (L jSHr) (L jSDT))))) (B 98 (B 94 (B 92 (L jSHs) (B 93 (L jSHt) jSAX)) (B 96 (B 95 (L (O (Q (S (K 4) jSBS)) (Q (S jSBS (K 8))))) (L (O (Q (S jSI (S (S (V 1) (V 5)) (V 0)))) (Q (S (S (S (V 1) (V 5)) (V 0)) (K 0)))))) (B 97 (L (O (Q (S jSI (S jSg jSBQ))) (Q (S (S jSg jSBQ) (K 0))))) (L jSHu)))) (B 101 (B 99 (L (O (Q (S jSY jSHv)) (Q (S jSHv (K 0))))) (B 100 (L jSHw) (L (O (Q (S jSI (S (V 0) jSN))) (Q (S (S (V 0) jSN) (K 0))))))) (B 103 (B 102 (L jSHy) (L (O (Q (S jSF (S jSP jSM))) (Q (S (S jSP jSM) (K 0)))))) (B 104 (L jSHz) (L jSH0))))))))
abbrev jNC:=(B 57 (B 28 (B 14 (B 7 (B 3 (B 1 jSBL (B 2 jSBi jSBy)) (B 5 (B 4 jSAv jSW) (B 6 (L (Q (S jSFB jSC))) (L (Q jSDO))))) (B 10 (B 8 jSBk (B 9 jSCL (L (O (Q (D 13)) (Q (D 9)))))) (B 12 (B 11 (L (O jSs jSH1)) jSBN) (B 13 (L (Q (A jSCP jSC))) (L (Q (A jSCQ jSAw))))))) (B 21 (B 17 (B 15 (L (Q (S jSCR jSAw))) (B 16 (L jSHL) jSDP)) (B 19 (B 18 jSDQ jSCS) (B 20 (L (Q (A jSHO (C 3 11)))) (L (O (Q (S (A (A jSF (V 0)) jSd) jSN)) (Q (A (S (D 0) jSd) jSN))))))) (B 24 (B 22 (L (O (Q (A (S (K 0) jSQ) (V 9))) (Q (S jSBA (K 8))))) (B 23 jSBx (L (Q (A (D 7) jSL))))) (B 26 (B 25 jSAW jSCK) (B 27 jSCa jSh))))) (B 42 (B 35 (B 31 (B 29 jSCM (B 30 (L jSHU) (L (Q (A jSCN jSH))))) (B 33 (B 32 (L (Q (A jSCO (C 3 15)))) (L jSHV)) (B 34 (L jSHW) (L jSHX)))) (B 38 (B 36 (L jSHY) (B 37 (L (O jSBm (Q (D 18)))) (L jSHZ))) (B 40 (B 39 (L jSC6) (L jSHc)) (B 41 (L jSHe) (L (O (Q (D 14)) (O (Q (D 13)) jSCU))))))) (B 49 (B 45 (B 43 (L jSHg) (B 44 (L jSC9) (L jSCW))) (B 47 (B 46 jSE5 (L jSCX)) (B 48 jSBP jSV))) (B 53 (B 51 (B 50 jSAv (L jSHN)) (B 52 jSDP jSDQ)) (B 55 (B 54 (L jSHh) (L jSHi)) (B 56 (L jSHj) (L (O (Q jSCY) (Q (S (S (S (A jS6 jST) (V 5)) jSt) (V 1))))))))))) (B 85 (B 71 (B 64 (B 60 (B 58 (L jSHl) (B 59 (L (Q (S jSL (V 11)))) (L (O (Q jSFC) jSHm)))) (B 62 (B 61 (L (Q (A (A (S (A (S (A (A (S (C 7 0) (C 9 2)) jSc) (C 3 4)) jSd) (C 24 7)) (C 8 8)) (C 1 10)) (C 2 11)))) (L (Q jSHn))) (B 63 (L (Q (A jSHo (C 24 11)))) (L (Q jSHp))))) (B 67 (B 65 (L (T (A (A (S (A (S (A (S (C 9 0) (C 12 2)) jSc) (C 12 4)) (C 8 5)) (C 12 6)) (C 40 7)) (C 144 11)) (K 0))) (B 66 (L (O (Q (S jSA jSBT)) (Q (S jSBT (K 0))))) (L jSHJ))) (B 69 (B 68 (L jSHq) (L (O (Q (S jSA (S (V 2) (V 0)))) (Q (S (S (V 2) (V 0)) (K 0)))))) (B 70 (L (O (Q (S jSA jSBz)) (Q (S jSBz (K 0))))) (L jSHz))))) (B 78 (B 74 (B 72 (L jSHr) (B 73 (L jSHs) (L (O (Q (S jSF (S jSBA jSM))) (Q (S (S jSBA jSM) (K 0))))))) (B 76 (B 75 (L jSDL) (L jSH2)) (B 77 (L (O (Q (S jSA jSDW)) (Q (S jSDW (K 0))))) (L (O (Q (S jSA jSH3)) (Q (S jSH3 (K 0)))))))) (B 81 (B 79 (L jSHw) (B 80 (L (O (Q (S jSA jSDX)) (Q (S jSDX (K 0))))) (L jSHu))) (B 83 (B 82 (L (O (Q (S jSA (S (V 4) jSM))) (Q (S (S (V 4) jSM) (K 0))))) (L (O (Q (S (K 0) jSDV)) (Q (S jSDV (K 4)))))) (B 84 (L jSHt) (L (O jSE6 jSDD))))))) (B 99 (B 92 (B 88 (B 86 (L (O (Q (S (K 0) jSBS)) (Q (S jSBS (K 4))))) (B 87 (L (O (Q (S jSY jSBA)) (Q (S jSBA (K 0))))) (L (O (Q (S (K 0) jSDY)) (Q (S jSDY (K 4))))))) (B 90 (B 89 (L (O (Q (S jSF jSBS)) (Q (S jSBS (K 0))))) jSFD) (B 91 (L (O (Q jSDa) jSFE)) (L (O (Q (S jSF (S jSN jSBQ))) (Q (S (S jSN jSBQ) (K 0)))))))) (B 95 (B 93 (L (O (Q (S jSY (S jSAe jSAU))) (Q (S (S jSAe jSAU) jSF)))) (B 94 (L (O (Q (S (K 0) jSBz)) (Q (S jSBz (K 1))))) (L jSHy))) (B 97 (B 96 (L (O (Q (S (K 0) (S (C 2 0) (C 3 17)))) (Q (S (S (C 2 0) (C 3 17)) (K 4))))) (L (O (Q (S jSI (S jSk (C 3 0)))) (Q (S (S jSk (C 3 0)) (K 0)))))) (B 98 (L (O (Q (S jSF jSH4)) (Q (S jSH4 (K 0))))) (L (O (Q (S (K 0) (S jS0 (C 2 20)))) (Q (S (S jS0 (C 2 20)) (K 2))))))))) (B 106 (B 102 (B 100 (L (O (Q (S jSA (A (V 0) jSr))) (Q (S (A (V 0) jSr) (K 0))))) (B 101 (L (O (Q (S jSF jSH5)) (Q (S jSH5 (K 0))))) (L (O (Q (S jSA jSAf)) (Q (S jSAf (K 0))))))) (B 104 (B 103 (L (O (Q (S jSF jSDY)) (Q (S jSDY (K 0))))) (L (O (Q (S jSF jSAe)) (Q (S jSAe (K 0)))))) (B 105 (L (O (Q (S jSF (A (M 2 jSDZ) jSAw))) (Q (S (A (M 2 jSDZ) jSAw) (K 0))))) (L (O (Q (S jSA (S (V 0) jSc))) (Q (S (S (V 0) jSc) (K 0)))))))) (B 110 (B 108 (B 107 (L (O (Q (S jSY (A jSP jSA8))) (Q (S (A jSP jSA8) (K 0))))) (L (O (Q (S jSA (S (C 2 0) (C 3 3)))) (Q (S (S (C 2 0) (C 3 3)) (K 0)))))) (B 109 (L (O (Q (S jSI jSB0)) (Q (S jSB0 (K 0))))) (L jSH0))) (B 112 (B 111 (L jSH6) (L (O (Q (S jSI jSBz)) (Q (S jSBz jSA))))) (B 113 (L (O (Q (S (K 8) jSBS)) (Q (S jSBS (K 12))))) (L (O (Q (S jSF (A jSDW jSd))) (Q (S (A jSDW jSd) (K 0))))))))))))
abbrev jND:=(B 80 (B 40 (B 20 (B 10 (B 5 (B 2 (B 1 jSBx (L (Q (A (D 7) jSH)))) (B 3 jS7 (B 4 jSBL jSC0))) (B 7 (B 6 (L (Q (V 3))) jSBi) (B 8 jSBy (B 9 jSAv jS8)))) (B 15 (B 12 (B 11 (L (Q (S jSDb jSN))) (L (Q jSDc))) (B 13 jSCK (B 14 jSBk jSCL))) (B 17 (B 16 jSW jSAd) (B 18 jSh (B 19 jSCM (L (O jSs jSH1))))))) (B 30 (B 25 (B 22 (B 21 jSBN (L (O (Q jSCY) (Q (A (S (A (S (D 1) (V 5)) jST) jS6) jSAw))))) (B 23 (L (Q (A jSCO (C 3 17)))) (B 24 (L (Q (A jSCP jSN))) (L jSH7)))) (B 27 (B 26 (L (Q (A jSCQ jSAu))) (L (Q (S jSCR jSAu)))) (B 28 (L jSH8) (B 29 (L jSH9) (L (Q jSFF)))))) (B 35 (B 32 (B 31 (L jSIA) (L jSIB)) (B 33 jSDd (B 34 (L (O jSDG (Q jSG))) (L jSIC)))) (B 37 (B 36 (L (Q jSID)) jSCS) (B 38 (L jSIE) (B 39 (L (Q (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 7 1)) (V 2)) (C 4 3)) (C 9 4)) (C 7 5)) jSd) (C 39 7)) (C 6 8)) (C 10 9)) (C 5 13)))) (L (Q jSIF)))))))) (B 60 (B 50 (B 45 (B 42 (B 41 (L (Q (A (A (S (A (S (A (A (S (C 11 0) (C 16 2)) (C 4 3)) (C 8 4)) jSd) (C 40 7)) (C 4 8)) (C 8 9)) (C 4 13)))) (L (Q jSIG))) (B 43 jSAx (B 44 jSDe (L (Q jSIH))))) (B 47 (B 46 jSBR (L jSFG)) (B 48 (L (Q jSX)) (B 49 jSDf (L (O (Q (S (V 9) jSC)) (Q (A (S jSI (V 9)) jSC)))))))) (B 55 (B 52 (B 51 (L jSC6) (L (O jSs (Q (A jSA (V 2)))))) (B 53 (L jSII) (B 54 (L (O (Q (D 4)) (Q (A jSA (V 4))))) (L (O (Q (S (S jSF (V 0)) jSd)) (Q (A (V 0) jSd))))))) (B 57 (B 56 (L (O (Q jSIJ) jSIK)) (L jSIL)) (B 58 (L (O jSIM (Q jSIN))) (B 59 (L (O (Q (S (K 2) (V 4))) (Q (A jSAY (V 4))))) (L jSIO)))))) (B 70 (B 65 (B 62 (B 61 (L (O (Q (S (A (S (A (S jSF jSJ) jSK) jSS) (V 24)) jSX)) (Q (A (S (A jSP jSS) (V 24)) jSX)))) (L (O (Q jSIP) (Q jSIQ)))) (B 63 (L (O jSFH (Q (A jSAM (V 4))))) (B 64 (L (O (Q (A (S (K 8) (V 0)) jSd)) (Q (S (A jSBU (V 0)) jSd)))) (L (O (Q (A (S (K 4) (V 0)) jSc)) (Q (S (A jSY (V 0)) jSc))))))) (B 67 (B 66 (L (O (Q (S (A (S (S (A (A (S (C (-4) 9) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)) (Q (A (S (A (A (S (S (A (A jSF (C 4 9)) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)))) (L jSIS)) (B 68 (L (O (Q (A (D 2) (K 1))) (Q (S (V 2) (K 2))))) (B 69 (L (O (Q (A (N jSP) (K 4))) jSFE)) (L (O (Q (A (N (A jSDh (C (-2) 19))) jSF)) (Q (S (A jSDh (C (-2) 19)) (K 0))))))))) (B 75 (B 72 (B 71 (L (O (Q (A (N (A jSDh (C (-2) 22))) jSF)) (Q (S (A jSDh (C (-2) 22)) (K 0))))) (L (O jSBO (O (Q jSCb) (Q (S jSC (K 1))))))) (B 73 (L (O (Q (A (N jSIT) jSF)) (Q (S jSIT (K 0))))) (B 74 (L (O (Q (A (N jSIU) jSF)) (Q (S jSIU (K 0))))) (L (O (Q (A (N jSDi) jSF)) (Q (S jSDi (K 0)))))))) (B 77 (B 76 (L (O (Q (A (N jSDi) (K 0))) (Q (S jSDi (K 4))))) (L (Q jSCz))) (B 78 (L jSDS) (B 79 (L (O (Q jSDC) (O jSA9 (O jSBm (Q (S jSDc (K 1))))))) (L (O (Q (A (S (V 31) jSU) (K 4))) (Q (S (S jSU (V 31)) (K 8)))))))))))) (B 120 (B 100 (B 90 (B 85 (B 82 (B 81 (L (O (Q (S (K 0) jSIV)) (Q (S jSIV (K 4))))) (L (Q (S (K 2) (V 29))))) (B 83 (L (Q (S (K 2) (V 30)))) (B 84 (L (Q (S (K 2) (V 31)))) (L (O (Q (D 31)) (Q (S (V 31) (K 2)))))))) (B 87 (B 86 (L (Q (V 29))) (L (Q (V 30)))) (B 88 (L (Q (V 31))) (B 89 (L jSCX) (L (O (Q (S (K 1) (V 3))) (O (Q (S (V 3) (K 3))) (Q (D 6))))))))) (B 95 (B 92 (B 91 (L (O (Q (S jSDb (C 3 17))) (P (Q (S (S (S (S (A (V 5) jS6) jSN) (V 7)) (V 3)) jSl)) (Q (A (A (A (A (S (D 5) jS6) jSN) (V 7)) (V 3)) jSl))))) (L jSIW)) (B 93 (L (Q (A jSCN jSO))) (B 94 jSIX (L jSIY)))) (B 97 (B 96 (L jSIZ) jSIa) (B 98 (L jSIc) (B 99 (L jSC9) (L jSCW)))))) (B 110 (B 105 (B 102 (B 101 (L (O jSAV (Q (D 9)))) jSBP) (B 103 jSV (B 104 jSAv (L (Q jSFF))))) (B 107 (B 106 jSDd (L (O jSE4 (Q jSM)))) (B 108 (L jSId) (B 109 (L (Q (S jSH (V 11)))) (L (O jSAV (Q (S (A (S (A (A (V 3) jS0) jS3) (V 7)) jSH) jSN)))))))) (B 115 (B 112 (B 111 (L (O (Q jSFJ) jSIe)) (L (Q (A jSDj jSa)))) (B 113 jSAx (B 114 jSDe jSBR))) (B 117 (B 116 (L jSFG) (L (Q (V 25)))) (B 118 (L (Q (S (K 2) (V 25)))) (B 119 (L (Q jSX)) jSDf)))))) (B 140 (B 130 (B 125 (B 122 (B 121 (L (T (A (A (S (A (S (S (A (A (S (C 23 0) (C 17 1)) (C 21 3)) (C 90 4)) (C 51 5)) (C 7 6)) (C 138 7)) (C 72 8)) (C 161 9)) (C 10 13)) (K 0))) (L (O (Q (S jSI (S (V 0) (C 2 22)))) (Q (S (S (V 0) (C 2 22)) (K 0)))))) (B 123 (L (O (Q (S jSI jSDk)) (Q (S jSDk (K 0))))) (B 124 (L (O (Q (S jSF (S jSDl jS3))) (Q (S (S jSDl jS3) (K 0))))) (L (O (Q (S (K 0) jSAy)) (Q (S jSAy (K 4)))))))) (B 127 (B 126 (L (O (Q (S jSI jSDm)) (Q (S jSDm (K 0))))) (L (O (Q (S (K 0) jSDn)) (Q (S jSDn (K 4)))))) (B 128 (L (O (Q (S (K 0) jSBV)) (Q (S jSBV (K 4))))) (B 129 (L jSDo) (L (O (Q (S jSI (S (V 0) jS3))) (Q (S (S (V 0) jS3) (K 0))))))))) (B 135 (B 132 (B 131 (L (O (Q (S jSF jSAy)) (Q (S jSAy (K 0))))) (L jSDp)) (B 133 (L (O (Q (S jSF jSDm)) (Q (S jSDm jSI)))) (B 134 (L (O (Q (S jSF jSDq)) (Q (S jSDq (K 0))))) (L (O (Q (S jSF (A (S jS3 jSG) jSX))) (Q (S (A (S jS3 jSG) jSX) (K 0)))))))) (B 137 (B 136 (L (O (Q (S (K 4) jSDn)) (Q (S jSDn (K 8))))) (L (O (Q jSDr) (Q (S jSX (K 2)))))) (B 138 (L (O (Q (S jSF jSDk)) (Q (S jSDk jSI)))) (B 139 jSFL (L (O (Q (S (K 4) jSBV)) (Q (S jSBV (K 8)))))))))) (B 150 (B 145 (B 142 (B 141 (L (O (Q (S (K 0) jSDq)) (Q (S jSDq (K 4))))) (L (O (Q (S (K 2) (S (V 0) (C 4 13)))) (Q (S (S (V 0) (C 4 13)) (K 4)))))) (B 143 (L (O (Q (S (K 8) jSBV)) (Q (S jSBV (K 12))))) (B 144 (L jSIf) (L (O (Q (S jSI (S (C 2 22) (V 0)))) (Q (S (S (C 2 22) (V 0)) (K 0)))))))) (B 147 (B 146 (L (O (Q (S jSF jSBV)) (Q (S jSBV (K 0))))) (L (O (Q (S (K 0) (S jSBQ (M 3 jSAe)))) (Q (S (S jSBQ (M 3 jSAe)) (K 4)))))) (B 148 (L jSDM) (B 149 (L (O (Q (S jSY jSAy)) (Q (S jSAy jSF)))) (L jSCd))))) (B 155 (B 152 (B 151 jSBW (L (O (Q (S (K 0) (M 2 (S (V 0) jSG)))) (Q (S (M 2 (S (V 0) jSG)) (K 4)))))) (B 153 jSAF (B 154 (L jSIg) (L (O (Q (S jSZ jSIh)) (Q (S jSIh (K 20)))))))) (B 157 (B 156 (L (O (Q (S (K 4) jSAy)) (Q (S jSAy (K 8))))) (L (O (Q (S (K 8) jSCc)) (Q (S jSCc (K 12)))))) (B 158 (L jSIi) (B 159 (L (O (Q (S (K 8) jSAy)) (Q (S jSAy (K 12))))) (L jSDL)))))))))
abbrev jNE:=(B 70 (B 35 (B 17 (B 8 (B 4 jSIj (B 6 jSFO (B 7 jSAc jSEu))) (B 12 (B 10 (B 9 (L (Q jSBj)) (L (Q jSDs))) (B 11 (L (Q (S (C 2 28) jSH))) (L (Q (S (A jSH (K 1)) (C 2 28)))))) (B 14 (B 13 (L (Q jSC7)) jSBk) (B 15 (L jSFP) (B 16 (L jSFQ) (L jSFR)))))) (B 26 (B 21 (B 19 (B 18 jSBM jSAd) (B 20 jSBN jSC3)) (B 23 (B 22 (L (Q jSFS)) (L jSFT)) (B 24 (L jSIl) (B 25 jSCZ (L jSFU))))) (B 30 (B 28 (B 27 jSFV jSC4) (B 29 jSFW (L jSFX))) (B 32 (B 31 jSFY jSFZ) (B 33 jSBR (B 34 jSAx (L jSFa))))))) (B 52 (B 43 (B 39 (B 37 (B 36 (L jSFb) (L jSFc)) (B 38 jSFd jSBL)) (B 41 (B 40 (L (Q jSFe)) jSDI) (B 42 (L jSFf) (L jSFg)))) (B 47 (B 45 (B 44 (L jSFh) (L jSFi)) (B 46 (L jSC5) (L jSFj))) (B 49 (B 48 (L jSDF) (L jSDH)) (B 50 jSFk (B 51 (L jSFl) jSFn))))) (B 61 (B 56 (B 54 (B 53 jSFo jSh) (B 55 (L jSDE) (L jSFp))) (B 58 (B 57 (L (Q jSFq)) jSV) (B 59 jSBP (B 60 (L (Q jSCe)) (L (Q jSBB)))))) (B 65 (B 63 (B 62 (L jSFr) (L jSFs)) (B 64 (L (Q (S (K 8) (V 27)))) (L (Q (V 27))))) (B 67 (B 66 (L jSIq) (L (Q jSFt))) (B 68 (L (Q jSFu)) (B 69 (L (Q (A (A (A (A (S (A (S (A (S (S (A (A (S (S (C 15 0) (C 8 1)) (C 11 2)) (V 3)) (C 13 4)) (V 5)) (V 6)) (C 66 7)) (C 21 8)) (C 11 25)) (C 6 10)) (C 38 11)) (C 2 12)) (C 7 29)) jSX))) (L (Q jSFv))))))))) (B 105 (B 87 (B 78 (B 74 (B 72 (B 71 (L jSFw) (L (Q (V 30)))) (B 73 (L jSFx) (L jSFy))) (B 76 (B 75 (L (O (Q (A (A (V 29) jSO) (K 1))) (Q jSIr))) (L (Q (S jSA (A (A (A (A (S (A (A (S (A (A (A (S (S (C 98 0) (C 35 1)) (C 113 2)) (C 45 3)) (C 56 4)) (C 25 5)) (C 45 6)) (C 392 7)) (C 106 25)) (C 59 10)) (C 42 11)) (C 28 12)) (C 60 29)) (C 9 26)))))) (B 77 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) (K 8))))) (L (O (Q jSDa) jSFE))))) (B 82 (B 80 (B 79 (L jSF0) (L jSDo)) (B 81 (L jSDu) (L (O (Q jSDr) (Q (S jSX jSZ)))))) (B 84 (B 83 jSF1 jSF2) (B 85 (L (O (Q (S jSI jSAN)) (Q (S jSAN (K 0))))) (B 86 (L (O (Q (S jSA jSM)) (Q (S jSM (K 0))))) jSAq))))) (B 96 (B 91 (B 89 (B 88 (L jSH6) (L jSIs)) (B 90 (L jSCd) (L jSIt))) (B 93 (B 92 (L jSDM) jSAO) (B 94 jSf (B 95 (L jSIu) (L jSB3))))) (B 100 (B 98 (B 97 (L (O (Q (S (K 0) jSN)) (Q (S jSN (K 1))))) jSAG) (B 99 (L jSIv) (L jSIw))) (B 102 (B 101 (L jSF4) (L (O (Q (S jSA (V 0))) (Q (S (V 0) (K 0)))))) (B 103 (L jSIx) (B 104 (L (O (Q (S (K 0) jSDv)) (Q (S jSDv (K 1))))) jSF5)))))) (B 122 (B 113 (B 109 (B 107 (B 106 (L (O (Q (S (K 0) (A (C 2 12) jSAL))) (Q (S (A (C 2 12) jSAL) (K 1))))) (L (O (Q (S (K 0) (A jSH jSK))) (Q (S (A jSH jSK) (K 1)))))) (B 108 (L (O (Q (S jSY jSP)) jSF3)) jSi)) (B 111 (B 110 (L (O (Q (S jSBC jSX)) (Q (S jSX (K 0))))) (L jSF6)) (B 112 jSF7 (L jSIy)))) (B 117 (B 115 (B 114 (L jSIz) (L jSI0)) (B 116 jSF8 (L (O (Q (S (K 2) jSBB)) (Q (S jSBB (K 4))))))) (B 119 (B 118 (L jSDT) jSm) (B 120 (L (O (Q (S jSF jSAf)) (Q (S jSAf jSI)))) (B 121 (L (O (Q (S jSAY jSB4)) (Q (S jSB4 jSI)))) (L (O (Q (S jSAM jSAf)) (Q (S jSAf jSF))))))))) (B 131 (B 126 (B 124 (B 123 (L jSI1) (L (O (Q (S jSI jSJ)) (Q (S jSJ jSA))))) (B 125 (L jSDp) jSF9)) (B 128 (B 127 (L jSDJ) (L jSI2)) (B 129 (L (O (Q (S (K 1) jSB2)) (Q (S jSB2 (K 2))))) (B 130 (L (O (Q (S (K 1) jSDv)) (Q (S jSDv (K 2))))) (L (O jSCT (O jSBO (O (Q (S (K 2) jSBl)) (Q (S jSBl (K 4))))))))))) (B 135 (B 133 (B 132 (L jSDx) (L (O (Q (S (K 0) jSDs)) (Q (S jSDs (K 2)))))) (B 134 (L (O (Q (S jSI (A jSg jSl))) (Q (S (A jSg jSl) jSA)))) jSGA)) (B 137 (B 136 (L (O (Q (S jSA jSB2)) (Q (S jSB2 (K 0))))) (L (O (Q (S (K 2) jSAN)) (Q (S jSAN (K 4)))))) (B 138 (L (O (Q (S (K 4) jSAN)) (Q (S jSAN (K 6))))) (B 139 (L (O (Q (S (K 4) jSg)) (Q (S jSg (K 6))))) (L jSI3)))))))))
abbrev jNF:=(B 73 (B 36 (B 18 (B 9 (B 4 jSIj (B 6 jSFO jSI4)) (B 13 jSI5 (B 15 (B 14 (L jSFP) (L jSFQ)) (B 16 (L jSFR) (B 17 jSBM jSAd))))) (B 27 (B 22 (B 20 (B 19 jSBN jSC3) (B 21 (L (Q jSFS)) (L jSFT))) (B 24 (B 23 jSCZ (L jSFU)) (B 25 jSFV (B 26 jSC4 jSFW)))) (B 31 (B 29 (B 28 (L jSFX) jSFY) (B 30 jSFZ jSBR)) (B 33 (B 32 jSAx (L jSFa)) (B 34 (L jSFb) (B 35 (L jSFc) jSFd)))))) (B 54 (B 45 (B 40 (B 38 (B 37 jSBL (L (Q jSFe))) (B 39 jSDI (L jSFf))) (B 42 (B 41 (L jSFg) (L jSFh)) (B 43 (L jSFi) (B 44 (L jSC5) (L jSFj))))) (B 49 (B 47 (B 46 (L jSDF) (L jSDH)) (B 48 jSFk (L jSFl))) (B 51 (B 50 jSFn jSFo) (B 52 jSh (B 53 (L jSDE) (L jSFp)))))) (B 63 (B 58 (B 56 (B 55 (L (Q jSFq)) jSV) (B 57 jSBP (L (O jSA9 (O (Q (A jSA (V 3))) (Q jSI6)))))) (B 60 (B 59 (L (O jSA9 (O jSBO (Q jSI6)))) (L (Q jSCe))) (B 61 (L (Q jSBB)) (B 62 (L jSFr) (L jSFs))))) (B 68 (B 65 (B 64 (L (Q (S jSZ (V 27)))) (L jSIq)) (B 66 (L (Q jSFt)) (B 67 (L (Q jSFu)) (L (O jSA9 (O (Q (D 3)) (O jSE7 (O (Q (A (V 0) (K 1))) (O (Q (S (D 0) (K 3))) (Q jSJ)))))))))) (B 70 (B 69 (L (Q jSI7)) (L (Q jSFv))) (B 71 (L jSFw) (B 72 (L (Q (V 30))) (L jSFx)))))))) (B 109 (B 91 (B 82 (B 77 (B 75 (B 74 (L jSFy) (L (Q (S jSA (A (A (A (S (A (S (A (S (S (A (A (S (S (C 104 0) (C 25 1)) (C 89 2)) (C 25 3)) (C 49 4)) (C 19 5)) (C 25 6)) (C 351 7)) (C 32 8)) (C 11 25)) jSr) (C 8 12)) (C 6 29)) (C 4 26)))))) (B 76 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) jSZ)))) (L (O (Q (N jSg)) (Q (S jSg (K 2))))))) (B 79 (B 78 (L jSF0) jSAO) (B 80 (L (O jSFK jSFm)) (B 81 (L jSDo) (L (O (Q jSDa) (Q (S jSP jSZ)))))))) (B 86 (B 84 (B 83 (L jSB3) jSm) (B 85 jSF1 (L jSDp))) (B 88 (B 87 (L jSDJ) jSF5) (B 89 (L (O (Q (S (K 0) (V 29))) (Q (S (V 29) (K 1))))) (B 90 (L jSIw) jSF8))))) (B 100 (B 95 (B 93 (B 92 jSAG jSF7) (B 94 (L (O (Q (S (K 0) jSBB)) (Q (S jSBB (K 2))))) (L jSI2))) (B 97 (B 96 (L jSIx) (L jSI8)) (B 98 (L jSF6) (B 99 (L jSIt) (L jSCd))))) (B 104 (B 102 (B 101 jSF2 (L jSIs)) (B 103 (L (O (Q (S (N (K 32)) jSX)) (Q (S jSX (K 0))))) (L jSI9))) (B 106 (B 105 (L (O (Q (S (K 4) jSa)) (Q (S jSa (K 6))))) (L (O (Q jSDr) (Q (S jSX (K 1)))))) (B 107 (L (O (Q (S jSI jSAP)) (Q (S jSAP jSA)))) (B 108 (L (O (Q (S jSBD jSAf)) (Q (S jSAf jSY)))) (L (O jSCT (O jSBO (O (Q (S (K 20) jSBl)) (Q (S jSBl (K 22))))))))))))) (B 127 (B 118 (B 113 (B 111 (B 110 (L (O (Q (S (K 20) jSAN)) (Q (S jSAN (K 22))))) (L (O (Q (S (K 22) jSAN)) (Q (S jSAN (K 24)))))) (B 112 (L jSI0) (L (O (Q jSDr) (Q (S jSX (K 32))))))) (B 115 (B 114 (L (O (Q (S (K 14) jSa)) (Q (S jSa jSZ)))) (L (O (Q (S (K 32) jSX)) (Q (S jSX (K 64)))))) (B 116 (L jSIy) (B 117 (L jSIz) (L (O (Q (S (K 2) jSDz)) (Q (S jSDz (K 3))))))))) (B 122 (B 120 (B 119 (L (O (Q (S jSBU jSAf)) (Q (S jSAf jSBD)))) (L (O (Q (S (K 6) (V 4))) (Q (S (V 4) (K 7)))))) (B 121 jSF9 (L (O (Q (S (K 1) (V 4))) jSDA)))) (B 124 (B 123 jSGA (L (O (Q (S (N (K 5)) jSB4)) (Q (S jSB4 jSF))))) (B 125 (L jSJA) (B 126 (L jSJB) (L (O (Q (S (K 2) (V 4))) (Q (S (V 4) (K 3)))))))))) (B 136 (B 131 (B 129 (B 128 (L jSDx) jSFL) (B 130 jSGB (L (O (Q (S (K 4) (V 4))) (Q (S (V 4) (K 5))))))) (B 133 (B 132 (L jSB5) (L (O jSFH (Q (S (V 4) (K 6)))))) (B 134 (L jSJC) (B 135 (L (O (Q (S jSF jSAP)) (Q (S jSAP jSAY)))) (L (O (Q (S (K 3) jSDz)) (Q (S jSDz (K 4))))))))) (B 141 (B 138 (B 137 (L (O (Q (S (K 3) jSAP)) (Q (S jSAP (K 4))))) (L jSI1)) (B 139 (L (O (Q (S (K 3) jSBX)) (Q (S jSBX (K 4))))) (B 140 (L jSF4) jSAq))) (B 143 (B 142 (L jSHK) jSFD) (B 144 (L (O (Q (S jSZ jSAN)) (Q (S jSAN (K 18))))) (B 145 (L (O (Q (S (N (K 32)) jSP)) (Q (S jSP jSBC)))) (L jSJD)))))))))
abbrev jNG:=(B 55 (B 27 (B 13 (B 6 (B 3 (B 1 jSBx (B 2 (L jSFN) jSAC)) (B 4 jSBi jSFO)) (B 9 jSI4 jSI5)) (B 20 (B 16 (B 14 (L jSFP) (B 15 (L jSFQ) (L jSFR))) (B 18 (B 17 jSBM jSAd) (B 19 jSBN jSC3))) (B 23 (B 21 (L (Q jSFS)) (B 22 (L jSFT) (L jSIl))) (B 25 (B 24 jSCZ (L jSFU)) (B 26 jSFV jSC4))))) (B 41 (B 34 (B 30 (B 28 jSFW (B 29 (L jSFX) jSFY)) (B 32 (B 31 jSFZ jSBR) (B 33 jSAx (L jSFa)))) (B 37 (B 35 (L jSFb) (B 36 (L jSFc) jSFd)) (B 39 (B 38 jSBL (L (Q jSFe))) (B 40 jSDI (L jSFf))))) (B 48 (B 44 (B 42 (L jSFg) (B 43 (L jSFh) (L jSFi))) (B 46 (B 45 (L jSC5) (L jSFj)) (B 47 (L jSDF) (L jSDH)))) (B 51 (B 49 jSFk (B 50 (L jSFl) jSFn)) (B 53 (B 52 jSFo jSh) (B 54 (L jSDE) (L jSFp))))))) (B 82 (B 68 (B 61 (B 58 (B 56 (L (Q jSFq)) (B 57 jSV jSBP)) (B 59 (L (Q jSCe)) (B 60 (L (Q jSBB)) (L jSFr)))) (B 64 (B 62 (L jSFs) (B 63 (L (Q jSFt)) (L (Q jSFu)))) (B 66 (B 65 (L (Q jSI7)) (L (Q jSFv))) (B 67 (L jSFw) (L jSFx))))) (B 75 (B 71 (B 69 (L jSFy) (B 70 (L (Q (S jSA (A (A (S (A (A (S (A (A (A (S (S (C 14 0) (C 5 1)) (C 19 2)) (C 7 3)) (C 6 4)) (C 3 5)) (C 7 6)) (C 49 7)) (C 12 25)) (C 8 10)) (C 6 11)) (C 8 29))))) (L (O (Q (S (N (K 32)) jSP)) jSF3)))) (B 73 (B 72 (L (O (Q jSDa) (Q (S jSP (K 32))))) (L jSF0)) (B 74 jSF2 (L jSDo)))) (B 78 (B 76 (L (O (Q (S (K 0) (S jSC1 jSA7))) (Q (S (S jSC1 jSA7) (K 1))))) (B 77 (L jSDp) jSAq)) (B 80 (B 79 (L jSI8) jSi) (B 81 (L jSF4) (L jSD0)))))) (B 96 (B 89 (B 85 (B 83 (L (O (Q (S (K 0) jSDy)) (Q (S jSDy (K 1))))) (B 84 jSm jSFD)) (B 87 (B 86 (L jSIv) jSF7) (B 88 (L jSF6) jSAG))) (B 92 (B 90 jSBW (B 91 jSAO (L (O (Q (S (N (K 22)) jSAf)) (Q (S jSAf jSB6)))))) (B 94 (B 93 jSF1 (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 64)))))) (B 95 (L (O (Q (S jSA (V 5))) (Q (S (V 5) (K 0))))) (L (O (Q (S (K 8) jSa)) (Q (S jSa (K 10))))))))) (B 103 (B 99 (B 97 (L jSI9) (B 98 (L (O (Q (S jSBD jSJ)) (Q (S jSJ (N (K 9)))))) (L (O (Q (S (K 9) jSBX)) (Q (S jSBX (K 10))))))) (B 101 (B 100 jSF5 (L (O (Q (S (K 20) jSBB)) (Q (S jSBB (K 22)))))) (B 102 (L jSDT) (L jSIu)))) (B 106 (B 104 (L jSDL) (B 105 jSF8 (L jSDJ))) (B 108 (B 107 jSF9 (L (O (Q (S (K 0) jSJ)) jSCV))) (B 109 (L jSCd) (L jSI3))))))))
abbrev jNH:=(B 62 (B 31 (B 15 (B 7 (B 3 (B 1 jSBx (B 2 jSV (L (Q (A (D 7) jSH))))) (B 5 (B 4 jS7 jSBL) (B 6 jSC0 (L (Q (V 3)))))) (B 11 (B 9 (B 8 jSBi jSBy) (B 10 jSAv jS8)) (B 13 (B 12 (L (Q (S jSDb jSN))) (L (Q jSDc))) (B 14 jSCK jSBk)))) (B 23 (B 19 (B 17 (B 16 jSCL jSW) (B 18 jSh jSCM)) (B 21 (B 20 jSBN (L (Q (A jSCO (C 3 17))))) (B 22 (L (O (Q (S jSDb (C 3 17))) (P (Q (A (S jSEv jS6) jSN)) (Q (S (A jSEw jS6) jSN))))) (L (O jSs (O (Q jSEx) (Q (S (S (D 2) jSK) jSC)))))))) (B 27 (B 25 (B 24 (L jSH7) (L (Q (A jSCQ jSAu)))) (B 26 (L (Q (S jSCR jSAu))) (L jSH8))) (B 29 (B 28 (L jSH9) (L jSIB)) (B 30 jSDd (L (O jSE4 (Q jSM)))))))) (B 46 (B 38 (B 34 (B 32 (L (Q jSID)) (B 33 jSCS (L jSIE))) (B 36 (B 35 (L (Q jSIF)) (L (Q jSIG))) (B 37 jSDe (L (Q jSIH))))) (B 42 (B 40 (B 39 jSDf (L (Q (S (K 2) (V 27))))) (B 41 (L (O (Q (D 20)) (Q (A jSI jSM)))) (L jSC6))) (B 44 (B 43 (L (O (Q (A (D 19) jSX)) (Q (S (A jSF jSG) jSX)))) (L (O (Q (A (S jSF (V 0)) jSd)) (Q jSAe)))) (B 45 (L jSII) (L (O (Q (D 23)) (Q (A jSI jSa)))))))) (B 54 (B 50 (B 48 (B 47 (L (O (Q jSIJ) jSIK)) (L jSIL)) (B 49 (L (O jSIM (Q jSIN))) (L jSIO))) (B 52 (B 51 (L (O (Q (D 26)) (Q (A jSI jSX)))) (L (O (Q (S jSY jSr)) (Q (A (K 4) jSr))))) (B 53 (L (O (Q (A (A (S jSF jSJ) jSK) (C 2 22))) (Q (S jSP (C 2 22))))) (L (O (Q jSIP) (Q jSIQ)))))) (B 58 (B 56 (B 55 (L (O (Q (A (S (K 4) (C 5 10)) jSK)) (Q (S (A jSY (C 5 10)) jSK)))) (L (O (Q (S (S (K 8) (V 0)) jSd)) (Q (A (A jSBU (V 0)) jSd))))) (B 57 (L (O (Q (A (S (S (A (S (K 4) (C 4 9)) jS3) jSG) (C 4 23)) jSX)) (Q (S (A (A (S (A jSY (C 4 9)) jS3) jSG) (C 4 23)) jSX)))) (L jSIS))) (B 60 (B 59 (L (O (Q jSDg) (O jSBm (O (Q (S jSD1 (K 6))) (Q (S (K 4) jSD1)))))) (L (O (Q jSDg) (O jSBm (O (Q (S jSD1 (K 8))) (Q (S (K 6) jSD1))))))) (B 61 jSIa (L (O (Q jSCb) jSCU)))))))) (B 93 (B 77 (B 69 (B 65 (B 63 (L (Q jSCz)) (B 64 (L (Q (A (S (A jSDj jSU) jSG) jSX))) (L (Q (A (S (A jSDj jSU) jSM) (V 27)))))) (B 67 (B 66 (L jSCX) (L (Q (A (A (A (S (A (S (S (A (A (S (C 2 0) (C 3 2)) jSc) (C 6 4)) jSk) jSd) (C 13 7)) (C 4 8)) (C 2 9)) (C 3 11)) jSQ)))) (B 68 jSAd (L jSIW)))) (B 73 (B 71 (B 70 (L (Q (A jSCN jSO))) (L (Q (A jSCP jSN)))) (B 72 (L jSIA) jSIX)) (B 75 (B 74 (L jSIY) (L jSIZ)) (B 76 (L jSIc) (L jSC9))))) (B 85 (B 81 (B 79 (B 78 (L jSCW) (L (O jSAV (Q (D 9))))) (B 80 jSBP jSV)) (B 83 (B 82 jSAv (L (Q jSFF))) (B 84 jSDd (L (O jSDG (Q jSG)))))) (B 89 (B 87 (B 86 (L jSIC) jSFA) (B 88 (L (O (Q jSCY) (Q (S (S (S (A jSAw jST) (V 5)) jS6) (V 1))))) (L jSId))) (B 91 (B 90 (L (Q (S jSH (V 11)))) (L (O (Q jSFJ) jSIe))) (B 92 (L (Q (A (A (A (S (A (S (A (A (S (S (C 5 0) (C 2 1)) (C 6 2)) (C 4 3)) (C 7 4)) (C 4 6)) (C 21 7)) (C 1 8)) (C 14 9)) (C 6 11)) (C 7 13)))) (L (Q (A (A (S (A (S (S (A (A (S (S (C 59 0) (C 42 1)) (C 15 2)) (C 20 3)) (C 34 4)) (C 17 5)) (C 5 6)) (C 244 7)) (C 42 8)) (C 52 9)) (C 26 13))))))))) (B 109 (B 101 (B 97 (B 95 (B 94 (L (Q (A jSDj jSa))) jSAx) (B 96 jSDe jSBR)) (B 99 (B 98 (L jSFG) (L (Q jSX))) (B 100 jSDf (L (T (A (A (A (S (A (A (A (S (C 25 0) (C 50 2)) (C 23 3)) (C 42 4)) (C 4 5)) (C 23 6)) (C 100 7)) (C 74 9)) (C 37 13)) (K 0)))))) (B 105 (B 103 (B 102 (L (O (Q (S (K 2) jSBT)) (Q (S jSBT (K 3))))) (L jSJA)) (B 104 (L jSIf) (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 36))))))) (B 107 (B 106 jSGA (L (O (Q (S jSZ jSDl)) (Q (S jSDl (K 20)))))) (B 108 (L (O (Q (S (K 20) jSB1)) (Q (S jSB1 (K 24))))) (L (O (Q (S (K 28) jSP)) (Q (S jSP (K 32))))))))) (B 117 (B 113 (B 111 (B 110 (L jSDT) (L jSH2)) (B 112 jSAF (L (O (Q (S (K 8) jSB1)) (Q (S jSB1 (K 12))))))) (B 115 (B 114 (L (O (Q (S (K 0) (V 24))) (Q (S (V 24) (K 2))))) (L jSIg)) (B 116 (L (O (Q (S (K 0) jSB0)) (Q (S jSB0 (K 1))))) jSFL))) (B 121 (B 119 (B 118 (L (O (Q (S (K 0) jSBT)) (Q (S jSBT (K 1))))) (L jSCd)) (B 120 (L jSDM) (L (O (Q (S (K 4) jSQ)) (Q (S jSQ (K 5))))))) (B 123 (B 122 (L jSIi) (L jSJD)) (B 124 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L (O (Q (S (N (K 7)) jSJ)) (Q (S jSJ jSAM)))))))))))
abbrev jNI:=(B 12 (B 6 (B 3 jSCf jSJE) (B 9 (B 7 jSj (B 8 jSV jSb)) (B 10 jS4 (B 11 jS2 jSAg)))) (B 18 (B 15 (B 13 jSAr (B 14 jSAs (L jSGE))) (B 16 jSo (B 17 (L (O jSs jSJG)) jSAh))) (B 21 (B 19 jSB7 (B 20 jSD2 jSp)) (B 22 (L jSB8) (B 23 jSGF jS9)))))
abbrev jNJ:=(B 7 (B 3 jSCf (B 5 jSGG (B 6 jSV jSb))) (B 11 (B 9 jSGH (B 10 jSAg jSBE)) (B 13 (B 12 jSAi (L jSD3)) (B 14 jSB7 jSD2))))
abbrev jNK:=(B 20 (B 10 (B 5 jSBa (B 7 (B 6 jSn jSAZ) jSJJ)) (B 15 (B 12 (B 11 jSAI jSBG) (B 13 jSW jSGK)) (B 17 (B 16 jSAR jSAD) (B 18 jSb (B 19 jSAg jSBE))))) (B 30 (B 25 (B 22 (B 21 jSe jSAj) (B 23 jSBH (B 24 jSo jSB7))) (B 27 (B 26 jSD2 jS9) (B 28 (L jSB9) (B 29 jSAG (L jSCg))))) (B 35 (B 32 (B 31 jSAF jSp) (B 33 jSAO (B 34 jSBI jSAq))) (B 37 (B 36 jSf jSAA) (B 38 jSBb (B 39 jSi jSBo))))))
abbrev jNL:=(B 31 (B 15 (B 7 (B 3 jSCA (B 5 (B 4 jSAd jSAQ) jSD5)) (B 11 (B 9 jSGL (B 10 jSh jSW)) (B 13 (B 12 jSAc jS7) (B 14 jSAR jSAD)))) (B 23 (B 19 (B 17 (B 16 jSb jS4) (B 18 jS2 jS8)) (B 21 (B 20 jSAg (L jSGM)) (B 22 jSBE jSe))) (B 27 (B 25 (B 24 jSv jSAk) (B 26 jSAl jSAm)) (B 29 (B 28 jSAn jSD2) (B 30 jSGN jSAo))))) (B 46 (B 38 (B 34 (B 32 jSAa (B 33 jSi (L jSB5))) (B 36 (B 35 (L jSD6) jSGO) (B 37 (L jSCh) (L jSB9)))) (B 42 (B 40 (B 39 jSAG jSAX) (B 41 jSGP jSAA)) (B 44 (B 43 jSf jSm) (B 45 jSAt jSAS)))) (B 54 (B 50 (B 48 (B 47 jSGQ jSAz) (B 49 (L jSCB) jSBq)) (B 52 (B 51 jSBr (L jSD7)) (B 53 (L jSD8) (L jSB8)))) (B 58 (B 56 (B 55 jSGR jSGS) (B 57 jSBs jSGT)) (B 60 (B 59 jSGU jSGV) (B 61 (L jSJK) jSGW))))))
abbrev jNQ:=(B 22 (B 11 (B 5 jSBa (B 8 (B 6 jSBp (B 7 jSn jSAZ)) (B 9 jSBZ jSGf))) (B 16 (B 13 (B 12 jSh jSAI) (B 14 jSBG (B 15 jSW jS7))) (B 19 (B 17 jSAR (B 18 jSAD jSb)) (B 20 jS4 (B 21 jS2 jSAg))))) (B 33 (B 27 (B 24 (B 23 jSAr jSAs) (B 25 (L jSGE) (B 26 jSo jSBc))) (B 30 (B 28 jSAh (B 29 jSA3 jSBJ)) (B 31 jSBt (B 32 jSBu jSEF)))) (B 38 (B 35 (B 34 (L jSB8) jSGF) (B 36 jSp (B 37 jSBI (L jSJW)))) (B 41 (B 39 jSBf (B 40 jS9 jSBv)) (B 42 (L (O (Q (S (K 0) (V 9))) (Q (S (V 9) (K 8))))) (B 43 jSm jSGg))))))
abbrev jNR:=(B 15 (B 7 (B 3 jSCA (B 5 jSGh (B 6 jSj jSV))) (B 11 (B 9 (B 8 jSh jSAI) (B 10 jSW jS7)) jSJX)) (B 23 (B 19 (B 17 (B 16 jS2 jSAg) (B 18 jSBE jSe)) (B 21 (B 20 jSAi (L (O jSGD (Q (S (S (A jST (V 8)) (V 6)) (V 4)))))) (B 22 jSBe jSA3))) (B 27 (B 25 (B 24 jSBt jSBu) (B 26 jSEF jSAF)) (B 29 (B 28 jSBv (L (O (Q (S (K 1) jSQ)) (Q (S jSQ (K 2)))))) (B 30 (L jSCh) jSGY)))))
abbrev jNS:=(B 16 (B 8 (B 4 jSJY (B 6 (B 5 jSn jSAZ) (B 7 jSj jSV))) (B 12 (B 10 (B 9 jSh jSAI) (B 11 jSW jS7)) (B 14 (B 13 jSAR jSAD) (B 15 jSb jSAg)))) (B 24 (B 20 (B 18 (B 17 jSBE jSe) (B 19 jSAj jSA1)) (B 22 (B 21 jSBH jSo) (B 23 jSA3 jSBJ))) (B 28 (B 26 (B 25 jSBu jSEF) (B 27 jSp jSBI)) (B 30 (B 29 jSBf jSBv) (B 31 jSAA (B 32 jS9 jSAq))))))
abbrev jNT:=(B 53 (B 26 (B 13 (B 6 jSCl (B 9 jSEH (B 11 jSEC (B 12 jSBG jSW)))) (B 19 (B 16 (B 14 jSAc jSGi) (B 17 jSAD (B 18 jSb jS4))) (B 22 (B 20 jS2 (B 21 jS8 jSAg)) (B 24 (B 23 (L jSGM) jSBE) (B 25 jSe jSv))))) (B 39 (B 32 (B 29 (B 27 jSAk (B 28 jSAl jSAm)) (B 30 jSAn (B 31 jSA2 jSA3))) (B 35 (B 33 jSBJ (B 34 jSBt jSBu)) (B 37 (B 36 jSEF jSGN) (B 38 jSAa (L (O jSGC (Q jSDB))))))) (B 46 (B 42 (B 40 (L jSGZ) (B 41 jSAo jSi)) (B 44 (B 43 (L jSJZ) (L (O (Q (S jSC (K 4))) (O (Q (S (K 2) jSC)) jSEI)))) (B 45 jSf jSAX))) (B 49 (B 47 jSAO (B 48 jSAA (L jSJa))) (B 51 (B 50 (L jSD0) jSAt) (B 52 (L jSJQ) jSAF)))))) (B 80 (B 66 (B 59 (B 56 (B 54 jSGP (B 55 (L jSCB) (L jSB5))) (B 57 jSAz (B 58 (L jSD7) jSBf))) (B 62 (B 60 jSBv (B 61 jSm (L jSD6))) (B 64 (B 63 (L jSCh) jSGB) (B 65 jSBq (L jSGb))))) (B 73 (B 69 (B 67 jSBr (B 68 jSAS (L jSCC))) (B 71 (B 70 (L jSJR) jSGO) (B 72 jSBW (L jSCg)))) (B 76 (B 74 (L jSED) (B 75 (L jSB8) jSGT)) (B 78 (B 77 (L jSGj) (L jSGd)) (B 79 (L (O (Q (S jSC (K 6))) (O (Q (S (K 4) jSC)) jSEI))) (L jSJb)))))) (B 93 (B 86 (B 83 (B 81 (L jSJC) (B 82 jSGS (L jSGa))) (B 84 (L jSJB) (B 85 (L jSJV) (L (O (Q (S (K 10) jSL)) (Q (S jSL (K 11)))))))) (B 89 (B 87 (L (O (Q (S jSBD jSG)) (Q (S jSG jSY)))) (B 88 (L (O (Q (S jSC (K 10))) (O (Q (S (K 8) jSC)) jSEI))) jSGV)) (B 91 (B 90 jSGR (L jSGk)) (B 92 (L jSJc) (L jSJd))))) (B 100 (B 96 (B 94 (L jSJT) (B 95 (L (O (Q (S (N (K 14)) jSG)) (Q (S jSG jSBU)))) (L jSJe))) (B 98 (B 97 (L (O (Q (S (K 8) jSL)) (Q (S jSL (K 9))))) (L (O (Q (S (K 13) jSL)) (Q (S jSL (K 14)))))) (B 99 (L (O (Q (S jSBU jSG)) (Q (S jSG jSBD)))) jSGl))) (B 103 (B 101 (L jSJf) (B 102 (L jSDx) (L jSEE))) (B 105 (B 104 (L jSCj) (L jSJU)) (B 106 (L jSJg) jSGW)))))))
abbrev jNU:=(B 10 (B 5 (B 2 jSEA (B 3 jSAQ (B 4 jSn jSAZ))) (B 7 (B 6 jSBZ jSj) (B 8 jSV (B 9 jSb jS4)))) (B 15 (B 12 (B 11 jS2 jSA4) (B 13 jSAr (B 14 jSAs jSo))) (B 17 (B 16 (L (O jSs jSJG)) jSAh) (B 18 jSB7 (B 19 jSEJ jSp)))))
abbrev jNV:=(B 6 (B 3 jSCf (B 4 jSn (B 5 jSj jSV))) (B 9 (B 7 jSb jSGH) (B 11 (B 10 jSw jSAi) (B 12 jSB7 jSEJ))))
abbrev jNW:=(B 19 (B 9 (B 4 jSEK (B 6 (B 5 jSAQ jSn) jSGm)) (B 14 (B 11 jSEC (B 12 jSBG (B 13 jSW jSAc))) (B 16 jSGi (B 17 jSAD (B 18 jSb jSw))))) (B 29 (B 24 (B 21 (B 20 jSAj jSBH) (B 22 jSo (B 23 jSB7 jSEJ))) (B 26 (B 25 jS9 (L jSB9)) (B 27 jSAG (B 28 jSp (L jSCg))))) (B 34 (B 31 (B 30 jSAF jSAO) (B 32 jSBI (B 33 (L jSCm) jSf))) (B 36 (B 35 jSAq jSAA) (B 37 jSBb (B 38 jSi jSBo))))))
abbrev jNX:=(B 12 (B 6 (B 3 (B 1 jSBn (B 2 jSBY jSAd)) (B 4 jSAQ (B 5 jSn jSj))) (B 9 (B 7 jSV jSGH) (B 10 jSw (B 11 jSAk jSAl)))) (B 18 (B 15 (B 13 jSAm (B 14 jSAn jSEJ)) (B 16 jSBq (B 17 jSm jSAS))) (B 21 (B 19 jSf (B 20 jSBs jSBK)) (B 22 jSAo (B 23 jSAA jSAt)))))
abbrev jNg:=(B 17 (B 8 jSEW (B 12 (B 10 jSGt (B 11 jSV jSb)) (B 14 (B 13 jSA5 jSAb) (B 15 jSA4 (B 16 (L jSCn) jSW))))) (B 25 (B 21 jSJ3 (B 23 (B 22 jSBc jSAh) (B 24 jSGp (L (O (Q jSJ4) (Q jSJ5)))))) (B 29 (B 27 (B 26 (L jSJ6) jSEX) (B 28 jSGx jSBo)) (B 31 (B 30 (L (O (Q (S jSY jSE)) (Q (S jSE jSF)))) (L (O (Q (S jSAM jSy)) (Q (S jSy jSF))))) (B 32 jSi (B 33 jSA6 jSp))))))
abbrev jNh:=(B 8 (B 4 jSGy jSJ7) (B 12 (B 10 (B 9 jSA4 jSAC) (B 11 jSw jSAi)) (B 14 (B 13 (L jSD3) jSBw) (B 15 (L (Q jSGz)) (B 16 jSCv jSEX)))))
abbrev jNi:=(B 19 (B 9 jSJ8 (B 14 (B 11 jSEY (B 12 jSA5 (B 13 jSAb jSW))) (B 16 (B 15 jSAC jSw) (B 17 jSe (B 18 jSv jSAj))))) (B 28 (B 23 (B 21 (B 20 jSA1 (L jSFM)) (B 22 (L jSEP) jSo)) (B 25 (B 24 jSBw jSA0) (B 26 (L (Q jSGz)) (B 27 (L (O jSCV jSJ9)) jSEX)))) (B 33 (B 30 (B 29 jS9 (L jSKA)) (B 31 jSA6 (B 32 jSp jSAz))) (B 35 (B 34 jSm jSf) (B 36 (L jSB3) (B 37 jSBo (L (O (Q (S jSF jSEZ)) (Q (S jSEZ jSI))))))))))
abbrev jNj:=(B 45 (B 22 (B 11 (B 5 jSBa (B 8 jSJN (B 9 jSV jSEY))) (B 16 (B 13 (B 12 jSA5 jSCa) (B 14 jSAb (B 15 jSBM jSAW))) (B 19 jSKB (B 20 jSe (B 21 jSv jSAk))))) (B 33 (B 27 (B 24 (B 23 jSAl jSAm) (B 25 jSAn (B 26 jSA2 (L jSG0)))) (B 30 (B 28 jSBw (B 29 (L jSEa) (L (O (Q (S jSAL (V 7))) (Q jSCG))))) (B 31 (L (Q (S jSG (K 1)))) (B 32 (L (Q jSGz)) (L (O (Q (S (C 8 19) jSH)) (Q (S jSH (C 16 19))))))))) (B 39 (B 36 (B 34 jSCv (B 35 (L jSKC) (L jSKD))) (B 37 jSEX (B 38 jSG1 jSAa))) (B 42 (B 40 jSAG (B 41 jSG2 jSAS)) (B 43 (L jSCt) (B 44 jSf (L jSEb))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L jSCr) (L jSEc)) (B 48 jSGQ (B 49 jSm jSG3))) (B 53 (B 51 (L jSEd) (B 52 (L jSEe) (L jSCq))) (B 54 jSAt (B 55 (L jSEf) (L jSEg))))) (B 62 (B 59 (B 57 (L jSCw) (B 58 jSAX (L jSCs))) (B 60 jSAA (B 61 jSBK jSAo))) (B 65 (B 63 (L jSKE) (B 64 (L jSCB) (L jSEh))) (B 66 jSG4 (B 67 (L jSEj) (L (O (Q (S jSBC jSz)) (Q (S jSz jSBU))))))))) (B 79 (B 73 (B 70 (B 69 jSAz (L jSKF)) (B 71 (L jSCk) (B 72 (L jSCj) (L jSCF)))) (B 76 (B 74 jSi (B 75 jSBr (L (O (Q (S (N (K 24)) jSz)) (Q (S jSz jSB6)))))) (B 77 jSG5 (B 78 (L (O (Q (S jSI jSO)) (Q (S jSO jSA)))) (L (O (Q (S (K 1) jSG)) (Q jSDB))))))) (B 85 (B 82 (B 80 (L jSEV) (B 81 jSAF (L jSEl))) (B 83 jSG6 (B 84 jSG7 (L jSJx)))) (B 88 (B 86 (L jSKG) (B 87 (L jSGv) (L (O (Q (S (K 14) jSq)) (Q (S jSq jSZ)))))) (B 89 (L jSJt) (B 90 jSG8 (L jSGw))))))))
abbrev jNk:=(B 13 jSKI (B 19 (B 16 (B 14 jSA4 (B 15 jSAW jSW)) (B 17 jSAC (B 18 jSAr jSAs))) (B 22 (B 20 jSo (B 21 jSAh jS8)) (B 24 (B 23 jSEm jSA6) (B 25 jSp (L jSCI))))))
abbrev jNl:=(B 7 (B 3 (B 1 jSBn (B 2 jSGI jSAQ)) (B 5 jSGG (B 6 jSV jSA5))) (B 10 (B 8 jSAb (B 9 jSAW jSw)) (B 12 (B 11 jSAi jSBe) (B 13 jS8 jSEm))))
abbrev jNm:=(B 16 (B 8 jSEW (B 12 (B 10 jSG9 (B 11 jSh jSb)) (B 14 (B 13 jSAW jSW) (B 15 jSAC jSe)))) (B 24 (B 20 (B 18 (B 17 jSv jSAj) (B 19 jSA1 jSBH)) (B 22 (B 21 jSo jS8) (B 23 jSEm jSA6))) (B 28 (B 26 (B 25 jSp jSAz) (B 27 jS9 jSm)) (B 30 (B 29 (L jSCm) jSBb) (B 31 jSf (L jSCI))))))
abbrev jNn:=(B 40 (B 20 (B 10 jSKJ (B 15 (B 12 jSCx jSKK) (B 17 (B 16 jSAW jSW) (B 18 jSAC (B 19 jSw jSe))))) (B 30 (B 25 (B 22 (B 21 jSv jSAk) (B 23 jSAl (B 24 jSAm jSAn))) (B 27 (B 26 jSA2 (L jSG0)) (B 28 (L jSEa) (B 29 jSHA jS8)))) (B 35 (B 32 (B 31 (L jSHB) (L (P (F jSH jSZ) (F jSZ jSH)))) (B 33 jSEm (B 34 (L jSCs) (L jSEh)))) (B 37 (B 36 jSAS (L jSJ2)) (B 38 jSAG (B 39 (L jSCq) jSAa)))))) (B 60 (B 50 (B 45 (B 42 (B 41 jSf jSG3) (B 43 jSm (B 44 (L jSCw) jSAX))) (B 47 (B 46 (L jSEb) (L jSEj)) (B 48 (L jSCI) (B 49 (L jSCr) jSAF)))) (B 55 (B 52 (B 51 (L (O (Q (S jSY jS5)) (Q (S jS5 jSAM)))) (L jSKL)) (B 53 (L jSEd) (B 54 jSG5 (L jSEc)))) (B 57 (B 56 jSAo (L jSEe)) (B 58 (L jSEf) (B 59 jSBs (L jSKM)))))) (B 70 (B 65 (B 62 (B 61 (L jSKN) (L (O (Q (S (K 10) jSCJ)) (Q (S jSCJ (K 11)))))) (B 63 (L (O (Q (S jSZ jSCG)) (Q (S jSCG (K 32))))) (B 64 (L jSEg) jSAt))) (B 67 (B 66 (L (O (Q (S (K 4) jS5)) (Q (S jS5 (K 6))))) (L jSCC)) (B 68 (L (O (Q (S (K 8) jSz)) (Q (S jSz (K 12))))) (B 69 jSAA (L jSKO))))) (B 75 (B 72 (B 71 (L (O (Q (S (K 2) jS5)) (Q (S jS5 (K 4))))) jSHC) (B 73 (L (O (Q (S (K 2) jSCH)) (Q (S jSCH (K 4))))) (B 74 jSAO jSi))) (B 78 (B 76 (L jSCt) (B 77 jSBr (L (O (Q (S jSZ jSE)) (Q (S jSE (K 20))))))) (B 79 jSG4 (B 80 (L jSEl) (L jSKP))))))))
abbrev jN0:=(B 12 (B 6 jSGs (B 9 jSKH (B 10 jSV jSCx))) (B 18 (B 15 (B 13 jSAb (B 14 jSA4 jSW)) (B 16 (L jSAV) (B 17 jSAr jSAs))) (B 21 (B 19 jSo (B 20 jSBc jSAh)) (B 22 jSEt (B 23 jSA6 jSp)))))
abbrev jN1:=(B 5 jSGX (B 8 (B 6 jSA5 (B 7 jSAb jSw)) (B 9 jSAi (B 10 jSBe jSEt))))
abbrev jN2:=(B 7 (B 3 (B 1 jSBn (B 2 jSBY jSn)) (B 5 (B 4 jSAZ jSj) (B 6 jSb jSW))) (B 11 (B 9 (B 8 (L jSAV) jSe) (B 10 jSv jSAj)) (B 13 (B 12 jSA1 jSBH) (B 14 jSEt jSA6))))
abbrev jN3:=(B 101 (B 50 (B 25 (B 12 (B 6 jSCl (B 9 jSEH (B 10 jSh jSCx))) (B 18 (B 15 (B 13 jSAb (B 14 jSBM jSAW)) (B 16 jSW (B 17 (L jSAV) jSw))) (B 21 (B 19 jSe (B 20 jSv jSAk)) (B 23 (B 22 jSAl jSAm) (B 24 jSAn jSA2))))) (B 37 (B 31 (B 28 (B 26 jSEt (B 27 jSAo jSm)) (B 29 jSAF (B 30 jSAa (L jSCj)))) (B 34 (B 32 (L jSKO) (B 33 jSf jSAt)) (B 35 jSBK (B 36 (L (O (Q (S (K 40) jSE)) (Q (S jSE (K 44))))) (L jSCF))))) (B 43 (B 40 (B 38 jSAA (B 39 (L (O (Q (S (K 62) jSy)) (Q (S jSy (K 64))))) (L jSGv))) (B 41 (L (O (Q (S (K 84) jSE)) (Q (S jSE (K 88))))) (B 42 (L jSGw) (L (O (Q (S (K 104) jSE)) (Q (S jSE (K 108)))))))) (B 46 (B 44 (L jSJv) (B 45 (L (O (Q (S (K 126) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 96) (V 7))) (Q (S (V 7) (K 112))))))) (B 48 (B 47 (L (O (Q (S (K 148) jSE)) (Q (S jSE (K 152))))) (L (O (Q (S (K 112) (V 7))) (Q (S (V 7) (K 128)))))) (B 49 (L (O (Q (S (K 168) jSE)) (Q (S jSE (K 172))))) (L (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 144))))))))))) (B 75 (B 62 (B 56 (B 53 (B 51 (L (O (Q (S (K 190) jSy)) (Q (S jSy (K 192))))) (B 52 (L (O (Q (S (K 144) (V 7))) (Q (S (V 7) (K 160))))) (L (O (Q (S (K 212) jSE)) (Q (S jSE (K 216))))))) (B 54 (L (O (Q (S (K 160) (V 7))) (Q (S (V 7) (K 176))))) (B 55 (L (O (Q (S (K 232) jSE)) (Q (S jSE (K 236))))) (L (O (Q (S (K 176) (V 7))) (Q (S (V 7) (K 192)))))))) (B 59 (B 57 (L (O (Q (S (K 254) jSy)) (Q (S jSy (K 256))))) (B 58 (L (O (Q (S (K 192) (V 7))) (Q (S (V 7) (K 208))))) (L (O (Q (S (K 276) jSE)) (Q (S jSE (K 280))))))) (B 60 (L (O (Q (S (K 208) (V 7))) (Q (S (V 7) (K 224))))) (B 61 (L (O (Q (S (K 296) jSE)) (Q (S jSE (K 300))))) (L (O (Q (S (K 224) (V 7))) (Q (S (V 7) (K 240))))))))) (B 68 (B 65 (B 63 (L (O (Q (S (K 318) jSy)) (Q (S jSy (K 320))))) (B 64 (L (O (Q (S (K 240) (V 7))) (Q (S (V 7) (K 256))))) (L (O (Q (S (K 340) jSE)) (Q (S jSE (K 344))))))) (B 66 (L (O (Q (S (K 256) (V 7))) (Q (S (V 7) (K 272))))) (B 67 (L (O (Q (S (K 360) jSE)) (Q (S jSE (K 364))))) (L (O (Q (S (K 272) (V 7))) (Q (S (V 7) (K 288)))))))) (B 71 (B 69 (L (O (Q (S (K 382) jSy)) (Q (S jSy (K 384))))) (B 70 (L (O (Q (S (K 288) (V 7))) (Q (S (V 7) (K 304))))) (L (O (Q (S (K 404) jSE)) (Q (S jSE (K 408))))))) (B 73 (B 72 (L (O (Q (S (K 304) (V 7))) (Q (S (V 7) (K 320))))) (L (O (Q (S (K 424) jSE)) (Q (S jSE (K 428)))))) (B 74 (L (O (Q (S (K 320) (V 7))) (Q (S (V 7) (K 336))))) (L (O (Q (S (K 446) jSy)) (Q (S jSy (K 448)))))))))) (B 88 (B 81 (B 78 (B 76 (L (O (Q (S (K 336) (V 7))) (Q (S (V 7) (K 352))))) (B 77 (L (O (Q (S (K 468) jSE)) (Q (S jSE (K 472))))) (L (O (Q (S (K 352) (V 7))) (Q (S (V 7) (K 368))))))) (B 79 (L (O (Q (S (K 488) jSE)) (Q (S jSE (K 492))))) (B 80 (L (O (Q (S (K 368) (V 7))) (Q (S (V 7) (K 384))))) (L jSEE)))) (B 84 (B 82 (L jSCw) (B 83 jSAX (L (O (Q (S (K 64) jSE)) (Q (S jSE (K 68))))))) (B 86 (B 85 (L (O (Q (S (K 128) jSE)) (Q (S jSE (K 132))))) (L (O (Q (S (K 192) jSE)) (Q (S jSE (K 196)))))) (B 87 (L (O (Q (S (K 256) jSE)) (Q (S jSE (K 260))))) (L jSCC))))) (B 94 (B 91 (B 89 (L (O (Q (S jSF jSB)) (Q (S jSB jSAY)))) (B 90 jSGe (L (O (Q (S (N (K 9)) jSB)) (Q (S jSB jSY)))))) (B 92 jSGc (B 93 (L (O (Q (S (K 62) jSD)) (Q (S jSD (K 64))))) (L (O (Q (S (K 94) jSD)) (Q (S jSD (K 96)))))))) (B 97 (B 95 (L (O (Q (S (K 126) jSD)) (Q (S jSD (K 128))))) (B 96 (L (O (Q (S (K 158) jSD)) (Q (S jSD (K 160))))) (L (O (Q (S (K 190) jSD)) (Q (S jSD (K 192))))))) (B 99 (B 98 (L (O (Q (S (K 222) jSD)) (Q (S jSD (K 224))))) (L (O (Q (S (K 254) jSD)) (Q (S jSD (K 256)))))) (B 100 (L (O (Q (S (K 384) (V 7))) (Q (S (V 7) (K 400))))) (L (O (Q (S (K 532) jSE)) (Q (S jSE (K 536)))))))))))) (B 151 (B 126 (B 113 (B 107 (B 104 (B 102 (L (O (Q (S (K 400) (V 7))) (Q (S (V 7) (K 416))))) (B 103 (L (O (Q (S (K 552) jSE)) (Q (S jSE (K 556))))) (L (O (Q (S (K 416) (V 7))) (Q (S (V 7) (K 432))))))) (B 105 (L (O (Q (S (K 286) jSD)) (Q (S jSD (K 288))))) (B 106 (L (O (Q (S (K 432) (V 7))) (Q (S (V 7) (K 448))))) (L (O (Q (S (K 596) jSE)) (Q (S jSE (K 600)))))))) (B 110 (B 108 (L (O (Q (S (K 448) (V 7))) (Q (S (V 7) (K 464))))) (B 109 (L (O (Q (S (K 616) jSE)) (Q (S jSE (K 620))))) (L (O (Q (S (K 464) (V 7))) (Q (S (V 7) (K 480))))))) (B 111 (L (O (Q (S (K 318) jSD)) (Q (S jSD (K 320))))) (B 112 (L (O (Q (S (K 480) (V 7))) (Q (S (V 7) (K 496))))) (L (O (Q (S (K 660) jSE)) (Q (S jSE (K 664))))))))) (B 119 (B 116 (B 114 (L (O (Q (S (K 496) (V 7))) (Q (S (V 7) (K 512))))) (B 115 (L (O (Q (S (K 680) jSE)) (Q (S jSE (K 684))))) (L (O (Q (S (K 512) (V 7))) (Q (S (V 7) (K 528))))))) (B 117 (L (O (Q (S (K 350) jSD)) (Q (S jSD (K 352))))) (B 118 (L (O (Q (S (K 528) (V 7))) (Q (S (V 7) (K 544))))) (L (O (Q (S (K 724) jSE)) (Q (S jSE (K 728)))))))) (B 122 (B 120 (L (O (Q (S (K 544) (V 7))) (Q (S (V 7) (K 560))))) (B 121 (L (O (Q (S (K 744) jSE)) (Q (S jSE (K 748))))) (L (O (Q (S (K 560) (V 7))) (Q (S (V 7) (K 576))))))) (B 124 (B 123 (L (O (Q (S (K 382) jSD)) (Q (S jSD (K 384))))) (L (O (Q (S (K 576) (V 7))) (Q (S (V 7) (K 592)))))) (B 125 (L (O (Q (S (K 788) jSE)) (Q (S jSE (K 792))))) (L (O (Q (S (K 592) (V 7))) (Q (S (V 7) (K 608)))))))))) (B 138 (B 132 (B 129 (B 127 (L (O (Q (S (K 808) jSE)) (Q (S jSE (K 812))))) (B 128 (L (O (Q (S (K 608) (V 7))) (Q (S (V 7) (K 624))))) (L (O (Q (S (K 414) jSD)) (Q (S jSD (K 416))))))) (B 130 (L (O (Q (S (K 624) (V 7))) (Q (S (V 7) (K 640))))) (B 131 (L (O (Q (S (K 852) jSE)) (Q (S jSE (K 856))))) (L (O (Q (S (K 640) (V 7))) (Q (S (V 7) (K 656)))))))) (B 135 (B 133 (L (O (Q (S (K 872) jSE)) (Q (S jSE (K 876))))) (B 134 (L (O (Q (S (K 656) (V 7))) (Q (S (V 7) (K 672))))) (L (O (Q (S (K 446) jSD)) (Q (S jSD (K 448))))))) (B 136 (L (O (Q (S (K 672) (V 7))) (Q (S (V 7) (K 688))))) (B 137 (L (O (Q (S (K 916) jSE)) (Q (S jSE (K 920))))) (L (O (Q (S (K 688) (V 7))) (Q (S (V 7) (K 704))))))))) (B 144 (B 141 (B 139 jSAS (B 140 jSBs (L (O (Q (S jSBD jSB)) (Q (S jSB (N (K 9)))))))) (B 142 (L jSJu) (B 143 (L (O (Q (S (N (K 26)) jSB)) (Q (S jSB (N (K 25)))))) (L (O (Q (S (K 72) jSD)) (Q (S jSD (K 74)))))))) (B 147 (B 145 (L (O (Q (S (N (K 42)) jSB)) (Q (S jSB (N (K 41)))))) (B 146 (L (O (Q (S (K 104) jSD)) (Q (S jSD (K 106))))) (L (O (Q (S (N (K 58)) jSB)) (Q (S jSB (N (K 57)))))))) (B 149 (B 148 (L (O (Q (S (K 136) jSD)) (Q (S jSD (K 138))))) (L (O (Q (S (N (K 74)) jSB)) (Q (S jSB (N (K 73))))))) (B 150 (L (O (Q (S (K 168) jSD)) (Q (S jSD (K 170))))) (L (O (Q (S (N (K 90)) jSB)) (Q (S jSB (N (K 89)))))))))))) (B 176 (B 163 (B 157 (B 154 (B 152 (L (O (Q (S (K 200) jSD)) (Q (S jSD (K 202))))) (B 153 (L (O (Q (S (N (K 106)) jSB)) (Q (S jSB (N (K 105)))))) (L (O (Q (S (K 232) jSD)) (Q (S jSD (K 234))))))) (B 155 (L (O (Q (S (N (K 122)) jSB)) (Q (S jSB (N (K 121)))))) (B 156 (L (O (Q (S (K 264) jSD)) (Q (S jSD (K 266))))) (L (O (Q (S (N (K 138)) jSB)) (Q (S jSB (N (K 137))))))))) (B 160 (B 158 (L (O (Q (S (K 296) jSD)) (Q (S jSD (K 298))))) (B 159 (L (O (Q (S (N (K 154)) jSB)) (Q (S jSB (N (K 153)))))) (L (O (Q (S (K 328) jSD)) (Q (S jSD (K 330))))))) (B 161 (L (O (Q (S (N (K 170)) jSB)) (Q (S jSB (N (K 169)))))) (B 162 (L (O (Q (S jSB6 jSB)) (Q (S jSB (N (K 19)))))) (L (O (Q (S (N (K 25)) jSB)) (Q (S jSB (N (K 24)))))))))) (B 169 (B 166 (B 164 (L (O (Q (S (N (K 36)) jSB)) (Q (S jSB (N (K 35)))))) (B 165 (L (O (Q (S (N (K 41)) jSB)) (Q (S jSB (N (K 40)))))) (L (O (Q (S (N (K 52)) jSB)) (Q (S jSB (N (K 51)))))))) (B 167 (L (O (Q (S (N (K 57)) jSB)) (Q (S jSB (N (K 56)))))) (B 168 (L (O (Q (S (N (K 68)) jSB)) (Q (S jSB (N (K 67)))))) (L (O (Q (S (N (K 73)) jSB)) (Q (S jSB (N (K 72))))))))) (B 172 (B 170 (L (O (Q (S (N (K 84)) jSB)) (Q (S jSB (N (K 83)))))) (B 171 (L (O (Q (S (N (K 89)) jSB)) (Q (S jSB (N (K 88)))))) (L (O (Q (S (N (K 100)) jSB)) (Q (S jSB (N (K 99)))))))) (B 174 (B 173 (L (O (Q (S (N (K 105)) jSB)) (Q (S jSB (N (K 104)))))) (L (O (Q (S jSAY jSAB)) (Q (S jSAB jSI))))) (B 175 (L (O (Q (S (K 6) jS1)) (Q (S jS1 (K 7))))) (L (O (Q (S (N (K 19)) jSB)) (Q (S jSB (N (K 18))))))))))) (B 189 (B 182 (B 179 (B 177 (L (O (Q (S (N (K 24)) jSB)) (Q (S jSB (N (K 23)))))) (B 178 (L (O (Q (S (N (K 35)) jSB)) (Q (S jSB (N (K 34)))))) (L (O (Q (S (N (K 40)) jSB)) (Q (S jSB (N (K 39)))))))) (B 180 (L (O (Q (S (N (K 51)) jSB)) (Q (S jSB (N (K 50)))))) (B 181 (L (O (Q (S (N (K 56)) jSB)) (Q (S jSB (N (K 55)))))) (L (O (Q (S jSF jSAB)) (Q (S jSAB jSAY))))))) (B 185 (B 183 (L (O (Q (S jSY jSB)) (Q (S jSB (N (K 7)))))) (B 184 (L jSKP) (L (O (Q (S (K 3) jS1)) (Q (S jS1 (K 4))))))) (B 187 (B 186 (L jSJw) (L (O (Q (S (K 52) jSD)) (Q (S jSD (K 54)))))) (B 188 (L (O (Q (S (K 84) jSD)) (Q (S jSD (K 86))))) jSi)))) (B 195 (B 192 (B 190 (L jSJz) (B 191 (L (O (Q (S (N (K 31)) jSB)) (Q (S jSB (N (K 30)))))) (L (O (Q (S (N (K 47)) jSB)) (Q (S jSB (N (K 46)))))))) (B 193 (L (O (Q (S (N (K 63)) jSB)) (Q (S jSB (N (K 62)))))) (B 194 jSBq (L jSCk)))) (B 198 (B 196 (L jSJ0) (B 197 (L (O (Q (S (K 18) jSR)) (Q (S jSR (K 19))))) (L (O (Q (S (K 29) jSR)) (Q (S jSR (K 30))))))) (B 200 (B 199 (L (O (Q (S (K 34) jSR)) (Q (S jSR (K 35))))) (L (O (Q (S (K 45) jSR)) (Q (S jSR (K 46)))))) (B 201 (L (O (Q (S (K 50) jSR)) (Q (S jSR (K 51))))) (L jSCu)))))))))
end
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev nG:=Proof.sum 12 2
abbrev nI:=Proof.sum 12 3
abbrev nK:=Proof.sum 13 5
abbrev nM:=Proof.sum 12 4
abbrev nN:=jI 387
abbrev nO:=jI 394761
abbrev nP:=Proof.sum 13 6
abbrev nS:=jI 399113
abbrev nT:=jI 263816
abbrev nV:=jI 2504330
abbrev nW:=jI 1669
abbrev nX:=jI 2364301
abbrev nZ:=jI 2436
abbrev nAA:=jI 1209877
abbrev nAB:=jI 2155539
abbrev nAC:=jI 2372363
abbrev nAD:=jI 395017
abbrev nAE:=jI 1074709
abbrev nAF:=jI 1209878
abbrev nAG:=jI 2372492
abbrev nAH:=jI 2504586
abbrev nAI:=jI 1209879
abbrev nAJ:=jI 1476117
abbrev nAK:=jI 263817
abbrev nAL:=jI 399112
abbrev nAM:=jI 1611287
abbrev nAN:=jI 1205781
abbrev nAO:=jI 1881625
abbrev nAP:=jI 1746457
abbrev nAQ:=jI 1836050
abbrev nAR:=jI 1340951
abbrev nAS:=jI 1345046
abbrev nAT:=jI 1476120
abbrev nAU:=jI 263432
abbrev nAV:=jI 1471891
abbrev nAW:=jI 2016790
abbrev nAX:=jI 2831634
abbrev nAY:=jI 1476118
abbrev nAZ:=jI 1476121
abbrev nAa:=jI 1611290
abbrev nAb:=jI 2151443
abbrev nAd:=jI 263815
abbrev nAe:=jI 394249
abbrev nAf:=jI 398732
abbrev nAg:=Proof.sum 13 4
abbrev nAh:=Proof.sum 15 6
abbrev nAi:=jI 1205783
abbrev nAj:=jI 1345049
abbrev nAk:=jI 1480216
abbrev nAl:=jI 1611285
abbrev nAm:=jI 1746453
abbrev nAn:=jI 1746458
abbrev nAo:=jI 1750551
abbrev nAp:=jI 2098195
abbrev nAq:=jI 668684
abbrev nAr:=jI 939540
abbrev nAs:=Proof.sum 14 5
abbrev nAt:=jI 1201551
abbrev nAu:=jI 1345047
abbrev nAv:=jI 1476119
abbrev nAw:=jI 1480218
abbrev nAx:=jI 1615381
abbrev nAy:=jI 1615385
abbrev nAz:=jI 2098194
abbrev nA0:=jI 2286611
abbrev nA1:=jI 263049
abbrev nA2:=jI 263814
abbrev nA3:=Proof.sum 15 8
abbrev nA4:=jI 1066383
abbrev nA5:=jI 1074711
abbrev nA6:=jI 1205647
abbrev nA7:=jI 1340948
abbrev nA8:=jI 1340952
abbrev nA9:=jI 1345044
abbrev nBA:=jI 1345048
abbrev nBB:=jI 1467795
abbrev nBC:=jI 1480213
abbrev nBD:=jI 1480214
abbrev nBE:=jI 1611286
abbrev nBF:=jI 1877525
abbrev nBG:=jI 2016793
abbrev nBH:=jI 2155540
abbrev nBI:=jI 525324
abbrev nBJ:=jI 939541
abbrev nBK:=jI 939543
abbrev nBL:=Proof.sum 13 3
abbrev nBM:=jI 1074708
abbrev nBN:=jI 1181207
abbrev nBO:=jI 1209880
abbrev nBP:=jI 1345045
abbrev nBQ:=jI 1611288
abbrev nBR:=jI 1746456
abbrev nBS:=jI 1750552
abbrev nBT:=jI 1881624
abbrev nBU:=jI 2155538
abbrev nBV:=jI 2155795
abbrev nBW:=jI 263433
abbrev nBX:=jI 2884883
abbrev nBY:=jI 4596881
abbrev nBZ:=jI 525832
abbrev nBa:=jI 1209876
abbrev nBb:=jI 1340947
abbrev nBc:=jI 1340950
abbrev nBd:=jI 1471890
abbrev nBe:=jI 1476122
abbrev nBf:=jI 1480215
abbrev nBg:=jI 1607190
abbrev nBh:=jI 1746455
abbrev nBi:=jI 2016791
abbrev nBj:=jI 2286610
abbrev nBk:=jI 2503435
abbrev nBl:=jI 263046
abbrev nBm:=jI 263688
abbrev nBn:=jI 394504
abbrev nBp:=jI 533901
abbrev nBq:=jI 804372
abbrev nBr:=jI 939542
abbrev nBs:=Proof.sum 14 6
abbrev nBt:=jI 1070614
abbrev nBu:=jI 1205782
abbrev nBv:=jI 1345043
abbrev nBw:=jI 1412
abbrev nBx:=jI 1607316
abbrev nBy:=jI 1611289
abbrev nBz:=jI 1615384
abbrev nB0:=jI 1668
abbrev nB1:=jI 1750553
abbrev nB3:=jI 1967123
abbrev nB5:=jI 2626831
abbrev nB6:=jI 3093778
abbrev nB7:=jI 394251
abbrev nB8:=jI 398857
abbrev nB9:=jI 525450
abbrev nCA:=jI 525575
abbrev nCB:=jI 1201554
abbrev nCC:=jI 1205905
abbrev nCD:=jI 1471892
abbrev nCE:=jI 1471893
abbrev nCF:=jI 1472020
abbrev nCG:=jI 1476116
abbrev nCH:=jI 1480217
abbrev nCI:=jI 1611155
abbrev nCJ:=jI 1615382
abbrev nCK:=jI 1738134
abbrev nCL:=jI 1742227
abbrev nCM:=jI 1742230
abbrev nCN:=jI 1746452
abbrev nCO:=jI 1750549
abbrev nCP:=jI 2287131
abbrev nCQ:=jI 263813
abbrev nCR:=jI 263944
abbrev nCS:=jI 263945
abbrev nCT:=jI 2827791
abbrev nCU:=jI 525962
abbrev nCV:=jI 526087
abbrev nCW:=jI 668428
abbrev nCX:=jI 1062287
abbrev nCY:=jI 1074707
abbrev nCZ:=jI 1074710
abbrev nCa:=jI 1201552
abbrev nCb:=jI 1205906
abbrev nCc:=jI 1341077
abbrev nCd:=jI 1471889
abbrev nCe:=jI 1472019
abbrev nCf:=jI 1472021
abbrev nCg:=jI 1607193
abbrev nCh:=jI 1615383
abbrev nCi:=jI 1738130
abbrev nCj:=jI 1742357
abbrev nCk:=jI 1877529
abbrev nCl:=jI 1881623
abbrev nCm:=jI 1881626
abbrev nCp:=jI 2426128
abbrev nCq:=jI 263560
abbrev nCs:=jI 394124
abbrev nCt:=jI 394636
abbrev nCu:=jI 394637
abbrev nCv:=jI 398599
abbrev nCw:=jI 398856
abbrev nCx:=jI 4727952
abbrev nCy:=jI 534032
abbrev nCz:=jI 804371
abbrev nC0:=jI 1062290
abbrev nC1:=jI 1066129
abbrev nC2:=jI 1074577
abbrev nC3:=jI 1201807
abbrev nC4:=jI 1205654
abbrev nC5:=jI 1209625
abbrev nC6:=jI 1209881
abbrev nC7:=jI 1336722
abbrev nC8:=jI 1336725
abbrev nC9:=jI 1341073
abbrev nDA:=jI 1345050
abbrev nDB:=jI 1472024
abbrev nDC:=jI 1475988
abbrev nDD:=jI 1607057
abbrev nDE:=jI 1607191
abbrev nDF:=jI 1615128
abbrev nDG:=jI 1734034
abbrev nDH:=jI 1738132
abbrev nDI:=jI 1877524
abbrev nDJ:=jI 1881622
abbrev nDK:=jI 1885719
abbrev nDL:=jI 2016792
abbrev nDM:=jI 2286612
abbrev nDN:=jI 2290707
abbrev nDO:=jI 2504074
abbrev nDP:=jI 263045
abbrev nDQ:=jI 263183
abbrev nDR:=jI 263563
abbrev nDS:=jI 263818
abbrev nDT:=jI 263946
abbrev nDU:=jI 2757646
abbrev nDV:=jI 2884627
abbrev nDW:=jI 3101971
abbrev nDX:=jI 394763
abbrev nDY:=jI 398985
abbrev nDc:=jI 525321
abbrev nDd:=jI 525577
abbrev nDe:=jI 525579
abbrev nDf:=jI 533642
abbrev nDg:=jI 656774
abbrev nDh:=jI 939411
abbrev nDi:=jI 1201553
abbrev nDj:=jI 1201555
abbrev nDk:=jI 1205779
abbrev nDl:=jI 1205903
abbrev nDm:=jI 1336850
abbrev nDn:=jI 1340949
abbrev nDo:=jI 1413
abbrev nDp:=jI 1443351
abbrev nDq:=jI 1467796
abbrev nDr:=jI 1472018
abbrev nDs:=jI 1472023
abbrev nDt:=jI 1472026
abbrev nDu:=jI 1615386
abbrev nDv:=jI 1615387
abbrev nDw:=jI 1738133
abbrev nDx:=jI 1742356
abbrev nDy:=jI 1742484
abbrev nDz:=jI 1746454
abbrev nD0:=jI 1836306
abbrev nD1:=jI 1877522
abbrev nD2:=jI 1877526
abbrev nD3:=jI 1877527
abbrev nD4:=jI 1881621
abbrev nD5:=jI 1967122
abbrev nD7:=jI 2012696
abbrev nD8:=jI 2012697
abbrev nEB:=jI 2098450
abbrev nEC:=jI 2549008
abbrev nED:=jI 263048
abbrev nEE:=jI 2757905
abbrev nEF:=jI 3028241
abbrev nEG:=jI 3503378
abbrev nEH:=jI 394758
abbrev nEI:=jI 394887
abbrev nEJ:=jI 394890
abbrev nEK:=jI 4465938
abbrev nEL:=jI 804373
abbrev nEM:=Proof.sum 13 8
abbrev nEN:=jI 1062288
abbrev nEO:=jI 1062414
abbrev nEP:=jI 1066384
abbrev nEQ:=jI 1066386
abbrev nER:=jI 1181208
abbrev nES:=jI 1201689
abbrev nET:=jI 1205904
abbrev nEU:=jI 1209748
abbrev nEV:=jI 132741
abbrev nEW:=jI 132874
abbrev nEX:=jI 1336724
abbrev nEY:=jI 1336981
abbrev nEZ:=jI 1340954
abbrev nEa:=jI 1345171
abbrev nEb:=jI 1472025
abbrev nEc:=jI 1475985
abbrev nEd:=jI 1475986
abbrev nEe:=jI 1475989
abbrev nEf:=jI 1480212
abbrev nEg:=jI 1606803
abbrev nEh:=jI 1607060
abbrev nEi:=jI 1607063
abbrev nEj:=jI 1611030
abbrev nEk:=jI 1611152
abbrev nEl:=jI 1738131
abbrev nEm:=jI 1746065
abbrev nEn:=jI 1746322
abbrev nEo:=jI 1746326
abbrev nEp:=jI 1750550
abbrev nEq:=jI 1750554
abbrev nEr:=jI 1836049
abbrev nEs:=jI 1881620
abbrev nEu:=jI 2012694
abbrev nEw:=jI 2020887
abbrev nEx:=jI 2020889
abbrev nEz:=jI 2147864
abbrev nE2:=jI 2283034
abbrev nE3:=jI 2291224
abbrev nE4:=jI 2417934
abbrev nE5:=jI 2417937
abbrev nE6:=jI 2549006
abbrev nE7:=jI 2549264
abbrev nE8:=jI 2622739
abbrev nE9:=jI 263302
abbrev nFA:=jI 263689
abbrev nFC:=jI 3236881
abbrev nFD:=jI 3363858
abbrev nFE:=jI 398855
abbrev nFF:=jI 398986
abbrev nFG:=jI 4596625
abbrev nFH:=jI 787984
abbrev nFI:=jI 787987
abbrev nFJ:=jI 787988
abbrev nFK:=jI 787989
abbrev nFM:=jI 939410
abbrev nFN:=jI 1050130
abbrev nFO:=jI 1062286
abbrev nFP:=jI 1066130
abbrev nFQ:=jI 1070481
abbrev nFR:=jI 1070612
abbrev nFS:=jI 1181202
abbrev nFT:=jI 1181205
abbrev nFU:=jI 1181206
abbrev nFV:=jI 1201297
abbrev nFW:=jI 1201298
abbrev nFX:=jI 1201550
abbrev nFY:=jI 1205651
abbrev nFZ:=jI 1205909
abbrev nFa:=jI 132742
abbrev nFb:=jI 1336721
abbrev nFc:=jI 1336726
abbrev nFd:=jI 1340820
abbrev nFe:=jI 1467794
abbrev nFf:=jI 1471887
abbrev nFg:=jI 1472022
abbrev nFh:=jI 1472143
abbrev nFi:=jI 1472147
abbrev nFj:=jI 1472149
abbrev nFk:=jI 1475990
abbrev nFl:=jI 1476115
abbrev nFm:=jI 1476242
abbrev nFn:=jI 1602838
abbrev nFo:=jI 1606802
abbrev nFp:=jI 1607058
abbrev nFq:=jI 1607059
abbrev nFr:=jI 1607188
abbrev nFs:=jI 1607192
abbrev nFt:=jI 1611154
abbrev nFu:=jI 1742360
abbrev nFv:=jI 1746459
abbrev nFw:=jI 1967247
abbrev nFx:=jI 2004372
abbrev nFy:=jI 2012692
abbrev nFz:=jI 2098192
abbrev nF0:=jI 2098448
abbrev nF1:=jI 2155794
abbrev nF2:=jI 2229266
abbrev nF5:=jI 2360337
abbrev nF6:=jI 2413965
abbrev nF8:=jI 2417936
abbrev nF9:=jI 2418200
abbrev nGA:=jI 2426131
abbrev nGB:=jI 2561168
abbrev nGD:=jI 2757904
abbrev nGE:=jI 2819345
abbrev nGF:=jI 2827281
abbrev nGG:=jI 2827536
abbrev nGH:=jI 2958356
abbrev nGI:=jI 3028242
abbrev nGJ:=jI 3097873
abbrev nGK:=jI 3101713
abbrev nGL:=jI 3228690
abbrev nGM:=jI 3237138
abbrev nGO:=jI 394255
abbrev nGP:=jI 394380
abbrev nGS:=jI 4728081
abbrev nGU:=jI 529804
abbrev nGV:=jI 530064
abbrev nGW:=jI 534160
abbrev nGX:=jI 668430
abbrev nGY:=jI 935445
abbrev nGZ:=jI 939409
abbrev nGa:=jI 939412
abbrev nGb:=jI 939539
abbrev nGc:=jI 1050134
abbrev nGd:=jI 1070479
abbrev nGe:=jI 1070480
abbrev nGf:=jI 1070611
abbrev nGg:=jI 1074579
abbrev nGh:=jI 1193365
abbrev nGi:=jI 1197459
abbrev nGj:=jI 1201682
abbrev nGk:=jI 1201801
abbrev nGl:=jI 1205646
abbrev nGm:=jI 1205648
abbrev nGn:=jI 1205780
abbrev nGo:=jI 1205784
abbrev nGp:=jI 1205785
abbrev nGq:=jI 1205908
abbrev nGr:=jI 1209624
abbrev nGs:=jI 1209882
abbrev nGt:=jI 1312277
abbrev nGu:=jI 1312279
abbrev nGv:=jI 132485
abbrev nGw:=jI 1336466
abbrev nGx:=jI 1336720
abbrev nGy:=jI 1336723
abbrev nGz:=jI 1336975
abbrev nG0:=jI 1336978
abbrev nG1:=jI 1340819
abbrev nG2:=jI 1340823
abbrev nG3:=jI 1340953
abbrev nG4:=jI 1344918
abbrev nG5:=jI 1467922
abbrev nG6:=jI 1475730
abbrev nG7:=jI 1476114
abbrev nG8:=jI 1476241
abbrev nG9:=jI 1476245
abbrev nHA:=jI 1479961
abbrev nHB:=jI 1574422
abbrev nHC:=jI 1606799
abbrev nHD:=jI 1606934
abbrev nHE:=jI 1607062
abbrev nHF:=jI 1611032
abbrev nHG:=jI 1611156
abbrev nHH:=jI 1611283
abbrev nHI:=jI 1615380
abbrev nHJ:=jI 1670
abbrev nHK:=jI 1734163
abbrev nHL:=jI 1737878
abbrev nHM:=jI 1741974
abbrev nHN:=jI 1742355
abbrev nHO:=jI 1746324
abbrev nHP:=jI 1750296
abbrev nHQ:=jI 1750423
abbrev nHR:=jI 1750547
abbrev nHT:=jI 1881370
abbrev nHW:=jI 1885721
abbrev nHY:=jI 2012180
abbrev nHZ:=jI 2098451
abbrev nHb:=jI 2151961
abbrev nHc:=jI 2155793
abbrev nHd:=jI 2156055
abbrev nHe:=jI 2229522
abbrev nHf:=jI 2286864
abbrev nHg:=jI 2287122
abbrev nHh:=jI 2287129
abbrev nHj:=jI 2290963
abbrev nHl:=jI 2364300
abbrev nHm:=jI 2417681
abbrev nHo:=jI 2422033
abbrev nHp:=jI 2425874
abbrev nHq:=jI 2503818
abbrev nHt:=jI 263176
abbrev nHu:=jI 263439
abbrev nHv:=jI 263564
abbrev nHx:=jI 2827537
abbrev nH0:=jI 2966801
abbrev nH1:=jI 3089682
abbrev nH2:=jI 3093776
abbrev nH3:=jI 3232786
abbrev nH4:=jI 3363859
abbrev nH5:=jI 3367954
abbrev nH6:=jI 394125
abbrev nH7:=jI 394128
abbrev nH8:=jI 394252
abbrev nH9:=jI 394381
abbrev nIA:=jI 394760
abbrev nIB:=jI 395018
abbrev nIC:=jI 398475
abbrev nID:=jI 399111
abbrev nIH:=jI 4596879
abbrev nIK:=jI 4736274
abbrev nIM:=jI 526088
abbrev nIN:=jI 533768
abbrev nIO:=jI 534157
abbrev nIQ:=jI 665232
abbrev nIR:=jI 787728
abbrev nIS:=jI 787856
abbrev nIT:=jI 787986
abbrev nIU:=jI 804369
abbrev nIV:=jI 804370
abbrev nIW:=jI 939536
abbrev nIX:=jI 939538
abbrev nIY:=jI 1062030
abbrev nIZ:=jI 1062033
abbrev nIa:=jI 1062034
abbrev nIb:=jI 1062415
abbrev nIc:=jI 1066381
abbrev nId:=jI 1066385
abbrev nIe:=jI 1066633
abbrev nIf:=jI 1197457
abbrev nIg:=jI 1201685
abbrev nIh:=jI 1201690
abbrev nIi:=jI 1201806
abbrev nIj:=jI 1205391
abbrev nIk:=jI 1205393
abbrev nIl:=jI 1205786
abbrev nIm:=jI 1205902
abbrev nIn:=jI 1209623
abbrev nIo:=jI 1209626
abbrev nIp:=jI 1209746
abbrev nIq:=jI 1209875
abbrev nIr:=jI 1312280
abbrev nIs:=jI 132486
abbrev nIt:=jI 1336467
abbrev nIu:=jI 1336851
abbrev nIv:=jI 1336852
abbrev nIw:=jI 1336854
abbrev nIx:=jI 1336855
abbrev nIy:=jI 1340816
abbrev nIz:=jI 1340818
abbrev nI0:=jI 1344791
abbrev nI1:=jI 1344914
abbrev nI2:=jI 1345042
abbrev nI3:=jI 1443349
abbrev nI4:=jI 1443353
abbrev nI5:=jI 1463702
abbrev nI6:=jI 1467537
abbrev nI7:=jI 1467797
abbrev nI8:=jI 1467923
abbrev nI9:=jI 1468050
abbrev nJA:=jI 1471639
abbrev nJB:=jI 1471895
abbrev nJC:=jI 1475865
abbrev nJD:=jI 1475984
abbrev nJE:=jI 1475987
abbrev nJF:=jI 1479699
abbrev nJG:=jI 1480088
abbrev nJH:=jI 1574424
abbrev nJI:=jI 1602961
abbrev nJJ:=jI 1606804
abbrev nJK:=jI 1607189
abbrev nJL:=jI 1607194
abbrev nJM:=jI 1607315
abbrev nJN:=jI 1607317
abbrev nJO:=jI 1611153
abbrev nJP:=jI 1611160
abbrev nJQ:=jI 1611284
abbrev nJR:=jI 1611413
abbrev nJS:=jI 1615129
abbrev nJT:=jI 1741975
abbrev nJU:=jI 1742225
abbrev nJV:=jI 1742226
abbrev nJW:=jI 1742231
abbrev nJX:=jI 1742359
abbrev nJY:=jI 1742362
abbrev nJZ:=jI 1746323
abbrev nJb:=jI 1750555
abbrev nJc:=jI 1873430
abbrev nJd:=jI 1877395
abbrev nJe:=jI 1877530
abbrev nJf:=jI 1881368
abbrev nJg:=jI 1881493
abbrev nJh:=jI 1881619
abbrev nJi:=jI 1885717
abbrev nJj:=jI 1885718
abbrev nJk:=jI 1885720
abbrev nJl:=jI 1885722
abbrev nJm:=jI 1885723
abbrev nJn:=jI 2012181
abbrev nJo:=jI 2012439
abbrev nJp:=jI 2012564
abbrev nJt:=jI 2151962
abbrev nJu:=jI 2155663
abbrev nJv:=jI 2279058
abbrev nJw:=jI 2286608
abbrev nJx:=jI 2287126
abbrev nJz:=jI 2291227
abbrev nJ0:=jI 2360592
abbrev nJ1:=jI 2360593
abbrev nJ2:=jI 2393099
abbrev nJ3:=jI 2417935
abbrev nJ4:=jI 2417938
abbrev nJ5:=jI 2421778
abbrev nJ6:=jI 2426000
abbrev nJ7:=jI 2626575
abbrev nJ8:=jI 2626830
abbrev nKA:=jI 263304
abbrev nKB:=jI 263434
abbrev nKC:=jI 263562
abbrev nKD:=jI 264072
abbrev nKE:=jI 2688017
abbrev nKF:=jI 2696465
abbrev nKI:=jI 2827282
abbrev nKJ:=jI 2827408
abbrev nKK:=jI 2831635
abbrev nKM:=jI 2962706
abbrev nKO:=jI 2966803
abbrev nKP:=jI 3093523
abbrev nKR:=jI 3101714
abbrev nKS:=jI 3236882
abbrev nKT:=jI 3372050
abbrev nKU:=jI 3503122
abbrev nKV:=jI 3638291
abbrev nKX:=jI 394374
abbrev nKY:=jI 394506
abbrev nKZ:=jI 394508
abbrev nKa:=jI 394638
abbrev nKb:=jI 394889
abbrev nKc:=jI 398473
abbrev nKd:=jI 398604
abbrev nKe:=jI 398731
abbrev nKf:=jI 398859
abbrev nKg:=jI 399114
abbrev nKi:=jI 4596754
abbrev nKj:=jI 4727825
abbrev nKk:=jI 4727953
abbrev nKl:=jI 4727954
abbrev nKm:=jI 4728208
abbrev nKn:=jI 4858898
abbrev nKo:=jI 525193
abbrev nKp:=jI 525323
abbrev nKq:=jI 525831
abbrev nKr:=jI 529805
abbrev nKs:=jI 529931
abbrev nKt:=jI 533644
abbrev nKu:=jI 533899
abbrev nKv:=jI 533903
abbrev nKw:=jI 534031
abbrev nKx:=jI 668556
abbrev nKy:=jI 668686
abbrev nKz:=jI 669062
abbrev nK0:=jI 669198
abbrev nK1:=jI 669201
abbrev nK2:=jI 800145
abbrev nK3:=jI 919060
abbrev nK4:=jI 935443
abbrev nK5:=jI 935444
abbrev nK6:=jI 939413
abbrev nK7:=jI 1049998
abbrev nK8:=jI 1050000
abbrev nK9:=jI 1050132
abbrev nLA:=jI 1053837
abbrev nLB:=jI 1066120
abbrev nLC:=jI 1066638
abbrev nLD:=jI 1070482
abbrev nLE:=jI 1070613
abbrev nLF:=jI 1070616
abbrev nLG:=jI 1070734
abbrev nLH:=jI 1070736
abbrev nLI:=jI 1074712
abbrev nLJ:=jI 1181204
abbrev nLK:=jI 1181209
abbrev nLL:=jI 1197458
abbrev nLM:=jI 1201294
abbrev nLN:=jI 1201681
abbrev nLO:=jI 1201687
abbrev nLP:=jI 1201812
abbrev nLQ:=jI 1201813
abbrev nLR:=jI 1205527
abbrev nLS:=jI 1205645
abbrev nLT:=jI 1205649
abbrev nLU:=jI 1205650
abbrev nLV:=jI 1209489
abbrev nLW:=jI 1209874
abbrev nLX:=jI 1312025
abbrev nLY:=jI 1312281
abbrev nLZ:=jI 132487
abbrev nLa:=jI 1336465
abbrev nLb:=jI 1336856
abbrev nLc:=jI 1336858
abbrev nLd:=jI 1336977
abbrev nLe:=jI 1340561
abbrev nLf:=jI 1340567
abbrev nLg:=jI 1340814
abbrev nLh:=jI 1340815
abbrev nLi:=jI 1340817
abbrev nLj:=jI 1340946
abbrev nLk:=jI 1341070
abbrev nLl:=jI 1341076
abbrev nLm:=jI 1344915
abbrev nLn:=jI 1345040
abbrev nLo:=jI 1345173
abbrev nLp:=jI 1443350
abbrev nLq:=jI 1471896
abbrev nLr:=jI 1475734
abbrev nLs:=jI 1475864
abbrev nLt:=jI 1475866
abbrev nLu:=jI 1475991
abbrev nLv:=jI 1476240
abbrev nLw:=jI 1479958
abbrev nLx:=jI 1479960
abbrev nLy:=jI 1480086
abbrev nLz:=jI 1480340
abbrev nL0:=jI 1598868
abbrev nL1:=jI 1602965
abbrev nL2:=jI 1603216
abbrev nL3:=jI 1603221
abbrev nL4:=jI 1606807
abbrev nL5:=jI 1607186
abbrev nL6:=jI 1607311
abbrev nL7:=jI 1607313
abbrev nL9:=jI 1611031
abbrev nMA:=jI 1611159
abbrev nMB:=jI 1611410
abbrev nMC:=jI 1611412
abbrev nMD:=jI 1615379
abbrev nME:=jI 1734036
abbrev nMF:=jI 1734038
abbrev nMG:=jI 1738135
abbrev nMI:=jI 1742100
abbrev nMJ:=jI 1742104
abbrev nMK:=jI 1742228
abbrev nML:=jI 1742354
abbrev nMM:=jI 1742358
abbrev nMN:=jI 1742485
abbrev nMO:=jI 1746069
abbrev nMP:=jI 1746200
abbrev nMQ:=jI 1746451
abbrev nMR:=jI 1750297
abbrev nMS:=jI 1750298
abbrev nMU:=jI 1873302
abbrev nMV:=jI 1877014
abbrev nMW:=jI 1877396
abbrev nMX:=jI 1877400
abbrev nMY:=jI 1877401
abbrev nMZ:=jI 1881361
abbrev nMa:=jI 1881369
abbrev nMb:=jI 1885464
abbrev nMc:=jI 1967120
abbrev nMd:=jI 2008596
abbrev nMe:=jI 2012310
abbrev nMf:=jI 2012693
abbrev nMg:=jI 2012698
abbrev nMh:=jI 2016534
abbrev nMi:=jI 2016535
abbrev nMj:=jI 2016789
abbrev nMk:=jI 2020886
abbrev nMl:=jI 2020888
abbrev nMm:=jI 2020891
abbrev nMo:=jI 2102668
abbrev nMp:=jI 2143635
abbrev nMq:=jI 2147349
abbrev nMr:=jI 2147861
abbrev nMs:=jI 2151958
abbrev nMt:=jI 2156057
abbrev nMw:=jI 2233739
abbrev nMx:=jI 2278804
abbrev nMy:=jI 2278933
abbrev nMz:=jI 2282646
abbrev nM0:=jI 2282903
abbrev nM1:=jI 2283032
abbrev nM3:=jI 2287120
abbrev nM4:=jI 2287124
abbrev nM5:=jI 2287127
abbrev nM6:=jI 2287130
abbrev nM7:=jI 2291225
abbrev nM8:=jI 2360464
abbrev nM9:=jI 2360465
abbrev nNA:=jI 2360594
abbrev nNE:=jI 2421904
abbrev nNG:=jI 2422295
abbrev nNJ:=jI 2425999
abbrev nNL:=jI 2426127
abbrev nNN:=jI 2491666
abbrev nNQ:=jI 2553105
abbrev nNR:=jI 2557202
abbrev nNS:=jI 2557465
abbrev nNU:=jI 2626573
abbrev nNW:=jI 2626829
abbrev nNX:=jI 262919
abbrev nNY:=jI 263181
abbrev nNZ:=jI 263303
abbrev nNa:=jI 263306
abbrev nNb:=jI 263307
abbrev nNc:=jI 263557
abbrev nNd:=jI 2692116
abbrev nNe:=jI 2692632
abbrev nNf:=jI 2819344
abbrev nNg:=jI 2823442
abbrev nNh:=jI 2827283
abbrev nNi:=jI 2827284
abbrev nNj:=jI 2827538
abbrev nNk:=jI 2831380
abbrev nNl:=jI 2831632
abbrev nNm:=jI 2884628
abbrev nNn:=jI 2888718
abbrev nNo:=jI 2888721
abbrev nNp:=jI 2889234
abbrev nNs:=jI 2937875
abbrev nNt:=jI 2958355
abbrev nNu:=jI 2962705
abbrev nNw:=jI 2966802
abbrev nNx:=jI 3097875
abbrev nNy:=jI 3101969
abbrev nNz:=jI 3101970
abbrev nN0:=jI 3359761
abbrev nN1:=jI 3367952
abbrev nN2:=jI 3499026
abbrev nN3:=jI 394122
abbrev nN4:=jI 394509
abbrev nN6:=jI 398217
abbrev nN7:=jI 398348
abbrev nN8:=jI 398606
abbrev nN9:=jI 398733
abbrev nOA:=jI 398862
abbrev nOB:=jI 398984
abbrev nOK:=jI 4727951
abbrev nOL:=jI 4998542
abbrev nOM:=jI 525449
abbrev nON:=jI 525582
abbrev nOO:=jI 525704
abbrev nOP:=jI 525833
abbrev nOQ:=jI 525840
abbrev nOR:=jI 525961
abbrev nOS:=jI 525967
abbrev nOT:=jI 526089
abbrev nOU:=jI 529547
abbrev nOV:=jI 533387
abbrev nOW:=jI 534284
abbrev nOX:=jI 534286
abbrev nOY:=jI 656652
abbrev nOZ:=jI 656781
abbrev nOa:=jI 656916
abbrev nOb:=jI 656917
abbrev nOc:=jI 668685
abbrev nOd:=jI 668944
abbrev nOe:=jI 669197
abbrev nOf:=jI 787858
abbrev nOg:=jI 787990
abbrev nOh:=jI 804230
abbrev nOi:=jI 919059
abbrev nOj:=jI 919061
abbrev nOk:=jI 935058
abbrev nOl:=jI 1050002
abbrev nOm:=jI 1050135
abbrev nOn:=jI 1053836
abbrev nOo:=jI 1062289
abbrev nOp:=jI 1066126
abbrev nOq:=jI 1066510
abbrev nOr:=jI 1070354
abbrev nOs:=jI 1070615
abbrev nOt:=jI 1070738
abbrev nOu:=jI 1074455
abbrev nOv:=jI 1074456
abbrev nOw:=jI 1181074
abbrev nOx:=jI 1193366
abbrev nOy:=jI 1197454
abbrev nOz:=jI 1197456
abbrev nO0:=jI 1197460
abbrev nO1:=jI 1201299
abbrev nO2:=jI 1201556
abbrev nO3:=jI 1201686
abbrev nO4:=jI 1201688
abbrev nO5:=jI 1205392
abbrev nO6:=jI 1205394
abbrev nO7:=jI 1205395
abbrev nO8:=jI 1205529
abbrev nO9:=jI 1205655
abbrev nPA:=jI 1205777
abbrev nPB:=jI 1205787
abbrev nPC:=jI 1205907
abbrev nPD:=jI 1209488
abbrev nPE:=jI 1209744
abbrev nPF:=jI 1209745
abbrev nPG:=jI 1209747
abbrev nPH:=jI 1210001
abbrev nPI:=jI 1312274
abbrev nPJ:=jI 1328528
abbrev nPK:=jI 1332883
abbrev nPL:=jI 1336463
abbrev nPM:=jI 1336719
abbrev nPN:=jI 1336974
abbrev nPO:=jI 1336980
abbrev nPP:=jI 1340944
abbrev nPQ:=jI 1341074
abbrev nPR:=jI 1344785
abbrev nPS:=jI 1344794
abbrev nPT:=jI 1344916
abbrev nPU:=jI 1443355
abbrev nPV:=jI 1463700
abbrev nPW:=jI 1467540
abbrev nPX:=jI 1471638
abbrev nPY:=jI 1471641
abbrev nPZ:=jI 1471888
abbrev nPa:=jI 1471897
abbrev nPb:=jI 1475731
abbrev nPc:=jI 1475863
abbrev nPd:=jI 1475994
abbrev nPe:=jI 1476244
abbrev nPf:=jI 1480211
abbrev nPg:=jI 1602701
abbrev nPh:=jI 1602967
abbrev nPi:=jI 1603092
abbrev nPj:=jI 1603093
abbrev nPk:=jI 1603219
abbrev nPl:=jI 1606801
abbrev nPm:=jI 1606808
abbrev nPn:=jI 1606936
abbrev nPo:=jI 1606937
abbrev nPp:=jI 1607054
abbrev nPq:=jI 1607056
abbrev nPr:=jI 1607061
abbrev nPs:=jI 1607064
abbrev nPt:=jI 1607310
abbrev nPu:=jI 1610772
abbrev nPv:=jI 1610903
abbrev nPw:=jI 1611033
abbrev nPx:=jI 1611034
abbrev nPy:=jI 1611158
abbrev nPz:=jI 1615122
abbrev nP0:=jI 1615252
abbrev nP1:=jI 1615253
abbrev nP2:=jI 1705364
abbrev nP3:=jI 1705493
abbrev nP4:=jI 1705494
abbrev nP5:=jI 1705619
abbrev nP6:=jI 1734289
abbrev nP7:=jI 1738128
abbrev nP8:=jI 1738258
abbrev nP9:=jI 1738261
abbrev nQA:=jI 1738262
abbrev nQB:=jI 1742106
abbrev nQC:=jI 1742229
abbrev nQD:=jI 1742361
abbrev nQE:=jI 1742479
abbrev nQF:=jI 1742482
abbrev nQG:=jI 1742483
abbrev nQH:=jI 1746066
abbrev nQI:=jI 1746072
abbrev nQJ:=jI 1746203
abbrev nQK:=jI 1746578
abbrev nQL:=jI 1750294
abbrev nQM:=jI 1750416
abbrev nQN:=jI 1750424
abbrev nQO:=jI 1750677
abbrev nQQ:=jI 1836431
abbrev nQR:=jI 1869206
abbrev nQS:=jI 1873303
abbrev nQT:=jI 1873433
abbrev nQU:=jI 1877011
abbrev nQV:=jI 1877146
abbrev nQW:=jI 1877394
abbrev nQX:=jI 1877528
abbrev nQY:=jI 1881105
abbrev nQZ:=jI 1881109
abbrev nQa:=jI 1881489
abbrev nQb:=jI 1881494
abbrev nQc:=jI 1881627
abbrev nQd:=jI 1885466
abbrev nQg:=jI 2000279
abbrev nQh:=jI 2004118
abbrev nQi:=jI 2004499
abbrev nQj:=jI 2008468
abbrev nQk:=jI 2008598
abbrev nQl:=jI 2008719
abbrev nQn:=jI 2012438
abbrev nQo:=jI 2012690
abbrev nQp:=jI 2016273
abbrev nQq:=jI 2016537
abbrev nQs:=jI 2020890
abbrev nQt:=jI 2143254
abbrev nQu:=jI 2151566
abbrev nQv:=jI 2151705
abbrev nQw:=jI 2151954
abbrev nQx:=jI 2151959
abbrev nQy:=jI 2151960
abbrev nQz:=jI 2155661
abbrev nQ0:=jI 2155662
abbrev nQ2:=jI 2155927
abbrev nQ4:=jI 2156054
abbrev nQ5:=jI 2156056
abbrev nQ6:=jI 2156060
abbrev nQ8:=jI 2229265
abbrev nQ9:=jI 2233228
abbrev nRA:=jI 2237709
abbrev nRB:=jI 2270744
abbrev nRC:=jI 2274454
abbrev nRG:=jI 2282902
abbrev nRH:=jI 2283029
abbrev nRI:=jI 2283031
abbrev nRL:=jI 2286996
abbrev nRN:=jI 2291226
abbrev nRP:=jI 2360849
abbrev nRQ:=jI 2364171
abbrev nRR:=jI 2368910
abbrev nRS:=jI 2369039
abbrev nRT:=jI 2409875
abbrev nRV:=jI 2413719
abbrev nRW:=jI 2413973
abbrev nRX:=jI 2417682
abbrev nRY:=jI 2418192
abbrev nRa:=jI 2422036
abbrev nRb:=jI 2422296
abbrev nRc:=jI 2422297
abbrev nRd:=jI 2491930
abbrev nRf:=jI 2507660
abbrev nRi:=jI 2556690
abbrev nRj:=jI 2556945
abbrev nRk:=jI 2556946
abbrev nRl:=jI 2557201
abbrev nRp:=jI 2663179
abbrev nRq:=jI 2688019
abbrev nRr:=jI 2688531
abbrev nRu:=jI 2823704
abbrev nRw:=jI 2827409
abbrev nRz:=jI 2831378
abbrev nR0:=jI 2884371
abbrev nR1:=jI 2884884
abbrev nR2:=jI 2885139
abbrev nR3:=jI 2888722
abbrev nR4:=jI 2888723
abbrev nR5:=jI 2888977
abbrev nR6:=jI 2905612
abbrev nR7:=jI 2962450
abbrev nR8:=jI 2962451
abbrev nR9:=jI 2962452
abbrev nSA:=jI 2962707
abbrev nSB:=jI 2966800
abbrev nSC:=jI 2967057
abbrev nSE:=jI 3085328
abbrev nSF:=jI 3094034
abbrev nSG:=jI 3097617
abbrev nSH:=jI 3097618
abbrev nSJ:=jI 3097872
abbrev nSK:=jI 3159314
abbrev nSL:=jI 3228691
abbrev nSM:=jI 3237139
abbrev nSN:=jI 3363857
abbrev nSO:=jI 3368210
abbrev nSP:=jI 3372306
abbrev nSQ:=jI 3499282
abbrev nSd:=jI 4727826
end ProximityPrize.SubmissionBinaryLower.ugQ
