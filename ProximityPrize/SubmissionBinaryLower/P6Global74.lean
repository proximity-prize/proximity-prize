import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
/-! Bounded positional representation of integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.uAQs
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 5192296858534827628530496329220096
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
 | var i => exact coeff_ok (i+1)
 | add a b u v => exact u.total v
 | sub a b u v => exact diff_ok u v
 | neg a u => simpa [encode,eval,HasCode,mul] using u.scale (-1)
 | mulL k a u | mulR a k u => simpa [encode,eval,HasCode,mul] using u.scale k

def inputs (c : Context) : Vec
 | 0 => 1
 | i+1 => c.get i

theorem eval_ok (c : Context) (e : Expr) : eval e (inputs c) = e.denote c := by
 induction e with
 | num k => simp [eval,inputs,Expr.denote]
 | var i => simp [eval,inputs,Expr.denote,Var.denote]
 | add a b u v => simp [eval,Expr.denote,u,v]
 | sub a b u v => simp [eval,Expr.denote,u,v]
 | neg a u => simp [eval,Expr.denote,u]
 | mulL k a u => simp [eval,Expr.denote,u]
 | mulR a k u => simp [eval,Expr.denote,u,mul_comm]

inductive Formula where
 | le (a b : Expr)
 | lt (a b : Expr)
 | alt (p q : Formula)
 | both (p q : Formula)

def seen (c : Context) : Formula → Prop
 | .le a b => a.denote c ≤ b.denote c
 | .lt a b => a.denote c < b.denote c
 | .alt p q => seen c p ∨ seen c q
 | .both p q => seen c p ∧ seen c q

abbrev Store := Nat → Formula
def known (c : Context) (g : Store) : Prop := ∀ i, seen c (g i)

def pick (b : Bool) : Formula → Formula
 | .alt p q => bif b then q else p
 | f => f

def follow (g : Store) (i : Nat) (b : Bool) : Store :=
 fun j => bif Nat.beq i j then pick b (g i) else g j

theorem choose {c : Context} {g : Store} (h : known c g) (i : Nat) :
 known c (follow g i false) ∨ known c (follow g i true) := by
 have step (s : Bool) (hs : seen c (pick s (g i))) : known c (follow g i s) := by
  intro j
  by_cases e : i = j
  ·subst j; simpa [follow] using hs
  ·simpa [follow,e] using h j
 have split : seen c (pick false (g i)) ∨ seen c (pick true (g i)) := by
  have u := h i
  cases eq : g i with
  | le a b | lt a b | both a b => rw [eq] at u; exact Or.inl u
  | alt p q => rw [eq] at u; exact u
 exact split.imp (step false) (step true)

def Can (c : Context) (x : Code) : Prop :=
 ∃ f, HasCode x f ∧ f (inputs c) ≤ 0

theorem zero_ok (c : Context) : Can c (atom 0) :=
 ⟨fun _ => 0, by simpa [HasCode,atom] using Fits.done le_rfl, le_rfl⟩

def project (s : Bool) : Formula → Formula
 | .both p q => bif s then q else p
 | f => f

def row : Formula → Code
 | .le a b => diff (encode a) (encode b)
 | .lt a b => inc (diff (encode a) (encode b)) (atom 1)
 | .alt _ _ | .both _ _ => atom 0

theorem extract {c : Context} {f : Formula} (h : seen c f) (s : Bool) :
 Can c (row (project s f)) := by
 have atomOk : ∀ {g : Formula}, seen c g → Can c (row g) := by
  intro g hg
  cases g with
  | le a b =>
    refine ⟨_, diff_ok (enc_ok a) (enc_ok b), ?_⟩
    simpa [eval_ok] using sub_nonpos.mpr hg
  | lt a b =>
    refine ⟨_, (diff_ok (enc_ok a) (enc_ok b)).total (atom_ok 1), ?_⟩
    simp only [eval_ok,inputs,mul_one]
    change a.denote c - b.denote c + 1 ≤ 0
    have : a.denote c < b.denote c := hg
    omega
  | alt | both => exact zero_ok _
 cases f with
 | le | lt | alt => exact atomOk h
 | both p q =>
   cases s
   ·exact atomOk h.1
   ·exact atomOk h.2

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

/-- The low eleven bits in a slot select a hypothesis and projection.
The remaining bits give the multiplier. The soundness proof works for
every packet and does not assume any property of the encoding. -/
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
/-- A proof can also cite an original assumption directly. The first 512
positions of the initial context have a second address, starting at 512.
Both contexts contain true formulas, so soundness is independent of the
choice of address. -/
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

/-- Pure-`Nat` triple representing `(p - n : Int)` and radius `r`. -/
structure N3 where
  p : Nat
  n : Nat
  r : Nat

/-- Normalized code: `(if neg then -(mag : Int) else (mag : Int), rad)`. -/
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
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 112 (Nat.succ i)), 0, 1⟩)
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
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg 5192296858534827628530496329220095)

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
theorem encExpr_var (i : Nat) : encExpr (.var i) = ⟨Nat.shiftLeft 1 (Nat.mul 112 (Nat.succ i)), 0, 1⟩ := rfl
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
    change ((1 <<< (112 * (i + 1)) : Nat) : Int) = base67 ^ (i + 1)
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

theorem rgetC_eq (t : RArray EncF) (i : Nat) : rgetC t i = rget t i := by
  cases i <;> rfl

theorem rgetC_present {c : Context} {t : RArray EncF} (h : presentEnc c t) (i : Nat) :
    seenEnc c (rgetC t i) := by
  rw [rgetC_eq]; exact rget_present h i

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
  simp only [uzV, Bool.and_eq_true, decide_eq_true_eq, base67]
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

theorem payLoop_succ (init cur : RArray EncF) (b mask n rem p neg r : Nat) :
    payLoop init cur b mask (n + 1) rem p neg r =
      let a := Nat.shiftRight (Nat.land rem mask) 11
      let s := Nat.beq (Nat.land rem 1) 1
      let idx := Nat.land (Nat.shiftRight rem 1) 511
      let ef := rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur) idx
      @NCode.casesOn (fun _ => Bool) (projEnc s ef) (fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payLoop init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoop init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl

theorem payStep_sound {c : Context} {init cur : RArray EncF}
    (b mask n rem p neg r a : Nat) (s : Bool) (ef : EncF)
    (hef : seenEnc c ef) (hc : Can c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (rem' p' neg' r' : Nat), Can c ⟨(p' : Int) - neg', r'⟩ →
      payLoop init cur b mask n rem' p' neg' r' = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projEnc s ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoop init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoop init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projEnc_sound hef s
  have hcomb := @combine_ncode c p neg r a (projEnc s ef) hc hp
  cases hv : projEnc s ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ (hcomb.2 rfl) h

theorem payLoop_sound {c : Context} {init cur : RArray EncF}
    (h0 : presentEnc c init) (h1 : presentEnc c cur) (b mask : Nat) :
    ∀ (n rem p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      payLoop init cur b mask n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hc h
  | n + 1, rem, p, neg, r, hc, h => by
    rw [payLoop_succ] at h
    have htree : presentEnc c (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur) := by
      cases Nat.beq (Nat.land rem 1024) 0
      · exact h0
      · exact h1
    exact payStep_sound b mask n rem p neg r
      (Nat.shiftRight (Nat.land rem mask) 11)
      (Nat.beq (Nat.land rem 1) 1)
      (rgetC (@Bool.casesOn (fun _ => RArray EncF) (Nat.beq (Nat.land rem 1024) 0) init cur) (Nat.land (Nat.shiftRight rem 1) 511))
      (rgetC_present htree _) hc (payLoop_sound h0 h1 b mask n) h

noncomputable def validEnc (init : RArray EncF) (p : Proof) (cur : RArray EncF) : Bool :=
  @Proof.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur =>
      let ef := rgetC cur i
      ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
    (fun b n k cur => payLoop init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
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
    have hold : seenEnc c (rgetC cur i) := by rw [rgetC_eq]; exact rget_present h1 i
    rcases pickEnc_sound hold with hl | hr
    · exact validEnc_sound h0 l _ (rset_present h1 i hl) h.1
    · exact validEnc_sound h0 r _ (rset_present h1 i hr) h.2
  | .sum b n k, cur, h1, h =>
    payLoop_sound h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (zero_ok c) h

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validFast t p) : False :=
 validEnc_sound (encTree_present h) p (encTree t) (encTree_present h) cert
end ProximityPrize.SubmissionBinaryLower.uAQs
namespace ProximityPrize.SubmissionBinaryLower.uAQs.Gap74
open Lean (RArray)
open Int.Internal.Linear
noncomputable def pay (g : Store) (d b : Nat) : Nat → Nat → Nat → Code :=
 Nat.rec (motive := fun _ => Nat → Nat → Code) (fun _ _ => atom 0)
  (fun _ rest pos k =>
   let atRow := pos + k % (1 <<< d)
   let w := (k % (1 <<< b)) >>> d
   inc (mul (Int.ofNat w) (row (project false (g atRow)))) (rest (atRow+1) (k >>> b)))

theorem pay_ok {c : Context} {g : Store} (h : known c g) (d b n pos k : Nat) :
    Can c (pay g d b n pos k) := by
 induction n generalizing pos k with
 | zero => exact zero_ok _
 | succ n ih =>
   let idx := pos + k % (1 <<< d)
   let w := (k % (1 <<< b)) >>> d
   exact combine w (extract (h idx) false) (ih (idx+1) (k >>> b))

inductive Tree where
 | s (d b n k : Nat)
 | d (i : Nat) (p q : Tree)

noncomputable def payGapStore (g : Store) (d md b mb : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ p neg r => overNat p neg r)
    (fun _ ih pos k p neg r =>
      let atRow := Nat.add pos (Nat.land k md)
      let wt := Nat.shiftRight (Nat.land k mb) d
      let pos' := Nat.add atRow 1
      let k' := Nat.shiftRight k b
      @NCode.casesOn (fun _ => Bool) (projEnc false (encFormula (g atRow))) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (ih pos' k' (Nat.add p (Nat.mul wt vm)) neg (Nat.add r (Nat.mul wt vr)))
          (ih pos' k' p (Nat.add neg (Nat.mul wt vm)) (Nat.add r (Nat.mul wt vr))))

theorem payGapStore_sound {c : Context} {g : Store} (h : known c g) (d md b mb : Nat) :
    ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      payGapStore g d md b mb n pos k p neg r = true → False
  | 0, _, _, p, neg, r, hc, hok => overNat_sound hc hok
  | n + 1, pos, k, p, neg, r, hc, hok => by
    change (let atRow := Nat.add pos (Nat.land k md)
      let wt := Nat.shiftRight (Nat.land k mb) d
      let pos' := Nat.add atRow 1
      let k' := Nat.shiftRight k b
      @NCode.casesOn (fun _ => Bool) (projEnc false (encFormula (g atRow))) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payGapStore g d md b mb n pos' k' (Nat.add p (Nat.mul wt vm)) neg (Nat.add r (Nat.mul wt vr)))
          (payGapStore g d md b mb n pos' k' p (Nat.add neg (Nat.mul wt vm)) (Nat.add r (Nat.mul wt vr)))) = true at hok
    dsimp only at hok
    set atRow := Nat.add pos (Nat.land k md)
    set wt := Nat.shiftRight (Nat.land k mb) d
    have hp := projEnc_sound (encFormula_sound (h atRow)) false
    have hcomb := @combine_ncode c p neg r wt (projEnc false (encFormula (g atRow))) hc hp
    cases hv : projEnc false (encFormula (g atRow)) with
    | mk vn vm vr =>
      rw [hv] at hok hcomb
      cases vn with
      | false => exact payGapStore_sound h d md b mb n _ _ _ _ _ (hcomb.1 rfl) hok
      | true => exact payGapStore_sound h d md b mb n _ _ _ _ _ (hcomb.2 rfl) hok

noncomputable def payGapEnc (cur : RArray EncF) (d md b mb : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ p neg r => overNat p neg r)
    (fun _ ih pos k p neg r =>
      let atRow := Nat.add pos (Nat.land k md)
      let wt := Nat.shiftRight (Nat.land k mb) d
      let pos' := Nat.add atRow 1
      let k' := Nat.shiftRight k b
      @NCode.casesOn (fun _ => Bool) (projEnc false (rgetC cur atRow)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (ih pos' k' (Nat.add p (Nat.mul wt vm)) neg (Nat.add r (Nat.mul wt vr)))
          (ih pos' k' p (Nat.add neg (Nat.mul wt vm)) (Nat.add r (Nat.mul wt vr))))

theorem payGapEnc_sound {c : Context} {cur : RArray EncF} (h : presentEnc c cur) (d md b mb : Nat) :
    ∀ (n pos k p neg r : Nat), Can c ⟨(p : Int) - neg, r⟩ →
      payGapEnc cur d md b mb n pos k p neg r = true → False
  | 0, _, _, p, neg, r, hc, hok => overNat_sound hc hok
  | n + 1, pos, k, p, neg, r, hc, hok => by
    change (let atRow := Nat.add pos (Nat.land k md)
      let wt := Nat.shiftRight (Nat.land k mb) d
      let pos' := Nat.add atRow 1
      let k' := Nat.shiftRight k b
      @NCode.casesOn (fun _ => Bool) (projEnc false (rgetC cur atRow)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payGapEnc cur d md b mb n pos' k' (Nat.add p (Nat.mul wt vm)) neg (Nat.add r (Nat.mul wt vr)))
          (payGapEnc cur d md b mb n pos' k' p (Nat.add neg (Nat.mul wt vm)) (Nat.add r (Nat.mul wt vr)))) = true at hok
    dsimp only at hok
    set atRow := Nat.add pos (Nat.land k md)
    set wt := Nat.shiftRight (Nat.land k mb) d
    have hp := projEnc_sound (rgetC_present h atRow) false
    have hcomb := @combine_ncode c p neg r wt (projEnc false (rgetC cur atRow)) hc hp
    cases hv : projEnc false (rgetC cur atRow) with
    | mk vn vm vr =>
      rw [hv] at hok hcomb
      cases vn with
      | false => exact payGapEnc_sound h d md b mb n _ _ _ _ _ (hcomb.1 rfl) hok
      | true => exact payGapEnc_sound h d md b mb n _ _ _ _ _ (hcomb.2 rfl) hok

noncomputable def accepts (g : Store) : Tree → Bool
 | .s d b n k => payGapStore g d (Nat.sub (Nat.shiftLeft 1 d) 1) b (Nat.sub (Nat.shiftLeft 1 b) 1) n 0 k 0 0 0
 | .d i p q => accepts (follow g i false) p && accepts (follow g i true) q

theorem udp {c : Context} {g : Store} (p : Tree) (a : known c g) (h : accepts g p) : False := by
 induction p generalizing g with
 | s d b n k => exact payGapStore_sound a _ _ _ _ _ 0 k 0 0 0 (zero_ok c) h
 | d i p q l r =>
   rw [accepts, Bool.and_eq_true] at h
   exact (choose a i).elim (fun u => l u h.1) (fun v => r v h.2)

noncomputable def acceptsEnc (p : Tree) (cur : RArray EncF) : Bool :=
  @Tree.rec (fun _ => RArray EncF → Bool)
    (fun d b n k cur => payGapEnc cur d (Nat.sub (Nat.shiftLeft 1 d) 1) b (Nat.sub (Nat.shiftLeft 1 b) 1) n 0 k 0 0 0)
    (fun i _ _ ihl ihr cur =>
      let ef := rgetC cur i
      ihl (rset cur i (pickEnc false ef)) && ihr (rset cur i (pickEnc true ef)))
    p cur

noncomputable def acceptsFast (t : RArray Formula) (p : Tree) : Bool :=
  acceptsEnc p (encTree t)

theorem acceptsEnc_sound {c : Context} :
    ∀ (p : Tree) (cur : RArray EncF), presentEnc c cur → acceptsEnc p cur = true → False
  | .s d b n k, cur, h1, hok =>
    payGapEnc_sound h1 d (Nat.sub (Nat.shiftLeft 1 d) 1) b (Nat.sub (Nat.shiftLeft 1 b) 1) n 0 k 0 0 0 (zero_ok c) hok
  | .d i l r, cur, h1, hok => by
    change (acceptsEnc l (rset cur i (pickEnc false (rgetC cur i))) &&
      acceptsEnc r (rset cur i (pickEnc true (rgetC cur i)))) = true at hok
    rw [Bool.and_eq_true] at hok
    have hold : seenEnc c (rgetC cur i) := by rw [rgetC_eq]; exact rget_present h1 i
    rcases pickEnc_sound hold with hl | hr
    · exact acceptsEnc_sound l _ (rset_present h1 i hl) hok.1
    · exact acceptsEnc_sound r _ (rset_present h1 i hr) hok.2

theorem uci (c : Context) (t : RArray Formula) (p : Tree) (h : present c t) (cert : acceptsFast t p) : False :=
 acceptsEnc_sound p (encTree t) (encTree_present h) cert
end ProximityPrize.SubmissionBinaryLower.uAQs.Gap74
namespace ProximityPrize.SubmissionBinaryLower.ujG
open Lean (RArray)
open Int.Internal.Linear
open uAQs
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
private abbrev s := Gap74.Tree.s
private abbrev d := Gap74.Tree.d
theorem uCiJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤-1+(-2)*x11+x6+x7)
 (r1:0≤x4)
 (r2:0≤x2)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤x10)
 (r7:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r8:0≤(-1)*x11+x13+2*x14)
 (r9:0≤x11+(-1)*x13+(-2)*x14)
 (r10:0≤-2097152+4*x15+x18+4*x19)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤(-4)*x12+x18)
 (r13:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r15:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r16:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r17:0≤(-2)*x14+(-1)*x16+x17)
 (r18:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r19:0≤-3145728+59*x1+(-3)*x11+2*x12+(-5)*x13+10*x16+(-61)*x2+(-16)*x19+(-6)*x3+(-16)*x5+5*x6+17*x8+3*x9)
 (r20:0≤40*x1+8*x13+(-12)*x16+108*x2+(-12)*x19+(-12)*x3+2*x6+9*x8)
 (r21:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r22:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r23:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r24:0≤-2097152+30*x1+(-2)*x11+2*x12+(-3)*x13+4*x16+(-28)*x2+(-6)*x19+(-4)*x3+(-16)*x5+3*x6+8*x8+2*x9)
 (r25:0≤29*x1+2*x12+x13+(-30)*x2+(-10)*x19+(-4)*x3+(-15)*x5+3*x6+8*x8)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 13 (b 6 (b 3 (b 1 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (b 2 (l (q (v 4))) (l (q (v 2))))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 5 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 9 (b 7 (l (q (v 10))) (b 8 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))))) (b 11 (b 10 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19)))))) (b 12 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (m (-4) (v 12)) (v 18)))))))) (b 19 (b 16 (b 14 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))))) (b 17 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))) (b 18 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9))))))) (b 22 (b 20 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 59 (v 1))) (m (-3) (v 11))) (m 2 (v 12))) (m (-5) (v 13))) (m 10 (v 16))) (m (-61) (v 2))) (m (-16) (v 19))) (m (-6) (v 3))) (m (-16) (v 5))) (m 5 (v 6))) (m 17 (v 8))) (m 3 (v 9))))) (b 21 (l (q (a (a (a (a (a (a (a (m 40 (v 1)) (m 8 (v 13))) (m (-12) (v 16))) (m 108 (v 2))) (m (-12) (v 19))) (m (-12) (v 3))) (m 2 (v 6))) (m 9 (v 8))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))))) (b 24 (b 23 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))) (b 25 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 30 (v 1))) (m (-2) (v 11))) (m 2 (v 12))) (m (-3) (v 13))) (m 4 (v 16))) (m (-28) (v 2))) (m (-6) (v 19))) (m (-4) (v 3))) (m (-16) (v 5))) (m 3 (v 6))) (m 8 (v 8))) (m 2 (v 9))))) (l (q (a (a (a (a (a (a (a (a (m 29 (v 1)) (m 2 (v 12))) (v 13)) (m (-30) (v 2))) (m (-10) (v 19))) (m (-4) (v 3))) (m (-15) (v 5))) (m 3 (v 6))) (m 8 (v 8))))))))))
  (d 23 (d 22 (d 21 (s 2 35 19 0xa767a70022d1c8e00ad1004506965d950003793500075514690027c8199094a9da6000000cb04252a769804a54ed30009f2066250eb4ac500d2cbb2a809f206608a4c245c83bba92ca0d1de9fee0027c8198) (s 3 36 17 0xdefaf70015a20088034b2eca815e06a168001bc9a8001d5451a011edd3a510a41958020000065840fffe3f102bc0d42d1094a9da6003dbdf6808a9fd83001d35e1be03423f42800a4195800)) (d 21 (s 1 36 20 0x68a0c8600ae18ec600ac22383083bf4fa40022bc120024a9660900c6e87f90031ba1fe0c7010c22000007ee000d2cbb2a0b9d450f80b9d450f80063743fd318e88e8b006f5772e018dd0ff0acdf2d73a25549bbe4419591fa7) (s 3 36 17 0xdefaf71034b2eca815e06a168001bc9a8001d5451a011edd3a5012953b4c000f6f7da004a54ed31000006584194a81970271b855a203dbdf6808a9fd83001d35e1be03423f428000f6f7da0))) (d 21 (s 1 37 20 0x4ea37a5008dda2b8801cb05eb21733b60f4002d27b10017d482524096b64582012d6c8b01008dbbdf000005278004a3f13641dbfbee0c0edfdf706005d558824fe32e2c920069e0ffe03d02f368707a8de9d8c05357258aa122076b) (d 22 (s 3 36 18 0xdefaf71034b2eca815e06a168001bc9a8001d5451a011edd3a50056880220078d556f0015a2008900000658412b4240202a66b424906965d95003dbdf6808a9fd83001d35e1be03423f4280078d556f0) (s 3 36 17 0xdefaf71034b2eca815e06a168001bc9a8001d5451a011edd3a5012953b4c000f6f7da004a54ed31000006584194a81970271b855a203dbdf6808a9fd83001d35e1be03423f428000f6f7da0))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDfw {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz:ℤ}
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem24:0≤(-4)*r+b)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem98:0≤-3145728+59*p+(-3)*o+2*r+(-5)*j+10*d+(-61)*v+(-16)*Zz+(-6)*z+(-16)*n₁+5*a+17*k+3*e)
 (prem99:0≤40*p+8*j+(-12)*d+108*v+(-12)*Zz+(-12)*z+2*a+9*k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem100:0≤-2097152+30*p+(-2)*o+2*r+(-3)*j+4*d+(-28)*v+(-6)*Zz+(-4)*z+(-16)*n₁+3*a+8*k+2*e)
 (prem101:0≤29*p+2*r+j+(-30)*v+(-10)*Zz+(-4)*z+(-15)*n₁+3*a+8*k)
 : False:=uCiJ (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) prem4 prem5 prem7 prem8 prem11 prem12 prem14 prem15 prem17 prem18 prem19 prem20 prem24 prem27 prem51 prem52 prem60 prem63 prem64 prem98 prem99 prem85 prem86 prem87 prem100 prem101
theorem uCiK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤-1+(-2)*x11+x6+x7)
 (r1:0≤x4)
 (r2:0≤x2)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r10:0≤(-1)*x11+x13+2*x14)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x18+4*x19)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r15:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r16:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r17:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r18:0≤(-3)*x13+2*x16+x6+x7)
 (r19:0≤(-2)*x14+(-1)*x16+x17)
 (r20:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r21:0≤-1048576+31*x1+(-1)*x11+(-1)*x13+4*x16+(-33)*x2+(-10)*x19+(-3)*x3+2*x6+9*x8+x9)
 (r22:0≤-1048576+31*x1+(-1)*x11+2*x12+(-4)*x13+9*x16+(-8)*x2+(-8)*x19+(-5)*x3+(-17)*x5+3*x6+8*x8+x9)
 (r23:0≤-3145728+59*x1+(-3)*x11+2*x12+(-5)*x13+10*x16+(-61)*x2+(-16)*x19+(-6)*x3+(-16)*x5+5*x6+17*x8+3*x9)
 (r24:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r25:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r26:0≤-1048562+4*x1+(-1)*x11+(-1)*x12+2*x13+2*x14+2*x15+(-2)*x16+(-4)*x2+(-1)*x3+(-2)*x5+x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 13 (b 6 (b 3 (b 1 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (b 2 (l (q (v 4))) (l (q (v 2))))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 5 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 9 (b 7 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (b 8 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 11 (b 10 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14)))))) (b 12 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))))))) (b 20 (b 16 (b 14 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 15 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))))) (b 18 (b 17 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7)))))) (b 19 (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7)))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17))))))) (b 23 (b 21 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (b 22 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 31 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 4 (v 16))) (m (-33) (v 2))) (m (-10) (v 19))) (m (-3) (v 3))) (m 2 (v 6))) (m 9 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 31 (v 1))) (m (-1) (v 11))) (m 2 (v 12))) (m (-4) (v 13))) (m 9 (v 16))) (m (-8) (v 2))) (m (-8) (v 19))) (m (-5) (v 3))) (m (-17) (v 5))) (m 3 (v 6))) (m 8 (v 8))) (v 9)))))) (b 25 (b 24 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 59 (v 1))) (m (-3) (v 11))) (m 2 (v 12))) (m (-5) (v 13))) (m 10 (v 16))) (m (-61) (v 2))) (m (-16) (v 19))) (m (-6) (v 3))) (m (-16) (v 5))) (m 5 (v 6))) (m 17 (v 8))) (m 3 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 26 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048562)) (m 4 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m 2 (v 15))) (m (-2) (v 16))) (m (-4) (v 2))) (m (-1) (v 3))) (m (-2) (v 5))) (v 8)) (v 9)))))))))
  (d 25 (d 24 (s 2 35 21 0x173f59a10b59fe7600492539a003523160006104c1903538116004143ae340353811606596bd5c0000094301c4d9a8b032cb5eae00d4e045a373a6a2c00a87d7870082875c600b9a6df800d72bc418770e9280ae76078429654db79) (s 2 37 20 0x3b11037002fd36a1109c9d39198059a9f37000fea614000786ac5407c650382007cdb65010ce11e920007cdb650400002d7e003b1103721d5b9e3d801cd363bd126e9e52cc1df2a0651f01591e401af15d304197ac216e019c23d240)) (d 24 (s 2 35 21 0x173f59a10b59fe7600492539a003523160006104c1903538116004143ae340353811606596bd5c0000094301c4d9a8b032cb5eae00d4e045a373a6a2c00a87d7870082875c600b9a6df800d72bc418770e9280ae76078429654db79) (s 2 37 20 0x3b11037002fd36a1109c9d39198059a9f37000fea614000786ac5407c650382037a12061100ec440dc037a12061400002d7e003b110372295078c1c01cd363bd10f00302440608eb5c9f01591e401af15d304197ac216e001d8881b8)))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDfx {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz:ℤ}
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem71:0≤-1048576+31*p+(-1)*o+(-1)*j+4*d+(-33)*v+(-10)*Zz+(-3)*z+2*a+9*k+e)
 (prem102:0≤-1048576+31*p+(-1)*o+2*r+(-4)*j+9*d+(-8)*v+(-8)*Zz+(-5)*z+(-17)*n₁+3*a+8*k+e)
 (prem98:0≤-3145728+59*p+(-3)*o+2*r+(-5)*j+10*d+(-61)*v+(-16)*Zz+(-6)*z+(-16)*n₁+5*a+17*k+3*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem103:0≤-1048562+4*p+(-1)*o+(-1)*r+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*n₁+k+e)
 : False:=uCiK (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) prem4 prem5 prem7 prem8 prem11 prem12 prem13 prem14 prem15 prem16 prem17 prem18 prem19 prem20 prem27 prem51 prem52 prem60 prem61 prem63 prem64 prem71 prem102 prem98 prem85 prem86 prem103
theorem uCiL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤-1+(-2)*x11+x6+x7)
 (r1:0≤x4)
 (r2:0≤(-1)*x1+x4+x5)
 (r3:0≤x0+(-1)*x6)
 (r4:0≤-2+x0+(-1)*x7)
 (r5:0≤x10)
 (r6:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r7:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r8:0≤(-1)*x11+x13+2*x14)
 (r9:0≤x11+(-1)*x13+(-2)*x14)
 (r10:0≤-2097152+4*x15+x18+4*x19)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤(-4)*x12+x18)
 (r13:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r15:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r16:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r17:0≤(-3)*x13+2*x16+x6+x7)
 (r18:0≤(-2)*x14+(-1)*x16+x17)
 (r19:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r20:0≤-1048576+31*x1+(-1)*x11+(-1)*x13+4*x16+(-33)*x2+(-10)*x19+(-3)*x3+2*x6+9*x8+x9)
 (r21:0≤-1048576+23*x1+(-1)*x11+x12+(-1)*x13+3*x16+(-27)*x2+(-7)*x19+(-1)*x3+(-8)*x5+2*x6+7*x8+x9)
 (r22:0≤-2097152+17*x1+(-2)*x11+x12+(-3)*x16+(-15)*x2+(-1)*x19+(-5)*x3+(-8)*x5+2*x6+4*x8+2*x9)
 (r23:0≤-1048576+31*x1+(-1)*x11+2*x12+(-4)*x13+9*x16+(-8)*x2+(-8)*x19+(-5)*x3+(-17)*x5+3*x6+8*x8+x9)
 (r24:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r25:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r26:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r27:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 (r28:0≤-1048569+5*x1+(-1)*x11+(-1)*x12+2*x13+x14+x15+(-4)*x16+(-8)*x2+(-1)*x19+x3+2*x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 14 (b 7 (b 3 (b 1 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (b 2 (l (q (v 4))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))))) (b 5 (b 4 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 6 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))))) (b 10 (b 8 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (b 9 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 12 (b 11 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 13 (l (q (a (m (-4) (v 12)) (v 18)))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))))))) (b 21 (b 17 (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (b 16 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))))) (b 19 (b 18 (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7)))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17))))) (b 20 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 31 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 4 (v 16))) (m (-33) (v 2))) (m (-10) (v 19))) (m (-3) (v 3))) (m 2 (v 6))) (m 9 (v 8))) (v 9))))))) (b 25 (b 23 (b 22 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 23 (v 1))) (m (-1) (v 11))) (v 12)) (m (-1) (v 13))) (m 3 (v 16))) (m (-27) (v 2))) (m (-7) (v 19))) (m (-1) (v 3))) (m (-8) (v 5))) (m 2 (v 6))) (m 7 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 17 (v 1))) (m (-2) (v 11))) (v 12)) (m (-3) (v 16))) (m (-15) (v 2))) (m (-1) (v 19))) (m (-5) (v 3))) (m (-8) (v 5))) (m 2 (v 6))) (m 4 (v 8))) (m 2 (v 9)))))) (b 24 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 31 (v 1))) (m (-1) (v 11))) (m 2 (v 12))) (m (-4) (v 13))) (m 9 (v 16))) (m (-8) (v 2))) (m (-8) (v 19))) (m (-5) (v 3))) (m (-17) (v 5))) (m 3 (v 6))) (m 8 (v 8))) (v 9)))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))))) (b 27 (b 26 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))) (b 28 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048569)) (m 5 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m 2 (v 13))) (v 14)) (v 15)) (m (-4) (v 16))) (m (-8) (v 2))) (m (-1) (v 19))) (v 3)) (m 2 (v 8))) (v 9)))))))))
  (d 25 (d 24 (s 2 41 20 0x332ebb5f1875a03bd1800eccd89e40011a3d60600054bdf860014ba78f1000f1e6c97400332ebb5f200665d76be073016b6b5000002a0e4001bdf3b3640e4dee813406c099c9dc40beb80e1527fadfa85c006bca503f681092b5dd739003640740b053e50b81) (s 2 40 20 0x332ebb5f2075a03bd1807d7e91e0003b3362790008d1eb0300054bdf86002974f1e2004458086b802175b3be20085d6cef80e01c164bc00000a839000bf8081780e0efbd0c00d4240e34503b7b849b1473100fffa01f2dd6374e400d901d05829f285c1)) (d 27 (d 26 (d 24 (s 2 43 21 0x19975daf830b55b4f835007666c4f20002347ac0c0002a5efc30002974f1e20000d29147aa00665d76be000d794a07ed00665d76be0201ead5ccf000002a0e40006f7cecd900ffd17c23181e60b9a96b0018dc9269d1feb7ea170101af2940fd80424ad775c390036407402c14f942e01) (s 2 40 20 0x332ebb5f2057b42796c243b2c283403b3362790008d1eb0300054bdf86002974f1e201eca024d401b0267277100ccbaed7c06c099c9dd00000a839100ccbaed7e2ab1c0060001dec143ac3fd6fd42e2020017cf78e400d901d05829f285c000ccbaed7c)) (d 24 (s 2 40 20 0x332ebb5f10145575071113eb61b1003b3362790008d1eb0300054bdf86002974f1e20050cf27642016f6695b50cde87eb8000000a83910dab42d8fc0cde87eb8103737c9b493fd6fd42e00c5cdd94e102a2c377b0e400d901d05829f285c0016f6695b4) (s 2 40 20 0x332ebb5f2057b42796c243b2c283403b3362790008d1eb0300054bdf86002974f1e201eca024d401b0267277100ccbaed7c06c099c9dd00000a839100ccbaed7e2ab1c0060001dec143ac3fd6fd42e2020017cf78e400d901d05829f285c000ccbaed7c))) (d 24 (s 2 41 20 0x332ebb5f1875a03bd1800eccd89e40011a3d60600054bdf860014ba78f1000f1e6c97400332ebb5f200665d76be073016b6b5000002a0e4001bdf3b3640e4dee813406c099c9dc40beb80e1527fadfa85c006bca503f681092b5dd739003640740b053e50b81) (s 2 40 20 0x332ebb5f2057b42796c243b2c283403b3362790008d1eb0300054bdf86002974f1e201eca024d401b0267277100ccbaed7c06c099c9dd00000a839100ccbaed7e2ab1c0060001dec143ac3fd6fd42e2020017cf78e400d901d05829f285c000ccbaed7c))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨⟨r21,r22⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDfy {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz:ℤ}
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem24:0≤(-4)*r+b)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem71:0≤-1048576+31*p+(-1)*o+(-1)*j+4*d+(-33)*v+(-10)*Zz+(-3)*z+2*a+9*k+e)
 (prem104:0≤-1048576+23*p+(-1)*o+r+(-1)*j+3*d+(-27)*v+(-7)*Zz+(-1)*z+(-8)*n₁+2*a+7*k+e)
 (prem105:0≤-2097152+17*p+(-2)*o+r+(-3)*d+(-15)*v+(-1)*Zz+(-5)*z+(-8)*n₁+2*a+4*k+2*e)
 (prem102:0≤-1048576+31*p+(-1)*o+2*r+(-4)*j+9*d+(-8)*v+(-8)*Zz+(-5)*z+(-17)*n₁+3*a+8*k+e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem106:0≤-1048569+5*p+(-1)*o+(-1)*r+2*j+y+u+(-4)*d+(-8)*v+(-1)*Zz+z+2*k+e)
 : False:=uCiL (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) prem4 prem5 prem8 prem12 prem13 prem14 prem15 prem16 prem17 prem18 prem19 prem20 prem24 prem27 prem51 prem52 prem60 prem61 prem63 prem64 prem71 prem104 prem105 prem102 prem85 prem86 prem87 prem88 prem106
theorem uCiM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤x19)
 (r1:0≤x4)
 (r2:0≤x2)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤(-1)*x11+x13+2*x14)
 (r10:0≤-2097152+4*x15+x17+4*x18)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x19+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r13:0≤-4+x0+4*x10+(-1)*x17+(-1)*x6)
 (r14:0≤-5+2*x0+x10+(-1)*x9)
 (r15:0≤(-3)*x13+2*x16+x6+x7)
 (r16:0≤x1+x13+(-1)*x16+(-1)*x3)
 (r17:0≤-31457280+172*x1+(-2)*x11+28*x12+(-6)*x13+12*x16+7*x17+(-216)*x2+(-12)*x18+(-10)*x3+18*x6+54*x8+2*x9)
 (r18:0≤-12582912+48*x1+(-4)*x12+8*x13+(-8)*x14+8*x15+(-16)*x16+3*x17+(-48)*x2+16*x8+4*x9)
 (r19:0≤-12582912+64*x1+(-4)*x12+(-8)*x13+(-8)*x14+8*x15+16*x16+3*x17+(-40)*x2+(-8)*x3+(-16)*x5+8*x6+16*x8+4*x9)
 (r20:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 10 (b 5 (b 2 (b 1 (l (q (v 19))) (l (q (v 4)))) (b 3 (l (q (v 2))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 14)))))) (b 7 (b 6 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 8 (l (q (v 10))) (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))))))) (b 15 (b 12 (b 11 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 17)) (m 4 (v 18))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 13 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 19))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (b 14 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 17))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))))) (b 18 (b 16 (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7)))) (b 17 (l (q (a (a (a (v 1) (v 13)) (m (-1) (v 16))) (m (-1) (v 3))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-31457280)) (m 172 (v 1))) (m (-2) (v 11))) (m 28 (v 12))) (m (-6) (v 13))) (m 12 (v 16))) (m 7 (v 17))) (m (-216) (v 2))) (m (-12) (v 18))) (m (-10) (v 3))) (m 18 (v 6))) (m 54 (v 8))) (m 2 (v 9))))))) (b 19 (l (q (a (a (a (a (a (a (a (a (a (a (k (-12582912)) (m 48 (v 1))) (m (-4) (v 12))) (m 8 (v 13))) (m (-8) (v 14))) (m 8 (v 15))) (m (-16) (v 16))) (m 3 (v 17))) (m (-48) (v 2))) (m 16 (v 8))) (m 4 (v 9))))) (b 20 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-12582912)) (m 64 (v 1))) (m (-4) (v 12))) (m (-8) (v 13))) (m (-8) (v 14))) (m 8 (v 15))) (m 16 (v 16))) (m 3 (v 17))) (m (-40) (v 2))) (m (-8) (v 3))) (m (-16) (v 5))) (m 8 (v 6))) (m 16 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))))))))
  (d 20 (s 0 33 21 0x8377bc8016237a1808b1b704016963b8018dce9001e53fd6033d570002bc313480000146005ffe7ce0087856500d9c3020752b54a80857e90c00f29feb02181e33019eab800ca32d9a80481f192277d61b60000a4460) (s 0 33 21 0x41bbde4016237a1808b1b704016963b8018dce9001e53fd60444467902bc313480000146005ffe7ce0087856500d9c3020752b54a8022e4c3600f29feb02181e33019eab800ca32d9a80481f192277d61b60000a4460))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDfz {t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (prem0:0≤E)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem17:0≤(-1)*o+j+2*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem68:0≤p+j+(-1)*d+(-1)*z)
 (prem131:0≤-31457280+172*p+(-2)*o+28*r+(-6)*j+12*d+7*b+(-216)*v+(-12)*Zz+(-10)*z+18*a+54*k+2*e)
 (prem132:0≤-12582912+48*p+(-4)*r+8*j+(-8)*y+8*u+(-16)*d+3*b+(-48)*v+16*k+4*e)
 (prem133:0≤-12582912+64*p+(-4)*r+(-8)*j+(-8)*y+8*u+16*d+3*b+(-40)*v+(-8)*z+(-16)*n₁+8*a+16*k+4*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 : False:=uCiM (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=b) (x18:=Zz) (x19:=E) prem0 prem5 prem7 prem8 prem11 prem12 prem13 prem14 prem15 prem17 prem19 prem20 prem37 prem51 prem53 prem61 prem68 prem131 prem132 prem133 prem85
theorem uCiN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤(-1)*x3+x6)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤-2097152+4*x15+x18+4*x19)
 (r14:0≤x13+(-4)*x15+(-2)*x16)
 (r15:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r16:0≤282975999999+(-1000000)*x0+1126357*x2+(-126)*x20+109203*x3+(-2280921)*x4+(-1140374)*x5)
 (r17:0≤299416999999+(-1000000)*x0+1162101*x2+(-146)*x20+67279*x3+(-2521551)*x4+(-1260696)*x5)
 (r18:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r19:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r20:0≤-5+2*x0+x10+(-1)*x9)
 (r21:0≤(-2)*x14+(-1)*x16+x17)
 (r22:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r23:0≤-4194304+28*x1+4*x12+4*x14+4*x16+x18+(-32)*x2+(-4)*x19+(-4)*x3+4*x6+8*x8)
 (r24:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r25:0≤-4194304+24*x1+4*x12+x18+(-32)*x2+(-4)*x19+4*x6+8*x8)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 13 (b 6 (b 3 (b 1 (l (q (v 20))) (b 2 (l (q (v 3))) (l (q (a (m (-1) (v 3)) (v 6)))))) (b 4 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (b 5 (l (q (v 4))) (l (q (v 5)))))) (b 9 (b 7 (l (q (v 2))) (b 8 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6))))))) (b 11 (b 10 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 12 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))))) (b 19 (b 16 (b 14 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (b 15 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))))) (b 17 (l (q (a (a (a (a (a (a (k 282975999999) (m (-1000000) (v 0))) (m 1126357 (v 2))) (m (-126) (v 20))) (m 109203 (v 3))) (m (-2280921) (v 4))) (m (-1140374) (v 5))))) (b 18 (l (q (a (a (a (a (a (a (k 299416999999) (m (-1000000) (v 0))) (m 1162101 (v 2))) (m (-146) (v 20))) (m 67279 (v 3))) (m (-2521551) (v 4))) (m (-1260696) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))))) (b 22 (b 20 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (b 21 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))))) (b 24 (b 23 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m 4 (v 12))) (m 4 (v 14))) (m 4 (v 16))) (v 18)) (m (-32) (v 2))) (m (-4) (v 19))) (m (-4) (v 3))) (m 4 (v 6))) (m 8 (v 8)))))) (b 25 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (k (-4194304)) (m 24 (v 1))) (m 4 (v 12))) (v 18)) (m (-32) (v 2))) (m (-4) (v 19))) (m 4 (v 6))) (m 8 (v 8))))))))))
  (d 24 (s 3 28 19 0x3d090007a120003d09040f4240000000aa07a120007a120007a120044aa20007a120003d090003d0900c65d40039f3b38039efc0cda1bd803d0901047ac280005fd0) (s 2 46 21 0xa816801b000508ac80cf000a816801b0002a05a006c000a816801b0007a906813b0002a05a006c009313b017a000000180db7c00000180aa400700f00120003f08700a2000fc21c0288001502d003600af17701c2038dd2fc16c800aa8ad2f4a858dd7bc2b1d540380780090002b42e880c300010ad21f98))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨r16,⟨r17,r18⟩⟩⟩,⟨⟨r19,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,r25⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf0 {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem35:0≤282975999999+(-1000000)*t+1126357*v+(-126)*E+109203*z+(-2280921)*n₀+(-1140374)*n₁)
 (prem43:0≤299416999999+(-1000000)*t+1162101*v+(-146)*E+67279*z+(-2521551)*n₀+(-1260696)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem134:0≤-4194304+28*p+4*r+4*y+4*d+b+(-32)*v+(-4)*Zz+(-4)*z+4*a+8*k)
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem135:0≤-4194304+24*p+4*r+b+(-32)*v+(-4)*Zz+4*a+8*k)
 : False:=uCiN (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem3 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem35 prem43 prem51 prem52 prem53 prem63 prem64 prem134 prem87 prem135
theorem uCiO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ℤ}
 (r0:0≤x18)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r10:0≤x11+(-1)*x13+(-2)*x14)
 (r11:0≤(-4)*x12+x16)
 (r12:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x18+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r13:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x18+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r15:0≤3*x13+(-2)*x15+(-1)*x6+(-1)*x7)
 (r16:0≤-8388580+36*x1+(-4)*x11+x16+(-48)*x2+12*x8+4*x9)
 (r17:0≤-4194276+92*x1+18*x12+(-4)*x13+8*x15+x16+(-12)*x2+(-14)*x17+(-30)*x3+(-54)*x5+14*x6+20*x8)
 (r18:0≤-25165740+156*x1+(-12)*x11+4*x13+8*x15+3*x16+(-72)*x2+(-4)*x17+4*x3+(-68)*x5+36*x8+12*x9)
 (r19:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r20:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r21:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r22:0≤-1048576+5*x1+(-1)*x11+(-1)*x15+(-5)*x2+x17+(-2)*x3+(-1)*x5+x8+x9)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 14 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (b 13 (l x12) (l x13)))) (b 16 (b 15 (l x14) (l x15)) (b 17 (l x16) (b 18 (l x17) (l x18))))))
  (b 11 (b 5 (b 2 (b 1 (l (q (v 18))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))) (b 3 (l (q (v 4))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 14)))))) (b 8 (b 6 (l (q (a (v 0) (m (-1) (v 6))))) (b 7 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10))))) (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 10 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))))) (b 17 (b 14 (b 12 (l (q (a (m (-4) (v 12)) (v 16)))) (b 13 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 18))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 18))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6))))) (b 16 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 15))) (m (-1) (v 6))) (m (-1) (v 7))))) (l (q (a (a (a (a (a (a (k (-8388580)) (m 36 (v 1))) (m (-4) (v 11))) (v 16)) (m (-48) (v 2))) (m 12 (v 8))) (m 4 (v 9)))))))) (b 20 (b 18 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-4194276)) (m 92 (v 1))) (m 18 (v 12))) (m (-4) (v 13))) (m 8 (v 15))) (v 16)) (m (-12) (v 2))) (m (-14) (v 17))) (m (-30) (v 3))) (m (-54) (v 5))) (m 14 (v 6))) (m 20 (v 8))))) (b 19 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-25165740)) (m 156 (v 1))) (m (-12) (v 11))) (m 4 (v 13))) (m 8 (v 15))) (m 3 (v 16))) (m (-72) (v 2))) (m (-4) (v 17))) (m 4 (v 3))) (m (-68) (v 5))) (m 36 (v 8))) (m 12 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))))) (b 21 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 22 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 5 (v 1))) (m (-1) (v 11))) (m (-1) (v 15))) (m (-5) (v 2))) (v 17)) (m (-2) (v 3))) (m (-1) (v 5))) (v 8)) (v 9)))))))))
  (d 21 (d 20 (d 19 (s 2 52 20 0x5321536eb1e21060c4de8b32000a941029a3dc002ea5cc5270800cfe8e2194bc00c690a03d2a003cc3bcdad6fc0000053b20360000001bde112000d1ea1772fa4043e1eb9d6b312a6318243c2401b3228ed8665001587ebcae2f80019541b82e6c087c3d73ad660af1e5ce1c44c0372997e729260021f0f5ceb5980002fef59ef00) (s 2 52 20 0x5321536eb1e21060c4de8b32000a941029a3dc002ea5cc5270800cfe8e2194bc00c690a03d2a003cc3bcdad6fc0000053b20360000001bde112000d1ea1772fa4043e1eb9d6b30058f60cf8fff02a6318243c24103f9805c63c9802ba55bb3880c087c3d73ad660af1e5ce1c44c0372997e72926004c010fca0f380002fef59ef00)) (d 19 (s 2 52 20 0x5321536eb1e21060c4de8b32000a941029a3dc002ea5cc5270800cfe8e2194bc00c690a03d2a003cc3bcdad6fc0000053b20360000001bde112000d1ea1772fa4043e1eb9d6b312a6318243c2401b3228ed8665001587ebcae2f80019541b82e6c087c3d73ad660af1e5ce1c44c0372997e729260021f0f5ceb5980002fef59ef00) (s 2 52 20 0x5321536eb1e21060c4de8b32000a941029a3dc002ea5cc5270800cfe8e2194bc00c690a03d2a003cc3bcdad6fc0000053b20360000001bde112000d1ea1772fa4043e1eb9d6b30058f60cf8fff02a6318243c24103f9805c63c9802ba55bb3880c087c3d73ad660af1e5ce1c44c0372997e72926004c010fca0f380002fef59ef00))) (d 19 (s 1 51 20 0x5321536eb1e00065506e0b9b4424db45643fe0054a0814d1ee002ea5cc52708019fd1c432978031a4280f4a801ccc9cb53d120000053b203600000037bc2240027d0781b4b3021f0f5ceb5992a6318243c24037f993933b36005c74b60c459843e1eb9d6b30af1e5ce1c44c06e532fce524c008e18de1b90100017f7acf780) (s 1 51 20 0x5321536eb1e001a3d42ee5f4c44cabbd7f8b10054a0814d1ee002ea5cc52708019fd1c432978031a4280f4a8017d28db1d3ac0000053b203600000037bc224410f87ae75acc01f5c650550542a6318243c2420cde7d45797081178a7a879d5043e1eb9d6b30af1e5ce1c44c06e532fce524c01cd73d0be78900017f7acf780)))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf1 {t p v z n₀ n₁ a h k e c o r j y d b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem24:0≤(-4)*r+b)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem74:0≤-8388580+36*p+(-4)*o+b+(-48)*v+12*k+4*e)
 (prem75:0≤-4194276+92*p+18*r+(-4)*j+8*d+b+(-12)*v+(-14)*Zz+(-30)*z+(-54)*n₁+14*a+20*k)
 (prem76:0≤-25165740+156*p+(-12)*o+4*j+8*d+3*b+(-72)*v+(-4)*Zz+4*z+(-68)*n₁+36*k+12*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem89:0≤-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+Zz+(-2)*z+(-1)*n₁+k+e)
 : False:=uCiO (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=d) (x16:=b) (x17:=Zz) (x18:=E) prem0 prem4 prem5 prem8 prem11 prem12 prem13 prem14 prem15 prem16 prem18 prem24 prem34 prem42 prem51 prem60 prem74 prem75 prem76 prem85 prem86 prem87 prem89
theorem uCiP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤x19)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r10:0≤x11+(-1)*x13+(-2)*x14)
 (r11:0≤(-4)*x12+x17)
 (r12:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x19+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r13:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x19+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x17+(-1)*x6)
 (r15:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x16+(-4)*x6)
 (r16:0≤3*x13+(-2)*x15+(-1)*x6+(-1)*x7)
 (r17:0≤(-3)*x13+2*x15+x6+x7)
 (r18:0≤(-2)*x14+(-1)*x15+x16)
 (r19:0≤-4194276+18*x1+x17+(-24)*x2+6*x8+x9)
 (r20:0≤-4194276+92*x1+18*x12+(-4)*x13+8*x15+x17+(-12)*x2+(-14)*x18+(-30)*x3+(-54)*x5+14*x6+20*x8)
 (r21:0≤-100662484+624*x1+20*x11+16*x13+32*x15+29*x17+(-288)*x2+(-16)*x18+16*x3+(-272)*x5+144*x8+14*x9)
 (r22:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r23:0≤-16777188+80*x1+(-12)*x11+(-16)*x15+x17+(-80)*x2+16*x18+(-32)*x3+(-16)*x5+16*x8+14*x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 12 (b 6 (b 3 (b 1 (l (q (v 19))) (b 2 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 5 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 9 (b 7 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (b 8 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 10 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (b 11 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (m (-4) (v 12)) (v 17)))))))) (b 18 (b 15 (b 13 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 19))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (b 14 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 19))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 17))) (m (-1) (v 6))))))) (b 16 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 16))) (m (-4) (v 6))))) (b 17 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 15))) (m (-1) (v 6))) (m (-1) (v 7))))) (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 15))) (v 6)) (v 7))))))) (b 21 (b 19 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 15))) (v 16)))) (b 20 (l (q (a (a (a (a (a (k (-4194276)) (m 18 (v 1))) (v 17)) (m (-24) (v 2))) (m 6 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-4194276)) (m 92 (v 1))) (m 18 (v 12))) (m (-4) (v 13))) (m 8 (v 15))) (v 17)) (m (-12) (v 2))) (m (-14) (v 18))) (m (-30) (v 3))) (m (-54) (v 5))) (m 14 (v 6))) (m 20 (v 8))))))) (b 22 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-100662484)) (m 624 (v 1))) (m 20 (v 11))) (m 16 (v 13))) (m 32 (v 15))) (m 29 (v 17))) (m (-288) (v 2))) (m (-16) (v 18))) (m 16 (v 3))) (m (-272) (v 5))) (m 144 (v 8))) (m 14 (v 9))))) (b 23 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-16777188)) (m 80 (v 1))) (m (-12) (v 11))) (m (-16) (v 15))) (v 17)) (m (-80) (v 2))) (m 16 (v 18))) (m (-32) (v 3))) (m (-16) (v 5))) (m 16 (v 8))) (m 14 (v 9))))))))))
  (d 22 (s 2 54 20 0x5321536eb1e021f01f7570a78002a5040a68f7000ba973149c20019fd1c4329788031a4280f4a8107be9a4e44f3d0000014ec80d80000001bde112000347a85dcbe90043e1eb9d6b304a98c6090f09000b68aeeb2854c0152b74f516ce40019541b82e6c021f0f5ceb5980af1e5ce1c44c00dca65f9ca498006116ddd82dd90000bfbd67bc00) (s 1 53 21 0xa642a6dd63c087c07dd5c29e001528205347b800ba973149c20033fa388652f00347a85dcbe90006ea1c75465440347a85dcbe900dd9606da3f320000053b20360000000def089040a692a2bc2fa002eb9cb4a23782a6318243c24084098968d1566001af2da61bc4c10f87ae75acc0af1e5ce1c44c01b94cbf39493001cd73d0be78900005fdeb3de00))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨r10,r11⟩⟩⟩⟩,⟨⟨⟨r12,⟨r13,r14⟩⟩,⟨r15,⟨r16,r17⟩⟩⟩,⟨⟨r18,⟨r19,r20⟩⟩,⟨r21,⟨r22,r23⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf2 {t p v z n₀ n₁ a h k e c o r j y d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem24:0≤(-4)*r+b)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem90:0≤-4194276+18*p+b+(-24)*v+6*k+e)
 (prem75:0≤-4194276+92*p+18*r+(-4)*j+8*d+b+(-12)*v+(-14)*Zz+(-30)*z+(-54)*n₁+14*a+20*k)
 (prem91:0≤-100662484+624*p+20*o+16*j+32*d+29*b+(-288)*v+(-16)*Zz+16*z+(-272)*n₁+144*k+14*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem92:0≤-16777188+80*p+(-12)*o+(-16)*d+b+(-80)*v+16*Zz+(-32)*z+(-16)*n₁+16*k+14*e)
 : False:=uCiP (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=d) (x16:=fo) (x17:=b) (x18:=Zz) (x19:=E) prem0 prem4 prem5 prem8 prem11 prem12 prem13 prem14 prem15 prem16 prem18 prem24 prem34 prem42 prem51 prem52 prem60 prem61 prem63 prem90 prem75 prem91 prem85 prem92
theorem uCiQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤x2)
 (r4:0≤(-1)*x1+x4+x5)
 (r5:0≤x14)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r8:0≤x11+(-1)*x13+(-2)*x14)
 (r9:0≤-2097152+4*x15+x18+4*x19)
 (r10:0≤x13+(-4)*x15+(-2)*x16)
 (r11:0≤(-4)*x12+x18)
 (r12:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x20+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r13:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r15:0≤-5+2*x0+x10+(-1)*x9)
 (r16:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r17:0≤(-2)*x14+(-1)*x16+x17)
 (r18:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r19:0≤-12582828+76*x1+12*x12+(-8)*x13+24*x16+3*x18+(-88)*x2+(-12)*x19+4*x3+(-8)*x5+12*x6+24*x8)
 (r20:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r21:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 (r22:0≤-4194276+28*x1+4*x12+4*x16+x18+(-32)*x2+(-4)*x19+(-4)*x3+4*x6+8*x8)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 11 (b 5 (b 2 (b 1 (l (q (v 20))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))) (b 3 (l (q (v 4))) (b 4 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 8 (b 6 (l (q (v 14))) (b 7 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 9 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 10 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))))) (b 17 (b 14 (b 12 (l (q (a (m (-4) (v 12)) (v 18)))) (b 13 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 20))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))) (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (b 16 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7)))))))) (b 20 (b 18 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (b 19 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-12582828)) (m 76 (v 1))) (m 12 (v 12))) (m (-8) (v 13))) (m 24 (v 16))) (m 3 (v 18))) (m (-88) (v 2))) (m (-12) (v 19))) (m 4 (v 3))) (m (-8) (v 5))) (m 12 (v 6))) (m 24 (v 8))))))) (b 21 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 22 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (a (k (-4194276)) (m 28 (v 1))) (m 4 (v 12))) (m 4 (v 16))) (v 18)) (m (-32) (v 2))) (m (-4) (v 19))) (m (-4) (v 3))) (m 4 (v 6))) (m 8 (v 8))))))))))
  (d 21 (d 20 (s 1 50 22 0x308186d26d00157e5d93a0f0006f11b87b370029a6a52e34a070519490c9302afcbb2741e007067ce7444401c146524324c08524e727e38000000d3eb658000003ca13c4007742b0187ca01795b86cafe005e56e1b2bf80e0cf9ce88880a1394c4c15cd34e354f8faae21962405c74f81f5c23e96e361efd1978a685807067ce744440000f16966890) (s 1 48 22 0x40acb3c33c0063d2c96953001bc46e1ecdc00de2370f66e08e5a8696b340c7a592d2a600a0fb1d2fe080aa1ef4b58100aa1ef4b58100000046a3cc80000050d6fb001ca5861df960232615a61700232615a6170141f63a5fc103529ac78b8514684714bf8e8b320c01ed1a829d02fe1e848a545dd2e22c80a0fb1d2fe08000507877830)) (s 1 48 22 0x40acb3c33c0042927393f1d00de2370f66e05c7121e209c10a49ce4fc70066b44d16fb405c7121e209c0ce2f064f5b40000046a3cc80000050d6fb0027c0e55d7ee03c1ac8006bc03c1ac8006bc1528d8155da03529ac78b850055f9764e83c4684714bf8e8b320c01ed1a829d02fe1e848a545dd2e22c8066b44d16fb4000507877830))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf3 {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem24:0≤(-4)*r+b)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem93:0≤-12582828+76*p+12*r+(-8)*j+24*d+3*b+(-88)*v+(-12)*Zz+4*z+(-8)*n₁+12*a+24*k)
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem94:0≤-4194276+28*p+4*r+4*d+b+(-32)*v+(-4)*Zz+(-4)*z+4*a+8*k)
 : False:=uCiQ (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem4 prem5 prem7 prem8 prem11 prem12 prem15 prem18 prem19 prem20 prem24 prem37 prem38 prem51 prem53 prem60 prem63 prem64 prem93 prem87 prem88 prem94
theorem uCiR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤x19)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤-1+(-2)*x11+x6+x7)
 (r5:0≤x4)
 (r6:0≤x5)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x14)
 (r10:0≤x0+(-1)*x6)
 (r11:0≤-2+x0+(-1)*x7)
 (r12:0≤x10)
 (r13:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r14:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r15:0≤x11+(-1)*x13+(-2)*x14)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤(-4)*x12+x18)
 (r19:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r20:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r21:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x19+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r22:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x19+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r23:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x19+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r24:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r25:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r26:0≤-5+2*x0+x10+(-1)*x9)
 (r27:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r28:0≤(-2)*x14+(-1)*x16+x17)
 (r29:0≤-1048576+5*x1+(-1)*x11+x14+x16+(-4)*x2+(-1)*x5+x8+x9)
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 (r33:0≤-1048576+5*x1+(-1)*x11+x13+(-2)*x16+(-4)*x2+(-1)*x3+x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 19))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (m (-1) (v 3)) (v 6)))))) (b 6 (b 5 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4)))) (b 7 (l (q (v 5))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 12 (b 10 (b 9 (l (q (v 15))) (l (q (v 14)))) (b 11 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))))) (b 14 (b 13 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 15 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (b 16 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (m (-4) (v 12)) (v 18))))) (b 20 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 19))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 19))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5)))))) (b 24 (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 19))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))))) (b 29 (b 27 (b 26 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 28 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))))) (b 31 (b 30 (l (q (a (a (a (a (a (a (a (a (k (-1048576)) (m 5 (v 1))) (m (-1) (v 11))) (v 14)) (v 16)) (m (-4) (v 2))) (m (-1) (v 5))) (v 8)) (v 9)))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 32 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 33 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (k (-1048576)) (m 5 (v 1))) (m (-1) (v 11))) (v 13)) (m (-2) (v 16))) (m (-4) (v 2))) (m (-1) (v 3))) (v 8)) (v 9))))))))))
  (d 31 (d 30 (s 3 28 17 0xb29f02230632017dc42100c431300000870d768312306320230632005f710805f71080310c41af1efa17f6bd6006bb4190511490075f39002c7e00) (s 3 35 16 0x6528c3a20bb0b0ce02ec2c338110ed56210abc492802dce5b93000001ac8800542843268767b225c911ecacabc49280e518897b185fad05201578925041386f5908001ac800)) (d 32 (d 30 (s 2 29 19 0x57799d022fd7201a3e15815de67413ae902045fae421e9dc3d08bf5c8800005cc22fd72438dbd95324c53f917eb907edf68d8078a24cb4542db02732a200a7ce98000cf00) (s 3 45 19 0x30cf23b3be02ca0b1f40800a20cb79478071f27c418c134c978ebbc0594163e810004150d368402083861332e000004be53e000000689ac4041d840eea12289d14241c9760eacdb22cd32b3184403cb574ff416998824a64efc0105434da10030be3602f2400097ca7c00)) (d 30 (s 3 28 17 0xa3aa0222fd72018c2d2600000850226c900c6169122fd72022fd7200630b480630b49089b240aef33a17d723600630b4904b841005c1f900004800) (s 2 44 19 0x619e47677d051065bca3c27a2add74b826992f1d778165058fa040020a869b4210594163e8130000097ca7c000001a26b2020ec2077512289d14241c1aef6fd4b1c2ec1d59b64734cacc61101e5aba7fa0b598824a64efc020a869b4200c2f8d80bca0004be53e00))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf4 {t p v z n₀ n₁ a h k e c o r j y u d fo b E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem24:0≤(-4)*r+b)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem160:0≤-1048576+5*p+(-1)*o+y+d+(-4)*v+(-1)*n₁+k+e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem161:0≤-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+k+e)
 : False:=uCiR (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=E) prem0 prem1 prem2 prem3 prem4 prem5 prem6 prem8 prem10 prem11 prem12 prem13 prem14 prem15 prem16 prem18 prem20 prem21 prem24 prem25 prem26 prem34 prem38 prem40 prem51 prem52 prem53 prem60 prem63 prem160 prem85 prem86 prem88 prem161
theorem uCiS {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:ℤ}
 (r0:0≤x3)
 (r1:0≤(-1)*x3+x6)
 (r2:0≤x4)
 (r3:0≤x5)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x13)
 (r7:0≤x8)
 (r8:0≤-5+2*x0+(-1)*x8+(-1)*x7)
 (r9:0≤x9+(-1)*x11+(-2)*x12)
 (r10:0≤x11+(-4)*x13+(-2)*x14)
 (r11:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r12:0≤-4+x0+4*x8+(-1)*x16+(-1)*x6)
 (r13:0≤-11+4*x0+(-1)*x8+(-2)*x9+(-4)*x10+4*x12+(-4)*x15)
 (r14:0≤-4194304+16*x1+4*x10+4*x14+4*x15+x16+(-16)*x2+4*x7)
 : False := by
 exact Gap74.uci (b 8 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (l x7)))) (b 12 (b 10 (b 9 (l x8) (l x9)) (b 11 (l x10) (l x11))) (b 14 (b 13 (l x12) (l x13)) (b 15 (l x14) (b 16 (l x15) (l x16))))))
  (b 7 (b 3 (b 1 (l (q (v 3))) (b 2 (l (q (a (m (-1) (v 3)) (v 6)))) (l (q (v 4))))) (b 5 (b 4 (l (q (v 5))) (l (q (v 2)))) (b 6 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 13)))))) (b 11 (b 9 (b 8 (l (q (v 8))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 8))) (m (-1) (v 7)))))) (b 10 (l (q (a (a (v 9) (m (-1) (v 11))) (m (-2) (v 12))))) (l (q (a (a (v 11) (m (-4) (v 13))) (m (-2) (v 14))))))) (b 13 (b 12 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 8))) (m (-1) (v 16))) (m (-1) (v 6)))))) (b 14 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 8))) (m (-2) (v 9))) (m (-4) (v 10))) (m 4 (v 12))) (m (-4) (v 15))))) (l (q (a (a (a (a (a (a (a (k (-4194304)) (m 16 (v 1))) (m 4 (v 10))) (m 4 (v 14))) (m 4 (v 15))) (v 16)) (m (-16) (v 2))) (m 4 (v 7)))))))))
  (s 0 15 15 0xfa01f403e8001a1f403e80fa007d07d01f4001b7070916201f403e8)
  ⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩ (by decide +kernel)
theorem uDf5 {t p v z n₀ n₁ a k c o r j y u d P b:ℤ}
 (prem1:0≤z)
 (prem3:0≤(-1)*z+a)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem172:0≤-4194304+16*p+4*r+4*d+4*P+b+(-16)*v+4*k)
 : False:=uCiS (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=k) (x8:=c) (x9:=o) (x10:=r) (x11:=j) (x12:=y) (x13:=u) (x14:=d) (x15:=P) (x16:=b) prem1 prem3 prem5 prem6 prem7 prem8 prem10 prem14 prem15 prem18 prem20 prem25 prem51 prem162 prem172
theorem uCiT {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x0+(-1)*x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤(-1)*x1+x4+x5)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤x11+(-1)*x13+(-2)*x14)
 (r10:0≤-2097152+4*x15+x19+4*x20)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤(-4)*x12+x19)
 (r13:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r14:0≤299276999999+(-1000000)*x0+1108016*x2+63613*x3+(-2490636)*x4+(-1245221)*x5)
 (r15:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r16:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r17:0≤289066999999+(-1000000)*x0+1103560*x2+(-146)*x21+85519*x3+(-2350477)*x4+(-1175133)*x5)
 (r18:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r19:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r20:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r21:0≤-5+2*x0+x10+(-1)*x9)
 (r22:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r23:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r24:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r25:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r26:0≤-3145728+24*x1+(-3)*x11+(-2)*x12+2*x13+(-1)*x16+3*x17+(-26)*x2+(-6)*x20+7*x8+3*x9)
 (r27:0≤-4718592+49*x1+(-4)*x11+(-1)*x12+4*x16+4*x17+(-48)*x2+(-10)*x20+(-1)*x3+(-8)*x5+x6+12*x8+4*x9)
 (r28:0≤-16777216+88*x1+(-4)*x11+8*x12+8*x13+16*x17+3*x19+(-32)*x2+(-8)*x3+(-24)*x5+8*x6+16*x8+4*x9)
 (r29:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r30:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r31:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (a (v 0) (m (-1) (v 3)))))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 7 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))))) (b 12 (b 10 (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 11 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))) (b 14 (b 13 (l (q (a (m (-4) (v 12)) (v 19)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 15 (l (q (a (a (a (a (a (k 299276999999) (m (-1000000) (v 0))) (m 1108016 (v 2))) (m 63613 (v 3))) (m (-2490636) (v 4))) (m (-1245221) (v 5))))) (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (a (a (k 289066999999) (m (-1000000) (v 0))) (m 1103560 (v 2))) (m (-146) (v 21))) (m 85519 (v 3))) (m (-2350477) (v 4))) (m (-1175133) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))))) (b 22 (b 21 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 23 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))))) (b 28 (b 26 (b 25 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 24 (v 1))) (m (-3) (v 11))) (m (-2) (v 12))) (m 2 (v 13))) (m (-1) (v 16))) (m 3 (v 17))) (m (-26) (v 2))) (m (-6) (v 20))) (m 7 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4718592)) (m 49 (v 1))) (m (-4) (v 11))) (m (-1) (v 12))) (m 4 (v 16))) (m 4 (v 17))) (m (-48) (v 2))) (m (-10) (v 20))) (m (-1) (v 3))) (m (-8) (v 5))) (v 6)) (m 12 (v 8))) (m 4 (v 9))))))) (b 30 (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-16777216)) (m 88 (v 1))) (m (-4) (v 11))) (m 8 (v 12))) (m 8 (v 13))) (m 16 (v 17))) (m 3 (v 19))) (m (-32) (v 2))) (m (-8) (v 3))) (m (-24) (v 5))) (m 8 (v 6))) (m 16 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 31 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))))))))
  (d 31 (d 29 (s 2 61 19 0x7083ab367783fa0032fed9403f8502031b94855e900d80637290abd201b085e80f88b6b65bdc2f037119c57a17400000aa9c41aa400000040e0385ce080000021d2a496c0034446a2a9609281117b0dd88184a4088bd86ec40c252983e7126e7aceda005e5c4d0277f11017a03e22dad96f40ca646fdc11eece6136cfc78eec7e0270d61d54fca52840510be469266c40) (d 30 (s 2 48 21 0x701816cd28c075fa7e3f7a400ea363e577001113036f25000c4e909d0200424d45e32d10a52824a5d40012dabea0a3e0ab5cd314f19000008bc2e5a0000012a70da07f72a7648c807f72a7648c8025b57d414783868d8a3216d0a819585efcc0c537edc8154d1465604ba3094513c28e668002f133b928d0004fb526e30) (s 3 52 20 0x1783c77d84a80522d129229b00522d129229b0009c073848b4000a900a1feb8000a5c977e14200340268183c0204657e3d6b69a07b36bf32c8b0000004fbccca10000020fc032405df564a526f005df564a526f008cafc7ad6d3024add3e18bf8a086b1e55302e0930898ad11c806b3d2d86d05a1006fd4ff14b0000fc3a755f3a0))) (d 30 (d 29 (s 2 61 20 0xe107566cef07f40065fdb2807f0a040637290abd201b00c6e52157a403610a2dfbc018bc6e6006888d4552c12582bbf2a771c1984c00000aa9c41aa400000040e0385ce080000021d2a496c4222f61bb10309481117b0dd88184a401a2235154b0494183e7126e7aceda0163b25fd7661ed8145bf7803178dcc0bd5355516c6c846136cfc78eec7e0270d61d54fca52840510be469266c40) (s 2 48 21 0x701816cd28c075fa7e3f7a400ea363e577001113036f25000c4e909d0200424d45e32d10a52824a5d40012dabea0a3e0ab5cd314f19000008bc2e5a0000012a70da07f72a7648c807f72a7648c8025b57d414783868d8a3216d0a819585efcc0c537edc8154d1465604ba3094513c28e668002f133b928d0004fb526e30)) (d 29 (s 2 62 20 0xd111a8aa5824a43b861c3de5228f800cbfb6500fe14040637290abd201b00637290abd201b042f407c45b5b2deb0aefca9dc70661280000155388354800000040e0385ce040000010e9524b61088bd86ec40c2520222f61bb1030949307ce24dcf59db4012f6df5acd015b00c38a7e5c298c9f030f6f8a5afcb6a4c26d9f8f1dd8fc0270d61d54fca5280006888d4552c12540a217c8d24cd880) (d 24 (s 3 60 21 0x7f277224a06f3007f277224a06f3000f9d5fd584288000e302caa934f8001145c9f20b6220053475472c0d8000478ed23243145106e6bd892dcb119023c76919218a280bf809288ceab70000001fd28bd620000005e2ca0e9000000030c325c9a404919a0d5ff1da004919a0d5ff1da0124668357fc768036a1decc07d50e208e132d256175d0e41c30b033d2680a71c5859c8e2a220175bc965a1b920) (s 2 62 20 0x374da8eb7adedf41c20eacd9de0fe800cbfb6500fe14040637290abd201b00637290abd201b0088bd86ec40c252105e80f88b6b65bd029f455087c98b650263f22f02fa3c080000155388354800000040e0385ce040000010e9524b61088bd86ec40c25242f407c45b5b2de8307ce24dcf59db40511e79c6304269103495ce652baa32309b67e3c7763f009c3587553f294a080a217c8d24cd880)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf6 {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem24:0≤(-4)*r+b)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem32:0≤299276999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem46:0≤289066999999+(-1000000)*t+1103560*v+(-146)*E+85519*z+(-2350477)*n₀+(-1175133)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem173:0≤-3145728+24*p+(-3)*o+(-2)*r+2*j+(-1)*d+3*P+(-26)*v+(-6)*Zz+7*k+3*e)
 (prem174:0≤-4718592+49*p+(-4)*o+(-1)*r+4*d+4*P+(-48)*v+(-10)*Zz+(-1)*z+(-8)*n₁+a+12*k+4*e)
 (prem175:0≤-16777216+88*p+(-4)*o+8*r+8*j+16*P+3*b+(-32)*v+(-8)*z+(-24)*n₁+8*a+16*k+4*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCiT (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem2 prem4 prem5 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem24 prem26 prem32 prem37 prem41 prem46 prem50 prem51 prem52 prem53 prem162 prem163 prem169 prem170 prem173 prem174 prem175 prem85 prem86 prem87
theorem uCiU {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r13:0≤x11+(-1)*x13+(-2)*x14)
 (r14:0≤-2097152+4*x15+x19+4*x20)
 (r15:0≤x13+(-4)*x15+(-2)*x16)
 (r16:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r17:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r18:0≤299276999999+(-1000000)*x0+1108016*x2+63613*x3+(-2490636)*x4+(-1245221)*x5)
 (r19:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r20:0≤283145999999+(-1000000)*x0+1125920*x2+(-117)*x21+108072*x3+(-2284487)*x4+(-1142110)*x5)
 (r21:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r22:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r23:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r24:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r25:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r26:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r27:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r28:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r29:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r30:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r31:0≤-6291456+24*x1+(-6)*x11+(-4)*x12+(-1)*x13+4*x14+46*x15+13*x16+7*x17+(-9)*x2+(-6)*x20+(-5)*x3+(-2)*x5+6*x6+5*x8+6*x9)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r34:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 12 (b 10 (b 9 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 11 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 14 (b 13 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 15 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 16 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 299276999999) (m (-1000000) (v 0))) (m 1108016 (v 2))) (m 63613 (v 3))) (m (-2490636) (v 4))) (m (-1245221) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 283145999999) (m (-1000000) (v 0))) (m 1125920 (v 2))) (m (-117) (v 21))) (m 108072 (v 3))) (m (-2284487) (v 4))) (m (-1142110) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5)))))) (b 24 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (b 25 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))))))) (b 30 (b 28 (b 27 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))) (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))))) (b 32 (b 31 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-6291456)) (m 24 (v 1))) (m (-6) (v 11))) (m (-4) (v 12))) (m (-1) (v 13))) (m 4 (v 14))) (m 46 (v 15))) (m 13 (v 16))) (m 7 (v 17))) (m (-9) (v 2))) (m (-6) (v 20))) (m (-5) (v 3))) (m (-2) (v 5))) (m 6 (v 6))) (m 5 (v 8))) (m 6 (v 9)))))) (b 33 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 34 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))))))))
  (d 34 (d 32 (s 2 34 21 0x320ad79800c2585201ab84f690051a408019e6d46207fa6a59c00001d0303096148042d5882007fa6a5900612c2912377427a00e366458073c0d6a02b3db37c81c77254023d359897af1f06c003096148012930844000d4100) (d 33 (s 3 31 20 0x89544000d59f80003d090003d09001007a12000fbc520825317c30000044803d090002887fa0025317c000f42401328b74020fbc520031975004d3f64000d2413f00050b702453e5b1001f3571) (s 3 37 20 0x5b53d5d80542f7432020c264c5002555555009691b1888049ad9404134dd73a216e59158900000a9ba825adea0806375cd54016e5915880bfc40f209cac6fa2883cac3f9317bfd56ec00d8ca5448d93ab139c404f73e2c2000a5bdb0))) (d 33 (d 32 (s 3 36 21 0xd137c67000d7f6c50060bd0f91007df8b4006b6bd3c2078ebf7ac000007402035fdb140114255540078ebf7a801afed8a122bac5090047fc71f0078eb40100b9986d1880cb5502007bf3fad177894ffe000d7f6c5001604f3a10003a0000) (s 3 37 21 0x150bdd0c8083099314009555554025a46c6220126b650009a16251800016252e42dcb22b1200001537504b5bd4100c6eb9aa802dcb22b1004b5bd4113e29906dc84d0b128c03cac3f9317bfd56ec00d8ca5448d93ab139c404f73e2c2000a5bdb0)) (d 32 (s 3 36 21 0x8e9c8800b59b553000a0701900825b1452064460fa20916596a800000738600474e440104b628a00916596a80140e0320005921d50240043d51064460fa00a33927a881f01eea00e66137917f7563fe1008b707a001deeeec000035b080) (d 29 (s 3 49 22 0x2f779b025ce012a3fad7c0300145f4aa5b9005c5a7ef0cd8036d1679ea84001006c281c20009205118538029a3313f74c01b68b3cf54201b68b3cf54200000018c50dc800005646b070176a10587f801d48fb4e39f11aa90f8c3e609eb367ad526840248144614e005c00d980530dfc2c491e6800a28a7bc1dd6752d071333356000c4edae4a0) (s 3 47 19 0xc2015c94a044e7541ad0c0005b4bef55000945b64ea20052bcd0e508080e43dd654838000010bdbc00000060a71322516d93a8804223c79bfe009453e849ed0004fe2716a6001b1a8b0d3c003be9d50fc8049771a96660011a72b64965320383e8188803635161a78080f2bd820511)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf7 {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem32:0≤299276999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem36:0≤283145999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem176:0≤-6291456+24*p+(-6)*o+(-4)*r+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*Zz+(-5)*z+(-2)*n₁+6*a+5*k+6*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCiU (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem26 prem32 prem34 prem36 prem37 prem39 prem50 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem176 prem85 prem86 prem87
theorem uCiV {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x15)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤-2097152+4*x15+x18+4*x19)
 (r14:0≤x13+(-4)*x15+(-2)*x16)
 (r15:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r16:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r17:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x20+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r18:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x20+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r19:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r20:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r21:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r22:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x19+(-1)*x3+x6+4*x8+x9)
 (r23:0≤-5242880+49*x1+(-5)*x11+(-8)*x12+3*x13+6*x16+12*x17+(-50)*x2+(-19)*x19+(-7)*x3+7*x6+14*x8+5*x9)
 (r24:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r25:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r26:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r27:0≤-20971520+144*x1+(-16)*x11+(-16)*x12+4*x13+16*x16+24*x17+x18+(-120)*x2+(-24)*x19+(-12)*x3+(-16)*x5+12*x6+32*x8+16*x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 14 (b 7 (b 3 (b 1 (l (q (v 20))) (b 2 (l (q (v 3))) (l (q (a (v 0) (m (-1) (v 3))))))) (b 5 (b 4 (l (q (v 4))) (l (q (v 5)))) (b 6 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 10 (b 8 (l (q (v 15))) (b 9 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))))) (b 12 (b 11 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 13 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))))))) (b 21 (b 17 (b 15 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 16 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))) (b 19 (b 18 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 20))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 20))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))) (b 20 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 24 (b 22 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (b 23 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 19))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-5242880)) (m 49 (v 1))) (m (-5) (v 11))) (m (-8) (v 12))) (m 3 (v 13))) (m 6 (v 16))) (m 12 (v 17))) (m (-50) (v 2))) (m (-19) (v 19))) (m (-7) (v 3))) (m 7 (v 6))) (m 14 (v 8))) (m 5 (v 9))))))) (b 26 (b 25 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 27 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-20971520)) (m 144 (v 1))) (m (-16) (v 11))) (m (-16) (v 12))) (m 4 (v 13))) (m 16 (v 16))) (m 24 (v 17))) (v 18)) (m (-120) (v 2))) (m (-24) (v 19))) (m (-12) (v 3))) (m (-16) (v 5))) (m 12 (v 6))) (m 32 (v 8))) (m 16 (v 9))))))))))
  (d 26 (d 24 (s 2 30 18 0x1036640007a120006acfc003b20b810fbc520800003540f4240003ef14800fbc520512a880005b8d8003b20b801312d007a2c940026ff01300157a60e96ce7c4018edd9) (d 25 (s 2 47 20 0x1e42d0d0820cabfaa41c001957f54838000a9762af60004292fe9780016e2878414042d1b98dd32080000011c9d8000009e8379818f71f78d0002ca28d99f00059451b33e0139c793814e0216e2878414003c0c965dbe0d8cc0ff09e001bafeb1681a800325847cbe2b834da8a3f9000008e4ec00) (s 2 42 21 0x3aac5ed8107558bdb0001d562f6c0200bbc12f8001489213200066ada5fa000000113a450000036e7d0177825f00007558bdb0001600a391000a4490990008cd0e3a00100bbc12f8004ff141398007558bdb0025677c768000278b8e47c00796cc1de47c1b277aa78000802159c))) (d 25 (d 24 (s 2 30 18 0x1036640007a120006acfc003b20b810fbc520800003540f4240003ef14800fbc520512a880005b8d8003b20b801312d007a2c940026ff01300157a60e96ce7c4018edd9) (s 2 47 20 0x1e42d0d0820cabfaa41c001957f54838000a9762af60004292fe9780016e2878414042d1b98dd32080000011c9d8000009e8379818f71f78d0002ca28d99f00059451b33e0139c793814e0216e2878414003c0c965dbe0d8cc0ff09e001bafeb1681a800325847cbe2b834da8a3f9000008e4ec00)) (d 24 (s 1 44 19 0xc5235f378001731567f000512caebc800b3be5e58410bf570997c1000000abd30000009722f60b98ab3f8000bf570997c00bf570997c1342f029dc0004594037d000b3be5e58400e7ed60f601b0d833886001da809eaebbb0e3306ad490029b4d7184000055e9800) (s 2 31 20 0x113ac5a113ac58022758b1006e44f00607c5200f136cd8000024803722780089d62c00cec1420303e29014aced0100dc89e02ef35a3022758b057deef4003198d2002700c023f09fc00044e912))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf8 {t p v z n₀ n₁ a h k e c o r j y u d P b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem178:0≤-5242880+49*p+(-5)*o+(-8)*r+3*j+6*d+12*P+(-50)*v+(-19)*Zz+(-7)*z+7*a+14*k+5*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem179:0≤-20971520+144*p+(-16)*o+(-16)*r+4*j+16*d+24*P+b+(-120)*v+(-24)*Zz+(-12)*z+(-16)*n₁+12*a+32*k+16*e)
 : False:=uCiV (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem2 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem26 prem34 prem50 prem51 prem162 prem163 prem170 prem178 prem85 prem86 prem87 prem179
theorem uCiW {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x19+4*x20)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤2*x15+x16+(-1)*x18)
 (r16:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r17:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r18:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r19:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r20:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r21:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r22:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r23:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r24:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r25:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r26:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r27:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r28:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r29:0≤-2097152+4*x1+(-2)*x11+2*x13+10*x15+(-7)*x16+2*x17+5*x18+(-2)*x3+2*x6+2*x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 15 (b 7 (b 3 (b 1 (l (q (v 21))) (b 2 (l (q (v 3))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 5 (b 4 (l (q (v 4))) (l (q (v 5)))) (b 6 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 11 (b 9 (b 8 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 10 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 13 (b 12 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 14 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))))))) (b 22 (b 18 (b 16 (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18))))) (b 17 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))))) (b 20 (b 19 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 21 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 26 (b 24 (b 23 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9)))))) (b 25 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 28 (b 27 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 29 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 4 (v 1))) (m (-2) (v 11))) (m 2 (v 13))) (m 10 (v 15))) (m (-7) (v 16))) (m 2 (v 17))) (m 5 (v 18))) (m (-2) (v 3))) (m 2 (v 6))) (m 2 (v 9))))))))))
  (d 28 (d 26 (s 2 46 18 0x3bd78a1f70878c53d8490007eed7cba2040ec786519400d3fb6e65f88271f2257521000001574d2000002ac403c12b35b29d30471ec8efe9e009c7c895d484d79aa2a39800ec78651940034fedb997e0169398f4800395e96f971000f6457c51e76e4c8d44191b) (d 27 (s 2 47 21 0x1b0ab346e410da253455f001b44a68abe001c8d090b3c081abd6eec6c00bf67c569842001b0b1faa00233c64c657080000095da18000009b6782821613399f50000d858fd5000ccd5f0f1d2008cf193195c00036163f5400f9ce170500085fb3e2b4c20142ee9d7c4019f58808874003863b5cc81ad3ce8e650a0b) (s 2 40 20 0x3dd6c157003dd6c15700f75b055c00f75b055c007bad82ae103dd6c157106c37d258404d4c71acc09a98e35990000015f3800000ac93e13531c6b3009a98e359817308880a039f95541920d86fa4b08e7e55506400e2a5530ac00b970d920bb05bbd7cb))) (d 27 (d 26 (s 2 32 19 0x3474a4a1c8413c00a5ed71102e5aa080ccf34de0bd1ac1400000c92106473691c361f7c0bd1ac153add58700b96a8200ccf34dc14d09e70ef6b84e013ff5ec1ccb36ca100dd58c800065490) (s 2 47 21 0x1b0ab346e410da253455f001b44a68abe001c8d090b3c081abd6eec6c00bf67c569842001b0b1faa00233c64c657080000095da18000009b6782821613399f50000d858fd5000ccd5f0f1d2008cf193195c00036163f5400f9ce170500085fb3e2b4c20142ee9d7c4019f58808874003863b5cc81ad3ce8e650a0b)) (d 26 (s 2 46 18 0x3bd78a1f70878c53d8490007eed7cba2040ec786519400d3fb6e65f88271f2257521000001574d2000002ac403c12b35b29d30471ec8efe9e009c7c895d484d79aa2a39800ec78651940034fedb997e0169398f4800395e96f971000f6457c51e76e4c8d44191b) (d 24 (s 2 40 20 0x3dd6c15710f75b055c00f75b055c007bad82ae007bad82ae003dd6c157106c37d258408b233303c09a98e35990000015f3800000ac93e0b9844405001eeb60ab81eeb60ab80361be92c2205cc222028e7e55506400e2a5530ac00b970d920bb05bbd7cb) (s 2 46 20 0x3bd78a1f7040613a69f4001cac65b954001fbb5f2e880271f225752000ec78651941069fdb732fc012b35b29d32000001574d2000002ac403e1321762abe045a6591ed24035e6a8a8e6001f6a3dcf8a00d93be08c2004417834a100e57a5be5c4003d915f1479db93235106460364ef823082)))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDf9 {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem177:0≤-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e)
 : False:=uCiW (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem23 prem26 prem27 prem37 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem85 prem86 prem87 prem177
theorem uCiX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r13:0≤x11+(-1)*x13+(-2)*x14)
 (r14:0≤-2097152+4*x15+x19+4*x20)
 (r15:0≤x13+(-4)*x15+(-2)*x16)
 (r16:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r17:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r20:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x21+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r21:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r22:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r23:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r24:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r25:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r26:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r27:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r28:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r29:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r30:0≤-2097152+22*x1+(-2)*x11+3*x16+3*x17+(-24)*x2+(-6)*x20+(-1)*x3+x6+6*x8+2*x9)
 (r31:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r32:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r33:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r34:0≤-5242880+53*x1+(-5)*x11+(-8)*x12+3*x13+7*x16+13*x17+(-54)*x2+(-21)*x20+(-7)*x3+7*x6+15*x8+5*x9)
 (r35:(0≤-1243640781+x0+530*x2+1576*x21+2510*x3+2238*x4+2238*x5∨0≤286834135646637+(-1000000000)*x0+1097861693*x2+(-19751674)*x21+91522917*x3+(-2312719386)*x4+(-1156215107)*x5))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 18 (b 9 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (b 8 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6))))))))) (b 13 (b 11 (b 10 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 12 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 15 (b 14 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 16 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 17 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))))))) (b 27 (b 22 (b 20 (b 19 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5)))))) (b 21 (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 21))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))) (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))))) (b 24 (b 23 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 25 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (b 26 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 31 (b 29 (b 28 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))) (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 22 (v 1))) (m (-2) (v 11))) (m 3 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (v 6)) (m 6 (v 8))) (m 2 (v 9))))))) (b 33 (b 32 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 34 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 35 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-5242880)) (m 53 (v 1))) (m (-5) (v 11))) (m (-8) (v 12))) (m 3 (v 13))) (m 7 (v 16))) (m 13 (v 17))) (m (-54) (v 2))) (m (-21) (v 20))) (m (-7) (v 3))) (m 7 (v 6))) (m 15 (v 8))) (m 5 (v 9))))) (l (o (q (a (a (a (a (a (a (k (-1243640781)) (v 0)) (m 530 (v 2))) (m 1576 (v 21))) (m 2510 (v 3))) (m 2238 (v 4))) (m 2238 (v 5)))) (q (a (a (a (a (a (a (k 286834135646637) (m (-1000000000) (v 0))) (m 1097861693 (v 2))) (m (-19751674) (v 21))) (m 91522917 (v 3))) (m (-2312719386) (v 4))) (m (-1156215107) (v 5))))))))))))
  (d 33 (d 31 (s 3 31 19 0x3d0900840d990083567e020fbc52042160ec00000036e87a1200010b076002160ec091a49a0001e848000fbc52002625a003c14dc001315b4d803ac60b1ef730328049bc7800032e68) (d 35 (s 3 44 21 0xed01e50019b5b065220da885b5b9405c8e149f400254772f9090b3f7d2c3e100000c09343059fbe961f0162cb4f0d200b3f7d2c3e00b3f7d2c3e004a8ee5f21006d442dadc83f264611fd105c8e149f400b689fe0130cfed68fea6022d0842d42007801e13900e70c30be2c105ee93c4e12) (d 32 (s 3 60 21 0x2084e9e00195fd361247141067eb96cfbcf9c0067eb96cfbcf9c104bbdd2a84688810014e8e845f4d300b9962113bc572800996bdff3160810d19c2fa87581ac000003461cb7e090f1599305e90c000d19c2fa87581a80d19c2fa87581a80132d7bfe62c10140cb12e421e99a10b9962113bc57280e6a51a3febc3f0c5ddc97dc8e7e802389bdfec7691d9c4ef7831e1ac6a302648d99fb424c0) (s 3 61 20 0x2084e9e000cafe9b09238a0002c8219177b38b00cfd72d9f79f380067eb96cfbcf9c0825dee95423444040053a3a117d34c20ccc39d121f18290d19c2fa87581aa000001a30e5bf0443c5664c17a430001a3385f50eb03500d19c2fa87581a806661ce890f8c144ebf9876e101b8341cd4a347fd787e0c5ddc97dc8e7e8011c4deff63b48ec713bde0c786b1a8604c91b33f684980)))) (d 32 (d 31 (s 3 31 19 0x3d0900840d990083567e020fbc52042160ec00000036e87a1200010b076002160ec091a49a0001e848000fbc52002625a003c14dc001315b4d803ac60b1ef730328049bc7800032e68) (d 35 (s 3 74 21 0x8326a72598570010ec34900c9c58038411faf7d90d661d83b8047ebdf643598760ee40eceadfe0b08cd031207c61b589297d20802001e75f8367d196b39909412cbec6e58021ea000001499df568357810000001d680ac8ef30400000a4c36520347890a5d79cb6e1fc2b55802504b2fb1b960087a809412cbec6e58021ea003cebf06cfa32d67312d885706c854a99c9e41f186d624a5f482008099ff11853f8eba86422be8f1e26b0fe4d96018ddbe401aaad744d662c505fdf19d7e7a9e4) (s 3 60 21 0x2084e9e00195fd361247141067eb96cfbcf9c0067eb96cfbcf9c104bbdd2a84688810014e8e845f4d300b9962113bc572800996bdff3160810d19c2fa87581ac000003461cb7e090f1599305e90c000d19c2fa87581a80d19c2fa87581a80132d7bfe62c10140cb12e421e99a10b9962113bc57280e6a51a3febc3f0c5ddc97dc8e7e802389bdfec7691d9c4ef7831e1ac6a302648d99fb424c0))) (d 35 (d 31 (s 3 38 16 0x1019b4c524567aa00a48acf54c3db40dbfa0f6d036fe40000345450f6d036fe03db40dbfa3db40dbf843db40dbf80a48acf54388fb744e01494a770801f9f84d80fae1d235043a0211992) (s 3 43 21 0x5a724600149159ea82061b26b19e01f7e91af168216c321d1108ff97569820000125f60c11ff2ead3007643c5046008ff975698011ff2ead300216c321d1097c80ff7241026908897b01a07f5ccca275e361ad900bd6ac2144006f34d338416323bdcd28009a42225ec01f41f5af22)) (d 31 (s 3 44 20 0x26400147dbdbd000048300c5110b2afcd8b91047b81815820a90d5d57420b34c3c35c60b5f9f0fc400b34c3c35c00b34c3c35c2308386f654003b077e8e400ab4eddb9c80c624e83a68a4c076c42c01def1c389c1a4cb0329fc0002418062890067f0d694002d0809da80) (d 28 (s 3 61 21 0x4109d3c00195fd361247140833f5cb67de7ce0019fae5b3ef3e7020977ba5508d11000d19c2fa87581a8000a747422fa69802ed6c8c72df95400116879f56732d8068ce17d43ac0d4068ce17d43ac0d5000000d1872df8221e2b3260bd218020e304a99ddcb4809d262cbb930cff042ed6c8c72df954002a11d52eec8490c5ddc97dc8e7e8011c4deff63b48ec713bde0c786b1a8604c91b33f684980) (s 3 56 20 0x1727d980208986a3f3600038f0ab9ee9e8114d81a4107e98238f0ab9ee9e802069bef594d6f85000005688b1a09071e1573dd3d010e3c2ae7ba7a010d37deb29adf0133db2e954be10010c6e96c897d800c33927d7b44001a6fbd6535be00b2f46485ba9000134b6d3c9e730002149b68cd2028b72e52cb1d7d780c33927d7b440201b42ce99ad670))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgA {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem171:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem181:0≤-5242880+53*p+(-5)*o+(-8)*r+3*j+7*d+13*P+(-54)*v+(-21)*Zz+(-7)*z+7*a+15*k+5*e)
 (prem182:(0≤-1243640781+t+530*v+1576*E+2510*z+2238*n₀+2238*n₁∨0≤286834135646637+(-1000000000)*t+1097861693*v+(-19751674)*E+91522917*z+(-2312719386)*n₀+(-1156215107)*n₁))
 : False:=uCiX (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem26 prem27 prem40 prem41 prem50 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem171 prem85 prem86 prem87 prem181 prem182
theorem uCiY {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x14)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤-2097152+4*x15+x19+4*x20)
 (r14:0≤x13+(-4)*x15+(-2)*x16)
 (r15:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r16:0≤2*x15+x16+(-1)*x18)
 (r17:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r18:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r19:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r20:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r21:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r22:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r23:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r24:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r25:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r26:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r27:0≤-5242880+49*x1+(-5)*x11+(-8)*x12+3*x13+6*x16+12*x17+(-50)*x2+(-19)*x20+(-7)*x3+7*x6+14*x8+5*x9)
 (r28:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r29:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r30:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r31:0≤-524288+2*x1+2*x12+6*x15+(-1)*x16+3*x18+(-2)*x3+2*x6)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 14)))))) (b 12 (b 10 (b 9 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 11 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 14 (b 13 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 15 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))))) (b 28 (b 26 (b 25 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-5242880)) (m 49 (v 1))) (m (-5) (v 11))) (m (-8) (v 12))) (m 3 (v 13))) (m 6 (v 16))) (m 12 (v 17))) (m (-50) (v 2))) (m (-19) (v 20))) (m (-7) (v 3))) (m 7 (v 6))) (m 14 (v 8))) (m 5 (v 9))))))) (b 30 (b 29 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 31 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (k (-524288)) (m 2 (v 1))) (m 2 (v 12))) (m 6 (v 15))) (m (-1) (v 16))) (m 3 (v 18))) (m (-2) (v 3))) (m 2 (v 6))))))))))
  (d 30 (d 28 (s 2 30 18 0x1036640007a120006acfc083b20b820fbc520800003550f4240003ef14800fbc520512a880005b8d8003b20b801312d007a2c940026ff01300157a60e96ce7c4018edd9) (d 29 (s 2 36 23 0x12367c150775600940651f8480017057d580494d59ed008032e1c0bacc6231003a4f66c0baa9045d00000a6a90280f9a8c0a252cc480ea028bc00baa9045c0198068ec3b13e24050bacc62301087371bc0246cf828b560650d016b91e871af65e72d2000535400) (s 2 38 22 0x12367c14003fafa36407756009401947e1200017057d5801253567b1008032e1c417598c46000da8dd0f02eaa4117100000a6a882894b31200d5fabe7a02eaa411700e85498620d275031260f46ba4760091b3e0a0b560650d005ae47a1c1af65e72d080014d5000))) (d 29 (d 28 (s 2 47 19 0x136d3c89640004922c5c90001fff3687f0208db35f3570412daf6fdd200000000abd30800003e76ff5092458b9200012daf6fdd20025b5edfba409491c7a08800036da1456c0011b66be6ae002db5bb9da00c5b5248394001772bf7e8f9b16e650c8e444009a271eb1c000008b9b700) (s 2 36 23 0x12367c150775600940651f8480017057d580494d59ed008032e1c0bacc6231003a4f66c0baa9045d00000a6a90280f9a8c0a252cc480ea028bc00baa9045c0198068ec3b13e24050bacc62301087371bc0246cf828b560650d016b91e871af65e72d2000535400)) (d 28 (s 2 30 18 0x1036640007a120006acfc083b20b820fbc520800003550f4240003ef14800fbc520512a880005b8d8003b20b801312d007a2c940026ff01300157a60e96ce7c4018edd9) (d 25 (s 2 37 22 0x48d9f0520eeac01280651f848000b82beac01253567b003fafa364008032e1c82eb3188c00765317a01755208b900000a6a905129662402d88bb320135a265541082c6a1419cf411b883524f4b10048d9f050b560650d00b5c8f4386bd979cb44000a6a800) (s 2 34 20 0x24fbf9d44ae7aab402320f3000fc141c03a3829a80017f8eb107da2c6dc00002b430e8e0a6a43ed1636830bd6c6804c8f0dec0a84d5250664fd15dad363520438c9fae0c524b82002a135494019684bc00015a000)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgB {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem178:0≤-5242880+49*p+(-5)*o+(-8)*r+3*j+6*d+12*P+(-50)*v+(-19)*Zz+(-7)*z+7*a+14*k+5*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem180:0≤-524288+2*p+2*r+6*u+(-1)*d+3*fo+(-2)*z+2*a)
 : False:=uCiY (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem6 prem7 prem8 prem11 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem23 prem26 prem34 prem42 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem178 prem85 prem86 prem87 prem180
theorem uCiZ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤x11+(-1)*x13+(-2)*x14)
 (r14:0≤-2097152+4*x15+x19+4*x20)
 (r15:0≤x13+(-4)*x15+(-2)*x16)
 (r16:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r17:0≤(-4)*x12+x19)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r20:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r22:0≤-5+2*x0+x10+(-1)*x9)
 (r23:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r24:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r25:0≤(-1)*x16+x18)
 (r26:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r27:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r28:0≤-8388608+70*x1+(-8)*x11+(-12)*x12+5*x13+10*x17+(-51)*x2+(-22)*x20+(-8)*x3+(-13)*x5+8*x6+21*x8+8*x9)
 (r29:0≤-30408704+351*x1+(-25)*x11+(-19)*x13+49*x16+11*x17+x19+(-416)*x2+(-89)*x20+(-25)*x3+(-32)*x5+25*x6+104*x8+25*x9)
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r33:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 (r34:0≤-3145728+34*x1+(-3)*x11+(-3)*x12+x13+2*x16+4*x17+(-39)*x2+(-11)*x20+(-5)*x3+(-10)*x5+5*x6+10*x8+3*x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (m (-1) (v 3)) (v 6)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 12 (b 10 (b 9 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 11 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10))))) (b 14 (b 13 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 15 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 16 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (m (-4) (v 12)) (v 19)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 20 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 24 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (b 25 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (m (-1) (v 16)) (v 18)))))))) (b 30 (b 28 (b 27 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9))))) (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-8388608)) (m 70 (v 1))) (m (-8) (v 11))) (m (-12) (v 12))) (m 5 (v 13))) (m 10 (v 17))) (m (-51) (v 2))) (m (-22) (v 20))) (m (-8) (v 3))) (m (-13) (v 5))) (m 8 (v 6))) (m 21 (v 8))) (m 8 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-30408704)) (m 351 (v 1))) (m (-25) (v 11))) (m (-19) (v 13))) (m 49 (v 16))) (m 11 (v 17))) (v 19)) (m (-416) (v 2))) (m (-89) (v 20))) (m (-25) (v 3))) (m (-32) (v 5))) (m 25 (v 6))) (m 104 (v 8))) (m 25 (v 9))))))) (b 32 (b 31 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 33 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 34 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 34 (v 1))) (m (-3) (v 11))) (m (-3) (v 12))) (v 13)) (m 2 (v 16))) (m 4 (v 17))) (m (-39) (v 2))) (m (-11) (v 20))) (m (-5) (v 3))) (m (-10) (v 5))) (m 5 (v 6))) (m 10 (v 8))) (m 3 (v 9)))))))))))
  (d 32 (d 30 (s 3 48 18 0x8c7e210d030e56a96aab000081f7a4240403e3ce48e0020d50188328c100000036f79000000a1a213901a57a6327000cfcb1567f000cce20df04c13bef025c490006aea04fa60003e3ce48e00006035b727c4000ba41dde900c9cbb99a8b0041d0b400e6799e5f93f84334) (d 31 (s 3 38 20 0x79b356481f911c6f807e4471be00233d3e800012f0f96c1148b07f800039965443a1068f5200000b5824097b2d2100df725434037dc950d0000732ca812755771e104522c1fe01a281b1b9ddb7fa43811721868f00031e66be2bdf289384) (s 3 39 19 0xf366ac8416ecc42fc03f2238df007e4471be00119e9f400004bc3e5a011657ba990e841a3d44000016b044097b2d21006fb92a1a00df725434008b2bdd4c11eb11ede50345036371ddb7fa43808b90c3478000c799af857be512704))) (d 31 (d 30 (s 3 48 18 0x8c7e210d030e56a96aab000081f7a4240403e3ce48e0020d50188328c100000036f79000000a1a213901a57a6327000cfcb1567f000cce20df04c13bef025c490006aea04fa60003e3ce48e00006035b727c4000ba41dde900c9cbb99a8b0041d0b400e6799e5f93f84334) (s 3 38 20 0x79b356481f911c6f807e4471be00233d3e800012f0f96c1148b07f800039965443a1068f5200000b5824097b2d2100df725434037dc950d0000732ca812755771e104522c1fe01a281b1b9ddb7fa43811721868f00031e66be2bdf289384)) (d 30 (s 3 48 18 0x8c7e210d030e56a96aab000081f7a4240403e3ce48e0020d50188328c100000036f79000000a1a213901a57a6327000cfcb1567f000cce20df04c13bef025c490006aea04fa60003e3ce48e00006035b727c4000ba41dde900c9cbb99a8b0041d0b400e6799e5f93f84334) (d 26 (d 33 (s 3 33 19 0x5b8d80042aea540400f4240007a12000052041800098968020632ea0000b71b00055d4a80800001eb000f4240311a49a001443fd01230c2b00022592d68004d97a040374508002dc6c0201af4851) (s 2 50 21 0xc907899df804776989d7cb41457a2be60240515e8af98090016d2760dcc000155ab352bd423bb4c4ebe59019773272a2d0025bd886e411094a1cebe6c600000063ccd7d000005b419ca405e387fbe9ba0a1cbf57219e0a917958ce96d019773272a2d0106aa6ab0bc58e18728af8840ae4a84aa66d9713578ac42f9c0002e64384a4)) (s 2 40 18 0x15cca1f79077e57ad1506218d8d9e082cbcbcd02fafa24d6a0367f94eac0d9fe53ab2000002db48000005f3fa0d9fe53ab106cff29d582e52d82df017d7d126b606cff29d58a0c52a815028c42e6b0985916f8f9900e7024412)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgC {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem24:0≤(-4)*r+b)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem185:0≤-8388608+70*p+(-8)*o+(-12)*r+5*j+10*P+(-51)*v+(-22)*Zz+(-8)*z+(-13)*n₁+8*a+21*k+8*e)
 (prem183:0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+b+(-416)*v+(-89)*Zz+(-25)*z+(-32)*n₁+25*a+104*k+25*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem186:0≤-3145728+34*p+(-3)*o+(-3)*r+j+2*d+4*P+(-39)*v+(-11)*Zz+(-5)*z+(-10)*n₁+5*a+10*k+3*e)
 : False:=uCiZ (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem3 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem24 prem26 prem27 prem50 prem51 prem53 prem162 prem163 prem165 prem169 prem170 prem185 prem183 prem85 prem86 prem87 prem88 prem186
theorem uCia {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x19+4*x20)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤2*x15+x16+(-1)*x18)
 (r16:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r17:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r18:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r19:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r20:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r21:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r22:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r23:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r24:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r25:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r26:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r27:0≤-30408704+351*x1+(-25)*x11+(-19)*x13+49*x16+11*x17+x19+(-416)*x2+(-89)*x20+(-25)*x3+(-32)*x5+25*x6+104*x8+25*x9)
 (r28:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r29:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r30:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r31:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 (r32:0≤-2097152+4*x1+(-2)*x11+6*x15+x16+4*x17+3*x18+(-2)*x3+2*x6+2*x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 11 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 14 (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18))))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))))) (b 28 (b 26 (b 25 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-30408704)) (m 351 (v 1))) (m (-25) (v 11))) (m (-19) (v 13))) (m 49 (v 16))) (m 11 (v 17))) (v 19)) (m (-416) (v 2))) (m (-89) (v 20))) (m (-25) (v 3))) (m (-32) (v 5))) (m 25 (v 6))) (m 104 (v 8))) (m 25 (v 9))))))) (b 30 (b 29 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 31 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 32 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 4 (v 1))) (m (-2) (v 11))) (m 6 (v 15))) (v 16)) (m 4 (v 17))) (m 3 (v 18))) (m (-2) (v 3))) (m 2 (v 6))) (m 2 (v 9)))))))))))
  (d 30 (d 28 (s 2 46 18 0x15397c2330c4591c18fc800096ee1d6c0c17953498e020db5202c0f080000012fbc800000acae2b00feb1d1a6411118f9553c003478c83a8c13d50bbf3e00019f0ed0e90005e54d263800265275786c0d43ed95fe000ec20a94e42cae8fdc241f6802ef8772fe1) (d 29 (s 2 50 22 0x11c678d9c88818d6e12aafa00635b84aabe80019ae16b7422000aa826a23e011f70523b06500536f2820b802566494f906400000503f33e800000b76f96c02077a0852b800536f2820b800ba132519b39023cb67e41c4400a6de5041700c5f92af31df1047dc148ec1901887a9d7d8d8965bfce6c78009ead697a64d47c35c2f77afac0009cbb71518) (s 2 51 21 0x8e33c6ce4410374f924212d80c6b709557d0018d6e12aafa000335c2d6e842000aa826a23e2047dc148ec190035536a8d59804acc929f20c800000503f33e4000005bb7cb640536f2820b80054ebaa6b8ee808f2d9f9071100c50b93aadca0baf62e58f307028f16b8e66d0965bfce6c78004f56b4bd326a1f0d70bddebe980013976e2a30))) (d 29 (d 31 (d 28 (s 2 46 18 0x15397c2330c4591c18fc800096ee1d6c0c17953498e020db5202c0f080000012fbc800000acae2b00feb1d1a6411118f9553c003478c83a8c13d50bbf3e00019f0ed0e90005e54d263800265275786c0d43ed95fe000ec20a94e42cae8fdc241f6802ef8772fe1) (s 2 50 22 0x11c678d9c88818d6e12aafa00635b84aabe80019ae16b7422000aa826a23e011f70523b06500536f2820b802566494f906400000503f33e800000b76f96c02077a0852b800536f2820b800ba132519b39023cb67e41c4400a6de5041700c5f92af31df1047dc148ec1901887a9d7d8d8965bfce6c78009ead697a64d47c35c2f77afac0009cbb71518)) (d 28 (s 2 46 18 0x15397c2330c4591c18fc800096ee1d6c0c17953498e020db5202c0f080000012fbc800000acae2b00feb1d1a6411118f9553c003478c83a8c13d50bbf3e00019f0ed0e90005e54d263800265275786c0d43ed95fe000ec20a94e42cae8fdc241f6802ef8772fe1) (s 2 51 22 0x61e577ebcb103d2fecbd45e007a5fd97a8bc000f3105fbdd88005e82c32e1402e784e7ecd8d0069535ac7b40162add62c96340000140fccf88000023f06d1c02f17433eeb40034a9ad63da00398005ac0f86054df340c2e2c00d2a6b58f6807670c53439144173c273f66c6040cb368228c8b4458cb9014005c9a17475341253430534c989800140fccf800))) (d 28 (s 2 39 17 0x3c5f3ef831e2f9f7c021e2f9f7c085a8ede741078be7df020000075f5000000eedf05a8ede74092ddc3ad800f17cfbe0278be7df0045a8ede74012ddc3ad80f17cfbe0000a1556fbf3c64d63abd006a40c5e1) (d 25 (d 31 (s 3 35 21 0x189dea7005c0baf621d0826920230d614c00447fc4003befcb801ae42872815f0ecc80313bd4e0103031d2200001b8101b4ae818011a8f0881d08269208d478440ff25c8b0019b14d400da61ac402000f4f80001322c70000370000) (s 2 51 22 0x4719e36722000f52b21ce8dd0635b84aabe800c6b709557d00019ae16b742084796cfc83888000aa826a23e00411cf61896c004e9b3304ec601b232318de9809599253e419000000a07e67c800000b76f96c80a6de504170001aa9b546acc21a249dcb32800ad2249c86e50810473d8625b1965bfce6c78004f56b4bd326a1f0d70bddebe980013976e2a30)) (s 2 46 21 0x54e5f08cc1092cd9a9e0c46a4528374b00096ee1d6c04d1e320ea30202f2a6931c0003fac7469900096ee1d6c080000012fbc800000acae2b83c6e56c7be107e2b0c98480f542efcf80009c3c7c74cc0477c476f6700c581988054350fb657f8003b082a5390b2ba3f70907d811df11dbd9c402ef8772fe1)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgD {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem183:0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+b+(-416)*v+(-89)*Zz+(-25)*z+(-32)*n₁+25*a+104*k+25*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem184:0≤-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e)
 : False:=uCia (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem23 prem26 prem27 prem34 prem39 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem183 prem85 prem86 prem87 prem88 prem184
theorem uCib {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤x5)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤-2+x0+(-1)*x7)
 (r8:0≤x10)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤x11+(-1)*x13+(-2)*x14)
 (r11:0≤-2097152+4*x15+x19+4*x20)
 (r12:0≤x13+(-4)*x15+(-2)*x16)
 (r13:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r14:0≤2*x15+x16+(-1)*x18)
 (r15:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r16:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r17:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r18:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r19:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r20:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r21:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r22:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r23:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r24:0≤(-1)*x16+x18)
 (r25:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r26:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r27:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r28:0≤-2097152+22*x1+(-2)*x11+3*x16+3*x17+(-24)*x2+(-6)*x20+(-1)*x3+x6+6*x8+2*x9)
 (r29:0≤-37748736+264*x1+(-32)*x11+(-20)*x12+(-4)*x13+52*x16+44*x17+x19+(-88)*x2+(-44)*x20+(-4)*x3+(-84)*x5+4*x6+60*x8+32*x9)
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r33:0≤-2097152+6*x1+(-2)*x11+6*x15+x16+4*x17+3*x18+(-2)*x3+2*x6+2*x9)
 (r34:0≤-1048576+3*x1+(-1)*x11+(-1)*x12+2*x15+(-1)*x16+x18+(-4)*x2+x8+x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))) (b 3 (l (q (v 4))) (l (q (v 5))))) (b 6 (b 5 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))))) (b 12 (b 10 (b 9 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 11 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))))) (b 14 (b 13 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))) (b 15 (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18))))) (b 16 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5)))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))) (b 24 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (b 25 (l (q (a (m (-1) (v 16)) (v 18)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))))))) (b 30 (b 28 (b 27 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9))))) (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 22 (v 1))) (m (-2) (v 11))) (m 3 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (v 6)) (m 6 (v 8))) (m 2 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-37748736)) (m 264 (v 1))) (m (-32) (v 11))) (m (-20) (v 12))) (m (-4) (v 13))) (m 52 (v 16))) (m 44 (v 17))) (v 19)) (m (-88) (v 2))) (m (-44) (v 20))) (m (-4) (v 3))) (m (-84) (v 5))) (m 4 (v 6))) (m 60 (v 8))) (m 32 (v 9))))))) (b 32 (b 31 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 33 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 34 (l (q (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 6 (v 1))) (m (-2) (v 11))) (m 6 (v 15))) (v 16)) (m 4 (v 17))) (m 3 (v 18))) (m (-2) (v 3))) (m 2 (v 6))) (m 2 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 3 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m 2 (v 15))) (m (-1) (v 16))) (v 18)) (m (-4) (v 2))) (v 8)) (v 9))))))))))
  (d 32 (d 30 (s 2 47 20 0x3b05de0a7cc2b989fff36200024cdaf3ca01be1c695768064cb51f08e62117ada14f582fd5cda313e800002657eb80000065bf31416223343eeb002e011b0bc80b7eaccf76940bec3ffcf5d261f87639f1c00499b5e79400845eb6853d415e4daca26918d4c23073eeb029ac9c07508002c5b99d60) (d 31 (s 3 38 21 0x11b6299b002d2aebcc4306b43ea00c1ad0fa80005c4f8690ae2fde7c4005d3ff910d3589ce88300e51e9800000c511033965a740063b18074063485cd700bec8098c5210fcf7a10d3589ce8048b7c0e88e3ad22df00464b78a81d37c51ac040016e69c0) (s 3 33 22 0x2413bc80063a81200122dfb406e3ddfc0388d3aa409e0d8c101eecb8102e63a240125cb0d00bcfa44000000983078b15440179f4880298e81f0298245548016e4ac03932dfc1520500010bf0268054dd4040000b725600008d500))) (d 31 (d 30 (s 2 47 20 0x3b05de0a7cc2b989fff36200024cdaf3ca01be1c695768064cb51f08e62117ada14f582fd5cda313e800002657eb80000065bf31416223343eeb002e011b0bc80b7eaccf76940bec3ffcf5d261f87639f1c00499b5e79400845eb6853d415e4daca26918d4c23073eeb029ac9c07508002c5b99d60) (s 3 38 21 0x11b6299b002d2aebcc4306b43ea00c1ad0fa80005c4f8690ae2fde7c4005d3ff910d3589ce88300e51e9800000c511033965a740063b18074063485cd700bec8098c5210fcf7a10d3589ce8048b7c0e88e3ad22df00464b78a81d37c51ac040016e69c0)) (d 30 (s 2 47 20 0x3b05de0a7cc2b989fff36200024cdaf3ca01be1c695768064cb51f08e62117ada14f582fd5cda313e800002657eb80000065bf31416223343eeb002e011b0bc80b7eaccf76940bec3ffcf5d261f87639f1c00499b5e79400845eb6853d415e4daca26918d4c23073eeb029ac9c07508002c5b99d60) (d 26 (s 3 32 22 0x904ef20031d40910dc7bbf80e234eaa04f06c600245bf6801eecb8205cc744805ba0be805e7d220000009860cd06b2003a212b8170d0060285f65a1002dc9580c06f888a90280010bf02680a9ba8080002dc95800046a80) (s 2 45 22 0x8662b0790000b1731bf451168ab70e02000f8a3b36e423e9364598052817540ea1086b9dee7a882d6ff9e7a600eb83e34268003e28ecdbb000000ba97000000437b90835d9fb2bcd225703b27f982b32020751008a0340aec102382c9fdb480e03434f934aa5698a01a14afd89f87d002382c9fdb480000ba97000)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgE {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem171:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e)
 (prem187:0≤-37748736+264*p+(-32)*o+(-20)*r+(-4)*j+52*d+44*P+b+(-88)*v+(-44)*Zz+(-4)*z+(-84)*n₁+4*a+60*k+32*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem188:0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e)
 (prem189:0≤-1048576+3*p+(-1)*o+(-1)*r+2*u+(-1)*d+fo+(-4)*v+k+e)
 : False:=uCib (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem23 prem26 prem34 prem37 prem39 prem50 prem51 prem52 prem162 prem163 prem165 prem166 prem169 prem170 prem171 prem187 prem85 prem86 prem87 prem188 prem189
theorem uCic {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x19+4*x20)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r16:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r17:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r18:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r19:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r20:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r22:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r23:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r24:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r25:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r26:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r27:0≤-3145728+25*x1+(-3)*x11+(-2)*x12+3*x16+3*x17+(-28)*x2+(-6)*x20+(-1)*x3+(-1)*x5+x6+7*x8+3*x9)
 (r28:0≤-22020096+130*x1+(-21)*x11+(-31)*x12+24*x13+(-10)*x16+38*x17+(-131)*x2+(-43)*x20+(-17)*x3+(-8)*x5+17*x6+38*x8+21*x9)
 (r29:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r30:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r31:0≤-4194304+28*x1+4*x12+4*x16+4*x17+x19+(-32)*x2+(-4)*x20+(-4)*x3+4*x6+8*x8)
 (r32:0≤-1048576+6*x1+(-1)*x11+(-1)*x12+(-7)*x2+(-1)*x20+2*x8+x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 11 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 14 (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 28 (b 26 (b 25 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 25 (v 1))) (m (-3) (v 11))) (m (-2) (v 12))) (m 3 (v 16))) (m 3 (v 17))) (m (-28) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (m (-1) (v 5))) (v 6)) (m 7 (v 8))) (m 3 (v 9))))))) (b 30 (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-22020096)) (m 130 (v 1))) (m (-21) (v 11))) (m (-31) (v 12))) (m 24 (v 13))) (m (-10) (v 16))) (m 38 (v 17))) (m (-131) (v 2))) (m (-43) (v 20))) (m (-17) (v 3))) (m (-8) (v 5))) (m 17 (v 6))) (m 38 (v 8))) (m 21 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 31 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 32 (l (q (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m 4 (v 12))) (m 4 (v 16))) (m 4 (v 17))) (v 19)) (m (-32) (v 2))) (m (-4) (v 20))) (m (-4) (v 3))) (m 4 (v 6))) (m 8 (v 8))))) (l (q (a (a (a (a (a (a (a (k (-1048576)) (m 6 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m (-7) (v 2))) (m (-1) (v 20))) (m 2 (v 8))) (v 9))))))))))
  (d 29 (s 2 47 19 0x6c3235baa4442239b8e8e0002f33fdbc40014fe7b9b28009b5502b530448a82a9bf1108c6426b97710000067f0cac00000fbd83d4022080bea0007157994ace00e2af32959c28c6426b9770448a82a9bf100d49a204bf30f4f7ef972c0045284c856877b1fef2283df0003497f0c20) (d 30 (s 2 46 20 0x67982f791400be4533e84c065bf6111aa0196fd8446a800234425f2c0024b1f5d1c801a17a87e4e428f485dc8f20b894d3fe7d8000020185a10000021c64882240e1c11a80890387046a4eb7484875210a3d217723c03c8fc1682dcb12a2b3cc4a0737c7df79a1add9403dade80013e4acf20) (d 25 (s 2 45 21 0x112512ff490028d2b782dc03a8000234601d400011a300042fde4f11034e0ca54a804b3f795f86014ef578b5000401f35f1e404b3f795f8605fa8d520f4c00001b7bb02000007463a30d69e28b0f01bdfbca9e20414ef578b50009a60b1f4f0ba27224e200104903b32a06e066eb577040006eca9d80) (s 3 34 21 0x32116200003d090041e0a6e0017f6088041091f18104153a20000001f2e0a12bc4001054e8800848f8c009c67100001e0a6e001908b1000dbd26a02208c4c0012fd4d4a0127c71a88d984f4e01908b10000d27bc40000e7b98))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgF {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem193:0≤-3145728+25*p+(-3)*o+(-2)*r+3*d+3*P+(-28)*v+(-6)*Zz+(-1)*z+(-1)*n₁+a+7*k+3*e)
 (prem194:0≤-22020096+130*p+(-21)*o+(-31)*r+24*j+(-10)*d+38*P+(-131)*v+(-43)*Zz+(-17)*z+(-8)*n₁+17*a+38*k+21*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem197:0≤-4194304+28*p+4*r+4*d+4*P+b+(-32)*v+(-4)*Zz+(-4)*z+4*a+8*k)
 (prem196:0≤-1048576+6*p+(-1)*o+(-1)*r+(-7)*v+(-1)*Zz+2*k+e)
 : False:=uCic (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem26 prem34 prem37 prem39 prem42 prem50 prem51 prem52 prem162 prem163 prem169 prem170 prem193 prem194 prem85 prem86 prem197 prem196
theorem uCid {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x0+(-1)*x3)
 (r2:0≤x4)
 (r3:0≤x5)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x15)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x19+4*x20)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r16:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r17:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r18:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r19:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x21+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r20:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r22:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r23:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r24:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r25:0≤(-1)*x16+x18)
 (r26:0≤-205520896+1568*x1+(-140)*x11+(-160)*x12+100*x13+224*x16+424*x17+9*x19+(-1400)*x2+(-452)*x20+(-180)*x3+180*x6+392*x8+140*x9)
 (r27:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r28:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r29:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r30:0≤-10485760+168*x1+(-6)*x11+(-2)*x12+2*x13+26*x16+30*x17+x19+(-152)*x2+(-50)*x20+(-16)*x3+(-34)*x5+16*x6+38*x8+6*x9)
 (r31:0≤-1572864+9*x1+(-1)*x11+(-1)*x12+x13+x16+3*x17+(-6)*x2+(-2)*x20+x21+2*x8+x9)
 (r32:(0≤-1243640781+x0+530*x2+1576*x21+2510*x3+2238*x4+2238*x5∨0≤286834135646637+(-1000000000)*x0+1097861693*x2+(-19751674)*x21+91522917*x3+(-2312719386)*x4+(-1156215107)*x5))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (a (v 0) (m (-1) (v 3)))))) (b 3 (l (q (v 4))) (l (q (v 5))))) (b 6 (b 5 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 11 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 14 (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 21))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 28 (b 26 (b 25 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (m (-1) (v 16)) (v 18))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-205520896)) (m 1568 (v 1))) (m (-140) (v 11))) (m (-160) (v 12))) (m 100 (v 13))) (m 224 (v 16))) (m 424 (v 17))) (m 9 (v 19))) (m (-1400) (v 2))) (m (-452) (v 20))) (m (-180) (v 3))) (m 180 (v 6))) (m 392 (v 8))) (m 140 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))))) (b 30 (b 29 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))) (b 31 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-10485760)) (m 168 (v 1))) (m (-6) (v 11))) (m (-2) (v 12))) (m 2 (v 13))) (m 26 (v 16))) (m 30 (v 17))) (v 19)) (m (-152) (v 2))) (m (-50) (v 20))) (m (-16) (v 3))) (m (-34) (v 5))) (m 16 (v 6))) (m 38 (v 8))) (m 6 (v 9))))) (b 32 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1572864)) (m 9 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (v 13)) (v 16)) (m 3 (v 17))) (m (-6) (v 2))) (m (-2) (v 20))) (v 21)) (m 2 (v 8))) (v 9)))) (l (o (q (a (a (a (a (a (a (k (-1243640781)) (v 0)) (m 530 (v 2))) (m 1576 (v 21))) (m 2510 (v 3))) (m 2238 (v 4))) (m 2238 (v 5)))) (q (a (a (a (a (a (a (k 286834135646637) (m (-1000000000) (v 0))) (m 1097861693 (v 2))) (m (-19751674) (v 21))) (m 91522917 (v 3))) (m (-2312719386) (v 4))) (m (-1156215107) (v 5))))))))))))
  (d 29 (d 27 (s 2 47 18 0x18bc4d56010713e120db800015a4c3ab422f712853f2083e20f63f021800000ac899800000c3c1e6a1c99b96b700039f95541900073140bcb1a23e20f63f02002f712853f200765d0e108600037a7ae0180f0660f9bd0000fffff396e501cb06a4eec072432c37a40a) (d 28 (d 32 (s 3 43 21 0x52656c10066097ca220b394b1d6c01672963ad902847583f500078d1a2ca213981256b600000217982046a8918d0002af59846c01c071b0bb402597febae40078d1a2ca131f09e280e00a11d60fd4029ca2f613c093b1bae420a356fc47d40412deb3f2063786c056700052b253281) (s 3 52 22 0x278d0002e901399b2000026ef0ae60e105787bf62e26005787bf62e260000d045144520000ce6685d6a010e08cc5d19b00046450052e780003399a175a809b62a6a7e6160c7f8c83c3840091a148431710091a1484317100092fd34d4841318022fbeb8e010e08cc5d19b012b375c560581a8f7017b2e1c1068f8410ce300abc972f2d704001e6231cef881)) (d 32 (s 3 44 22 0x7c7068100d1465b9610273d312c200273d312c2100d1465b96002350ac415005070a4cda800345196e580b0935d46910000089bf040cc0affb2400a37ef78d300a37ef78d300a76b7c78012bd1219368002350ac415008569a72fa1af983c0bdc0177f528be000aba5bef70091bbeb09540013860aa501) (s 3 52 22 0x278d0002e901399b2000026ef0ae60e105787bf62e26005787bf62e260000d045144520000ce6685d6a005ef94d9754f005bec0f6810d80003399a175a809b62a6a7e6160c7f8c83c3840091a148431710091a1484317100b83f52130d012c07a705bd68005ef94d9754f012b375c560581a8f7017b2e1c1068f8410ce300abc972f2d704001e6231cef881)))) (d 32 (d 27 (s 2 37 19 0x1b2bb2081f1902ba00017c63bd0d07339990443ec016800001e0e60fb542e8007f5cd26003f34248f8887d802c01a0e67330104082d84001e912842102153e0004bac0ea003dac59b83eaa2da3000346e29c0000783800) (s 3 45 22 0x2d392302019b5b0652204d21112f608066d6c19480143f1482d6006fd658eb1800336b60ca4056c533554c0000024bec0a20c7a74dbc00a0af8e780805057c73c0401d90f14118004d21112f602eeb951ef400287e2905ac019112595cc3704ab20f0401cd1aebd28003cbec016c025b957929d800919930a701)) (d 27 (s 2 47 18 0x18bc4d56010713e120db800015a4c3ab422f712853f2083e20f63f021800000ac899800000c3c1e6a1c99b96b700039f95541900073140bcb1a23e20f63f02002f712853f200765d0e108600037a7ae0180f0660f9bd0000fffff396e501cb06a4eec072432c37a40a) (d 28 (s 3 52 22 0x278d0002e901399b2000026ef0ae60e105787bf62e26005787bf62e260000d045144520000ce6685d6a010e08cc5d19b00046450052e780003399a175a809b62a6a7e6160c7f8c83c3840091a148431710091a1484317100092fd34d4841318022fbeb8e010e08cc5d19b012b375c560581a8f7017b2e1c1068f8410ce300abc972f2d704001e6231cef881) (s 3 52 22 0x278d0002e901399b2000026ef0ae60e105787bf62e26005787bf62e260000d045144520000ce6685d6a005ef94d9754f005bec0f6810d80003399a175a809b62a6a7e6160c7f8c83c3840091a148431710091a1484317100b83f52130d012c07a705bd68005ef94d9754f012b375c560581a8f7017b2e1c1068f8410ce300abc972f2d704001e6231cef881)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgG {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem2:0≤t+(-1)*z)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem190:0≤-205520896+1568*p+(-140)*o+(-160)*r+100*j+224*d+424*P+9*b+(-1400)*v+(-452)*Zz+(-180)*z+180*a+392*k+140*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem191:0≤-10485760+168*p+(-6)*o+(-2)*r+2*j+26*d+30*P+b+(-152)*v+(-50)*Zz+(-16)*z+(-34)*n₁+16*a+38*k+6*e)
 (prem192:0≤-1572864+9*p+(-1)*o+(-1)*r+j+d+3*P+(-6)*v+(-2)*Zz+E+2*k+e)
 (prem182:(0≤-1243640781+t+530*v+1576*E+2510*z+2238*n₀+2238*n₁∨0≤286834135646637+(-1000000000)*t+1097861693*v+(-19751674)*E+91522917*z+(-2312719386)*n₀+(-1156215107)*n₁))
 : False:=uCid (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem2 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem26 prem27 prem34 prem40 prem41 prem51 prem52 prem162 prem163 prem165 prem190 prem85 prem86 prem87 prem191 prem192 prem182
theorem uCie {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤x11+(-1)*x13+(-2)*x14)
 (r11:0≤-2097152+4*x15+x19+4*x20)
 (r12:0≤x13+(-4)*x15+(-2)*x16)
 (r13:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r14:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r15:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r16:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r17:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r18:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r19:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r20:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r21:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r22:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r23:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r24:0≤-3145728+25*x1+(-3)*x11+(-2)*x12+3*x16+3*x17+(-28)*x2+(-6)*x20+(-1)*x3+(-1)*x5+x6+7*x8+3*x9)
 (r25:0≤-22020096+130*x1+(-21)*x11+(-31)*x12+24*x13+(-10)*x16+38*x17+(-131)*x2+(-43)*x20+(-17)*x3+(-8)*x5+17*x6+38*x8+21*x9)
 (r26:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r27:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r28:0≤-4194304+36*x1+4*x12+4*x16+4*x17+x19+(-32)*x2+(-4)*x20+(-4)*x3+(-8)*x5+4*x6+8*x8)
 (r29:0≤-1048576+6*x1+(-1)*x11+(-1)*x12+(-7)*x2+(-1)*x20+2*x8+x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 15 (b 7 (b 3 (b 1 (l (q (v 21))) (b 2 (l (q (v 3))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 5 (b 4 (l (q (v 4))) (l (q (v 5)))) (b 6 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 11 (b 9 (b 8 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 10 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 13 (b 12 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 14 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))))) (b 22 (b 18 (b 16 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (b 17 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 20 (b 19 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))) (b 21 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))))) (b 26 (b 24 (b 23 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9))))) (b 25 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 25 (v 1))) (m (-3) (v 11))) (m (-2) (v 12))) (m 3 (v 16))) (m 3 (v 17))) (m (-28) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (m (-1) (v 5))) (v 6)) (m 7 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-22020096)) (m 130 (v 1))) (m (-21) (v 11))) (m (-31) (v 12))) (m 24 (v 13))) (m (-10) (v 16))) (m 38 (v 17))) (m (-131) (v 2))) (m (-43) (v 20))) (m (-17) (v 3))) (m (-8) (v 5))) (m 17 (v 6))) (m 38 (v 8))) (m 21 (v 9))))))) (b 28 (b 27 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 36 (v 1))) (m 4 (v 12))) (m 4 (v 16))) (m 4 (v 17))) (v 19)) (m (-32) (v 2))) (m (-4) (v 20))) (m (-4) (v 3))) (m (-8) (v 5))) (m 4 (v 6))) (m 8 (v 8))))) (l (q (a (a (a (a (a (a (a (k (-1048576)) (m 6 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m (-7) (v 2))) (m (-1) (v 20))) (m 2 (v 8))) (v 9)))))))))
  (d 26 (s 2 48 19 0x1b0c8d6ea9108447371d1c0002f33fdbc4000a7f3dcd940026d540ad4c1091505537e2208c6426b97700000033f8655000003ef60f500441017d40007157994ace007157994ace1231909ae5dc0091505537e200d49a204bf3088023e82ea80114a13215a1d68b9978db33e0003497f0c20) (d 27 (s 2 47 20 0x6955e2a4de006b00e3819901c6e876307c038dd0ec60f80023dbe0382002731e1f19600410bbcfd5485d8e6f6c8d20cb166f850bc00000e6fe2800000100c2d084acafee21f809595fdc43f281f9bf258d802ec737b6468087feda65814def066a84730421f49df7f0693241228b350001cdfc5000) (d 22 (s 2 45 21 0x112512ff490028d2b782dc03a8000234601d400011a300042fde4f11034e0ca54a804b3f795f86014ef578b5000401f35f1e404b3f795f8605fa8d520f4400001b7bb02000007463a30d69e28b0f01bdfbca9e20014ef578b50009a60b1f4f0ce907e0f8e0104903b32a068ec17c51b840006eca9d80) (s 2 33 20 0xc845880001e848041e0a6e002ceb060000c042c001e22d80411d56e0600000f950a12bc40023aadc001e22d8004e33880007026f00070ea4002208c4c00286a180c021db330444b46bc01908b10000259959))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨r15,⟨r16,r17⟩⟩,⟨⟨r18,r19⟩,⟨r20,r21⟩⟩⟩,⟨⟨⟨r22,r23⟩,⟨r24,r25⟩⟩,⟨⟨r26,r27⟩,⟨r28,r29⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgH {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem193:0≤-3145728+25*p+(-3)*o+(-2)*r+3*d+3*P+(-28)*v+(-6)*Zz+(-1)*z+(-1)*n₁+a+7*k+3*e)
 (prem194:0≤-22020096+130*p+(-21)*o+(-31)*r+24*j+(-10)*d+38*P+(-131)*v+(-43)*Zz+(-17)*z+(-8)*n₁+17*a+38*k+21*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem195:0≤-4194304+36*p+4*r+4*d+4*P+b+(-32)*v+(-4)*Zz+(-4)*z+(-8)*n₁+4*a+8*k)
 (prem196:0≤-1048576+6*p+(-1)*o+(-1)*r+(-7)*v+(-1)*Zz+2*k+e)
 : False:=uCie (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem15 prem18 prem19 prem20 prem21 prem26 prem34 prem37 prem42 prem51 prem52 prem162 prem163 prem169 prem170 prem193 prem194 prem85 prem86 prem195 prem196
theorem uCif {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤x3)
 (r1:0≤x0+(-1)*x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x18+4*x19)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r16:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r17:0≤281258999999+(-1000000)*x0+1113741*x2+115585*x3+(-2231880)*x4+(-1115773)*x5)
 (r18:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r19:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r20:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r21:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x19+(-1)*x3+x6+4*x8+x9)
 (r22:0≤-20971520+132*x1+(-16)*x11+(-20)*x12+16*x13+(-4)*x16+28*x17+x18+(-76)*x2+(-24)*x19+(-8)*x3+(-36)*x5+8*x6+28*x8+16*x9)
 (r23:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r24:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r25:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r26:0≤-4194304+28*x1+4*x12+4*x16+4*x17+x18+(-32)*x2+(-4)*x19+(-4)*x3+4*x6+8*x8)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 13 (b 6 (b 3 (b 1 (l (q (v 3))) (b 2 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 4 (l (q (v 4))) (b 5 (l (q (v 5))) (l (q (v 2)))))) (b 9 (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 8 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))))) (b 11 (b 10 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 12 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))))))) (b 20 (b 16 (b 14 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))) (b 18 (b 17 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (k 281258999999) (m (-1000000) (v 0))) (m 1113741 (v 2))) (m 115585 (v 3))) (m (-2231880) (v 4))) (m (-1115773) (v 5)))))) (b 19 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 23 (b 21 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (b 22 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 19))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-20971520)) (m 132 (v 1))) (m (-16) (v 11))) (m (-20) (v 12))) (m 16 (v 13))) (m (-4) (v 16))) (m 28 (v 17))) (v 18)) (m (-76) (v 2))) (m (-24) (v 19))) (m (-8) (v 3))) (m (-36) (v 5))) (m 8 (v 6))) (m 28 (v 8))) (m 16 (v 9))))))) (b 25 (b 24 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 26 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m 4 (v 12))) (m 4 (v 16))) (m 4 (v 17))) (v 18)) (m (-32) (v 2))) (m (-4) (v 19))) (m (-4) (v 3))) (m 4 (v 6))) (m 8 (v 8))))))))))
  (d 25 (d 23 (s 2 30 18 0x1beec2840c5370009d79301966eb00f47564438978d600000c6015471d00bc97e002f25f813de9548015471d00f4756404d8a9eceaf1dc80444ad7803d243431968203) (d 24 (s 2 32 19 0x6e44f104bcf65004bcf6500052b3b4044eb1600789b669076e252e000006c804bcf65006ad2c8806ad2c89273281510789b66808b8f3fc8138c9400bfe0828011cbfd06c37442101636fd1) (s 2 44 20 0x511cd3e6010511cd3e6000511cd3e60000a239a7cc103cd59eec80079ab3dd9000e932e1354000000915cb0000003b4bcd0288e69f30008df272d28008df272d2800f3567bb2003cd59eec80103cd59eec8018b6c890140e932e1354000a787fdf1a5bba598af44e001a4c3d184))) (d 24 (d 23 (s 2 40 19 0x304c326020609864c0000609864c1090e4972000121c92e4008adb10d41000003afa8000003bb7d054855828005485582800243925c8022b6c435000121c92e40090e4972000f786822c08653ec1b00070c7a77fd6b343e4a7a006a40c5e0) (s 2 32 19 0x6e44f104bcf65004bcf6500052b3b4044eb1600789b669076e252e000006c804bcf65006ad2c8806ad2c89273281510789b66808b8f3fc8138c9400bfe0828011cbfd06c37442101636fd1)) (d 23 (s 1 39 18 0xc130c9800090e49721072b4f7a4000c130c9842d476f3a08456d886a1000003afa800000776fc1521560a002a42ac14122b6c4350217c580cb40402532e784329f60d80070c7a77fed6687c94f00243925c880352062f0) (s 2 44 20 0x511cd3e6010511cd3e6000511cd3e60000a239a7cc103cd59eec80079ab3dd9000e932e1354000000915cb0000003b4bcd0288e69f30008df272d28008df272d2800f3567bb2003cd59eec80103cd59eec8018b6c890140e932e1354000a787fdf1a5bba598af44e001a4c3d184))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgI {t p v z n₀ n₁ a h k e c o r j y u d P b Zz:ℤ}
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem28:0≤281258999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem198:0≤-20971520+132*p+(-16)*o+(-20)*r+16*j+(-4)*d+28*P+b+(-76)*v+(-24)*Zz+(-8)*z+(-36)*n₁+8*a+28*k+16*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem197:0≤-4194304+28*p+4*r+4*d+4*P+b+(-32)*v+(-4)*Zz+(-4)*z+4*a+8*k)
 : False:=uCif (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=b) (x19:=Zz) prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem21 prem26 prem27 prem28 prem51 prem162 prem163 prem170 prem198 prem85 prem86 prem87 prem197
theorem uCig {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤x5)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤-2+x0+(-1)*x7)
 (r8:0≤x10)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x19+4*x20)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r16:0≤2*x15+x16+(-1)*x18)
 (r17:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r20:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r21:0≤292832999999+(-1000000)*x0+1118652*x2+(-30003)*x21+76475*x3+(-2418879)*x4+(-1209322)*x5)
 (r22:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r23:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r24:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r25:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r26:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r27:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r28:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r29:0≤-20971520+132*x1+(-16)*x11+(-20)*x12+16*x13+(-4)*x16+28*x17+x19+(-76)*x2+(-24)*x20+(-8)*x3+(-36)*x5+8*x6+28*x8+16*x9)
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r33:0≤-2097152+6*x1+(-2)*x11+6*x15+x16+4*x17+3*x18+(-2)*x3+2*x6+2*x9)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))) (b 3 (l (q (v 4))) (l (q (v 5))))) (b 6 (b 5 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))))) (b 12 (b 10 (b 9 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 11 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 14 (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 16 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18)))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 20 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 292832999999) (m (-1000000) (v 0))) (m 1118652 (v 2))) (m (-30003) (v 21))) (m 76475 (v 3))) (m (-2418879) (v 4))) (m (-1209322) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))) (b 24 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))))) (b 29 (b 27 (b 26 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))) (b 28 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 31 (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-20971520)) (m 132 (v 1))) (m (-16) (v 11))) (m (-20) (v 12))) (m 16 (v 13))) (m (-4) (v 16))) (m 28 (v 17))) (v 19)) (m (-76) (v 2))) (m (-24) (v 20))) (m (-8) (v 3))) (m (-36) (v 5))) (m 8 (v 6))) (m 28 (v 8))) (m 16 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 32 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 33 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 6 (v 1))) (m (-2) (v 11))) (m 6 (v 15))) (v 16)) (m 4 (v 17))) (m 3 (v 18))) (m (-2) (v 3))) (m 2 (v 6))) (m 2 (v 9)))))))))))
  (d 32 (d 30 (s 2 32 20 0x1b3e44a152f7fa00072ff740a97bfd10efda0d20dbcbbfe00000af200079c88051bacd908fbf510126569600d49bc8a3feee50008fbf5100efda0d012d868d4f4c36e101230e909d47589e100055730) (d 31 (s 3 33 22 0x59b2ce20f2390600791c8300026218e01e4720c215844c210052820004d3cefa00000250a05d4b351073f463006755c400256d6b60014a0801356f86308561130803247de715ee445e00f7fe15000162520269835b4200089980) (s 3 34 21 0x59b2ce001761ebe01e4720c00791c830001310c700791c830815844c20010d186a0269e77d000000941c1cfd18c00b758bac0256d6b600cdc56e44bd4f72fa0b1ccac82bdc88bc00f7fe150000b129009a60d6d0400113300))) (d 31 (d 30 (s 2 42 20 0x13191be7a832fe1d1620003fca025d0197f0e8b110910116f6c8207926cd3d000001a9208000017e8810394b53b6e413ef20bd100b7334ec6001f79fec3ca2574eefc80013ef20bd100910116f6c02ecbfbbaf4903d9f235402f5d76a1317e54f6350c4030a814580) (s 3 33 22 0x59b2ce20f2390600791c8300026218e01e4720c215844c210052820004d3cefa00000250a05d4b351073f463006755c400256d6b60014a0801356f86308561130803247de715ee445e00f7fe15000162520269835b4200089980)) (d 30 (s 3 31 20 0x14256641dbcff00013aa4c03b79fe10a898d44132bc020000024281e38191062537c01a1c7400251cdb9163e5c00062537c015131a8035738cc555133600de55e4001bafa02591a31080021780) (d 27 (s 3 34 22 0x166cb3841e4720c00791c830001310c700791c8300256d6b60066f1d5c008a6116805bac5d60269e77d000000941c1cfd18c0021a30d443f2251812dddbe00419bc757001c16ff02bdc88bc00f7fe150000b129009a60d6d0400113300) (s 2 45 19 0x22c8ccc0f044f3b27b778000f75b055c11b0df4961000361be92c20801eeb60ab86000001214a8000006e837703dd6c1570041b0df49610409a98e3598024b782cba80870153e6db0041b42d6c7011a23d21cf0004a7d0a018602dc7f15f201d70f5a399700e7e5550641)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgJ {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem49:0≤292832999999+(-1000000)*t+1118652*v+(-30003)*E+76475*z+(-2418879)*n₀+(-1209322)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem198:0≤-20971520+132*p+(-16)*o+(-20)*r+16*j+(-4)*d+28*P+b+(-76)*v+(-24)*Zz+(-8)*z+(-36)*n₁+8*a+28*k+16*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem188:0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e)
 : False:=uCig (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem23 prem25 prem26 prem27 prem39 prem49 prem50 prem51 prem52 prem162 prem163 prem169 prem170 prem198 prem85 prem86 prem87 prem188
theorem uCih {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤(-1)*x1+x4+x5)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤x11+(-1)*x13+(-2)*x14)
 (r10:0≤-2097152+4*x15+x19+4*x20)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r13:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r14:0≤296878999999+(-1000000)*x0+1087331*x2+67688*x3+(-2436490)*x4+(-1218181)*x5)
 (r15:0≤299276999999+(-1000000)*x0+1108016*x2+63613*x3+(-2490636)*x4+(-1245221)*x5)
 (r16:0≤282975999999+(-1000000)*x0+1126357*x2+(-126)*x21+109203*x3+(-2280921)*x4+(-1140374)*x5)
 (r17:0≤283145999999+(-1000000)*x0+1125920*x2+(-117)*x21+108072*x3+(-2284487)*x4+(-1142110)*x5)
 (r18:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r19:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r20:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r21:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r22:0≤-5+2*x0+x10+(-1)*x9)
 (r23:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r24:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r25:0≤(-1)*x16+x18)
 (r26:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r27:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r28:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r29:0≤-2097152+22*x1+(-2)*x11+3*x16+3*x17+(-24)*x2+(-6)*x20+(-1)*x3+x6+6*x8+2*x9)
 (r30:0≤-4194304+20*x1+(-2)*x11+2*x12+(-2)*x13+4*x14+24*x15+10*x16+2*x17+(-2)*x2+(-2)*x3+(-6)*x5+3*x6+x7+2*x8+2*x9)
 (r31:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r32:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r33:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 7 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))))) (b 12 (b 10 (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 11 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))) (b 14 (b 13 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 15 (l (q (a (a (a (a (a (k 296878999999) (m (-1000000) (v 0))) (m 1087331 (v 2))) (m 67688 (v 3))) (m (-2436490) (v 4))) (m (-1218181) (v 5))))) (b 16 (l (q (a (a (a (a (a (k 299276999999) (m (-1000000) (v 0))) (m 1108016 (v 2))) (m 63613 (v 3))) (m (-2490636) (v 4))) (m (-1245221) (v 5))))) (l (q (a (a (a (a (a (a (k 282975999999) (m (-1000000) (v 0))) (m 1126357 (v 2))) (m (-126) (v 21))) (m 109203 (v 3))) (m (-2280921) (v 4))) (m (-1140374) (v 5)))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (a (a (a (a (k 283145999999) (m (-1000000) (v 0))) (m 1125920 (v 2))) (m (-117) (v 21))) (m 108072 (v 3))) (m (-2284487) (v 4))) (m (-1142110) (v 5))))) (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 24 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))))) (b 29 (b 27 (b 26 (l (q (a (m (-1) (v 16)) (v 18)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9)))))) (b 28 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 31 (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 22 (v 1))) (m (-2) (v 11))) (m 3 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (v 6)) (m 6 (v 8))) (m 2 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 20 (v 1))) (m (-2) (v 11))) (m 2 (v 12))) (m (-2) (v 13))) (m 4 (v 14))) (m 24 (v 15))) (m 10 (v 16))) (m 2 (v 17))) (m (-2) (v 2))) (m (-2) (v 3))) (m (-6) (v 5))) (m 3 (v 6))) (v 7)) (m 2 (v 8))) (m 2 (v 9)))))) (b 32 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 33 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))))))))
  (d 33 (d 31 (s 3 40 21 0x104ffd0ae001ea3531d004cdf2c778023c843b710028ca373908905d9bc000f51a98ea0985d58240000007ffa60004df05c0150314ad200985d5824005be9f95702a8ee94980056cadd9680c64c7ff600de69e1ae0b3c45e52d09ae82d091001ea3531d10003b7d360) (d 32 (s 3 48 21 0x786e6b279c80627ab3f1e3801e9c65181100303bc55c9e003d38ca30223066f60d22fe000f4e328c08a08592723b0f1000005135f24000002fe874113d3cd0cb75008592723b0f005bd52f483302cbf0fe43fa909934fbb84380be4fe33a1689e275ea78c4087382bcb9000013a2897d3480076359e2ee002674e59ad40) (s 3 50 21 0x194e83ff5b580b5dd6e9907e0252f9f9652a802c086aac8ac0145940ebee6804a368ccf97440058a836a32a066a793f1dfe8313fd8b11d010000070de3690000013b75a811cd31e2cfb480313fd8b11d001255ffd3cd540f5b4bcf4a159047815d3936e04635ef97bab8ea51bf1d671c3212b27aa2fd001b78f28cac240d5ca686b640))) (d 32 (d 31 (s 2 56 21 0xbde126939f20001a7ee99eaca28029f2c00c764b0034fdd33d594530596b09b15e13000d3f74cf56516073e9f3500ab5a00000395cc06090000031ae291d00000004f3ee7f2112e36d0816848073e9f3500ab5804f7cbcdc05e78204a5a07d841b00423d480caf96408e68dceeb75800ae6d5025d5778892a84ed288ea0755194f117d6b801a7ee99eaca290001a3763ec1a8) (s 3 47 21 0x4ebab312ef80701d410ca40055b3db68b801150d4d612002ad9edb45c3092beeab8c8002ad9edb45c00a16ed93df485ecc6c36920000005fd0e8000000adfa4186fad1aa9d3005ecc6c369200808dc91d1407d31946864e42f66361b490078558514dc0dfca5bb677017f5f6b72490402551a2fe20014aef1ca8c0)) (d 31 (s 2 62 21 0x431c4b9d065049101405426886c12008638973a0ca0900352055029d1bb8010c712e74194123092cccb20f1f9dcc24b332c83c7e7730000041ad1b4a80000001110cb63e610000007e6056148457086b7e013aad0092cccb20f1f9dc010c712e7419412028e4f7820ce37b8010c712e741941200de4ca03199142d03952a6dfb36b9d4adb6e64f217e8902524b5fd578871c0029f1af4223f22d4000814ccdbaac00) (d 27 (s 3 47 22 0x2afa901717c0476c226160802d8283aa0e007447ee667801add63d923006155c118b310107088107020ba733e292e4195c78c733c06155c118b30000005a2a2c000000c3493184443c57f1508f02e05db740365b31019b42098f8130e9a0131f0261d34736dbaf97f40c4c264c3f2c003df30bba7e0053b1754330017336a5e720) (s 3 46 20 0x74396310c046a89f024b0002ad9edb45c01150d4d6120055b3db68b80bd98d86d24305ecc6c3692c000017f43a00000056fd2186fad1aa9d311134cb3d5dc0d305cf4752005694282e5a059391b4e9e016d1cb142b037f296ed9dc0bfafb5b924804e829fe18700095468bf8800a5778e5460)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgK {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem31:0≤296878999999+(-1000000)*t+1087331*v+67688*z+(-2436490)*n₀+(-1218181)*n₁)
 (prem32:0≤299276999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*n₁)
 (prem35:0≤282975999999+(-1000000)*t+1126357*v+(-126)*E+109203*z+(-2280921)*n₀+(-1140374)*n₁)
 (prem36:0≤283145999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem171:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e)
 (prem199:0≤-4194304+20*p+(-2)*o+2*r+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*n₁+3*a+h+2*k+2*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCih (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem8 prem12 prem13 prem14 prem15 prem18 prem19 prem20 prem25 prem26 prem31 prem32 prem35 prem36 prem41 prem50 prem51 prem52 prem53 prem162 prem163 prem165 prem166 prem169 prem170 prem171 prem199 prem85 prem86 prem87
theorem uCii {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x19+4*x20)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r19:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r20:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r21:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r22:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r23:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r24:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r25:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r26:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r27:0≤(-1)*x16+x18)
 (r28:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r29:0≤-543162368+8304*x1+(-428)*x11+96*x12+(-378)*x13+76*x14+1228*x16+396*x17+20*x19+(-9552)*x2+(-2428)*x20+(-636)*x3+(-1160)*x5+655*x6+19*x7+2388*x8+428*x9)
 (r30:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r31:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r32:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r33:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r34:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 12 (b 10 (b 9 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 11 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10))))) (b 14 (b 13 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11)))))) (b 15 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 16 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5)))))) (b 20 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))) (b 24 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (b 25 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))))))) (b 30 (b 28 (b 27 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (m (-1) (v 16)) (v 18))))) (b 29 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-543162368)) (m 8304 (v 1))) (m (-428) (v 11))) (m 96 (v 12))) (m (-378) (v 13))) (m 76 (v 14))) (m 1228 (v 16))) (m 396 (v 17))) (m 20 (v 19))) (m (-9552) (v 2))) (m (-2428) (v 20))) (m (-636) (v 3))) (m (-1160) (v 5))) (m 655 (v 6))) (m 19 (v 7))) (m 2388 (v 8))) (m 428 (v 9))))))) (b 32 (b 31 (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7)))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 33 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 34 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6))))))))))))
  (d 33 (d 31 (s 2 34 20 0x7f8dcf04001312d2023863d0002ef7ed10badc4dcc00001f6d0125bb5002dbf1ee00b4e66cc008b3c880005a995c0b68269810292fd2c00af79e00008583b02787702c03233cf3d003fe876074ef1c1480108ce69) (d 32 (s 2 54 21 0x1778cd4802d8c04e934d6c1f8140019c9f2069ae013a9fbbea2cc00783d920b97ed0fca66f18b411400000b195973100000804f1296000048fb4dbbc80518ea701afcc03dda5a7bd72880f4975376a3b5012dbac2e6df61471b0f2b8294b406d47be6262f401ef255a18680002d21678b8ed0e06c65fddfe34123d964d1025c1a60a62a016dc4c000597c612f30) (s 2 54 21 0x15038dd02e7f405de335200b63013a4d35b07e050006727c81a6bc09f918988dd850fca66f18b411400000b195973100000804f1296000048fb4dbbc80518ea701afcc03dda5a7bd72880f4975376a3b5017c62b1e16a91467dbf4d8d7e5401e9fcf67d7c401ef255a18680002d21678b8ed0e06c65fddfe34123d964d1025c1a60a62a016dc4c000597c612f30))) (d 32 (d 34 (d 31 (s 2 35 20 0xb532b800e8754704001312d1012e5094000a9c1082175b89b8c00001f46806ea05000b6fc7b80169ccd9800822d3209706a934102b73a84005c449b0002160ec04ea22850031b1e5da802658ca81d1efa9c900281b8e9) (s 2 47 22 0xee41d7c078018eccb2be510004171ac6e2007286edc0800390f1befe8009168918468000e50ddb81014092d2a2d40000009167f1000002616fc5033bddf86f80136590fb1a4026cb21f6348017ed8fd83812d1c6b1e92e20263e6d904800475ff9a7f8c730873e28402ebd73dd127ad2ae5374be480005646f67c0000872ea120)) (d 31 (s 2 35 20 0xb532b800e8754704001312d1012e5094000a9c1082175b89b8c00001f46806ea05000b6fc7b80169ccd9800822d3209706a934102b73a84005c449b0002160ec04ea22850031b1e5da802658ca81d1efa9c900281b8e9) (s 2 54 21 0x1778cd4802d8c04e934d6c1f8140019c9f2069ae013a9fbbea2cc00783d920b97ed0fca66f18b411400000b195973100000804f1296000048fb4dbbc80518ea701afcc03dda5a7bd72880f4975376a3b5012dbac2e6df61471b0f2b8294b406d47be6262f401ef255a18680002d21678b8ed0e06c65fddfe34123d964d1025c1a60a62a016dc4c000597c612f30))) (d 31 (s 2 35 20 0xb532b800e8754704001312d100791ddc0015ef3c02175b89b8c00001f46806ea05000b6fc7b80169ccd9800dcc68e096ac0fd81014cd514005c449b0002160ec04ea22850031b1e5da802658ca81d1efa9c900281b8e9) (d 28 (d 30 (s 3 33 20 0xb71b0086bc3e4004abe8580000f424205e69ec30000062a84931cb00242e15c00121eac0a3957f400b0e816001c40aa800cf6c960006acfc03dde9f8009a110a9802e4a1605c169df801ea30482018994b1) (d 30 (s 2 54 22 0x5de335200b63013a4d35b07e040fca66f18b41100019c9f2069ac0a81c6e8173fa809f918988dd840540e3740b9fd800000b195973100000804f1296000048fb4dbbc80518ea701afcc013d33edb7a2a004c7ae4f52fbb041cd46be73a79413cdbd981de8401e9fcf67d7c40737c5638c697002d21678b8ed0e06c65fddfe34123d964d1025c1a60a62a016dc4c000597c612f30) (s 3 33 22 0x95ba14014d4f26012afa1600003d090401ab3f0205e69ec0001ab3f08000062b4485c2b80242e15c0073df160a3957f400401332c02fb6a92009b35e30fbbd3f0012c6c6d500db7a528c019eedc024d5ee8407d0b620000b7618))) (s 2 33 22 0x28cb6c5a24ea754d0004f0ac176d4fa800114a5a203d2250800114a5a003166b8800002046176d4fa904b07344970a823802666d9081e1f88cc064802b2d01f65a00c31b4500006a8e6073ea5f000758f3d1004e04c8200081000)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgL {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem200:0≤-543162368+8304*p+(-428)*o+96*r+(-378)*j+76*y+1228*d+396*P+20*b+(-9552)*v+(-2428)*Zz+(-636)*z+(-1160)*n₁+655*a+19*h+2388*k+428*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCii (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem25 prem26 prem34 prem37 prem50 prem51 prem52 prem162 prem163 prem165 prem169 prem200 prem77 prem85 prem86 prem87 prem88
theorem uCij {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x19+4*x20)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r19:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r20:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r21:0≤281258999999+(-1000000)*x0+1113741*x2+115585*x3+(-2231880)*x4+(-1115773)*x5)
 (r22:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r23:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r24:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r25:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r26:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r27:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r28:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r29:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r30:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r31:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r32:0≤-46137344+936*x1+(-44)*x11+(-4)*x12+(-42)*x13+20*x14+152*x16+48*x17+(-840)*x2+(-308)*x20+(-72)*x3+(-216)*x5+77*x6+5*x7+268*x8+44*x9)
 (r33:0≤-1048576+4*x1+(-1)*x11+(-1)*x13+6*x15+2*x16+(-4)*x2+(-1)*x3+x6+x8+x9)
 (r34:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r35:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r36:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r37:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 19 (b 9 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (b 8 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15))))))) (b 14 (b 11 (b 10 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 12 (l (q (v 10))) (b 13 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11)))))))) (b 16 (b 15 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 17 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 18 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))))))) (b 28 (b 23 (b 21 (b 20 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5)))))) (b 22 (l (q (a (a (a (a (a (k 281258999999) (m (-1000000) (v 0))) (m 1113741 (v 2))) (m 115585 (v 3))) (m (-2231880) (v 4))) (m (-1115773) (v 5))))) (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))))) (b 25 (b 24 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))) (b 26 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (b 27 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))))))) (b 33 (b 30 (b 29 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9)))))) (b 31 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (b 32 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-46137344)) (m 936 (v 1))) (m (-44) (v 11))) (m (-4) (v 12))) (m (-42) (v 13))) (m 20 (v 14))) (m 152 (v 16))) (m 48 (v 17))) (m (-840) (v 2))) (m (-308) (v 20))) (m (-72) (v 3))) (m (-216) (v 5))) (m 77 (v 6))) (m 5 (v 7))) (m 268 (v 8))) (m 44 (v 9)))))))) (b 35 (b 34 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 4 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 6 (v 15))) (m 2 (v 16))) (m (-4) (v 2))) (m (-1) (v 3))) (v 6)) (v 8)) (v 9)))) (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7))))))) (b 36 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 37 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))))))))
  (d 37 (d 35 (s 3 47 20 0xd2005b7bb82061efa407f000065186742002dc3e13d302053ad07f5f041aa523d6b9100000069c378000003fdf269006518674200264a0e0b3d00354a47ad720007e5e811280007e5e8112806997d258bf0416e4bc01c60042526cfcf4004ece5a78b0173d8ac88580073f78023e34c7a9071fd5d4) (d 36 (s 3 51 21 0x382c64706080061370a0cf80208bf49852b6000060d7f87ea00248085f6a80202e2fb869b80001aa1cabc6c042f6138b96a2080000012098c80000093e4c118076a22a018400499f1548ec4005ec27172d440029c3899035027566174a4b8040d7025f4e72003a1502498981b5041a8ddf600361ff5460d06630c0b0a82c6d800256e6e5540) (s 3 36 20 0x8693da880ac2bb09008c39d0a1078eabb9000331c99a00cbb07e102fe1b9090fc5726ab00000ce33035eeb2601b1b740000fc5726a807fb552014d9ee82d900ff8eff80ca77eb91f97f4f5a00b846bf1011cd91f50bd5eba7e4))) (d 36 (d 35 (s 3 35 20 0x158976e009b10f1880089d62d80f81b1c000a56768214ffa0b5400001bac0022758b0031f73cc014ffa0b4029ff41680151b31f12959da002053903de0084aaf0cc506a73c00c46277d0183d9a701a0b0ec30801f3cc42) (s 3 34 21 0x1d1269d0063acd884194657d0001a947e8029c4c600378887482148cdc90000077d401a947e011cc946002148cdc80109ccec4b6f9a36103fd6eea028769fd18dfa510801e1de3500668ae7c198965af10049bb004000c2980)) (d 35 (s 3 45 21 0x2d78c9810008114d0a801001a672aae1009e6b001402202dbc0410000000407cee0000034a39e001a672aae000a15a04d2001016de02080080b6f0104001c0d9d58e0000a449099003d8fa783080808403d566000c316bb5b03a8a5ee6e800130d416e59009a140f7e662871c0d506d60003bf42368) (d 30 (d 34 (s 4 29 20 0x3d090055d4a804a62f82007a12305b8d84000005c001e848225317c01298be001312d05054e88057bcf000d59f80066ff3078fb6700189b21018e0000575d970019bfcc2015ba61) (d 34 (s 3 52 21 0x598b6b31cd8004ca7f2ec560009b46b6fa7bc003574e73c188000149f26d58c003808cc16ca0008ed2c735fe0201d799025db8004769639aff05000001641b2d0000006396f35903285ebf1970005ca34a9ea28000c73efc47dc00d6a95fc72c812a187ce01c08100671bc22bbc00662ce62e33419343ee9d0b10017f7dfa8459197080ed03f71f4) (s 3 33 21 0x566299806da487c08193e64400d4a3f804fbd7a300000a5a003528fc440c9f3202064f990070f71789c72eedc03528fc0028b360f008b8b958e3428688029a47e201e024cf08adf2918018eb362013fdc60200086780))) (s 3 28 19 0xf7f4911a76e72003d0914a62f8202dc6c700000b8007a1211298be1081b3214153a200f42400175d7200a037a1e3ed9c00c4d90818e0000aebb2e0162c45100add31)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩,⟨⟨⟨⟨r19,r20⟩,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,⟨r26,r27⟩⟩⟩⟩,⟨⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,r34⟩,⟨r35,⟨r36,r37⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgM {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem28:0≤281258999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem201:0≤-46137344+936*p+(-44)*o+(-4)*r+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*Zz+(-72)*z+(-216)*n₁+77*a+5*h+268*k+44*e)
 (prem202:0≤-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+k+e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCij (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem26 prem27 prem28 prem34 prem42 prem50 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem201 prem202 prem77 prem85 prem86 prem87
theorem uCik {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤-1+(-2)*x11+x6+x7)
 (r5:0≤x4)
 (r6:0≤x5)
 (r7:0≤x2)
 (r8:0≤(-1)*x1+x4+x5)
 (r9:0≤x15)
 (r10:0≤x14)
 (r11:0≤x0+(-1)*x6)
 (r12:0≤-2+x0+(-1)*x7)
 (r13:0≤x10)
 (r14:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r15:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r16:0≤x11+(-1)*x13+(-2)*x14)
 (r17:0≤-2097152+4*x15+x19+4*x20)
 (r18:0≤x13+(-4)*x15+(-2)*x16)
 (r19:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r20:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r21:0≤2*x15+x16+(-1)*x18)
 (r22:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r23:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x21+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r24:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r25:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r26:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r27:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r28:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r29:0≤-5+2*x0+x10+(-1)*x9)
 (r30:0≤4+(-4)*x10+x19)
 (r31:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r32:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r33:0≤(-1)*x16+x18)
 (r34:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r35:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r36:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r37:0≤-46137344+936*x1+(-44)*x11+(-4)*x12+(-42)*x13+20*x14+152*x16+48*x17+(-840)*x2+(-308)*x20+(-72)*x3+(-216)*x5+77*x6+5*x7+268*x8+44*x9)
 (r38:0≤-1111490560+15156*x1+(-1060)*x11+(-284)*x12+(-786)*x13+332*x14+544*x15+2472*x16+548*x17+(-17412)*x2+(-4344)*x20+(-1076)*x3+(-1724)*x5+1159*x6+83*x7+4356*x8+1060*x9)
 (r39:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r40:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r41:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r42:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r43:0≤-2097152+16*x1+(-2)*x11+(-2)*x12+4*x14+4*x15+4*x16+2*x17+2*x18+(-12)*x2+(-6)*x20+4*x21+(-2)*x3+3*x6+x7+4*x8+2*x9)
 (r44:(0≤-1303511175+x0+504*x2+1674*x21+2622*x3+2330*x4+2330*x5∨0≤287046973328848+(-1000000000)*x0+1101088056*x2+(-19823068)*x21+90825385*x3+(-2320632483)*x4+(-1160179016)*x5))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 22 (b 11 (b 5 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (b 4 (l (q (a (m (-1) (v 3)) (v 6)))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))))) (b 8 (b 6 (l (q (v 4))) (b 7 (l (q (v 5))) (l (q (v 2))))) (b 9 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 10 (l (q (v 15))) (l (q (v 14))))))) (b 16 (b 13 (b 12 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 14 (l (q (v 10))) (b 15 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11)))))))) (b 19 (b 17 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 18 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))) (b 20 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 21 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18)))))))))) (b 33 (b 27 (b 24 (b 23 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 21))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5)))))) (b 25 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (b 26 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))))) (b 30 (b 28 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (b 29 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))))) (b 31 (l (q (a (a (k 4) (m (-4) (v 10))) (v 19)))) (b 32 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 39 (b 36 (b 34 (l (q (a (m (-1) (v 16)) (v 18)))) (b 35 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))))) (b 37 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (b 38 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-46137344)) (m 936 (v 1))) (m (-44) (v 11))) (m (-4) (v 12))) (m (-42) (v 13))) (m 20 (v 14))) (m 152 (v 16))) (m 48 (v 17))) (m (-840) (v 2))) (m (-308) (v 20))) (m (-72) (v 3))) (m (-216) (v 5))) (m 77 (v 6))) (m 5 (v 7))) (m 268 (v 8))) (m 44 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1111490560)) (m 15156 (v 1))) (m (-1060) (v 11))) (m (-284) (v 12))) (m (-786) (v 13))) (m 332 (v 14))) (m 544 (v 15))) (m 2472 (v 16))) (m 548 (v 17))) (m (-17412) (v 2))) (m (-4344) (v 20))) (m (-1076) (v 3))) (m (-1724) (v 5))) (m 1159 (v 6))) (m 83 (v 7))) (m 4356 (v 8))) (m 1060 (v 9)))))))) (b 42 (b 40 (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7)))))) (b 41 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))))) (b 43 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 44 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 16 (v 1))) (m (-2) (v 11))) (m (-2) (v 12))) (m 4 (v 14))) (m 4 (v 15))) (m 4 (v 16))) (m 2 (v 17))) (m 2 (v 18))) (m (-12) (v 2))) (m (-6) (v 20))) (m 4 (v 21))) (m (-2) (v 3))) (m 3 (v 6))) (v 7)) (m 4 (v 8))) (m 2 (v 9))))) (l (o (q (a (a (a (a (a (a (k (-1303511175)) (v 0)) (m 504 (v 2))) (m 1674 (v 21))) (m 2622 (v 3))) (m 2330 (v 4))) (m 2330 (v 5)))) (q (a (a (a (a (a (a (k 287046973328848) (m (-1000000000) (v 0))) (m 1101088056 (v 2))) (m (-19823068) (v 21))) (m 90825385 (v 3))) (m (-2320632483) (v 4))) (m (-1160179016) (v 5))))))))))))
  (d 42 (d 40 (s 3 42 22 0xb95b04f00400076417000016e360010107e649e040eb90a4480000002858be02684fe10003edd410c000eb90a4480008a856d00001150ada000e73c78e001052b66e4c001299ef2d000024f473000002faf0800c84caf0e0009bc6fcf2b80b43b9250e27d6ce5e36b004b4d37ec00012c13d88) (d 44 (s 3 44 21 0xc5f0b41014801dcd09031337ab8e2002bbbfb4f0005777f69e40222adc55b904c88f7ca410d7f028d61200000aad5440e59ae75ec00d7f028d6100d7f028d61005fab35bcd13ec85b43e8900daabe88b3cfbce9b740015e81deadc014692eb22c0b5d17696801029003b9a1004e445ffd92) (d 41 (s 3 53 23 0xf9c700024e3f4f6c0820c27bffeef400038691fd653888000d3df204040001abe38ce6b000e52c42685330332d9da5521e052c2a5d11abb4049c7e9ed8102062fe9e025fa00c6091741d9f4052c2a5d11aba00a353808499e260dcedc6af9c104713a241bd300244836c4124a000846b7428283266bba9c5188020e76515bd5c0024292015c8e01ead31bbdda9840040883935e12) (s 3 50 23 0xd47e000fb11ca2a4801ddee3dd3dd80af01bd11c6401a03c4e51051000398c4623440259713db264028fe1117e1e801f62394549011510817449dc111ee7917e40143542359a8404544205d12700a89fe84fed453ce263641d5902259976012401de7333a16300047ef57ac107e6c684b688404104a45fd5b001080ffe56780d18e73933ed88013b37d62402)))) (d 41 (d 40 (s 3 42 21 0x29dbef53210001ab4b2200052b3b40403b98ca26503532b00cf400000927e2808b2ec36e00e325d1c2803532b00cf001f484e960003e909d2c034386d9840412adda7da80433650f1600085877aa0000ac4bb702d3be3f284023dbbb7316020140709608ba4cfab88802b3b27072) (d 44 (s 3 46 22 0x79fbf4481a6a1d20d0004e8c6417784000b1f34afd02f9d998f5d02f2e6180813000008f6cd6c0c569e72b200d6caa97d5802f2e618081001e95d0e2a04e3ffb80dc0103fc6f21e6200f828478bd800379c076d80026ed386640adddd59f8f00ae251acf5480a029ba5a6a28330fa0bd90001bce03b6c40c7ba28c382) (s 3 53 23 0xf9c700024e3f4f6c0820c27bffeef400038691fd653888000d3df204040001abe38ce6b000e52c42685330332d9da5521e052c2a5d11abb4049c7e9ed8102062fe9e025fa00c6091741d9f4052c2a5d11aba00a353808499e260dcedc6af9c104713a241bd300244836c4124a000846b7428283266bba9c5188020e76515bd5c0024292015c8e01ead31bbdda9840040883935e12))) (d 44 (d 40 (s 3 45 21 0x15d793410173bdd81f884a7c28028c800aeefed3c808333f1ed040d534692121000004b6750c015ddfda7800cfbce9b7400d53469212006a9a349090006d55f445826a9a34909010688d64c8dc01793557896adb2ed190c801575a9f5a4016ef1eef180508c2127570006522b526b20a326b66a42) (s 3 51 22 0x29ec56d010342598f7ee10064c8bdc15f24000b3b0d61900220851f43dd0806b02eaf43c010d313cac29420608d79ff72e810d313cac294054ebc7597ec20000090ba540805d0d952fa1002a75e3acbf60054ebc7597ec00eaa88c8404825fab95447e10400704e85cfa1d5e37e578be801df9ab25782033c8033e9886040d7aaa874b50015db2db51002)) (d 40 (s 3 45 21 0x2d78c9810008114d0a801001a672aae1409e6b001406202dbc0410000000407ced8000034a39e401a672aae000a15a04d2001016de02080080b6f0104001c0d9d58e0000a449099003d8fa783080808403d566000c316bb5b05a8a5ee6e800130d416e59009a140f7e662871c0d506d80003bf42368) (d 39 (s 3 29 21 0x632ea0044aa20024b76a400f424a05b8d8103938708700e86000002ea00f42411298be0094c5f00206cc8282a744101312d00337f98b8fb670015029701c92ff85b0fcd4c0723540000ab10) (d 39 (d 35 (s 3 49 23 0x1ae04003f82ad2dee2166f505088d806afdcd46a7c04cd5a0f1e980000ecfc553e422fb2ffa7be20216b2ed20b000b77c05221e824f74563eb500fc5c7be018600965c4f6c9801f61d07ce9000bd68ba76de233c2bc34b02148a9503a8da882240a703268401283b6a8d83f97c405df6604204d535126002414daf429834fc73873b7a4001a3959a5c2) (s 3 33 21 0x1afecff9170cc545001a947e50327cc8604fbd7a008b8b959045c5cac40000296800d4a3f110327cc88387b8bc4e39776e01a947e001459b079e3428688029a47e201e024cf08adf291809a7f1c6413fdc60200086780)) (s 3 28 21 0x31975007de2900af79e1003d09502dc6c00a037a211a49a000000bd007a1211298be01298be0081b3214153a210fbc523e3ed9c00a814b81c92ff8b61f9a8039387201c8d500005588)))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgN {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem55:0≤4+(-4)*c+b)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem201:0≤-46137344+936*p+(-44)*o+(-4)*r+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*Zz+(-72)*z+(-216)*n₁+77*a+5*h+268*k+44*e)
 (prem203:0≤-1111490560+15156*p+(-1060)*o+(-284)*r+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*Zz+(-1076)*z+(-1724)*n₁+1159*a+83*h+4356*k+1060*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem204:0≤-2097152+16*p+(-2)*o+(-2)*r+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*Zz+4*E+(-2)*z+3*a+h+4*k+2*e)
 (prem205:(0≤-1303511175+t+504*v+1674*E+2622*z+2330*n₀+2330*n₁∨0≤287046973328848+(-1000000000)*t+1101088056*v+(-19823068)*E+90825385*z+(-2320632483)*n₀+(-1160179016)*n₁))
 : False:=uCik (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem3 prem4 prem5 prem6 prem7 prem8 prem10 prem11 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem23 prem26 prem40 prem41 prem42 prem50 prem51 prem52 prem53 prem55 prem162 prem163 prem165 prem166 prem169 prem170 prem201 prem203 prem77 prem85 prem86 prem87 prem204 prem205
theorem uCil {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x19+4*x20)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r19:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r20:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r21:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r22:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r23:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r24:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r25:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r26:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r27:0≤(-1)*x16+x18)
 (r28:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r29:0≤-4194304+74*x1+(-4)*x11+(-2)*x12+(-2)*x13+4*x14+11*x16+3*x17+(-84)*x2+(-24)*x20+(-4)*x3+(-8)*x5+5*x6+x7+21*x8+4*x9)
 (r30:0≤-46137344+936*x1+(-44)*x11+(-4)*x12+(-42)*x13+20*x14+152*x16+48*x17+(-840)*x2+(-308)*x20+(-72)*x3+(-216)*x5+77*x6+5*x7+268*x8+44*x9)
 (r31:0≤-4194304+56*x1+4*x12+12*x16+12*x17+x19+(-48)*x2+(-16)*x20+(-12)*x3+12*x6+12*x8)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r34:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r35:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 18 (b 9 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (b 8 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15))))))) (b 13 (b 11 (b 10 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 12 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 15 (b 14 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 16 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 17 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 27 (b 22 (b 20 (b 19 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 21 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 24 (b 23 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 25 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (b 26 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 31 (b 29 (b 28 (l (q (a (m (-1) (v 16)) (v 18)))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))) (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 74 (v 1))) (m (-4) (v 11))) (m (-2) (v 12))) (m (-2) (v 13))) (m 4 (v 14))) (m 11 (v 16))) (m 3 (v 17))) (m (-84) (v 2))) (m (-24) (v 20))) (m (-4) (v 3))) (m (-8) (v 5))) (m 5 (v 6))) (v 7)) (m 21 (v 8))) (m 4 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-46137344)) (m 936 (v 1))) (m (-44) (v 11))) (m (-4) (v 12))) (m (-42) (v 13))) (m 20 (v 14))) (m 152 (v 16))) (m 48 (v 17))) (m (-840) (v 2))) (m (-308) (v 20))) (m (-72) (v 3))) (m (-216) (v 5))) (m 77 (v 6))) (m 5 (v 7))) (m 268 (v 8))) (m 44 (v 9))))))) (b 33 (b 32 (l (q (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 56 (v 1))) (m 4 (v 12))) (m 12 (v 16))) (m 12 (v 17))) (v 19)) (m (-48) (v 2))) (m (-16) (v 20))) (m (-12) (v 3))) (m 12 (v 6))) (m 12 (v 8))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 34 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 35 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6))))))))))))
  (d 34 (d 32 (s 2 34 22 0x604afa800151bb70002303fe8042ecdd0028159de005833e340042ecdd030b976ca000008408172518c00bd9eed602f67bb5804a5a0c0002bc4fd82e66a66840cc1b75003c4ae6e68f6aad800f2ab97001be0dcc076ba9da0c00108000) (d 33 (s 2 39 22 0xf8e530b400fd35c038007f20ae30002ba3cfe0021dec66080a4b1e7b0029cd854f00334d224f0014963cf6061c5461920000087e440e398666802ee62053c05dcc40a7805c2ad4f0265d5700e240e45b3d880222ef17b1a8167d18c03316f5db05eb4c0f21180021f9000) (s 2 39 22 0xa54a261601f1ca616801fa6b807000fe415c600057479fc0043bd8cc1014963cf6205d1aa79e0014963cf6061c5461920000087e440e398666802ee62053c05dcc40a78085f85a3f2633897b93403d25284c0222ef17b1a8167d18c03316f5db05eb4c0f21180021f9000))) (d 33 (d 32 (s 2 39 21 0x291d85720065671d9a000e92d3a900015f46f8013b3365e205ca535a5001268924044c2dfa09e0000065c5300af068e600afaf3b3c04a5b9f94c094b73f298064a39d24297356aefc42170aec5c036dc7115dfb1ac655a0794699884729f6688d18002f4e930) (s 2 39 22 0xf8e530b400fd35c038007f20ae30002ba3cfe0021dec66080a4b1e7b0029cd854f00334d224f0014963cf6061c5461920000087e440e398666802ee62053c05dcc40a7805c2ad4f0265d5700e240e45b3d880222ef17b1a8167d18c03316f5db05eb4c0f21180021f9000)) (d 32 (s 3 45 21 0x2d78c9810008114d0a800801a672aae1009e6b001402202dbc0410000000407ced0000034a39e001a672aae000a15a04d2001016de02080080b6f0104001c0d9d58e0000a449099003d8fa783080808403d566000c316bb5b03a8a5ee6e800130d416e59009a140f7e662871c0d506d60003bf42368) (d 28 (d 35 (s 2 38 22 0xb8570542420ee7653100f0855b4000bf99f650b85705428144177d21131aee8c940000335e3075b66b08021587458806a4f8dd305e14b4930029469d381131bc9a9100ef8073d41b12438f0f9d21b1e0057841f141a90d41728405acd4f8000e1f7fe000014de300) (s 2 38 22 0x5d056c9240f8e530b401fa6b807001fc82b8c0015d1e7f0021dec6600ba0ad92441746a9e7a0c38a8c328000021f92071cc3334002f631a980018da82b036275b5292f072344441b18fc6c404ea9017100a4b1e7b0a8167d18c0662debb617ad303c84c0010fc800)) (s 3 33 20 0xdcc30648bc7f22e400d95d92847503c2028c18b20000052c401b2bb22211d40f107379b489d14c484036576400299ae89008ea5668e5772cb8025fc7b00281b8f90975e46f009dedfaa006681a02000a5800)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgO {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem206:0≤-4194304+74*p+(-4)*o+(-2)*r+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*Zz+(-4)*z+(-8)*n₁+5*a+h+21*k+4*e)
 (prem201:0≤-46137344+936*p+(-44)*o+(-4)*r+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*Zz+(-72)*z+(-216)*n₁+77*a+5*h+268*k+44*e)
 (prem207:0≤-4194304+56*p+4*r+12*d+12*P+b+(-48)*v+(-16)*Zz+(-12)*z+12*a+12*k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCil (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem26 prem34 prem42 prem50 prem51 prem52 prem162 prem163 prem165 prem169 prem206 prem201 prem207 prem85 prem86 prem87 prem88
theorem uCim {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤-1+(-2)*x11+x6+x7)
 (r5:0≤x4)
 (r6:0≤x5)
 (r7:0≤x2)
 (r8:0≤(-1)*x1+x4+x5)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x19+4*x20)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r19:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r20:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r21:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r22:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r23:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r24:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r25:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r26:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r27:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r28:0≤-2360084711604224+50321516179*x1+(-2250752174)*x11+(-148966949)*x12+(-2152912586)*x13+320186228*x14+8691034426*x16+4065023026*x17+(-57173819856)*x2+(-17382068852)*x20+(-4456381378)*x3+(-7066027454)*x5+4536427935*x6+80046557*x7+14293454964*x8+2250752174*x9)
 (r29:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r33:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (m (-1) (v 3)) (v 6)))))) (b 6 (b 5 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4)))) (b 7 (l (q (v 5))) (l (q (v 2)))))) (b 12 (b 10 (b 9 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 11 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10))))) (b 14 (b 13 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11)))))) (b 15 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 16 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5)))))) (b 20 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5)))))) (b 24 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))))) (b 29 (b 27 (b 26 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7))))) (b 28 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-2360084711604224)) (m 50321516179 (v 1))) (m (-2250752174) (v 11))) (m (-148966949) (v 12))) (m (-2152912586) (v 13))) (m 320186228 (v 14))) (m 8691034426 (v 16))) (m 4065023026 (v 17))) (m (-57173819856) (v 2))) (m (-17382068852) (v 20))) (m (-4456381378) (v 3))) (m (-7066027454) (v 5))) (m 4536427935 (v 6))) (m 80046557 (v 7))) (m 14293454964 (v 8))) (m 2250752174 (v 9))))))) (b 31 (b 30 (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7)))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 32 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 33 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6))))))))))))
  (d 32 (d 30 (s 2 57 19 0x4ff678c6164b04000000004c4b4207e49acfddf120028a32a63dfee089a623fb2764c8c000033ddb19a5a15a44b5f222720134c47f64ec99009a623fb2764c8017299a1be4638000b6013a7d1b204a4bec95be99d08226a70296c3100132d5ef493b8c1ffdec39e6bd0404ecbc1161c4ada0135bcb34f128831849b72f1fcfa601537cf134c169) (d 31 (s 3 39 17 0x23eca51a003e4e767a20000000024077d1b76c016cc4f0f910303549d600001682242fd0e1a8408181aa4e810303549d00c9781ff0516c4685248115cebdc0029557edd1bea5ff4ec11d053d42cd55d0d8eb5) (s 3 40 17 0x38df13468047d94a34003e4e767a1000000001203c92d50c910303549d300000b41110bf4386a1010303549d010303549d0082b07dd3144c176a5b9004c569dd0029557edd0df52ffa76047414f50b1aaba1b1d65))) (d 31 (d 30 (s 2 58 20 0x81a2a45abaaa01a73a3fd4b7b51000000000d95d940ba61cf077d59c01c226020a6365436fb1f282c68550000094e48aceec1e04e1102c4fc40dbec7ca0b1a15036fb1f282c68540405eea86f81744d4e3e4988813bd032a588e4b52bc00e1078f5962864b5af7b7b3fbd6e0d9a3a6e5d9869000064bd65f54ae2243ecf389a2c2a017a1287362a50400129c9159dc00) (s 3 39 17 0x23eca51a003e4e767a20000000024077d1b76c016cc4f0f910303549d600001682242fd0e1a8408181aa4e810303549d00c9781ff0516c4685248115cebdc0029557edd1bea5ff4ec11d053d42cd55d0d8eb5)) (d 30 (s 2 58 20 0x81a2a45abaaa01a73a3fd4b7b51000000000d95d94079907cda2004c0243c8a6651e0f436fb1f282c68550000094e48aceec1e04e1102c4fc40dbec7ca0b1a15036fb1f282c6854050933f124f6c84d2dd5a071d29150227134595dd6800e1078f5962864b5af7b7b3fbd6e0d9a3a6e5d9869000064bd65f54ae2243ecf389a2c2a017a1287362a50400129c9159dc00) (d 27 (d 33 (d 29 (s 3 63 21 0x3f80046323eb601088b9a840f94e20203a546a939271060000000004139dc0048ba9e8cd86c5c103dbbe35f2d7cf800127534536901f803ab3d57e1e5dcb4000005091d306a85076844e2891d6f800ed089c5123adf0045a9a8d4af528209b2236d2c81ef601004dccfbd58bbb037e1b531d26f0aa00d21205dd3fb1bc0c4b95df643e26301005de4ada96d6500055184bca5df920000784ec36b1e1c000020bb3dbab4400) (d 29 (s 2 64 21 0x6b642329289f6210739d5c0ba7483310df377d8f2caf488000000000dc9ec280a2753b33d47c8e903433bfbbca94ff401b888c0555ee96500000703d2b37f430007bc10e276062004eeaeef5ba416a803cc2425b5832ba003cc2425b5832ba011315f38de84f5e132d21aa7b92398c90041c9c713f5468808b56386a48ee968b05a008735becef034806dd9336f4d4183040723286d42d3007f07cf6106af100002d98d98ebb200) (s 3 61 21 0x122ea7a3361b171088b9a840f94e20883fcc5a12157d80000000004139dc0122ea7a3361b17103dbbe35f2d7cf9000005091d306a941da1138a2475be00ed089c5123adf0116a6a352bd4a089b2236d2c81ef6006483e9cceaff16022c21ea529fd8b80035c4f4f1daaac5f86d4c749bc2a80d21205dd3fb1bc312e577d90f898c00093a9a29b480fc81835385fe2e970000784ec36b1e1c000082ecf6ead100))) (s 3 40 18 0x38df13469047d94a34003e4e767a10000000010071be268d103c92d50c910303549d300000b41110bf4386a10091452e100091452e1000f46ea46014133857151004c569dd0029557edd0df52ffa76047414f50b1aaba1b1d65)) (s 3 64 18 0xe62923f55542829183857e5e39bebe90000000012c481204bf434938106c2810470d1f38e47ee1400000792e80da9d1000ecd200764e39912fd0d24e041b0a10994b9e471030d613e752bd09c74828012754df8638498c014008b0ff0eb3b480ab477f7fb872538dbe373b9e3e8e56042e032e9035ee4f99e314bc8fc87583013a7001146b1a2aa00a07e69cdac0071)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgP {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem208:0≤-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*r+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*Zz+(-4456381378)*z+(-7066027454)*n₁+4536427935*a+80046557*h+14293454964*k+2250752174*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCim (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem3 prem4 prem5 prem6 prem7 prem8 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem25 prem26 prem27 prem34 prem42 prem51 prem52 prem162 prem163 prem169 prem208 prem77 prem85 prem86 prem87 prem88
theorem uCin {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤-1+(-2)*x11+x6+x7)
 (r5:0≤x4)
 (r6:0≤x5)
 (r7:0≤x2)
 (r8:0≤(-1)*x1+x4+x5)
 (r9:0≤x15)
 (r10:0≤x0+(-1)*x6)
 (r11:0≤-2+x0+(-1)*x7)
 (r12:0≤x10)
 (r13:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r14:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r15:0≤x11+(-1)*x13+(-2)*x14)
 (r16:0≤-2097152+4*x15+x19+4*x20)
 (r17:0≤x13+(-4)*x15+(-2)*x16)
 (r18:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r19:0≤(-4)*x12+x19)
 (r20:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r21:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r22:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r23:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r24:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x21+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r25:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x21+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r26:0≤292832999999+(-1000000)*x0+1118652*x2+(-30003)*x21+76475*x3+(-2418879)*x4+(-1209322)*x5)
 (r27:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r28:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r29:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r30:0≤-5+2*x0+x10+(-1)*x9)
 (r31:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r32:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r33:0≤(-1)*x16+x18)
 (r34:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r35:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r36:0≤-6291456+131*x1+(-6)*x11+(-1)*x12+(-6)*x13+4*x14+22*x16+6*x17+(-152)*x2+(-44)*x20+(-10)*x3+(-15)*x5+11*x6+x7+38*x8+6*x9)
 (r37:0≤-29360128+320*x1+(-16)*x11+4*x12+(-2)*x13+12*x14+32*x16+16*x17+3*x19+(-144)*x2+(-52)*x20+(-16)*x3+(-100)*x5+19*x6+3*x7+68*x8+16*x9)
 (r38:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r39:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r40:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r41:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r42:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 (r43:0≤-4194304+32*x1+4*x12+4*x13+(-4)*x16+4*x17+x19+(-32)*x2+(-4)*x20+(-4)*x3+4*x6+8*x8)
 (r44:(0≤-1243640781+x0+530*x2+1576*x21+2510*x3+2238*x4+2238*x5∨0≤286834135646637+(-1000000000)*x0+1097861693*x2+(-19751674)*x21+91522917*x3+(-2312719386)*x4+(-1156215107)*x5))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 22 (b 11 (b 5 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (b 4 (l (q (a (m (-1) (v 3)) (v 6)))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))))) (b 8 (b 6 (l (q (v 4))) (b 7 (l (q (v 5))) (l (q (v 2))))) (b 9 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 10 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6))))))))) (b 16 (b 13 (b 12 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 14 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 15 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))))) (b 19 (b 17 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 18 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))))) (b 20 (l (q (a (m (-4) (v 12)) (v 19)))) (b 21 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))))))) (b 33 (b 27 (b 24 (b 23 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5)))))) (b 25 (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 21))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))) (b 26 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 21))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (a (a (k 292832999999) (m (-1000000) (v 0))) (m 1118652 (v 2))) (m (-30003) (v 21))) (m 76475 (v 3))) (m (-2418879) (v 4))) (m (-1209322) (v 5)))))))) (b 30 (b 28 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (b 29 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))))) (b 31 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (b 32 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 39 (b 36 (b 34 (l (q (a (m (-1) (v 16)) (v 18)))) (b 35 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 37 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-6291456)) (m 131 (v 1))) (m (-6) (v 11))) (m (-1) (v 12))) (m (-6) (v 13))) (m 4 (v 14))) (m 22 (v 16))) (m 6 (v 17))) (m (-152) (v 2))) (m (-44) (v 20))) (m (-10) (v 3))) (m (-15) (v 5))) (m 11 (v 6))) (v 7)) (m 38 (v 8))) (m 6 (v 9))))) (b 38 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-29360128)) (m 320 (v 1))) (m (-16) (v 11))) (m 4 (v 12))) (m (-2) (v 13))) (m 12 (v 14))) (m 32 (v 16))) (m 16 (v 17))) (m 3 (v 19))) (m (-144) (v 2))) (m (-52) (v 20))) (m (-16) (v 3))) (m (-100) (v 5))) (m 19 (v 6))) (m 3 (v 7))) (m 68 (v 8))) (m 16 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7))))))))) (b 42 (b 40 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 41 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))))) (b 43 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6)))))) (b 44 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 32 (v 1))) (m 4 (v 12))) (m 4 (v 13))) (m (-4) (v 16))) (m 4 (v 17))) (v 19)) (m (-32) (v 2))) (m (-4) (v 20))) (m (-4) (v 3))) (m 4 (v 6))) (m 8 (v 8))))) (l (o (q (a (a (a (a (a (a (k (-1243640781)) (v 0)) (m 530 (v 2))) (m 1576 (v 21))) (m 2510 (v 3))) (m 2238 (v 4))) (m 2238 (v 5)))) (q (a (a (a (a (a (a (k 286834135646637) (m (-1000000000) (v 0))) (m 1097861693 (v 2))) (m (-19751674) (v 21))) (m 91522917 (v 3))) (m (-2312719386) (v 4))) (m (-1156215107) (v 5))))))))))))
  (d 41 (d 39 (s 4 38 22 0x87b911d04013e1aab00095dbbd880482bcac0043dc88e880120af2b00b68dbd08000001fe880078703d802b6210ec00a7a47d0400e64dc44001846fbdc0af5b4ee6105c2384c40102eb58f00178f1ab02c604608410488f54681aba73cf42002ce9c904000ed4d80) (d 44 (s 3 45 20 0x83642d100711c71df24066d40a6dc4019b5029b7401347c1f494019b5029b7042358e395ba200000dcdb0709287c20f98046b1c72b7402358e395ba0080890d09312891a81d4cc8066d40a6dca12d9dc3cfc04fbdf344e000234ee71a783ac4ce9541840711c71df200691ff51dd2) (d 40 (s 4 49 21 0x594800053cc0f822903cb1743d37000e4b45c9ce0200e117457fc000b00ba25a11824179196cf0003724bd26f441e81a489c2090110f8abc13006f8d1036c300366d8d347ce00b7905fcd601434c5903cf308342505eb9c8019f0b4e8774002b1f5cdc940f470eb7776c0810eb48ff938230a664704f080691c2cc0500) (s 3 62 21 0x5687c860004837d230e281040d95cd5380338f804db536adc425c000926373156bfb61004837d230e2810001c0ed62c286d140211701ffd5f13682799e65c1b7f436000001cbf933db880272f3bcb8d065008c59a4e4355ccc0231669390d5733006b4a5de81509544a86e475326002a90148e2cf4349374011535d1bb35dd519e91563324cce8840363a8e9e2274f05ab88f910c3d0890065df1b142e6dc0)))) (d 40 (d 39 (s 4 38 21 0x21ee44741004f86aac002576ef6303ad70f9000120af2b20b68dbd08000001fe880078703d802da36f4200a7a47d0400e64dc44001846fbdc0af5b4ee610531e0b6c0127013e5003ba500102c604608410488f54681aba73cf42002ce9c904000ed4d80) (d 44 (s 3 42 22 0x86031ec0f7ecc97b003035272d4801b8c16630044de37f7840dc60b3180037182cc608037182cc600909f7587c800001b38e603dfb325ec025e09ec8200909f7587c00a54886521295221948040f7ecc97b101b8c166302011120f3e02018dbc12c5dfc79715d204d82f871a0023c409059) (s 4 49 21 0x594800053cc0f822903cb1743d37000e4b45c9ce0200e117457fc000b00ba25a11824179196cf0003724bd26f441e81a489c2090110f8abc13006f8d1036c300366d8d347ce00b7905fcd601434c5903cf308342505eb9c8019f0b4e8774002b1f5cdc940f470eb7776c0810eb48ff938230a664704f080691c2cc0500))) (d 44 (d 39 (s 3 43 20 0x8c6db0601a28cb72c01c1f0de82900a76b7c78401f642756841cc67964a0c000026dc8282f163b01c00e633cb25001cc67964a001a28cb72c09bcb5829ec102350ac415005118104a26f4015e0de0198a9efb70009841c65d815b3b1a2a5000398cf2c94818760d5202) (s 3 47 22 0x36ade1310016cab14a410a02d25dd4c200cd1b70bf40024840f8d990133a9291ee102754f3ed0120133a9291ee032be38c94090000058db5860beabe3487e016f7ca1262802def9424c5004d4dd3ab4c006dded4789e079ad98d401440716e59d5517757d875796108bc1a4f0de14cd2d31a0984063b4fb91f803af7c378172)) (d 39 (s 4 51 22 0x60f81801719ba4ce2006296d498a5c20079eb9843a8001b02d52af4100b6e164657c0032bd05f1210400b6e164657c021cf6595fcc48016948d4434007bcf80119b400f79f002336800bf2eb5a20500085e97f62350206821e505982089d7a3046b800b45578f8070c2024366e6d41028add40ddf8099af2ac02e30800f0824d500080e4522b44600) (d 34 (d 42 (d 38 (s 3 34 21 0x1e70a8f1066bfa60407ca97610111ff1041e70a8f2019afe9882a46dafc00000740c02f99b990429cb74010a72dd00cf6258c4a2af718102bc160ea30d614c028cb37805b07c7f4001aa16fe005d2be810006bb800000e8000) (d 38 (s 3 49 21 0x1203b170ce9105bfd12400908342079466b8403d5361800621203b170ce92016ff4490025020322cc99cd00000043bd9a200000a971198000115ea3e1080dcc5c5667c00621f02667000310f81333800dcc5c5667c0014b28a819ba0988c35bb422201ea9b0c003282b34e327330143f2b08d752597eb9683b60800010ef66800) (s 3 34 21 0x1e70a8f1066bfa6040f952ec10111ff1041e70a8f2019afe988227c439c00000740c02f99b990429cb74010a72dd00cf6258c4a2af718106a161bea30d614c028cb37805b07c7f4001aa16fe005d2be810006bb800000e8000))) (s 4 50 22 0x2ca400014f303e08a006cdb1a68f9c41e58ba1e9b800392d1727380401c22e8aff8000b00ba25a104366d8d347ce102f1f870ab58006943f56cc520f40d244e10240443e2af04c000563eb9b928453a38036e3013bb62a7c2850413ce9bed1420067c2d3a1dd000563eb9b9280f470eb7776c040875a47fc9c08c29991c13c100d2385980a00)) (s 4 46 18 0x11e013e3260475e1608dd8201eeb60ab805541d275e80202e6111014200000010ffa000000ca6fccc550749d7a0109a98e35980525bc165d4001164666078006e268862f800b1c96bda207f49c9df0a004ca5bcce6ec005352bb1a00c5d6f334ef80666bb038184))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩,⟨⟨⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩,⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩,⟨⟨⟨r33,⟨r34,r35⟩⟩,⟨r36,⟨r37,r38⟩⟩⟩,⟨⟨r39,⟨r40,r41⟩⟩,⟨r42,⟨r43,r44⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgQ {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem24:0≤(-4)*r+b)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem49:0≤292832999999+(-1000000)*t+1118652*v+(-30003)*E+76475*z+(-2418879)*n₀+(-1209322)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem209:0≤-6291456+131*p+(-6)*o+(-1)*r+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*Zz+(-10)*z+(-15)*n₁+11*a+h+38*k+6*e)
 (prem210:0≤-29360128+320*p+(-16)*o+4*r+(-2)*j+12*y+32*d+16*P+3*b+(-144)*v+(-52)*Zz+(-16)*z+(-100)*n₁+19*a+3*h+68*k+16*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem214:0≤-4194304+32*p+4*r+4*j+(-4)*d+4*P+b+(-32)*v+(-4)*Zz+(-4)*z+4*a+8*k)
 (prem182:(0≤-1243640781+t+530*v+1576*E+2510*z+2238*n₀+2238*n₁∨0≤286834135646637+(-1000000000)*t+1097861693*v+(-19751674)*E+91522917*z+(-2312719386)*n₀+(-1156215107)*n₁))
 : False:=uCin (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem3 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem24 prem25 prem26 prem27 prem34 prem40 prem41 prem49 prem50 prem51 prem52 prem53 prem162 prem163 prem165 prem169 prem170 prem209 prem210 prem77 prem85 prem86 prem87 prem88 prem214 prem182
theorem uCio {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤(-1)*x3+x6)
 (r4:0≤-1+(-2)*x11+x6+x7)
 (r5:0≤x4)
 (r6:0≤x5)
 (r7:0≤x2)
 (r8:0≤(-1)*x1+x4+x5)
 (r9:0≤x15)
 (r10:0≤x14)
 (r11:0≤x0+(-1)*x6)
 (r12:0≤-2+x0+(-1)*x7)
 (r13:0≤x10)
 (r14:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r15:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r16:0≤x11+(-1)*x13+(-2)*x14)
 (r17:0≤-2097152+4*x15+x19+4*x20)
 (r18:0≤x13+(-4)*x15+(-2)*x16)
 (r19:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r20:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r21:0≤(-4)*x12+x19)
 (r22:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r23:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x21+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r24:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r25:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r26:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r27:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r28:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r29:0≤(-1)*x16+x18)
 (r30:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r31:0≤-6291456+131*x1+(-6)*x11+(-1)*x12+(-6)*x13+4*x14+22*x16+6*x17+(-152)*x2+(-44)*x20+(-10)*x3+(-15)*x5+11*x6+x7+38*x8+6*x9)
 (r32:0≤-29360128+320*x1+(-16)*x11+4*x12+(-2)*x13+12*x14+32*x16+16*x17+3*x19+(-144)*x2+(-52)*x20+(-16)*x3+(-100)*x5+19*x6+3*x7+68*x8+16*x9)
 (r33:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r34:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r35:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r36:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r37:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 (r38:0≤4*x1+6*x13+4*x14+12*x15+(-10)*x16+6*x18+4*x2+(-4)*x20+(-4)*x3+5*x6+x7)
 (r39:0≤287511314694+(-1000000)*x0+1087569*x2+89769*x3+(-2308008)*x4+(-1153875)*x5)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 20 (b 10 (b 5 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (b 4 (l (q (a (m (-1) (v 3)) (v 6)))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7))))))) (b 7 (b 6 (l (q (v 4))) (l (q (v 5)))) (b 8 (l (q (v 2))) (b 9 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15))))))) (b 15 (b 12 (b 11 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 13 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (b 14 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))))) (b 17 (b 16 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 18 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 19 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 30 (b 25 (b 22 (b 21 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (l (q (a (m (-4) (v 12)) (v 19))))) (b 23 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (b 24 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 21))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))))) (b 27 (b 26 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6)))))) (b 28 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (b 29 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (m (-1) (v 16)) (v 18)))))))) (b 35 (b 32 (b 31 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-6291456)) (m 131 (v 1))) (m (-6) (v 11))) (m (-1) (v 12))) (m (-6) (v 13))) (m 4 (v 14))) (m 22 (v 16))) (m 6 (v 17))) (m (-152) (v 2))) (m (-44) (v 20))) (m (-10) (v 3))) (m (-15) (v 5))) (m 11 (v 6))) (v 7)) (m 38 (v 8))) (m 6 (v 9)))))) (b 33 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-29360128)) (m 320 (v 1))) (m (-16) (v 11))) (m 4 (v 12))) (m (-2) (v 13))) (m 12 (v 14))) (m 32 (v 16))) (m 16 (v 17))) (m 3 (v 19))) (m (-144) (v 2))) (m (-52) (v 20))) (m (-16) (v 3))) (m (-100) (v 5))) (m 19 (v 6))) (m 3 (v 7))) (m 68 (v 8))) (m 16 (v 9))))) (b 34 (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7)))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))))) (b 37 (b 36 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))) (b 38 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6)))))) (b 39 (l (q (a (a (a (a (a (a (a (a (a (a (m 4 (v 1)) (m 6 (v 13))) (m 4 (v 14))) (m 12 (v 15))) (m (-10) (v 16))) (m 6 (v 18))) (m 4 (v 2))) (m (-4) (v 20))) (m (-4) (v 3))) (m 5 (v 6))) (v 7)))) (l (q (a (a (a (a (a (k 287511314694) (m (-1000000) (v 0))) (m 1087569 (v 2))) (m 89769 (v 3))) (m (-2308008) (v 4))) (m (-1153875) (v 5)))))))))))
  (d 36 (d 34 (s 3 37 21 0x10f7223a1004f86aac004aeddec80eb5c3e400090579590b68dbd08000003fd1001e1c0f6016d1b7a100a7a47d0401cc9b88800611bef7057ada77310531e0b6c024e027ca40ee9400416302304210488f54683574e79e8800b3a724200076a6c0) (d 35 (s 3 50 22 0x6e613dc0006bdd5760c205d1111e13d8009bcbe32f4510050e6018890002214061854a039654d1dec2001139707136800287300c44802c1321ea3eda000000eaba9c803e86c718e680a62fc777e960284859d7d818043c931669084c210a104bf79052c4e44b1f40114c60ab2048006bdd5760c06b8eab444321102df98ee11fe193530c9884b5) (s 3 51 22 0x1b984f70000d7baaec1810405e6b5247700ba2223c27b0009bcbe32f45080287300c44800088501861526042020556876000a1cc0311200582643d47db2000000eaba9c401f43638c7340298bf1ddfa5805090b3afb03007d2e7e847ca25d71fbb080fa40657e5cb4cc802298c1564090006bdd5760c035c755a22190840b7e63b847f8326a619310965))) (d 35 (d 34 (s 3 32 21 0x3eaaee0072bdfe10062713000ce03e2057d95220f3de01800000a62002ef038001b64810f1ca2200de79c5003eaaee13cf780610772ec900683aab904d41740e58b64a0029d506005ee0ca08c64b3840004d2a0) (s 3 50 22 0x6e613dc0006bdd5760c205d1111e13d8009bcbe32f4510050e6018890002214061854a039654d1dec2001139707136800287300c44802c1321ea3eda000000eaba9c803e86c718e680a62fc777e960284859d7d818043c931669084c210a104bf79052c4e44b1f40114c60ab2048006bdd5760c06b8eab444321102df98ee11fe193530c9884b5)) (d 34 (s 3 41 22 0xeb970ae012e48f5f91005a8af8980055b528c04087d074e4009ad2d72810087d074e4068320850000000245d0800e9d26fa00bf6a0203805fb50101c01216dd8160033b30b3d831f39b59308348d0fa44010f30553a59487b433e1053439b3303cf10eace8800b9bc4c020008739d80) (d 30 (d 37 (d 33 (s 2 47 21 0x325f384dea905e81271808204493a019e4403f00c4bab00325f384deaa017a049c602213713cb59c54000005c4440000002971c800109198b870c0910758cb1e01220eb1963c059bfb342989256874ced8820453e0e3e7de03d64ab881013694b62d2016374c4842ac0025bdabe1250028b5573de100004af77400) (d 33 (s 3 33 20 0xa1f5408833b050842f619f22022758b00a1f540900cec143000001de403e06c7001b913c000dc89e003e06c70005d0a2a82adbcb488089d62c012174f6525c3a7602da3ff6800012fdc1ca82a7c4007f6d02) (s 3 29 20 0xaf79e085b8d8045e69ec203d09000af79e1016e36100000330053ec620a037a00501bd00520418290f56001c222600d97010fe773600965892801eeea06248308006acfc40087fd1))) (s 3 51 22 0x1b984f70000d7baaec18005317e3bbf4b20ba2223c27b0009bcbe32f45080287300c4480008850186152014242cebec0c40819242eb460008675d26ed790b04c87a8fb64000001d57538803e86c718e6800287300c44810fdeb55290b8255662e46380c40e7109fa01280251ff1628510006bdd5760c035c755a22190840b7e63b847f8326a619310965)) (s 3 29 19 0x8d24d04745928403d090053ec601016e3608000033a29f63010989680a43d580044aa200365c0400af79e17cee6c0124b7f300c11b18ccc28040ca2dd0805f70e0000bda8)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,r36⟩,⟨r37,⟨r38,r39⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgR {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem3:0≤(-1)*z+a)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem24:0≤(-4)*r+b)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem209:0≤-6291456+131*p+(-6)*o+(-1)*r+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*Zz+(-10)*z+(-15)*n₁+11*a+h+38*k+6*e)
 (prem210:0≤-29360128+320*p+(-16)*o+4*r+(-2)*j+12*y+32*d+16*P+3*b+(-144)*v+(-52)*Zz+(-16)*z+(-100)*n₁+19*a+3*h+68*k+16*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem211:0≤4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*Zz+(-4)*z+5*a+h)
 (prem212:0≤287511314694+(-1000000)*t+1087569*v+89769*z+(-2308008)*n₀+(-1153875)*n₁)
 : False:=uCio (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem3 prem4 prem5 prem6 prem7 prem8 prem10 prem11 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem24 prem26 prem42 prem50 prem51 prem52 prem162 prem163 prem165 prem169 prem209 prem210 prem77 prem85 prem86 prem87 prem88 prem211 prem212
theorem uCip {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x0+(-1)*x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x15)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤x10)
 (r11:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r12:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r13:0≤x11+(-1)*x13+(-2)*x14)
 (r14:0≤-2097152+4*x15+x19+4*x20)
 (r15:0≤x13+(-4)*x15+(-2)*x16)
 (r16:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r17:0≤2*x15+x16+(-1)*x18)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r20:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r21:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r22:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r23:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r24:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r25:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r26:0≤-4194304+74*x1+(-4)*x11+(-2)*x12+(-2)*x13+4*x14+11*x16+3*x17+(-84)*x2+(-24)*x20+(-4)*x3+(-8)*x5+5*x6+x7+21*x8+4*x9)
 (r27:0≤-29360128+320*x1+(-16)*x11+4*x12+(-2)*x13+12*x14+32*x16+16*x17+3*x19+(-144)*x2+(-52)*x20+(-16)*x3+(-100)*x5+19*x6+3*x7+68*x8+16*x9)
 (r28:(0≤-4+x0+(-1)*x19+(-1)*x6∨(0≤-4+4*x10+(-1)*x19∨0≤-2+2*x10+(-1)*x19+(-1)*x6+x7)))
 (r29:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r30:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r31:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r32:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x18+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-2)*x6))
 (r33:0≤16*x1+2*x13+4*x14+4*x15+(-2)*x16+2*x18+(-16)*x2+(-8)*x20+(-4)*x3+5*x6+x7+4*x8)
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (a (v 0) (m (-1) (v 3)))))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15)))))) (b 12 (b 10 (b 9 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 11 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 14 (b 13 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 15 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (b 16 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (m 2 (v 15)) (v 16)) (m (-1) (v 18))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))) (b 24 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20)))))))) (b 29 (b 27 (b 26 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 74 (v 1))) (m (-4) (v 11))) (m (-2) (v 12))) (m (-2) (v 13))) (m 4 (v 14))) (m 11 (v 16))) (m 3 (v 17))) (m (-84) (v 2))) (m (-24) (v 20))) (m (-4) (v 3))) (m (-8) (v 5))) (m 5 (v 6))) (v 7)) (m 21 (v 8))) (m 4 (v 9)))))) (b 28 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-29360128)) (m 320 (v 1))) (m (-16) (v 11))) (m 4 (v 12))) (m (-2) (v 13))) (m 12 (v 14))) (m 32 (v 16))) (m 16 (v 17))) (m 3 (v 19))) (m (-144) (v 2))) (m (-52) (v 20))) (m (-16) (v 3))) (m (-100) (v 5))) (m 19 (v 6))) (m 3 (v 7))) (m 68 (v 8))) (m 16 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (m (-1) (v 19))) (m (-1) (v 6)))) (o (q (a (a (k (-4)) (m 4 (v 10))) (m (-1) (v 19)))) (q (a (a (a (a (k (-2)) (m 2 (v 10))) (m (-1) (v 19))) (m (-1) (v 6))) (v 7)))))))) (b 31 (b 30 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 32 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (b 33 (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 18))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-2) (v 6)))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (m 16 (v 1)) (m 2 (v 13))) (m 4 (v 14))) (m 4 (v 15))) (m (-2) (v 16))) (m 2 (v 18))) (m (-16) (v 2))) (m (-8) (v 20))) (m (-4) (v 3))) (m 5 (v 6))) (v 7)) (m 4 (v 8)))))))))))
  (d 31 (d 29 (s 2 36 22 0x5a055ef0b5592129005a055ec01003d15001b447d29052aaa7ee0e0a16fa000000a00100b40abd8009864af00db0119b40cfc06ddc04d0a520002685290035c0095810792fd0ec06468da25d9ddcffe10391dbad08ab33e021010c947280004a6000) (d 30 (s 2 35 22 0x195049702a052284024216a9a0076f7700019e4a1801165ab11030d8761000800cd94247189440000034c100ca824b001c29fbc024d1c5d00434f7948037e9a802516b60554123338d2024415b9d8fb4ee0a2009dfc3c16d9e0ff9000188540) (s 2 36 22 0x65412590387400d40540a4508024216a99003b7bb80006792860022cb562201c6ca1d00032a092c091c6251000000698200e14fde008cf304e80869ef29006f16306926fc4be75017f46d380422ea4e18fb4ee0a1004efe1e05b6783fe2000310a80))) (d 30 (d 29 (s 2 33 22 0x1a0b1561b8cd7d900682c5400682c540100910320cf61346103775e4000005d04034162a2220025dc0efef0e8027109f8009c427e07cd99b3108ec139a040ddd790130c95e1fa270ef1015c043850b75934402832210000acec0) (s 2 36 22 0x654125a0540a4508024216a99003b7bb80006792860022cb56210372c8868000d65d9c0032a092c091c6251000000698200e14fde008cf304e80869ef290037e9a80128b5b02a904f20f5a00422ea4e18fb4ee0a1004efe1e05b6783fe2000310a80)) (d 29 (s 2 35 22 0x1bc27500de13a0004fcf0d8200612896003afd36980b9a467c0003784e8113dc60c000001805840a0b610080d262500bed8dd80029a3ae0102f1e2110184a2580064a0e4860574ba50018fa8e4804039f190a96e370e405caa9e80001653b8) (d 24 (d 32 (d 28 (s 2 30 21 0xa68eb8061289600f9d61501bc274006f09d201bc274420f6e9c000007ec30944b00c2512c01bc27412b5fd54414d1d7006f09d0662b5f8027a154e00657478801e56a00de13a0022f4b00000ea48) (d 28 (s 3 30 19 0x30944b108acc44422b311101bc274006f09d00c2512c406f09d103784e8000001fd1315afc00de13a02b5fd54406f09d298ad7e009e855380195d1e200795a9022f4b00000ea48) (s 2 29 20 0x2959da0303e290303e292037227801b913d00dc89ec00001fc181f1480c0f8a403722784ac4bb70113ac58113ac58037227865e7b2804f51cc400036d03e0e92400dc89e00600f21))) (s 2 36 22 0x65412580467982750540a4508024216a99003b7bb80006792860022cb56200869ef290015b6f0e801191295d091c6251000000698200e14fde00065412590dffe321123750bda102dab5e2004882b7398fb4ee0a1004efe1e05b6783fe2000310a80)) (s 2 29 20 0x98ad7e891bce1806f09d003784e830944b080de13a800001fe184a25906f09d095afeaa022b311022b311006f09d0cc56bf009e85538032ba3c801e56a07ceb0a008bd2c00007524)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgS {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem23:0≤2*u+d+(-1)*fo)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem206:0≤-4194304+74*p+(-4)*o+(-2)*r+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*Zz+(-4)*z+(-8)*n₁+5*a+h+21*k+4*e)
 (prem210:0≤-29360128+320*p+(-16)*o+4*r+(-2)*j+12*y+32*d+16*P+3*b+(-144)*v+(-52)*Zz+(-16)*z+(-100)*n₁+19*a+3*h+68*k+16*e)
 (prem77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)))
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 (prem213:0≤16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*Zz+(-4)*z+5*a+h+4*k)
 : False:=uCip (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem23 prem26 prem50 prem51 prem52 prem162 prem163 prem169 prem170 prem206 prem210 prem77 prem85 prem86 prem87 prem88 prem213
theorem uCiq {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x15)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤-2097152+4*x15+x19+4*x20)
 (r14:0≤x13+(-4)*x15+(-2)*x16)
 (r15:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r16:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r17:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r18:0≤281258999999+(-1000000)*x0+1113741*x2+115585*x3+(-2231880)*x4+(-1115773)*x5)
 (r19:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x21+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r20:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r21:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x21+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r22:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r23:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r24:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r25:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r26:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r27:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r28:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r29:0≤-54525952+1136*x1+(-52)*x11+(-12)*x12+(-34)*x13+68*x14+172*x16+36*x17+(-1288)*x2+(-376)*x20+(-84)*x3+(-136)*x5+101*x6+17*x7+322*x8+52*x9)
 (r30:0≤-12582912+144*x1+(-4)*x11+(-8)*x12+10*x13+20*x14+12*x16+8*x17+2*x19+(-96)*x2+(-40)*x20+(-8)*x3+12*x5+13*x6+5*x7+36*x8+4*x9)
 (r31:0≤-20971520+240*x1+(-8)*x11+8*x12+(-2)*x13+12*x14+40*x16+28*x17+3*x19+(-192)*x2+(-68)*x20+(-24)*x3+(-36)*x5+27*x6+3*x7+64*x8+8*x9)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 11 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 14 (b 13 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 15 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 16 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 281258999999) (m (-1000000) (v 0))) (m 1113741 (v 2))) (m 115585 (v 3))) (m (-2231880) (v 4))) (m (-1115773) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 21))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5))))) (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 21))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 24 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17)))))))) (b 29 (b 27 (b 26 (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9)))))) (b 28 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 31 (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-54525952)) (m 1136 (v 1))) (m (-52) (v 11))) (m (-12) (v 12))) (m (-34) (v 13))) (m 68 (v 14))) (m 172 (v 16))) (m 36 (v 17))) (m (-1288) (v 2))) (m (-376) (v 20))) (m (-84) (v 3))) (m (-136) (v 5))) (m 101 (v 6))) (m 17 (v 7))) (m 322 (v 8))) (m 52 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-12582912)) (m 144 (v 1))) (m (-4) (v 11))) (m (-8) (v 12))) (m 10 (v 13))) (m 20 (v 14))) (m 12 (v 16))) (m 8 (v 17))) (m 2 (v 19))) (m (-96) (v 2))) (m (-40) (v 20))) (m (-8) (v 3))) (m 12 (v 5))) (m 13 (v 6))) (m 5 (v 7))) (m 36 (v 8))) (m 4 (v 9)))))) (b 32 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-20971520)) (m 240 (v 1))) (m (-8) (v 11))) (m 8 (v 12))) (m (-2) (v 13))) (m 12 (v 14))) (m 40 (v 16))) (m 28 (v 17))) (m 3 (v 19))) (m (-192) (v 2))) (m (-68) (v 20))) (m (-24) (v 3))) (m (-36) (v 5))) (m 27 (v 6))) (m 3 (v 7))) (m 64 (v 8))) (m 8 (v 9))))) (b 33 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))))))))
  (d 33 (d 32 (s 2 68 22 0x65ad689b9040a7f0000ec6de39249bc70004e82af64202a6a8004e82af64202a6a8000ae6edbfbc46b3a00212539139a133480514709462824e9ac00b35a26e032612810de1b3d574f44cd340000046e675646a3c000004dcc9cff493e0000000c5a3e07ddd03503bc07d9cd50a00c592668805378bec0c592668805378bec07c18ad77968cccf136d3752ef39ed22510841dbd93f0453da407e5692c4b769a719b3b58b98a169f524197e2e53a9e6e9ef0600048293bae514920) (s 3 58 22 0x60319daa14c3c0001aa8f1f725500049fead3bada400127fab4eeb690000a40241223148007ccca4a3d1d004c67e52533a16002a97245c5c3110d12fc7ab310120000010eb527e00000004925917e900c91cfda7da0000ba1031888abde02e840c6222af78075128c10664704cebba7495988b107c4b62164fb8a01db73935105bf1a951984e59137063c7eec8bfe1b4100008402e4575400011145eecc1a0)) (d 32 (d 27 (s 3 61 23 0x2644bec808e2b80002e9c506c44d400076381c1a9c2a0003b1c0e0d4e150000419bfe28865c00004a1d742f32800be3bcaf89981d00018d3f6a9179c00019ed09b276b440095b202497805f005f1de57c4cc0e80a73fd1d2b35f10000001ac4b519e0000000ec122b5b8804fdcedab2e1540035a927f23e379801ad493f91f1bcc03da0190c46a254249007a7f49234a1029825ffe57b94143a95be132705105c98e2e7740020840006d4054a8aa40) (s 2 53 22 0x1992141407e500086bb8a23d9c00435dc511ece000519352976a42d8a8e98472e4057423551756509e683dad59d800000312086ae8000008a1400f20253c45ea55b90b6e57eb00700044ad780bdfe902c12c714e69b25543628a8df6805c1b3847c30602c847381128402260c1284b5733bde6a8835cb18680d9056733c0164239c08942002a0a97ad8f200005b587a6b88)) (d 27 (s 3 58 23 0x180c676a8530f00006aa3c7dc95400127fab4eeb6900049fead3bada4000290090488c51076dce4d4416fc0007ccca4a3d1d0002e18ea54b89a00bda3d15c2c60803b6e726a20b7e0344bf1eacc40480000043ad49f80000001249645fa4032473f69f6800010ccd32d125388043334cb4494e204d5d71d923f3a12dabcff7b515f040cb142e599e83aa951984e59137063c7eec8bfe1b4100008402e4575400011145eecc1a0) (s 2 55 22 0x1a57b449a64f8001eb4db0ee0cc003d69b61dc1980014ee2f5346a42f231f5fa55f0003298f751ea9102d2ccaefd6c02118ab0eab37e080000003ee5e68800003dd76bfc20bed5112879a800f248fcd89ee102b8017917a88802f416663357802786427ed608c2053a6c8663ca201565690f7711c02d1ae6b909b1095a0804752668000db90aa2d8941ec8ff7081ef81000003ee5e6800))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,r30⟩,⟨r31,⟨r32,r33⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgT {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem28:0≤281258999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem215:0≤-54525952+1136*p+(-52)*o+(-12)*r+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*Zz+(-84)*z+(-136)*n₁+101*a+17*h+322*k+52*e)
 (prem216:0≤-12582912+144*p+(-4)*o+(-8)*r+10*j+20*y+12*d+8*P+2*b+(-96)*v+(-40)*Zz+(-8)*z+12*n₁+13*a+5*h+36*k+4*e)
 (prem217:0≤-20971520+240*p+(-8)*o+8*r+(-2)*j+12*y+40*d+28*P+3*b+(-192)*v+(-68)*Zz+(-24)*z+(-36)*n₁+27*a+3*h+64*k+8*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 : False:=uCiq (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem4 prem5 prem6 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem26 prem28 prem34 prem37 prem50 prem51 prem52 prem162 prem163 prem166 prem169 prem170 prem215 prem216 prem217 prem85 prem86
theorem uCir {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x0+(-1)*x6)
 (r10:0≤-2+x0+(-1)*x7)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x19+4*x20)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r18:0≤283145999999+(-1000000)*x0+1125920*x2+(-117)*x21+108072*x3+(-2284487)*x4+(-1142110)*x5)
 (r19:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x21+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r20:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x21+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r21:0≤283205999999+(-1000000)*x0+1113172*x2+(-125)*x21+105408*x3+(-2276421)*x4+(-1138094)*x5)
 (r22:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r23:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r24:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r25:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r26:0≤(-1)*x16+x18)
 (r27:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r28:(0≤-2097152+(-2)*x16+2*x18+x19+4*x20∨0≤-524288+x12+x15+x20))
 (r29:0≤-2097152+32*x1+(-2)*x11+(-2)*x12+2*x13+4*x14+2*x16+2*x17+(-32)*x2+(-10)*x20+(-2)*x3+(-8)*x5+3*x6+x7+8*x8+2*x9)
 (r30:0≤-4194304+72*x1+(-4)*x11+(-4)*x12+2*x13+4*x14+8*x16+8*x17+(-28)*x2+(-16)*x20+(-4)*x3+(-28)*x5+5*x6+x7+12*x8+4*x9)
 (r31:0≤-4194304+40*x1+4*x12+x19+(-48)*x2+(-8)*x20+(-4)*x3+4*x6+12*x8)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r34:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))))) (b 12 (b 10 (b 9 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 11 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10))))) (b 14 (b 13 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11)))))) (b 15 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 16 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 283145999999) (m (-1000000) (v 0))) (m 1125920 (v 2))) (m (-117) (v 21))) (m 108072 (v 3))) (m (-2284487) (v 4))) (m (-1142110) (v 5)))))) (b 20 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 21))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 21))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 283205999999) (m (-1000000) (v 0))) (m 1113172 (v 2))) (m (-125) (v 21))) (m 105408 (v 3))) (m (-2276421) (v 4))) (m (-1138094) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 24 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (b 25 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 30 (b 28 (b 27 (l (q (a (m (-1) (v 16)) (v 18)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9)))))) (b 29 (l (o (q (a (a (a (a (k (-2097152)) (m (-2) (v 16))) (m 2 (v 18))) (v 19)) (m 4 (v 20)))) (q (a (a (a (k (-524288)) (v 12)) (v 15)) (v 20))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 32 (v 1))) (m (-2) (v 11))) (m (-2) (v 12))) (m 2 (v 13))) (m 4 (v 14))) (m 2 (v 16))) (m 2 (v 17))) (m (-32) (v 2))) (m (-10) (v 20))) (m (-2) (v 3))) (m (-8) (v 5))) (m 3 (v 6))) (v 7)) (m 8 (v 8))) (m 2 (v 9))))))) (b 32 (b 31 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 72 (v 1))) (m (-4) (v 11))) (m (-4) (v 12))) (m 2 (v 13))) (m 4 (v 14))) (m 8 (v 16))) (m 8 (v 17))) (m (-28) (v 2))) (m (-16) (v 20))) (m (-4) (v 3))) (m (-28) (v 5))) (m 5 (v 6))) (v 7)) (m 12 (v 8))) (m 4 (v 9))))) (l (q (a (a (a (a (a (a (a (a (k (-4194304)) (m 40 (v 1))) (m 4 (v 12))) (v 19)) (m (-48) (v 2))) (m (-8) (v 20))) (m (-4) (v 3))) (m 4 (v 6))) (m 12 (v 8)))))) (b 33 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 34 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))))))))
  (d 34 (d 32 (s 2 33 21 0x180fcb8001d37c0400897ed400603f2e2025cfad90792af7b07101097800002a4c18994a540c4ca52a0293fa6000a4fe9806bd914b10a26a9da05e8731c79e601ac019d6cfc0046e0a0e470c77c0400a6a042000aa724) (d 33 (s 3 35 20 0x7ace5c400661b8580077a145000700a8a0015defb820250c718417efa4480027bc1210d1aec9e80000139a02cf19e28059e33c50051af9e0274fbe558420e7b77804fed66e1d5f39310029609bd6604d8c0310034c9711) (s 2 47 21 0x1c4094f228405bcb605e66004e30ed3f04005e6b0ef8f800580b8e18f000f58031c54201c1704dc6480a0de1b9c2e8501beda28e8000001ad70aa00000b987368222745e1b7c0444e8bc36f808521f78cfb254db1a6d8d9406965d37dc803bf1329d651a3cd93c321801bcb507002c58dbb8a4d4138001decc89dc))) (d 33 (d 32 (s 2 50 21 0x3046546a21400247553ef7800072c752cbfea013947fb721a42027c4f9700c007c37f3c78643a7c639d7dd500000305b748000001fbce5120de78113b3770315f0ea19fd4048eaa7def000072c752cbfe838350e5e8654427543a262ff40cb907c63c8a018fbd6b4b820fe896e7ca528a2dd396cb94a202108bd20de200016cb0bcf10) (s 3 35 21 0x42ca712003a4132c003f67098003f38b5000aedd5410153982c0027bc12001d3aa8e88027bc1200df952ee80000151a02ff86a8805ff0d51005542b4027dbbf3d8426a51ed80530c71a1e73c915002939d756628bf6b31002f93e11)) (d 32 (s 2 49 22 0xaceadfb2d01236b6a828a801c54d733d0e00b2180db347803b5d59e66d00462c07e19a006f4f08900c680462c07e19a02d5d8dec78f2000004c6a19000000616d67904c90b03f09702648581f84b807c220aca708014e92bf703415c1518ea2c44216482919d5011747bf87ba9c4fa790b31d135faca997fb080691af6285b00008d2bf05f0) (d 28 (s 2 37 22 0x1c42d735806c12849401e5f35b60054de936005f103f60125764570013474d71017c7936c012576457019535724f00000999080cc0305c00660182e026d3269e131d90b0f88139f5ba1b33c0818402a7b682e1819f388e00026f6a7f0059ff43620008c5da0) (s 3 39 20 0x5df3ebc721cd66193e0059e0402800a4cb0990005bff8c00498864070002ad9aa9101a0dc75f901678100a800000f8f0024c43203884e74e8b112731794a800ffd99402035c18c05c0639134c99b31d899904ba891c02002f2b358948057052921)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgU {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem36:0≤283145999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem39:0≤283205999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem165:0≤(-1)*d+fo)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz))
 (prem218:0≤-2097152+32*p+(-2)*o+(-2)*r+2*j+4*y+2*d+2*P+(-32)*v+(-10)*Zz+(-2)*z+(-8)*n₁+3*a+h+8*k+2*e)
 (prem219:0≤-4194304+72*p+(-4)*o+(-4)*r+2*j+4*y+8*d+8*P+(-28)*v+(-16)*Zz+(-4)*z+(-28)*n₁+5*a+h+12*k+4*e)
 (prem220:0≤-4194304+40*p+4*r+b+(-48)*v+(-8)*Zz+(-4)*z+4*a+12*k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCir (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem26 prem36 prem37 prem38 prem39 prem51 prem52 prem162 prem163 prem165 prem166 prem169 prem218 prem219 prem220 prem85 prem86 prem87
theorem uCis {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:ℤ}
 (r0:0≤x21)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x15)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤-2+x0+(-1)*x7)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤-2097152+4*x15+x19+4*x20)
 (r14:0≤x13+(-4)*x15+(-2)*x16)
 (r15:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r16:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x20+(-1)*x3+x6+3*x8+x9)
 (r17:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r18:0≤296878999999+(-1000000)*x0+1087331*x2+67688*x3+(-2436490)*x4+(-1218181)*x5)
 (r19:0≤299276999999+(-1000000)*x0+1108016*x2+63613*x3+(-2490636)*x4+(-1245221)*x5)
 (r20:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x21+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r21:0≤299416999999+(-1000000)*x0+1162101*x2+(-146)*x21+67279*x3+(-2521551)*x4+(-1260696)*x5)
 (r22:0≤-4+x0+4*x10+(-1)*x19+(-1)*x6)
 (r23:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x18+(-4)*x6)
 (r24:0≤-11+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x14+(-4)*x17)
 (r25:0≤-1+(-1)*x13+(-2)*x17+x6+x7)
 (r26:0≤-2097152+14*x1+(-2)*x11+x16+x17+(-16)*x2+(-2)*x20+4*x8+2*x9)
 (r27:0≤(-1)*x16+x18)
 (r28:0≤-4194304+28*x1+(-4)*x11+(-4)*x13+11*x16+3*x17+(-24)*x2+(-2)*x20+(-1)*x3+(-6)*x5+x6+6*x8+4*x9)
 (r29:0≤-1048576+14*x1+(-1)*x11+(-1)*x13+3*x16+x17+(-16)*x2+(-4)*x20+(-1)*x3+x6+4*x8+x9)
 (r30:0≤-2097152+22*x1+(-2)*x11+3*x16+3*x17+(-24)*x2+(-6)*x20+(-1)*x3+x6+6*x8+2*x9)
 (r31:0≤-6291456+32*x1+(-6)*x11+6*x13+2*x16+14*x17+(-20)*x2+(-4)*x20+(-2)*x3+(-4)*x6+5*x8+6*x9)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r34:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 11 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 8 (b 6 (l x5) (b 7 (l x6) (l x7))) (b 9 (l x8) (b 10 (l x9) (l x10))))) (b 16 (b 13 (b 12 (l x11) (l x12)) (b 14 (l x13) (b 15 (l x14) (l x15)))) (b 19 (b 17 (l x16) (b 18 (l x17) (l x18))) (b 20 (l x19) (b 21 (l x20) (l x21))))))
  (b 17 (b 8 (b 4 (b 2 (b 1 (l (q (v 21))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (v 15))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (v 10)))) (b 11 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 14 (b 13 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 19)) (m 4 (v 20)))))) (b 15 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (b 16 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))))))) (b 26 (b 21 (b 19 (b 18 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 296878999999) (m (-1000000) (v 0))) (m 1087331 (v 2))) (m 67688 (v 3))) (m (-2436490) (v 4))) (m (-1218181) (v 5)))))) (b 20 (l (q (a (a (a (a (a (k 299276999999) (m (-1000000) (v 0))) (m 1108016 (v 2))) (m 63613 (v 3))) (m (-2490636) (v 4))) (m (-1245221) (v 5))))) (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 21))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))))) (b 23 (b 22 (l (q (a (a (a (a (a (a (k 299416999999) (m (-1000000) (v 0))) (m 1162101 (v 2))) (m (-146) (v 21))) (m 67279 (v 3))) (m (-2521551) (v 4))) (m (-1260696) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 19))) (m (-1) (v 6)))))) (b 24 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 18))) (m (-4) (v 6))))) (b 25 (l (q (a (a (a (a (a (a (k (-11)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 14))) (m (-4) (v 17))))) (l (q (a (a (a (a (k (-1)) (m (-1) (v 13))) (m (-2) (v 17))) (v 6)) (v 7)))))))) (b 30 (b 28 (b 27 (l (q (a (a (a (a (a (a (a (a (k (-2097152)) (m 14 (v 1))) (m (-2) (v 11))) (v 16)) (v 17)) (m (-16) (v 2))) (m (-2) (v 20))) (m 4 (v 8))) (m 2 (v 9))))) (l (q (a (m (-1) (v 16)) (v 18))))) (b 29 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 28 (v 1))) (m (-4) (v 11))) (m (-4) (v 13))) (m 11 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-2) (v 20))) (m (-1) (v 3))) (m (-6) (v 5))) (v 6)) (m 6 (v 8))) (m 4 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 14 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 3 (v 16))) (v 17)) (m (-16) (v 2))) (m (-4) (v 20))) (m (-1) (v 3))) (v 6)) (m 4 (v 8))) (v 9)))))) (b 32 (b 31 (l (q (a (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 22 (v 1))) (m (-2) (v 11))) (m 3 (v 16))) (m 3 (v 17))) (m (-24) (v 2))) (m (-6) (v 20))) (m (-1) (v 3))) (v 6)) (m 6 (v 8))) (m 2 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-6291456)) (m 32 (v 1))) (m (-6) (v 11))) (m 6 (v 13))) (m 2 (v 16))) (m 14 (v 17))) (m (-20) (v 2))) (m (-4) (v 20))) (m (-2) (v 3))) (m (-4) (v 6))) (m 5 (v 8))) (m 6 (v 9)))))) (b 33 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 34 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9)))))))))))
  (d 34 (d 32 (s 3 31 17 0x8d384f0021a7d820a1031cc44f5ebd03914b3200000748134d45a01c8a5990f526b80021a7d80227af5e01ae41dc050818e089c10c43138d15800259fd801650481) (d 33 (s 3 46 19 0x28f39613ff80a3ce584ffe00830b79d99c02e05f6a84003f15c4243aa04b45a00f1240000025256000000645ea8809bfe32246105ec566539e012d16803c4a274b330dc4443f15c4243a8055058331580137fc6448c0822aac95b30608bf459768000330247624400ce969ca80) (s 3 56 19 0xa7c0374eda8e80f220dd8e1741803036a7764dee003c4c940b8f1e50d5f8b926bc17908aa98587a49b0000008fca152620000008d2a2480000614942790a10b8e2075f8624008aa98587a49b008aa98587a49b01abf1724d782f002530531f9e598313bec4f4667e204048df4867e81d600fbde69cc01d606d75bae35a20005201400fac0))) (d 33 (d 32 (s 3 30 17 0x9be533003ed28d015dc7101e37ab68239b1b200000d0811f07f10b24d6a0239b1b236f29c004d5e0401e37ab60286185808f83f83dc07841f70bbb00011f9f2) (s 3 30 18 0x13deba804f7aea003f95890171b8301eb4dbe8242264a00000d48115e8210b346960242264a4bdfd9847ad36f80a1e814022bd040fb779f8001292b0fc163f8002489b2)) (d 32 (s 3 31 17 0x8d384f0021a7d820a1031cc44f5ebd03914b3200000748134d45a01c8a5990f526b80021a7d80227af5e01ae41dc050818e089c10c43138d15800259fd801650481) (s 2 35 20 0xbe1d633017c3ac6600a3c8710814c946700095230c010d90e8c006f659a0853d40224021b21d180ca34e98800002281816797c600651a74c00ca34e98064ad10b0923a53c0201f7429e34ec022d0681a3d8600009535f2))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨r15,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨r17,r18⟩,⟨r19,r20⟩⟩,⟨⟨r21,r22⟩,⟨r23,⟨r24,r25⟩⟩⟩⟩,⟨⟨⟨r26,r27⟩,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgV {t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem31:0≤296878999999+(-1000000)*t+1087331*v+67688*z+(-2436490)*n₀+(-1218181)*n₁)
 (prem32:0≤299276999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem43:0≤299416999999+(-1000000)*t+1162101*v+(-146)*E+67279*z+(-2521551)*n₀+(-1260696)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P)
 (prem163:0≤-1+(-1)*j+(-2)*P+a+h)
 (prem164:0≤-2097152+14*p+(-2)*o+d+P+(-16)*v+(-2)*Zz+4*k+2*e)
 (prem165:0≤(-1)*d+fo)
 (prem166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e)
 (prem170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e)
 (prem171:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e)
 (prem221:0≤-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*Zz+(-2)*z+(-4)*a+5*k+6*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCis (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=P) (x18:=fo) (x19:=b) (x20:=Zz) (x21:=E) prem0 prem1 prem2 prem5 prem6 prem8 prem10 prem12 prem13 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem22 prem25 prem31 prem32 prem40 prem43 prem51 prem52 prem162 prem163 prem164 prem165 prem166 prem170 prem171 prem221 prem85 prem86 prem87
theorem uCit {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ℤ}
 (r0:0≤x18)
 (r1:0≤x4)
 (r2:0≤(-1)*x1+x4+x5)
 (r3:0≤x14)
 (r4:0≤-2+x0+(-1)*x7)
 (r5:0≤x10)
 (r6:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r7:0≤x11+(-1)*x13+(-2)*x14)
 (r8:0≤(-4)*x12+x16)
 (r9:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r10:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x18+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r11:0≤287236999999+(-1000000)*x0+1114047*x2+(-119)*x18+90374*x3+(-2336795)*x4+(-1168273)*x5)
 (r12:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r13:0≤-5+2*x0+x10+(-1)*x9)
 (r14:0≤(-3)*x13+2*x15+x6+x7)
 (r15:0≤x1+x13+(-1)*x15+(-1)*x3)
 (r16:0≤-5242880+40*x1+(-1)*x11+4*x12+(-1)*x13+x16+(-48)*x2+(-6)*x17+(-1)*x3+(-3)*x5+4*x6+12*x8+x9)
 (r17:0≤-18874368+96*x1+24*x12+12*x13+(-8)*x15+3*x16+(-96)*x2+(-4)*x3+(-16)*x5+8*x6+24*x8)
 (r18:0≤-20971520+92*x1+20*x12+2*x13+5*x16+(-48)*x2+6*x17+(-26)*x5+12*x6+22*x8)
 (r19:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r20:0≤4*x1+(-4)*x2+(-1)*x17+(-2)*x3+x6+x8)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 14 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (b 13 (l x12) (l x13)))) (b 16 (b 15 (l x14) (l x15)) (b 17 (l x16) (b 18 (l x17) (l x18))))))
  (b 10 (b 5 (b 2 (b 1 (l (q (v 18))) (l (q (v 4)))) (b 3 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 4 (l (q (v 14))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))))) (b 7 (b 6 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 8 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (b 9 (l (q (a (m (-4) (v 12)) (v 16)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))))) (b 15 (b 12 (b 11 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 18))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (a (a (k 287236999999) (m (-1000000) (v 0))) (m 1114047 (v 2))) (m (-119) (v 18))) (m 90374 (v 3))) (m (-2336795) (v 4))) (m (-1168273) (v 5)))))) (b 13 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6))))) (b 14 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 15))) (v 6)) (v 7))))))) (b 18 (b 16 (l (q (a (a (a (v 1) (v 13)) (m (-1) (v 15))) (m (-1) (v 3))))) (b 17 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-5242880)) (m 40 (v 1))) (m (-1) (v 11))) (m 4 (v 12))) (m (-1) (v 13))) (v 16)) (m (-48) (v 2))) (m (-6) (v 17))) (m (-1) (v 3))) (m (-3) (v 5))) (m 4 (v 6))) (m 12 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-18874368)) (m 96 (v 1))) (m 24 (v 12))) (m 12 (v 13))) (m (-8) (v 15))) (m 3 (v 16))) (m (-96) (v 2))) (m (-4) (v 3))) (m (-16) (v 5))) (m 8 (v 6))) (m 24 (v 8))))))) (b 19 (l (q (a (a (a (a (a (a (a (a (a (k (-20971520)) (m 92 (v 1))) (m 20 (v 12))) (m 2 (v 13))) (m 5 (v 16))) (m (-48) (v 2))) (m 6 (v 17))) (m (-26) (v 5))) (m 12 (v 6))) (m 22 (v 8))))) (b 20 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (m 4 (v 1)) (m (-4) (v 2))) (m (-1) (v 17))) (m (-2) (v 3))) (v 6)) (v 8)))))))))
  (d 19 (s 1 52 20 0x3579f99f1a100a56d60b959fa017959a88e8e0005defefcdece00eabf0ee6488023a6a66a11600294f4f2883e800eabf0ee64880989981605d150000085b9bb180000013268e98002648ececfc200eabf0ee648841eb9d4fe10fa1ada7de8e38220294f4f2883e801d57e1dcc910df1cf5a2d6ca0813e2d1846bf003f531582bb70) (s 1 49 20 0x324cb5c3c6804ddddd434508058a504e3ec000b31553f3a600dc722edaf4010c43c96978009c9b9c5431015305bae872a08fcd172b292000000cc45f1000001d9c87ba004db5c8376a00dc722edaf41a2bef96226001731ae28db8c04e4dce2a18801b8e45db5e8690f618da6881e7091a4178c8070454a067f4))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,⟨r16,r17⟩⟩,⟨r18,⟨r19,r20⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgW {t p v z n₀ n₁ a h k e c o r j y d b Zz E:ℤ}
 (prem0:0≤E)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem24:0≤(-4)*r+b)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem50:0≤287236999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem68:0≤p+j+(-1)*d+(-1)*z)
 (prem137:0≤-5242880+40*p+(-1)*o+4*r+(-1)*j+b+(-48)*v+(-6)*Zz+(-1)*z+(-3)*n₁+4*a+12*k+e)
 (prem141:0≤-18874368+96*p+24*r+12*j+(-8)*d+3*b+(-96)*v+(-4)*z+(-16)*n₁+8*a+24*k)
 (prem142:0≤-20971520+92*p+20*r+2*j+5*b+(-48)*v+6*Zz+(-26)*n₁+12*a+22*k)
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem143:0≤4*p+(-4)*v+(-1)*Zz+(-2)*z+a+k)
 : False:=uCit (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=d) (x16:=b) (x17:=Zz) (x18:=E) prem0 prem5 prem8 prem11 prem13 prem14 prem15 prem18 prem24 prem26 prem41 prem50 prem51 prem53 prem61 prem68 prem137 prem141 prem142 prem87 prem143
theorem uCiu {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ℤ}
 (r0:0≤x18)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤-2+x0+(-1)*x7)
 (r8:0≤x10)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤(-1)*x11+x13+2*x14)
 (r11:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x15+(-12)*x2+(-2)*x17+(-1)*x3+x6+3*x8+x9)
 (r12:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x18+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r13:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x18+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r15:0≤-5+2*x0+x10+(-1)*x9)
 (r16:0≤(-3)*x13+2*x15+x6+x7)
 (r17:0≤-1048576+(-2)*x13+(-2)*x14+2*x17+x9)
 (r18:0≤-4194304+20*x1+4*x12+x16+(-24)*x2+(-1)*x3+(-2)*x5+3*x6+6*x8)
 (r19:0≤-4194304+22*x1+4*x12+2*x15+x16+(-24)*x2+(-4)*x3+(-2)*x5+4*x6+6*x8)
 (r20:0≤-6291456+28*x1+(-2)*x11+2*x13+(-2)*x15+x16+(-18)*x2+(-2)*x3+(-4)*x5+2*x6+8*x8+2*x9)
 (r21:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r22:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 14 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (b 13 (l x12) (l x13)))) (b 16 (b 15 (l x14) (l x15)) (b 17 (l x16) (b 18 (l x17) (l x18))))))
  (b 11 (b 5 (b 2 (b 1 (l (q (v 18))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (b 4 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4)))))) (b 8 (b 6 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 7 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))))) (b 9 (l (q (v 10))) (b 10 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))))))) (b 17 (b 14 (b 12 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 15))) (m (-12) (v 2))) (m (-2) (v 17))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (b 13 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 18))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 18))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))) (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6))))) (b 16 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 15))) (v 6)) (v 7))))))) (b 20 (b 18 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 17))) (v 9)))) (b 19 (l (q (a (a (a (a (a (a (a (a (k (-4194304)) (m 20 (v 1))) (m 4 (v 12))) (v 16)) (m (-24) (v 2))) (m (-1) (v 3))) (m (-2) (v 5))) (m 3 (v 6))) (m 6 (v 8))))) (l (q (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 22 (v 1))) (m 4 (v 12))) (m 2 (v 15))) (v 16)) (m (-24) (v 2))) (m (-4) (v 3))) (m (-2) (v 5))) (m 4 (v 6))) (m 6 (v 8))))))) (b 21 (l (q (a (a (a (a (a (a (a (a (a (a (a (k (-6291456)) (m 28 (v 1))) (m (-2) (v 11))) (m 2 (v 13))) (m (-2) (v 15))) (v 16)) (m (-18) (v 2))) (m (-2) (v 3))) (m (-4) (v 5))) (m 2 (v 6))) (m 8 (v 8))) (m 2 (v 9))))) (b 22 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))))))))
  (d 22 (d 21 (s 2 30 17 0xd1d614073786800e6f0d00133ebc0084db250267d7841b8c6e500000868cf4610c184515f0099f5e007378682a4106307f10884401b73e401e49e600010e18) (s 2 45 19 0xf3a961dcb04da28ad92e009b4515b25d01e752c3b96026d1456c9781b05edc5310000005c61a800000834c8c026d1456c9701368a2b64b88566059ec2800dbcf9d99404da28ad92e04da28ad92e1bce9021c918b00f5dbc3ac04da28ad92e403087724ed0000b84a1398)) (d 21 (s 2 46 19 0x79d4b0ee58154ff57a04e01368a2b64b901e752c3b9601368a2b64ba06c17b714c4000000b8c35000000834c8c01368a2b64b804da28ad92e1032ec02e9f825c5c24676e003cea58772c0aa7fabd027379d20439230b00f5dbc3ac003cea58772d00c21dc93b4000170942730) (s 2 45 18 0x79d4b0ee581368a2b64b804da28ad92e80f3a961dcb01368a2b64ba1737483dbe406c17b714c40000017186a0000020d323009b4515b25c04da28ad92e2065d805d3f01b05edc53121368a2b64b8de74810e48c5807aede1d6803087724ed0000b84a1398)))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,⟨r12,r13⟩⟩,⟨r14,⟨r15,r16⟩⟩⟩,⟨⟨r17,⟨r18,r19⟩⟩,⟨r20,⟨r21,r22⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgX {t p v z n₀ n₁ a h k e c o r j y d b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem17:0≤(-1)*o+j+2*y)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem136:0≤-4194304+20*p+4*r+b+(-24)*v+(-1)*z+(-2)*n₁+3*a+6*k)
 (prem138:0≤-4194304+22*p+4*r+2*d+b+(-24)*v+(-4)*z+(-2)*n₁+4*a+6*k)
 (prem144:0≤-6291456+28*p+(-2)*o+2*j+(-2)*d+b+(-18)*v+(-2)*z+(-4)*n₁+2*a+8*k+2*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 : False:=uCiu (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=d) (x16:=b) (x17:=Zz) (x18:=E) prem0 prem1 prem2 prem4 prem5 prem8 prem12 prem13 prem14 prem15 prem17 prem22 prem37 prem38 prem51 prem53 prem61 prem64 prem136 prem138 prem144 prem85 prem87
theorem uCiv {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤x4)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x0+(-1)*x6)
 (r5:0≤-2+x0+(-1)*x7)
 (r6:0≤x10)
 (r7:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r8:0≤(-1)*x11+x13+2*x14)
 (r9:0≤-2097152+4*x15+x18+4*x19)
 (r10:0≤x13+(-4)*x15+(-2)*x16)
 (r11:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x19+(-1)*x3+x6+3*x8+x9)
 (r12:0≤(-4)*x12+x18)
 (r13:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x20+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r14:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r15:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r16:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r17:0≤-5+2*x0+x10+(-1)*x9)
 (r18:0≤(-3)*x13+2*x16+x6+x7)
 (r19:0≤(-2)*x14+(-1)*x16+x17)
 (r20:0≤-4194304+20*x1+4*x12+x18+(-24)*x2+(-1)*x3+(-2)*x5+3*x6+6*x8)
 (r21:0≤-3145728+14*x1+x11+x13+(-1)*x16+x18+(-9)*x2+(-1)*x3+(-2)*x5+x6+4*x8)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 11 (b 5 (b 2 (b 1 (l (q (v 20))) (l (q (v 3)))) (b 3 (l (q (v 4))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 8 (b 6 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (b 7 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 9 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (b 10 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))))) (b 16 (b 13 (b 12 (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 19))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9)))) (l (q (a (m (-4) (v 12)) (v 18))))) (b 14 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 20))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (b 15 (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))))) (b 19 (b 17 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (b 18 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7)))))) (b 20 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (b 21 (l (q (a (a (a (a (a (a (a (a (k (-4194304)) (m 20 (v 1))) (m 4 (v 12))) (v 18)) (m (-24) (v 2))) (m (-1) (v 3))) (m (-2) (v 5))) (m 3 (v 6))) (m 6 (v 8))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 14 (v 1))) (v 11)) (v 13)) (m (-1) (v 16))) (v 18)) (m (-9) (v 2))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (m 4 (v 8))))))))))
  (s 0 45 22 0x26d1456c97003cea58772c04da28ad92e026d1456c9701368a2b64b8026d1456c970eb9810dfd38000017186a0000020d323001619130a9504da28ad92e01368a2b64b809b4515b25c04da28ad92e40cbb00ba7e012106a8c26c1368a2b64b80b15e28bcf1de74810e48c5807aede1d6003087724ed0000b84a1398)
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,r10⟩⟩⟩⟩,⟨⟨⟨r11,r12⟩,⟨r13,⟨r14,r15⟩⟩⟩,⟨⟨r16,⟨r17,r18⟩⟩,⟨r19,⟨r20,r21⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgY {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem17:0≤(-1)*o+j+2*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem24:0≤(-4)*r+b)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem136:0≤-4194304+20*p+4*r+b+(-24)*v+(-1)*z+(-2)*n₁+3*a+6*k)
 (prem145:0≤-3145728+14*p+o+j+(-1)*d+b+(-9)*v+(-1)*z+(-2)*n₁+a+4*k)
 : False:=uCiv (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem5 prem8 prem12 prem13 prem14 prem15 prem17 prem19 prem20 prem22 prem24 prem37 prem38 prem51 prem52 prem53 prem61 prem63 prem136 prem145
theorem uCiw {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:ℤ}
 (r0:0≤x17)
 (r1:0≤x4)
 (r2:0≤x2)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x14)
 (r5:0≤x0+(-1)*x6)
 (r6:0≤-2+x0+(-1)*x7)
 (r7:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r8:0≤x11+(-1)*x13+(-2)*x14)
 (r9:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x17+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r10:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x17+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r11:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r12:0≤(-3)*x13+2*x15+x6+x7)
 (r13:0≤-4194304+20*x1+4*x12+x16+(-21)*x2+(-1)*x3+(-1)*x5+2*x6+6*x8)
 (r14:0≤-2097152+8*x1+4*x13+x16+(-8)*x2+2*x8)
 (r15:0≤-29360128+142*x1+56*x13+14*x14+(-70)*x15+14*x16+(-77)*x2+(-42)*x3+(-2)*x5+14*x6+28*x8)
 (r16:0≤-524288+2*x1+(-1)*x11+x13+(-2)*x2+x8)
 (r17:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r18:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r19:0≤-2097152+8*x1+4*x13+2*x14+(-2)*x15+x16+(-8)*x2+2*x3+(-2)*x5+2*x8)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 13 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (l x12))) (b 15 (b 14 (l x13) (l x14)) (b 16 (l x15) (b 17 (l x16) (l x17))))))
  (b 10 (b 5 (b 2 (b 1 (l (q (v 17))) (l (q (v 4)))) (b 3 (l (q (v 2))) (b 4 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 14)))))) (b 7 (b 6 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 8 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 9 (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 17))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))))) (b 15 (b 12 (b 11 (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 17))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6)))))) (b 13 (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 15))) (v 6)) (v 7)))) (b 14 (l (q (a (a (a (a (a (a (a (a (k (-4194304)) (m 20 (v 1))) (m 4 (v 12))) (v 16)) (m (-21) (v 2))) (m (-1) (v 3))) (m (-1) (v 5))) (m 2 (v 6))) (m 6 (v 8))))) (l (q (a (a (a (a (a (k (-2097152)) (m 8 (v 1))) (m 4 (v 13))) (v 16)) (m (-8) (v 2))) (m 2 (v 8)))))))) (b 17 (b 16 (l (q (a (a (a (a (a (a (a (a (a (a (k (-29360128)) (m 142 (v 1))) (m 56 (v 13))) (m 14 (v 14))) (m (-70) (v 15))) (m 14 (v 16))) (m (-77) (v 2))) (m (-42) (v 3))) (m (-2) (v 5))) (m 14 (v 6))) (m 28 (v 8))))) (l (q (a (a (a (a (a (k (-524288)) (m 2 (v 1))) (m (-1) (v 11))) (v 13)) (m (-2) (v 2))) (v 8))))) (b 18 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 19 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (k (-2097152)) (m 8 (v 1))) (m 4 (v 13))) (m 2 (v 14))) (m (-2) (v 15))) (v 16)) (m (-8) (v 2))) (m 2 (v 3))) (m (-2) (v 5))) (m 2 (v 8))))))))))
  (d 18 (s 1 31 18 0xb26cc002170813066c867c009028a00b02305021708120ca479f01b52d73400002450336433e36a5ae601948f3e00bb0aae01aa454cb4bf8cc80f9c1a5280863b400028da0) (d 17 (s 1 48 19 0x3c87e44f9860548cca5cd8c0548cca5cd8c0b9f393ec018005d6b30914a02340e5842060548cca5cd8c108e25e8d6a4106135eafb2400000258666400000917ebf406566c98f28c4184d7abec90108e25e8d6a40548cca5cd8de4a4494c028c0a0b97522536c981df63707400d5cfabe3b0) (s 1 32 19 0x2c9b300042e1024042e10240ec8a6c40048145000a98402042e10240ca479f00b92638700000914066c867c36a5ae600ca479f0050332ca03548a98b4bf8cc807ce0d28a0218ed000051b40)))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgZ {t p v z n₀ n₁ a h k e c o r j y d b E:ℤ}
 (prem0:0≤E)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem140:0≤-4194304+20*p+4*r+b+(-21)*v+(-1)*z+(-1)*n₁+2*a+6*k)
 (prem146:0≤-2097152+8*p+4*j+b+(-8)*v+2*k)
 (prem147:0≤-29360128+142*p+56*j+14*y+(-70)*d+14*b+(-77)*v+(-42)*z+(-2)*n₁+14*a+28*k)
 (prem148:0≤-524288+2*p+(-1)*o+j+(-2)*v+k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem149:0≤-2097152+8*p+4*j+2*y+(-2)*d+b+(-8)*v+2*z+(-2)*n₁+2*k)
 : False:=uCiw (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=d) (x16:=b) (x17:=E) prem0 prem5 prem7 prem8 prem11 prem12 prem13 prem15 prem18 prem38 prem40 prem51 prem61 prem140 prem146 prem147 prem148 prem85 prem87 prem149
theorem uCix {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x0+(-1)*x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x14)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤-2+x0+(-1)*x7)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤(-1)*x11+x13+2*x14)
 (r12:0≤x11+(-1)*x13+(-2)*x14)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r15:(0≤-1790421375+x0+66*x2+2770*x20+3288*x3+2770*x4+2770*x5∨0≤292099999999+(-1000000)*x0+1153087*x2+81240*x3+(-2438450)*x4+(-1219161)*x5))
 (r16:0≤282975999999+(-1000000)*x0+1126357*x2+(-126)*x20+109203*x3+(-2280921)*x4+(-1140374)*x5)
 (r17:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x20+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r18:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r19:0≤295621999999+(-1000000)*x0+1147673*x2+(-22780)*x20+72576*x3+(-2478426)*x4+(-1239127)*x5)
 (r20:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x20+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r22:0≤-5+2*x0+x10+(-1)*x9)
 (r23:0≤(-3)*x13+2*x16+x6+x7)
 (r24:0≤(-2)*x14+(-1)*x16+x17)
 (r25:0≤-3145728+60*x1+(-3)*x11+6*x16+(-72)*x2+(-18)*x19+(-4)*x5+4*x6+18*x8+3*x9)
 (r26:0≤-5242880+40*x1+(-1)*x11+4*x12+(-1)*x13+x18+(-48)*x2+(-6)*x19+(-1)*x3+(-3)*x5+4*x6+12*x8+x9)
 (r27:0≤-4194304+30*x1+4*x12+x16+x18+(-36)*x2+(-4)*x19+(-1)*x3+(-2)*x5+3*x6+9*x8)
 (r28:0≤-4194304+20*x1+4*x12+x18+(-21)*x2+(-1)*x3+(-1)*x5+2*x6+6*x8)
 (r29:0≤-2097152+8*x1+4*x13+x18+(-8)*x2+2*x8)
 (r30:0≤-7864320+51*x1+7*x12+x13+2*x16+2*x18+(-42)*x2+(-2)*x3+(-15)*x5+3*x6+11*x8)
 (r31:0≤-29360128+142*x1+56*x13+14*x14+(-70)*x16+14*x18+(-77)*x2+(-42)*x3+(-2)*x5+14*x6+28*x8)
 (r32:0≤-7340032+74*x1+14*x12+10*x13+(-12)*x14+12*x15+(-12)*x16+(-55)*x2+(-8)*x19+(-12)*x3+(-18)*x5+6*x6+14*x8)
 (r33:0≤-7864320+22*x1+15*x12+13*x13+(-13)*x14+14*x15+(-12)*x16+(-15)*x2+4*x19+2*x3+(-6)*x5+3*x6+5*x8)
 (r34:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r35:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r36:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 18 (b 9 (b 4 (b 2 (b 1 (l (q (v 20))) (l (q (a (v 0) (m (-1) (v 3)))))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (b 8 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6))))))))) (b 13 (b 11 (b 10 (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 12 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 15 (b 14 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5)))))) (b 16 (l (o (q (a (a (a (a (a (a (k (-1790421375)) (v 0)) (m 66 (v 2))) (m 2770 (v 20))) (m 3288 (v 3))) (m 2770 (v 4))) (m 2770 (v 5)))) (q (a (a (a (a (a (k 292099999999) (m (-1000000) (v 0))) (m 1153087 (v 2))) (m 81240 (v 3))) (m (-2438450) (v 4))) (m (-1219161) (v 5)))))) (b 17 (l (q (a (a (a (a (a (a (k 282975999999) (m (-1000000) (v 0))) (m 1126357 (v 2))) (m (-126) (v 20))) (m 109203 (v 3))) (m (-2280921) (v 4))) (m (-1140374) (v 5))))) (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 20))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5)))))))))) (b 27 (b 22 (b 20 (b 19 (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))) (l (q (a (a (a (a (a (a (k 295621999999) (m (-1000000) (v 0))) (m 1147673 (v 2))) (m (-22780) (v 20))) (m 72576 (v 3))) (m (-2478426) (v 4))) (m (-1239127) (v 5)))))) (b 21 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 20))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))))) (b 24 (b 23 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7))))) (b 25 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (b 26 (l (q (a (a (a (a (a (a (a (a (a (k (-3145728)) (m 60 (v 1))) (m (-3) (v 11))) (m 6 (v 16))) (m (-72) (v 2))) (m (-18) (v 19))) (m (-4) (v 5))) (m 4 (v 6))) (m 18 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-5242880)) (m 40 (v 1))) (m (-1) (v 11))) (m 4 (v 12))) (m (-1) (v 13))) (v 18)) (m (-48) (v 2))) (m (-6) (v 19))) (m (-1) (v 3))) (m (-3) (v 5))) (m 4 (v 6))) (m 12 (v 8))) (v 9)))))))) (b 32 (b 29 (b 28 (l (q (a (a (a (a (a (a (a (a (a (a (k (-4194304)) (m 30 (v 1))) (m 4 (v 12))) (v 16)) (v 18)) (m (-36) (v 2))) (m (-4) (v 19))) (m (-1) (v 3))) (m (-2) (v 5))) (m 3 (v 6))) (m 9 (v 8))))) (l (q (a (a (a (a (a (a (a (a (k (-4194304)) (m 20 (v 1))) (m 4 (v 12))) (v 18)) (m (-21) (v 2))) (m (-1) (v 3))) (m (-1) (v 5))) (m 2 (v 6))) (m 6 (v 8)))))) (b 30 (l (q (a (a (a (a (a (k (-2097152)) (m 8 (v 1))) (m 4 (v 13))) (v 18)) (m (-8) (v 2))) (m 2 (v 8))))) (b 31 (l (q (a (a (a (a (a (a (a (a (a (a (k (-7864320)) (m 51 (v 1))) (m 7 (v 12))) (v 13)) (m 2 (v 16))) (m 2 (v 18))) (m (-42) (v 2))) (m (-2) (v 3))) (m (-15) (v 5))) (m 3 (v 6))) (m 11 (v 8))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-29360128)) (m 142 (v 1))) (m 56 (v 13))) (m 14 (v 14))) (m (-70) (v 16))) (m 14 (v 18))) (m (-77) (v 2))) (m (-42) (v 3))) (m (-2) (v 5))) (m 14 (v 6))) (m 28 (v 8)))))))) (b 34 (b 33 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-7340032)) (m 74 (v 1))) (m 14 (v 12))) (m 10 (v 13))) (m (-12) (v 14))) (m 12 (v 15))) (m (-12) (v 16))) (m (-55) (v 2))) (m (-8) (v 19))) (m (-12) (v 3))) (m (-18) (v 5))) (m 6 (v 6))) (m 14 (v 8))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-7864320)) (m 22 (v 1))) (m 15 (v 12))) (m 13 (v 13))) (m (-13) (v 14))) (m 14 (v 15))) (m (-12) (v 16))) (m (-15) (v 2))) (m 4 (v 19))) (m 2 (v 3))) (m (-6) (v 5))) (m 3 (v 6))) (m 5 (v 8)))))) (b 35 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 36 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6))))))))))))
  (d 36 (d 35 (s 2 57 19 0x442122cdbf4b6405a94cb78f0c6200c696251e9798010657922373d803b88d34d6e665405a94cb78f0c663293b128eb89c9105637bfae9cba8000013f038b2440000258a6209e609e846413a55aa4158defeba72e80ca4ec4a3ae272023a9b3bbb9a24819f03ca1758620f078cf083e26600001764054c52e6e64ae2822e00c401c5025af8dab0) (d 15 (s 3 49 20 0x5a65c23ae088048e9c3636400123a70d8d90001ceb19957001702e23a99000facf4c9cfb4220dd5ebb2200b4cb8475c1005a06893a324800002b49150c0000b1fc730205b24343c3d21c27fe723a980441babd764400071079aa31014108a9b559082a71a0cd97804ebb33d77d652058afa375220164f5eb8321) (d 34 (s 2 60 21 0x7493509639a598082298c604d7b980146159af1dc1010048db710757b40011f68090af676003f9eb0cef75f00008b6df48571cf20048769435bf201141701ee4e745e10ac02941f1a0832000002f9cc1de30000005d0bb072a304754b9e4e8238106498c57f0b07c02b00a507c6820c01496d64707e94cc08a972468e379edb961080e8c07e6283f30d27e4a6d40007fd458b974eed00049ab10f6bda0) (s 3 55 21 0x5a58d7e3636a006d47bfe463a2002ec29546b370002ec29546b37000040e9851338001dc60c270e800041b51f56016b44ed2f8cac6b80023b4f7f13199006380328737d5600000494ba880400001802b342083a733a98604c10da8f7fc8c744055ff47390139404ed2f8cac6b8002d8ddff6daa99ca0b82c66e8b001c746907774d859919d7abd0381000093bc7fa200)))) (d 34 (d 35 (s 2 61 20 0x83f0f3c241dd0c00697b604417db8005700ccab879ba0001f9111e1d6dc0005f3384ec8a068009a3b08a5a5b5401f6718c9f7ba7dc01a5ed81105f6e21947c04cf9fb70c88253d2d4620c33800000c4819ef500000011afa4745c304f164cc342cccd2094f4b518830cc0651f0133e7edc30121fe5858f173dc0d34beb933086987a3f8b638315584addb1cbdf006cde4000c5dc929f0dc0) (s 2 59 21 0x4bf01dd15651180a4ea199250221003397ae77d0c38000c7a14a8e643e0027721e24a8480011d1cbb60dd7100c05b6599a85e880342777be8dff90d5f251afbc0ea50d5e2dce8b9db4400000764ae254cc00001d6e2a47e8031d280682d0485097e03ba2aca2306af16e745ceda006af928d7de075205a8041c1aac5b5e72446d82369960080b79fc3286e569521914f9f37d900010a287d3eb00)) (d 35 (s 2 65 21 0xb1208240aef68e8007e75af4c98827000717d6e25672b540004a94aaafd326000077eec7c9cb23d000d5c8e6716e190802798025be68f3c5801f9d6bd326209c420e24edd58704cd90a648f3e30d496bb000001b3597487c0400001145ed67450406a4bb0613611799007e75af4c9882701547942bae41afe4041c49dbab0e099b00bac3110c7ac66940822085abe34d8f8500cf92ac8939d449d79eb71405b7b6e4000813beb29b6b00) (d 15 (s 3 44 19 0x44c1af30b40014f452a61054ccbe77c8044c1af30b311306bcc2c00b759d32c810abe435f9b80000078b6d400005486f12089835e616126acf28b6300b759d32c8001dcb658408213b7b134408bf80010d400996f5618c00108348a3c088b31e4fec1051c3186cf1) (s 3 57 22 0x4769efe2633200eb558fb8f8a50075aac7dc7c528008c47bfd41a50002311eff506940000c2bc8f39a8001654891d4ae0000c51f5e02043f011da7bf898cc802205bc4a30b82104aa025e569dfd800000dbe2f9804000012020671820af59afc920e410c7a097c7c70c0101fdd5ab03abc0440b78946170400d0138fc6f32e99788a214d2e8400555d3b1665e88532d361c0dc2a040001bb357ee600)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,⟨r30,r31⟩⟩⟩,⟨⟨r32,r33⟩,⟨r34,⟨r35,r36⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDga {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem30:(0≤-1790421375+t+66*v+2770*E+3288*z+2770*n₀+2770*n₁∨0≤292099999999+(-1000000)*t+1153087*v+81240*z+(-2438450)*n₀+(-1219161)*n₁))
 (prem35:0≤282975999999+(-1000000)*t+1126357*v+(-126)*E+109203*z+(-2280921)*n₀+(-1140374)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem40:0≤295621999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem65:0≤-3145728+60*p+(-3)*o+6*d+(-72)*v+(-18)*Zz+(-4)*n₁+4*a+18*k+3*e)
 (prem137:0≤-5242880+40*p+(-1)*o+4*r+(-1)*j+b+(-48)*v+(-6)*Zz+(-1)*z+(-3)*n₁+4*a+12*k+e)
 (prem139:0≤-4194304+30*p+4*r+d+b+(-36)*v+(-4)*Zz+(-1)*z+(-2)*n₁+3*a+9*k)
 (prem140:0≤-4194304+20*p+4*r+b+(-21)*v+(-1)*z+(-1)*n₁+2*a+6*k)
 (prem146:0≤-2097152+8*p+4*j+b+(-8)*v+2*k)
 (prem150:0≤-7864320+51*p+7*r+j+2*d+2*b+(-42)*v+(-2)*z+(-15)*n₁+3*a+11*k)
 (prem147:0≤-29360128+142*p+56*j+14*y+(-70)*d+14*b+(-77)*v+(-42)*z+(-2)*n₁+14*a+28*k)
 (prem151:0≤-7340032+74*p+14*r+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*Zz+(-12)*z+(-18)*n₁+6*a+14*k)
 (prem152:0≤-7864320+22*p+15*r+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*Zz+2*z+(-6)*n₁+3*a+5*k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCix (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem2 prem4 prem5 prem6 prem7 prem8 prem11 prem12 prem13 prem15 prem17 prem18 prem20 prem26 prem30 prem35 prem37 prem38 prem40 prem41 prem51 prem53 prem61 prem63 prem65 prem137 prem139 prem140 prem146 prem150 prem147 prem151 prem152 prem85 prem87 prem88
theorem uCiy {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r10:0≤(-1)*x11+x13+2*x14)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x18+4*x19)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x20+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r16:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r17:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r18:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r19:0≤-5+2*x0+x10+(-1)*x9)
 (r20:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r21:0≤(-2)*x14+(-1)*x16+x17)
 (r22:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r23:0≤6*x1+2*x14+2*x15+2*x16+(-4)*x2+(-2)*x19+(-1)*x3+(-2)*x5+x6+x8)
 (r24:0≤-3145728+13*x1+(-3)*x11+(-2)*x12+(-12)*x2+(-1)*x6+4*x8+3*x9)
 (r25:0≤-3145727+13*x1+(-3)*x11+2*x12+(-12)*x2+x6+3*x8+3*x9)
 (r26:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r27:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 14 (b 7 (b 3 (b 1 (l (q (v 20))) (b 2 (l (q (v 3))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 5 (b 4 (l (q (v 4))) (l (q (v 5)))) (b 6 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 10 (b 8 (l (q (v 10))) (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 12 (b 11 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))))) (b 21 (b 17 (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 16 (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 20))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))) (b 19 (b 18 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6)))))) (b 20 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7)))))))) (b 24 (b 22 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (b 23 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (m 6 (v 1)) (m 2 (v 14))) (m 2 (v 15))) (m 2 (v 16))) (m (-4) (v 2))) (m (-2) (v 19))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (v 8)))))) (b 26 (b 25 (l (q (a (a (a (a (a (a (a (k (-3145728)) (m 13 (v 1))) (m (-3) (v 11))) (m (-2) (v 12))) (m (-12) (v 2))) (m (-1) (v 6))) (m 4 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (k (-3145727)) (m 13 (v 1))) (m (-3) (v 11))) (m 2 (v 12))) (m (-12) (v 2))) (v 6)) (m 3 (v 8))) (m 3 (v 9)))))) (b 27 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))))))))
  (d 27 (s 2 26 18 0x69e1540a968804094605032e30d6ea3428197100000a00b1d20140cb80281970140cb88d6204d08a2b835e0fc001547e2280e0104f50c0001428) (d 26 (s 3 27 17 0x104e460028441006b95603be720077ce41077ce48000010006c35003be72425aa0b04b5416038857855ac9416f799800ef9c800b9b600002040) (s 2 29 20 0x63008e0e246c1421b54c01261d000930e8004350740018db3204350750000080804248801261d04086a0e80b0c67a15b5628412e66114c80b400251de043128b00018db320009000)))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgb {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k)
 (prem156:0≤-3145728+13*p+(-3)*o+(-2)*r+(-12)*v+(-1)*a+4*k+3*e)
 (prem157:0≤-3145727+13*p+(-3)*o+2*r+(-12)*v+a+3*k+3*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 : False:=uCiy (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem4 prem5 prem6 prem8 prem12 prem14 prem15 prem16 prem17 prem18 prem19 prem20 prem21 prem37 prem38 prem51 prem52 prem53 prem60 prem63 prem64 prem154 prem156 prem157 prem85 prem86
theorem uCiz {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x5)
 (r5:0≤x2)
 (r6:0≤(-1)*x1+x4+x5)
 (r7:0≤x15)
 (r8:0≤x0+(-1)*x6)
 (r9:0≤x10)
 (r10:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r11:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r12:0≤(-1)*x11+x13+2*x14)
 (r13:0≤x11+(-1)*x13+(-2)*x14)
 (r14:0≤-2097152+4*x15+x18+4*x19)
 (r15:0≤x13+(-4)*x15+(-2)*x16)
 (r16:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r17:0≤-1048576+10*x1+(-1)*x11+(-1)*x13+2*x16+(-12)*x2+(-2)*x19+(-1)*x3+x6+3*x8+x9)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r20:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x20+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r22:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r23:0≤-5+2*x0+x10+(-1)*x9)
 (r24:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r25:0≤(-2)*x14+(-1)*x16+x17)
 (r26:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r27:0≤6*x1+2*x14+2*x15+2*x16+(-4)*x2+(-2)*x19+(-1)*x3+(-2)*x5+x6+x8)
 (r28:0≤-3145728+13*x1+(-3)*x11+(-2)*x12+(-12)*x2+(-1)*x6+4*x8+3*x9)
 (r29:0≤-3145727+13*x1+(-3)*x11+2*x12+(-12)*x2+x6+3*x8+3*x9)
 (r30:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r31:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r32:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 20))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 5))) (l (q (v 2)))) (b 7 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15)))))) (b 12 (b 10 (b 9 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (v 10)))) (b 11 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 14 (b 13 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 15 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (m 2 (v 16))) (m (-12) (v 2))) (m (-2) (v 19))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))) (b 19 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 20))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))))) (b 28 (b 26 (b 25 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17))))) (b 27 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (m 6 (v 1)) (m 2 (v 14))) (m 2 (v 15))) (m 2 (v 16))) (m (-4) (v 2))) (m (-2) (v 19))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (v 8)))))) (b 30 (b 29 (l (q (a (a (a (a (a (a (a (k (-3145728)) (m 13 (v 1))) (m (-3) (v 11))) (m (-2) (v 12))) (m (-12) (v 2))) (m (-1) (v 6))) (m 4 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (k (-3145727)) (m 13 (v 1))) (m (-3) (v 11))) (m 2 (v 12))) (m (-12) (v 2))) (v 6)) (m 3 (v 8))) (m 3 (v 9)))))) (b 31 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (b 32 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6))))))))))))
  (d 31 (s 2 30 17 0x1f7b81d0325f3600ec1c0814832a8c32912850a41954800002810114f980520caa00a419540520caa235aa9f1426dc621d734f904037630086ee7f04170b5a1) (d 32 (d 30 (s 2 29 20 0x4158540d26eb4421b54c01261d00051b62c8146d8b8082b0aa0000102008491003519b50082b0a8082b0aa2b6ac50119fdd401b8f73b4c80b410251de043128b000a36c5a0009000) (s 2 27 20 0x50fdc838fd5f42093d0048fd80091fb000c0ccc006329480c0ccd00000860421b80123f6101819980bb76985788b8414503cd3688c0056ae8304ad70006329481e4e80)) (d 30 (s 2 29 20 0x4158540d26eb4421b54c01261d00051b62c8146d8b8082b0aa0000102008491003519b50082b0a8082b0aa2b6ac50119fdd401b8f73b4c80b410251de043128b000a36c5a0009000) (s 2 27 19 0xd05c7045fae48436a9808ee9f81261d0024c3a0855cc68024c3a40000104010922824c3a204dabca56d58a41261d00042488a5bbc9204a3bc21aa69d0002400))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,⟨r31,r32⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgc {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k)
 (prem156:0≤-3145728+13*p+(-3)*o+(-2)*r+(-12)*v+(-1)*a+4*k+3*e)
 (prem157:0≤-3145727+13*p+(-3)*o+2*r+(-12)*v+a+3*k+3*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCiz (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem4 prem5 prem6 prem7 prem8 prem10 prem12 prem14 prem15 prem16 prem17 prem18 prem19 prem20 prem21 prem22 prem26 prem38 prem41 prem51 prem52 prem53 prem60 prem63 prem64 prem154 prem156 prem157 prem85 prem86 prem88
theorem uCi0 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:ℤ}
 (r0:0≤x3)
 (r1:0≤x4)
 (r2:0≤(-1)*x1+x4+x5)
 (r3:0≤x13)
 (r4:0≤x0+(-1)*x6)
 (r5:0≤-2+x0+(-1)*x7)
 (r6:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r7:0≤x11+(-1)*x12+(-2)*x13)
 (r8:0≤-2097152+4*x14+x16+4*x17)
 (r9:0≤x12+(-4)*x14+(-2)*x15)
 (r10:0≤-1048576+10*x1+(-1)*x11+(-1)*x12+2*x15+(-12)*x2+(-2)*x17+(-1)*x3+x6+3*x8+x9)
 (r11:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r12:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r13:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r14:0≤-5+2*x0+x10+(-1)*x9)
 (r15:0≤(-3)*x12+2*x15+x6+x7)
 (r16:0≤6*x1+2*x13+2*x14+2*x15+(-4)*x2+(-2)*x17+(-1)*x3+(-2)*x5+x6+x8)
 (r17:0≤-3145728+13*x1+(-1)*x11+(-2)*x13+2*x14+(-12)*x2+(-1)*x6+4*x8+2*x9)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 13 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (l x12))) (b 15 (b 14 (l x13) (l x14)) (b 16 (l x15) (b 17 (l x16) (l x17))))))
  (b 9 (b 4 (b 2 (b 1 (l (q (v 3))) (l (q (v 4)))) (b 3 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 13))))) (b 6 (b 5 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 7 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 8 (l (q (a (a (v 11) (m (-1) (v 12))) (m (-2) (v 13))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 14))) (v 16)) (m 4 (v 17))))))))) (b 13 (b 11 (b 10 (l (q (a (a (v 12) (m (-4) (v 14))) (m (-2) (v 15))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m 2 (v 15))) (m (-12) (v 2))) (m (-2) (v 17))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))) (b 12 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))) (b 15 (b 14 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 16 (l (q (a (a (a (m (-3) (v 12)) (m 2 (v 15))) (v 6)) (v 7)))) (b 17 (l (q (a (a (a (a (a (a (a (a (a (m 6 (v 1)) (m 2 (v 13))) (m 2 (v 14))) (m 2 (v 15))) (m (-4) (v 2))) (m (-2) (v 17))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (v 8)))) (l (q (a (a (a (a (a (a (a (a (k (-3145728)) (m 13 (v 1))) (m (-1) (v 11))) (m (-2) (v 13))) (m 2 (v 14))) (m (-12) (v 2))) (m (-1) (v 6))) (m 4 (v 8))) (m 2 (v 9))))))))))
  (s 0 32 18 0x613330c0c26661802f1a2f80c565334062b299a000006490003d35b002fed1c0f47f62c062b299a064320282502f99c02f1a2f803099986005fda3899bf3f44692c9fe00310d802)
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgd {t p v z n₀ n₁ a h k e c o j y u d b Zz:ℤ}
 (prem1:0≤z)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k)
 (prem158:0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*k+2*e)
 : False:=uCi0 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=j) (x13:=y) (x14:=u) (x15:=d) (x16:=b) (x17:=Zz) prem1 prem5 prem8 prem11 prem12 prem13 prem15 prem18 prem19 prem20 prem22 prem25 prem26 prem51 prem53 prem61 prem154 prem158
theorem uCi1 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:ℤ}
 (r0:0≤x3)
 (r1:0≤x4)
 (r2:0≤(-1)*x1+x4+x5)
 (r3:0≤x13)
 (r4:0≤x0+(-1)*x6)
 (r5:0≤-2+x0+(-1)*x7)
 (r6:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r7:0≤x11+(-1)*x12+(-2)*x13)
 (r8:0≤-2097152+4*x14+x16+4*x17)
 (r9:0≤x12+(-4)*x14+(-2)*x15)
 (r10:0≤-1048576+10*x1+(-1)*x11+(-1)*x12+2*x15+(-12)*x2+(-2)*x17+(-1)*x3+x6+3*x8+x9)
 (r11:0≤316483000+(-1000)*x0+1197*x2+(-2600)*x4+(-1300)*x5)
 (r12:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r13:0≤-4+x0+4*x10+(-1)*x16+(-1)*x6)
 (r14:0≤-5+2*x0+x10+(-1)*x9)
 (r15:0≤(-3)*x12+2*x15+x6+x7)
 (r16:0≤6*x1+2*x13+2*x14+2*x15+(-4)*x2+(-2)*x17+(-1)*x3+(-2)*x5+x6+x8)
 (r17:0≤-3145728+13*x1+(-1)*x11+(-2)*x13+2*x14+(-12)*x2+(-1)*x6+4*x8+2*x9)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 13 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (l x12))) (b 15 (b 14 (l x13) (l x14)) (b 16 (l x15) (b 17 (l x16) (l x17))))))
  (b 9 (b 4 (b 2 (b 1 (l (q (v 3))) (l (q (v 4)))) (b 3 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 13))))) (b 6 (b 5 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 7 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 8 (l (q (a (a (v 11) (m (-1) (v 12))) (m (-2) (v 13))))) (l (q (a (a (a (k (-2097152)) (m 4 (v 14))) (v 16)) (m 4 (v 17))))))))) (b 13 (b 11 (b 10 (l (q (a (a (v 12) (m (-4) (v 14))) (m (-2) (v 15))))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m 2 (v 15))) (m (-12) (v 2))) (m (-2) (v 17))) (m (-1) (v 3))) (v 6)) (m 3 (v 8))) (v 9))))) (b 12 (l (q (a (a (a (a (k 316483000) (m (-1000) (v 0))) (m 1197 (v 2))) (m (-2600) (v 4))) (m (-1300) (v 5))))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))) (b 15 (b 14 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 16))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 16 (l (q (a (a (a (m (-3) (v 12)) (m 2 (v 15))) (v 6)) (v 7)))) (b 17 (l (q (a (a (a (a (a (a (a (a (a (m 6 (v 1)) (m 2 (v 13))) (m 2 (v 14))) (m 2 (v 15))) (m (-4) (v 2))) (m (-2) (v 17))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (v 8)))) (l (q (a (a (a (a (a (a (a (a (k (-3145728)) (m 13 (v 1))) (m (-1) (v 11))) (m (-2) (v 13))) (m 2 (v 14))) (m (-12) (v 2))) (m (-1) (v 6))) (m 4 (v 8))) (m 2 (v 9))))))))))
  (s 0 32 18 0x613330c0c26661802f1a2f80c565334062b299a000006490003d35b002fed1c0f47f62c062b299a064320282502f99c02f1a2f803099986005fda3899bf3f44692c9fe00310d802)
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDge {t p v z n₀ n₁ a h k e c o j y u d b Zz:ℤ}
 (prem1:0≤z)
 (prem5:0≤n₀)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e)
 (prem25:0≤316483000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k)
 (prem158:0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*k+2*e)
 : False:=uCi1 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=j) (x13:=y) (x14:=u) (x15:=d) (x16:=b) (x17:=Zz) prem1 prem5 prem8 prem11 prem12 prem13 prem15 prem18 prem19 prem20 prem22 prem25 prem26 prem51 prem53 prem61 prem154 prem158
theorem uCi2 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:ℤ}
 (r0:0≤x4)
 (r1:0≤x5)
 (r2:0≤x2)
 (r3:0≤(-1)*x1+x4+x5)
 (r4:0≤x0+(-1)*x6)
 (r5:0≤-2+x0+(-1)*x7)
 (r6:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r7:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r8:0≤x11+(-1)*x13+(-2)*x14)
 (r9:0≤-2097152+4*x15+x17+4*x18)
 (r10:0≤x13+(-4)*x15+(-2)*x16)
 (r11:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r12:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r13:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r14:0≤-4+x0+4*x10+(-1)*x17+(-1)*x6)
 (r15:0≤-5+2*x0+x10+(-1)*x9)
 (r16:0≤(-3)*x13+2*x16+x6+x7)
 (r17:0≤6*x1+2*x14+2*x15+2*x16+(-4)*x2+(-2)*x18+(-1)*x3+(-2)*x5+x6+x8)
 (r18:0≤-1048576+23*x1+(-1)*x11+(-2)*x12+3*x13+4*x14+4*x15+2*x16+(-10)*x2+(-4)*x18+(-2)*x3+(-15)*x5+3*x8+x9)
 : False := by
 exact Gap74.uci (b 9 (b 4 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (l x3))) (b 6 (b 5 (l x4) (l x5)) (b 7 (l x6) (b 8 (l x7) (l x8))))) (b 14 (b 11 (b 10 (l x9) (l x10)) (b 12 (l x11) (b 13 (l x12) (l x13)))) (b 16 (b 15 (l x14) (l x15)) (b 17 (l x16) (b 18 (l x17) (l x18))))))
  (b 9 (b 4 (b 2 (b 1 (l (q (v 4))) (l (q (v 5)))) (b 3 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))))) (b 6 (b 5 (l (q (a (v 0) (m (-1) (v 6))))) (l (q (a (a (k (-2)) (v 0)) (m (-1) (v 7)))))) (b 7 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (b 8 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))))) (b 14 (b 11 (b 10 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 17)) (m 4 (v 18))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 12 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 13 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5)))))))) (b 16 (b 15 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 17))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 17 (l (q (a (a (a (m (-3) (v 13)) (m 2 (v 16))) (v 6)) (v 7)))) (b 18 (l (q (a (a (a (a (a (a (a (a (a (m 6 (v 1)) (m 2 (v 14))) (m 2 (v 15))) (m 2 (v 16))) (m (-4) (v 2))) (m (-2) (v 18))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (v 8)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 23 (v 1))) (m (-1) (v 11))) (m (-2) (v 12))) (m 3 (v 13))) (m 4 (v 14))) (m 4 (v 15))) (m 2 (v 16))) (m (-10) (v 2))) (m (-4) (v 18))) (m (-2) (v 3))) (m (-15) (v 5))) (m 3 (v 8))) (v 9)))))))))
  (s 0 42 19 0xf75b055c003dd6c157000f75b055c003dd6c1570017308880a00000046fee8000001805307bad82ae002e6111014005cc22202802e6111014003dd6c157005cc222028003dd6c1570007bad82ae08745c6ee500304463781b03b382e86802d35592f5e)
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,⟨r12,r13⟩⟩⟩,⟨⟨r14,r15⟩,⟨r16,⟨r17,r18⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgf {t p v z n₀ n₁ a h k e c o r j y u d b Zz:ℤ}
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem12:0≤t+(-1)*a)
 (prem13:0≤-2+t+(-1)*h)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem61:0≤(-3)*j+2*d+a+h)
 (prem154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k)
 (prem159:0≤-1048576+23*p+(-1)*o+(-2)*r+3*j+4*y+4*u+2*d+(-10)*v+(-4)*Zz+(-2)*z+(-15)*n₁+3*k+e)
 : False:=uCi2 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=b) (x18:=Zz) prem5 prem6 prem7 prem8 prem12 prem13 prem15 prem16 prem18 prem19 prem20 prem21 prem26 prem27 prem51 prem53 prem61 prem154 prem159
theorem uCi3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x14)
 (r7:0≤x0+(-1)*x6)
 (r8:0≤x10)
 (r9:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r10:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x18+4*x19)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r16:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r17:0≤281987999999+(-1000000)*x0+1101832*x2+(-128)*x20+109671*x3+(-2244772)*x4+(-1122289)*x5)
 (r18:0≤283145999999+(-1000000)*x0+1125920*x2+(-117)*x20+108072*x3+(-2284487)*x4+(-1142110)*x5)
 (r19:0≤293473999999+(-1000000)*x0+1122903*x2+(-31034)*x20+74742*x3+(-2434298)*x4+(-1217079)*x5)
 (r20:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x20+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r21:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r22:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r23:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r24:0≤(-2)*x14+(-1)*x16+x17)
 (r25:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r26:0≤-29360017+148*x1+(-28)*x11+(-8)*x12+(-20)*x13+37*x14+37*x15+40*x16+(-168)*x2+(-20)*x19+(-8)*x3+20*x6+46*x8+28*x9)
 (r27:0≤-2097152+10*x1+(-2)*x11+(-8)*x2+(-1)*x3+(-1)*x5+x6+2*x8+2*x9)
 (r28:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r29:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r30:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r31:0≤-1048573+5*x1+(-1)*x11+(-1)*x13+x14+x15+2*x16+(-4)*x2+(-1)*x3+(-1)*x5+x6+x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (v 20))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 6 (b 5 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 7 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 12 (b 10 (b 9 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8)))))) (b 11 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))) (b 14 (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (a (k 281987999999) (m (-1000000) (v 0))) (m 1101832 (v 2))) (m (-128) (v 20))) (m 109671 (v 3))) (m (-2244772) (v 4))) (m (-1122289) (v 5)))))) (b 19 (l (q (a (a (a (a (a (a (k 283145999999) (m (-1000000) (v 0))) (m 1125920 (v 2))) (m (-117) (v 20))) (m 108072 (v 3))) (m (-2284487) (v 4))) (m (-1142110) (v 5))))) (l (q (a (a (a (a (a (a (k 293473999999) (m (-1000000) (v 0))) (m 1122903 (v 2))) (m (-31034) (v 20))) (m 74742 (v 3))) (m (-2434298) (v 4))) (m (-1217079) (v 5))))))) (b 22 (b 21 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 20))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))) (b 23 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7)))))))) (b 28 (b 26 (b 25 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9))))) (b 27 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-29360017)) (m 148 (v 1))) (m (-28) (v 11))) (m (-8) (v 12))) (m (-20) (v 13))) (m 37 (v 14))) (m 37 (v 15))) (m 40 (v 16))) (m (-168) (v 2))) (m (-20) (v 19))) (m (-8) (v 3))) (m 20 (v 6))) (m 46 (v 8))) (m 28 (v 9))))) (l (q (a (a (a (a (a (a (a (a (k (-2097152)) (m 10 (v 1))) (m (-2) (v 11))) (m (-8) (v 2))) (m (-1) (v 3))) (m (-1) (v 5))) (v 6)) (m 2 (v 8))) (m 2 (v 9))))))) (b 30 (b 29 (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9)))))) (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9))))))) (b 31 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048573)) (m 5 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (v 14)) (v 15)) (m 2 (v 16))) (m (-4) (v 2))) (m (-1) (v 3))) (m (-1) (v 5))) (v 6)) (v 8)) (v 9)))))))))
  (d 29 (d 28 (s 2 30 20 0x767910883ef38004b79300024e71208de6f340b8835300000a0812738800a1156d00b8835011bcde64bfe6b202471778053152f006bc9682dd7a3800e8c9e027c9f68008de6f340014000) (s 3 31 19 0x679208415345040d09a5580548f20000ecbb80127ea6083b2ee07000008000765dc0014581d082c632800813469058269da44713550ca47a1200cf54701071a3b801d977000035b021)) (d 30 (d 28 (s 2 47 20 0x2a2dc3161e42edd689bf6c01480ceae2400030344cab9204247e96be6203c415fd6744000004a747c000002dd5ae7030344cab9000c0d132ae40007882bface804247e96be61213953e0d4a033624fcc0c4035a4c364170c09b4c58667008818b9cfef0e36e2b22bbf01091fa5af988047d3048a64) (s 3 52 20 0xd14a5aa9b02108e1b818911a81bb938024463801848fdebb000008a07dc488a005644e9ad56401f36a180001a107cda8600006c0000047eb718000000493cdaa20841f22045bd104d2b38a5545006b998a76ef2828eb2efd19ce10beea17022e50129cdd493e780a061666244d200abb08fa5dfe0833b21aa32b8200023f5b8c000)) (d 28 (s 3 29 19 0x19e48286b02d500a91e4000765dd028b03a4093f53a000010003b2ee003b2ee00093f53014581d126c63ac0ec373e03dd4023291e8480cf547041c68ee014581d000d6c09) (s 3 37 20 0xa7ccb5e083a7fb44e0665e9271003a149c80007e910000278d5000069717a3420d2e2f46900000842280888633001cc7c05e20695b68d006ab0209412f697c60429d14b2201c1b5178092f562f00046fb4bb01e99374b840006b5a00))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,r15⟩⟩⟩⟩,⟨⟨⟨⟨r16,r17⟩,⟨r18,r19⟩⟩,⟨⟨r20,r21⟩,⟨r22,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨r30,r31⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgg {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem34:0≤281987999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁)
 (prem36:0≤283145999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*n₁)
 (prem41:0≤293473999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem112:0≤-29360017+148*p+(-28)*o+(-8)*r+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*Zz+(-8)*z+20*a+46*k+28*e)
 (prem113:0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*n₁+a+2*k+2*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem114:0≤-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*n₁+a+k+e)
 : False:=uCi3 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem4 prem5 prem7 prem8 prem11 prem12 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem26 prem27 prem34 prem36 prem41 prem42 prem51 prem52 prem60 prem63 prem64 prem112 prem113 prem85 prem86 prem87 prem114
theorem uCi4 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤-1+(-2)*x11+x6+x7)
 (r2:0≤x4)
 (r3:0≤x2)
 (r4:0≤(-1)*x1+x4+x5)
 (r5:0≤x14)
 (r6:0≤x0+(-1)*x6)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r10:0≤(-1)*x11+x13+2*x14)
 (r11:0≤x11+(-1)*x13+(-2)*x14)
 (r12:0≤-2097152+4*x15+x18+4*x19)
 (r13:0≤x13+(-4)*x15+(-2)*x16)
 (r14:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r15:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r16:0≤281258999999+(-1000000)*x0+1113741*x2+115585*x3+(-2231880)*x4+(-1115773)*x5)
 (r17:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x20+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r18:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r19:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r20:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r21:0≤(-2)*x14+(-1)*x16+x17)
 (r22:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r23:0≤-1572858+8*x1+(-1)*x11+x12+2*x14+2*x15+(-8)*x2+x3+(-1)*x5+2*x8+x9)
 (r24:0≤111+100*x1+4*x13+37*x14+37*x15+42*x16+(-100)*x2+(-50)*x19+(-23)*x3+23*x6+25*x8)
 (r25:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r26:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r27:0≤-1048576+7*x1+(-1)*x11+(-1)*x12+(-6)*x2+(-1)*x19+x3+(-2)*x5+2*x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 14 (b 7 (b 3 (b 1 (l (q (v 20))) (b 2 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (l (q (v 4))))) (b 5 (b 4 (l (q (v 2))) (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5))))) (b 6 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))))) (b 10 (b 8 (l (q (v 10))) (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))))) (b 12 (b 11 (l (q (a (a (m (-1) (v 11)) (v 13)) (m 2 (v 14))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 13 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))))))) (b 21 (b 17 (b 15 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 16 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (k 281258999999) (m (-1000000) (v 0))) (m 1113741 (v 2))) (m 115585 (v 3))) (m (-2231880) (v 4))) (m (-1115773) (v 5))))))) (b 19 (b 18 (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 20))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))) (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6)))))) (b 20 (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6))))) (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7)))))))) (b 24 (b 22 (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))) (b 23 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (k (-1572858)) (m 8 (v 1))) (m (-1) (v 11))) (v 12)) (m 2 (v 14))) (m 2 (v 15))) (m (-8) (v 2))) (v 3)) (m (-1) (v 5))) (m 2 (v 8))) (v 9)))))) (b 26 (b 25 (l (q (a (a (a (a (a (a (a (a (a (a (k 111) (m 100 (v 1))) (m 4 (v 13))) (m 37 (v 14))) (m 37 (v 15))) (m 42 (v 16))) (m (-100) (v 2))) (m (-50) (v 19))) (m (-23) (v 3))) (m 23 (v 6))) (m 25 (v 8))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 27 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (l (q (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 7 (v 1))) (m (-1) (v 11))) (m (-1) (v 12))) (m (-6) (v 2))) (m (-1) (v 19))) (v 3)) (m (-2) (v 5))) (m 2 (v 8))) (v 9)))))))))
  (d 26 (s 2 51 21 0x1c0d3abebde00d3a840d0bb1201bb9f066a4c0052873c83bc004375fe192829020b8bf02d3f20efb57b8f78f0000019c6f5c08000007dc627002378a65c8cc0204cf3a65dbe01df6af71ef1e04716e15209522eb2dad6d28b0217856c9c6da031bfe3b52a8ac01414b4bd70006d1614f53e20df2e8e8710fc0082e2fc0b4fc00014f1a7ac00) (d 25 (s 1 50 21 0xe069d5f5ef11a75081a1762003773e0cd498014a1cf20ef0056a50f40c2d908a8cdf6b317c0381a757d7bc00000671bd704000003ee313802378a65c8cc02624df32a41a00e069d5f5ef4115e9f8b2a1d217856c9c6da077dabdc7bc78130d3af3d07b600a0a5a5eb8006d1614f53e21be5d1d0e21f808a8cdf6b3178000a78d3d600) (s 2 52 19 0x5ef182f48a8008189499ddcf42064465bcf9ec014372d3ca421228dc2c664c601db10a71110f1076c429c4443e000004163d96000000665a8b00033dd038e27a00bafe6270ee2a16acc9a5809280aaa12d526bdc2eb23746343c10f8f6fc9d67d806b364169dec0b19bf4b0a5ce009636995d8d2099f1212715122)))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨r15,r16⟩⟩,⟨⟨r17,r18⟩,⟨r19,r20⟩⟩⟩,⟨⟨r21,⟨r22,r23⟩⟩,⟨⟨r24,r25⟩,⟨r26,r27⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgh {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem17:0≤(-1)*o+j+2*y)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem28:0≤281258999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem115:0≤-1572858+8*p+(-1)*o+r+2*y+2*u+(-8)*v+z+(-1)*n₁+2*k+e)
 (prem116:0≤111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*Zz+(-23)*z+23*a+25*k)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem117:0≤-1048576+7*p+(-1)*o+(-1)*r+(-6)*v+(-1)*Zz+z+(-2)*n₁+2*k+e)
 : False:=uCi4 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem4 prem5 prem7 prem8 prem11 prem12 prem14 prem15 prem16 prem17 prem18 prem19 prem20 prem21 prem27 prem28 prem42 prem51 prem52 prem60 prem63 prem64 prem115 prem116 prem85 prem86 prem117
theorem uCi5 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:ℤ}
 (r0:0≤x19)
 (r1:0≤x3)
 (r2:0≤-1+(-2)*x11+x6+x7)
 (r3:0≤x4)
 (r4:0≤x2)
 (r5:0≤(-1)*x1+x4+x5)
 (r6:0≤x14)
 (r7:0≤x10)
 (r8:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r9:0≤x11+(-1)*x13+(-2)*x14)
 (r10:0≤-2097152+4*x15+x17+4*x18)
 (r11:0≤x13+(-4)*x15+(-2)*x16)
 (r12:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r13:0≤272628999999+(-1000000)*x0+984249*x2+163073*x3+(-1970753)*x4+(-985132)*x5)
 (r14:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x19+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r15:0≤-4+x0+4*x10+(-1)*x17+(-1)*x6)
 (r16:0≤-5+2*x0+x10+(-1)*x9)
 (r17:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r18:0≤-1048573+8*x1+(-1)*x11+(-1)*x13+x14+x15+2*x16+(-7)*x2+(-1)*x18+(-2)*x3+(-3)*x5+x6+2*x8+x9)
 (r19:0≤-1048567+12*x1+(-1)*x11+(-2)*x12+2*x13+4*x14+3*x15+2*x16+(-3)*x2+(-2)*x18+(-5)*x5+(-1)*x6+2*x8+x9)
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 17 (b 16 (l x15) (l x16)) (b 18 (l x17) (b 19 (l x18) (l x19))))))
  (b 10 (b 5 (b 2 (b 1 (l (q (v 19))) (l (q (v 3)))) (b 3 (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))) (b 4 (l (q (v 4))) (l (q (v 2)))))) (b 7 (b 6 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 14)))) (b 8 (l (q (v 10))) (b 9 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14))))))))) (b 15 (b 12 (b 11 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 17)) (m 4 (v 18))))) (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16)))))) (b 13 (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8)))) (b 14 (l (q (a (a (a (a (a (k 272628999999) (m (-1000000) (v 0))) (m 984249 (v 2))) (m 163073 (v 3))) (m (-1970753) (v 4))) (m (-985132) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 19))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5)))))))) (b 17 (b 16 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 17))) (m (-1) (v 6))))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9)))))) (b 18 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))) (b 19 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048573)) (m 8 (v 1))) (m (-1) (v 11))) (m (-1) (v 13))) (v 14)) (v 15)) (m 2 (v 16))) (m (-7) (v 2))) (m (-1) (v 18))) (m (-2) (v 3))) (m (-3) (v 5))) (v 6)) (m 2 (v 8))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048567)) (m 12 (v 1))) (m (-1) (v 11))) (m (-2) (v 12))) (m 2 (v 13))) (m 4 (v 14))) (m 3 (v 15))) (m 2 (v 16))) (m (-3) (v 2))) (m (-2) (v 18))) (m (-5) (v 5))) (m (-1) (v 6))) (m 2 (v 8))) (v 9)))))))))
  (s 0 39 20 0x58e864280163a190a0010ab92c780855c963c0058e864280000002fb5000001b8a3858e8642800c80ae15a00b1d0c8500640570ad0163a190a00058e8642802157258f02f3b75354005943b2c6d42bd506ee60855c963c008a3ca4f280004d8620)
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgi {t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem11:0≤y)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem27:0≤272628999999+(-1000000)*t+984249*v+163073*z+(-1970753)*n₀+(-985132)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem118:0≤-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*Zz+(-2)*z+(-3)*n₁+a+2*k+e)
 (prem119:0≤-1048567+12*p+(-1)*o+(-2)*r+2*j+4*y+3*u+2*d+(-3)*v+(-2)*Zz+(-5)*n₁+(-1)*a+2*k+e)
 : False:=uCi5 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=b) (x18:=Zz) (x19:=E) prem0 prem1 prem4 prem5 prem7 prem8 prem11 prem14 prem15 prem18 prem19 prem20 prem21 prem27 prem42 prem51 prem53 prem60 prem118 prem119
theorem uCi6 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:ℤ}
 (r0:0≤x20)
 (r1:0≤x3)
 (r2:0≤x0+(-1)*x3)
 (r3:0≤-1+(-2)*x11+x6+x7)
 (r4:0≤x4)
 (r5:0≤x5)
 (r6:0≤x2)
 (r7:0≤(-1)*x1+x4+x5)
 (r8:0≤x15)
 (r9:0≤x14)
 (r10:0≤x0+(-1)*x6)
 (r11:0≤x10)
 (r12:0≤-5+2*x0+(-1)*x10+(-1)*x8)
 (r13:0≤-3+2*x0+(-1)*x10+(-2)*x11)
 (r14:0≤x11+(-1)*x13+(-2)*x14)
 (r15:0≤-2097152+4*x15+x18+4*x19)
 (r16:0≤x13+(-4)*x15+(-2)*x16)
 (r17:0≤-524288+3*x1+x12+(-4)*x2+x8)
 (r18:0≤285315999999+(-1000000)*x0+1103801*x2+96674*x3+(-2294668)*x4+(-1147192)*x5)
 (r19:0≤285100999999+(-1000000)*x0+1124016*x2+(-129)*x20+98910*x3+(-2316888)*x4+(-1158323)*x5)
 (r20:0≤294158999999+(-1000000)*x0+1146553*x2+(-144)*x20+75293*x3+(-2460846)*x4+(-1230349)*x5)
 (r21:0≤277723999999+(-1000000)*x0+1070781*x2+(-104)*x20+129025*x3+(-2137647)*x4+(-1068663)*x5)
 (r22:0≤-4+x0+4*x10+(-1)*x18+(-1)*x6)
 (r23:0≤-7+4*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-4)*x6)
 (r24:0≤-5+2*x0+x10+(-1)*x9)
 (r25:0≤3*x13+(-2)*x16+(-1)*x6+(-1)*x7)
 (r26:0≤(-2)*x14+(-1)*x16+x17)
 (r27:0≤-1048576+(-2)*x13+(-2)*x14+2*x19+x9)
 (r28:0≤-1048576+10*x1+(-1)*x11+(-3)*x13+2*x14+6*x16+(-12)*x2+(-2)*x19+x3+(-2)*x5+x6+3*x8+x9)
 (r29:0≤-7340032+36*x1+(-3)*x11+8*x12+5*x14+2*x16+x18+(-40)*x2+(-4)*x3+(-13)*x5+6*x6+10*x8+3*x9)
 (r30:0≤-1048576+7*x1+(-1)*x11+2*x16+(-4)*x2+(-4)*x3+2*x6+x8+x9)
 (r31:0≤-2097152+10*x1+(-2)*x11+(-8)*x2+(-1)*x3+(-2)*x5+x6+2*x8+2*x9)
 (r32:(0≤-4+x0+x11+(-1)*x9∨0≤-2+2*x10+2*x11+(-1)*x9))
 (r33:(0≤x8+(-1)*x9∨0≤4*x12+2*x6+(-1)*x9))
 (r34:(0≤(-4)*x12+(-2)*x6+x8∨0≤(-4)*x12+(-2)*x6+x9))
 (r35:(0≤-2+x0+(-2)*x12+2*x13+2*x14+(-2)*x17+(-2)*x6∨0≤-7+2*x0+(-1)*x10+(-2)*x11+(-4)*x12+4*x13+4*x14+(-4)*x17+(-2)*x6))
 : False := by
 exact Gap74.uci (b 10 (b 5 (b 2 (b 1 (l x0) (l x1)) (b 3 (l x2) (b 4 (l x3) (l x4)))) (b 7 (b 6 (l x5) (l x6)) (b 8 (l x7) (b 9 (l x8) (l x9))))) (b 15 (b 12 (b 11 (l x10) (l x11)) (b 13 (l x12) (b 14 (l x13) (l x14)))) (b 18 (b 16 (l x15) (b 17 (l x16) (l x17))) (b 19 (l x18) (b 20 (l x19) (l x20))))))
  (b 18 (b 9 (b 4 (b 2 (b 1 (l (q (v 20))) (l (q (v 3)))) (b 3 (l (q (a (v 0) (m (-1) (v 3))))) (l (q (a (a (a (k (-1)) (m (-2) (v 11))) (v 6)) (v 7)))))) (b 6 (b 5 (l (q (v 4))) (l (q (v 5)))) (b 7 (l (q (v 2))) (b 8 (l (q (a (a (m (-1) (v 1)) (v 4)) (v 5)))) (l (q (v 15))))))) (b 13 (b 11 (b 10 (l (q (v 14))) (l (q (a (v 0) (m (-1) (v 6)))))) (b 12 (l (q (v 10))) (l (q (a (a (a (k (-5)) (m 2 (v 0))) (m (-1) (v 10))) (m (-1) (v 8))))))) (b 15 (b 14 (l (q (a (a (a (k (-3)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))))) (l (q (a (a (v 11) (m (-1) (v 13))) (m (-2) (v 14)))))) (b 16 (l (q (a (a (a (k (-2097152)) (m 4 (v 15))) (v 18)) (m 4 (v 19))))) (b 17 (l (q (a (a (v 13) (m (-4) (v 15))) (m (-2) (v 16))))) (l (q (a (a (a (a (k (-524288)) (m 3 (v 1))) (v 12)) (m (-4) (v 2))) (v 8))))))))) (b 27 (b 22 (b 20 (b 19 (l (q (a (a (a (a (a (k 285315999999) (m (-1000000) (v 0))) (m 1103801 (v 2))) (m 96674 (v 3))) (m (-2294668) (v 4))) (m (-1147192) (v 5))))) (l (q (a (a (a (a (a (a (k 285100999999) (m (-1000000) (v 0))) (m 1124016 (v 2))) (m (-129) (v 20))) (m 98910 (v 3))) (m (-2316888) (v 4))) (m (-1158323) (v 5)))))) (b 21 (l (q (a (a (a (a (a (a (k 294158999999) (m (-1000000) (v 0))) (m 1146553 (v 2))) (m (-144) (v 20))) (m 75293 (v 3))) (m (-2460846) (v 4))) (m (-1230349) (v 5))))) (l (q (a (a (a (a (a (a (k 277723999999) (m (-1000000) (v 0))) (m 1070781 (v 2))) (m (-104) (v 20))) (m 129025 (v 3))) (m (-2137647) (v 4))) (m (-1068663) (v 5))))))) (b 24 (b 23 (l (q (a (a (a (a (k (-4)) (v 0)) (m 4 (v 10))) (m (-1) (v 18))) (m (-1) (v 6))))) (l (q (a (a (a (a (a (a (a (a (k (-7)) (m 4 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-4) (v 6)))))) (b 25 (l (q (a (a (a (k (-5)) (m 2 (v 0))) (v 10)) (m (-1) (v 9))))) (b 26 (l (q (a (a (a (m 3 (v 13)) (m (-2) (v 16))) (m (-1) (v 6))) (m (-1) (v 7))))) (l (q (a (a (m (-2) (v 14)) (m (-1) (v 16))) (v 17)))))))) (b 31 (b 29 (b 28 (l (q (a (a (a (a (k (-1048576)) (m (-2) (v 13))) (m (-2) (v 14))) (m 2 (v 19))) (v 9)))) (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-1048576)) (m 10 (v 1))) (m (-1) (v 11))) (m (-3) (v 13))) (m 2 (v 14))) (m 6 (v 16))) (m (-12) (v 2))) (m (-2) (v 19))) (v 3)) (m (-2) (v 5))) (v 6)) (m 3 (v 8))) (v 9))))) (b 30 (l (q (a (a (a (a (a (a (a (a (a (a (a (a (k (-7340032)) (m 36 (v 1))) (m (-3) (v 11))) (m 8 (v 12))) (m 5 (v 14))) (m 2 (v 16))) (v 18)) (m (-40) (v 2))) (m (-4) (v 3))) (m (-13) (v 5))) (m 6 (v 6))) (m 10 (v 8))) (m 3 (v 9))))) (l (q (a (a (a (a (a (a (a (a (k (-1048576)) (m 7 (v 1))) (m (-1) (v 11))) (m 2 (v 16))) (m (-4) (v 2))) (m (-4) (v 3))) (m 2 (v 6))) (v 8)) (v 9)))))) (b 33 (b 32 (l (q (a (a (a (a (a (a (a (a (k (-2097152)) (m 10 (v 1))) (m (-2) (v 11))) (m (-8) (v 2))) (m (-1) (v 3))) (m (-2) (v 5))) (v 6)) (m 2 (v 8))) (m 2 (v 9))))) (l (o (q (a (a (a (k (-4)) (v 0)) (v 11)) (m (-1) (v 9)))) (q (a (a (a (k (-2)) (m 2 (v 10))) (m 2 (v 11))) (m (-1) (v 9))))))) (b 34 (l (o (q (a (v 8) (m (-1) (v 9)))) (q (a (a (m 4 (v 12)) (m 2 (v 6))) (m (-1) (v 9)))))) (b 35 (l (o (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 8))) (q (a (a (m (-4) (v 12)) (m (-2) (v 6))) (v 9))))) (l (o (q (a (a (a (a (a (a (k (-2)) (v 0)) (m (-2) (v 12))) (m 2 (v 13))) (m 2 (v 14))) (m (-2) (v 17))) (m (-2) (v 6)))) (q (a (a (a (a (a (a (a (a (k (-7)) (m 2 (v 0))) (m (-1) (v 10))) (m (-2) (v 11))) (m (-4) (v 12))) (m 4 (v 13))) (m 4 (v 14))) (m (-4) (v 17))) (m (-2) (v 6))))))))))))
  (d 35 (d 33 (d 34 (d 32 (s 3 27 19 0x4118c4040f7ad0008462000846400108c00000220014af00008460002118482b5e8104631010463120108c028c429930f069000084600fb86602126280001a00) (s 4 45 14 0xce85cbf8024089cfbd800102273ef60500000365620400000934ca019d0b97f003102273ef6001833ade7100426b9163e80590233b30800171db2465d8c3c7245c0b0813beb69adc00007a41c800)) (d 32 (s 4 28 11 0x21af72010d7b9c000008521af72021af72010d7b92a86d3a1054bf806faf261042bf1009369a1) (s 2 28 19 0x7eb10424f858c159e42200d372800d372804f4af2013d2bf00000b104f4af200d37280e1ceb03a969ad117d058069b941ef4f1a00e049a19592ae20430c5800058b0))) (d 32 (s 4 28 11 0x21af72010d7b9c000008521af72021af72010d7b92a86d3a1054bf806faf261042bf1009369a1) (s 3 34 19 0x1bc59e5102189666026ee28180a0080b800227b59102227e1000889f8400de2cf28433ef2a24000006a441601d642033658d8481cb7a51038537340513e03618da4d23c03f9a46415d1f1e24c000d6290))) (d 32 (s 4 28 11 0x1e848000f4240c00000751e848001e848000f424029896800042bf1000768805c8254204eed21) (d 33 (s 2 34 20 0x13d035102e2c98b009c139984008618b0011aeef00046bbbc006e4a5f842552e85c01b9297e0008618b20000061441761d262015dfb4847cdfd685049f216c023e3f6b182d9d14803eb28e0154074d98c000c4050) (s 2 33 19 0x10c4b33034d0f740140101700089ed6481113f0800889f8401bc59e51098316be01bc59e5c00001a920b00eb22033658d890396f4a40e14dcd0289f01b18da4d23c07f348c85747c78960006b148))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,r10⟩,⟨r11,r12⟩⟩,⟨⟨r13,r14⟩,⟨r15,⟨r16,r17⟩⟩⟩⟩⟩,⟨⟨⟨⟨r18,r19⟩,⟨r20,r21⟩⟩,⟨⟨r22,r23⟩,⟨r24,⟨r25,r26⟩⟩⟩⟩,⟨⟨⟨r27,r28⟩,⟨r29,r30⟩⟩,⟨⟨r31,r32⟩,⟨r33,⟨r34,r35⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uDgj {t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (prem0:0≤E)
 (prem1:0≤z)
 (prem2:0≤t+(-1)*z)
 (prem4:0≤-1+(-2)*o+a+h)
 (prem5:0≤n₀)
 (prem6:0≤n₁)
 (prem7:0≤v)
 (prem8:0≤(-1)*p+n₀+n₁)
 (prem10:0≤u)
 (prem11:0≤y)
 (prem12:0≤t+(-1)*a)
 (prem14:0≤c)
 (prem15:0≤-5+2*t+(-1)*c+(-1)*k)
 (prem16:0≤-3+2*t+(-1)*c+(-2)*o)
 (prem18:0≤o+(-1)*j+(-2)*y)
 (prem19:0≤-2097152+4*u+b+4*Zz)
 (prem20:0≤j+(-4)*u+(-2)*d)
 (prem21:0≤-524288+3*p+r+(-4)*v+k)
 (prem26:0≤285315999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁)
 (prem37:0≤285100999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁)
 (prem38:0≤294158999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁)
 (prem42:0≤277723999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁)
 (prem51:0≤-4+t+4*c+(-1)*b+(-1)*a)
 (prem52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a)
 (prem53:0≤-5+2*t+c+(-1)*e)
 (prem60:0≤3*j+(-2)*d+(-1)*a+(-1)*h)
 (prem63:0≤(-2)*y+(-1)*d+fo)
 (prem64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (prem120:0≤-1048576+10*p+(-1)*o+(-3)*j+2*y+6*d+(-12)*v+(-2)*Zz+z+(-2)*n₁+a+3*k+e)
 (prem123:0≤-7340032+36*p+(-3)*o+8*r+5*y+2*d+b+(-40)*v+(-4)*z+(-13)*n₁+6*a+10*k+3*e)
 (prem125:0≤-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+k+e)
 (prem126:0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*n₁+a+2*k+2*e)
 (prem85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e))
 (prem86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e))
 (prem87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e))
 (prem88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a))
 : False:=uCi6 (x0:=t) (x1:=p) (x2:=v) (x3:=z) (x4:=n₀) (x5:=n₁) (x6:=a) (x7:=h) (x8:=k) (x9:=e) (x10:=c) (x11:=o) (x12:=r) (x13:=j) (x14:=y) (x15:=u) (x16:=d) (x17:=fo) (x18:=b) (x19:=Zz) (x20:=E) prem0 prem1 prem2 prem4 prem5 prem6 prem7 prem8 prem10 prem11 prem12 prem14 prem15 prem16 prem18 prem19 prem20 prem21 prem26 prem37 prem38 prem42 prem51 prem52 prem53 prem60 prem63 prem64 prem120 prem123 prem125 prem126 prem85 prem86 prem87 prem88
end ProximityPrize.SubmissionBinaryLower.ujG
