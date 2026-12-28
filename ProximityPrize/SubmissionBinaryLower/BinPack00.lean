import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower
/-- Build the usual proof tree from a postorder traversal (fast Nat.land mask edition). -/
def uDGXLoop {α : Type} (d : Nat → α → α → α) (a : Nat → α)
    (f : Nat → Nat → α) (v : Nat → α) (i mi i1 j mj j2 u mu u3 : Nat) :
    Nat → Nat → List α → List α :=
 Nat.rec (motive := fun _ => Nat → List α → List α) (fun _ stack => stack)
  (fun _ rest k stack =>
   bif Nat.beq (Nat.land k 1) 0 then
    let x := Nat.land (Nat.shiftRight k 1) mi
    match stack with
    | r::l::s => rest (Nat.shiftRight k i1) (d x l r :: s)
    | _ => []
   else bif Nat.beq (Nat.land k 3) 1 then
    rest (Nat.shiftRight k j2) (a (Nat.land (Nat.shiftRight k 2) mj) :: stack)
   else bif Nat.beq (Nat.land k 7) 3 then
    rest (Nat.shiftRight k 25) (v (Nat.land (Nat.shiftRight k 3) 4194303) :: stack)
   else
    let ix := Nat.land (Nat.shiftRight k 3) mu
    let b := Nat.shiftRight k u3
    let t := Nat.shiftLeft (Nat.land b 1023) 2
    rest (Nat.shiftRight b (Nat.add t 10))
      (f ix (Nat.land (Nat.shiftRight b 10) (Nat.sub (Nat.shiftLeft 1 t) 1)) :: stack))

def uDGX {α : Type} (d : Nat → α → α → α) (a : Nat → α)
    (f : Nat → Nat → α) (v : Nat → α) (i j u n k : Nat) (stack : List α) : List α :=
 uDGXLoop d a f v i (Nat.sub (Nat.shiftLeft 1 i) 1) (Nat.add i 1)
   j (Nat.sub (Nat.shiftLeft 1 j) 1) (Nat.add j 2)
   u (Nat.sub (Nat.shiftLeft 1 u) 1) (Nat.add u 3) n k stack

def tree85 {α:Type} (d : Nat → α → α → α) (a : Nat → α) (f : Nat → Nat → α) (v : Nat → α)
    (i j u k:Nat) : α :=
 (uDGX d a f v i j u (Nat.land k 511) (Nat.shiftRight k 9) []).headD (a 0)
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYu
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
 | .sum b n k => over (payment (uqs initial g) b n k)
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
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 29 (Nat.succ i)), 0, 1⟩)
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
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg 536870911)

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
theorem encExpr_var (i : Nat) : encExpr (.var i) = ⟨Nat.shiftLeft 1 (Nat.mul 29 (Nat.succ i)), 0, 1⟩ := rfl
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
    change ((1 <<< (29 * (i + 1)) : Nat) : Int) = base67 ^ (i + 1)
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
end ProximityPrize.SubmissionBinaryLower.uAYu
end
