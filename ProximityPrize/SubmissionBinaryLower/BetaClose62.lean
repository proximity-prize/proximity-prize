import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.all false
set_option Elab.async false
/-! Bounded positional representation of integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.IntSum73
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
end ProximityPrize.SubmissionBinaryLower.IntSum73

namespace ProximityPrize.SubmissionBinaryLower.ContextRows73
open ProximityPrize.SubmissionBinaryLower.IntSum73
private abbrev E := Int.Internal.Linear.Expr
private abbrev F := Formula
private abbrev A := Lean.RArray Formula
abbrev Xa:E:=(.num 0)
abbrev Xb:E:=(.var 7)
abbrev XcM:A:=(.leaf (.le Xa Xb))
abbrev Xca:E:=(.neg Xb)
abbrev Xf:E:=(.var 15)
abbrev Xc:E:=(.num 1)
abbrev Xdq:E:=(.sub Xc Xf)
abbrev XaD:A:=(.leaf (.le Xa Xdq))
abbrev XM:E:=(.var 11)
abbrev Xct:A:=(.leaf (.le Xa XM))
abbrev XgU:A:=(.leaf (.le Xa (.sub (.sub Xc Xb) XM)))
abbrev Xd:E:=(.var 3)
abbrev Xq:E:=(.var 6)
abbrev Xaa:E:=(.sub Xd Xq)
abbrev Xcq:A:=(.leaf (.le Xa Xaa))
abbrev Xn:E:=(.var 16)
abbrev Xa2:A:=(.leaf (.le Xa Xn))
abbrev Xk:E:=(.var 5)
abbrev XP:E:=(.mulL 2 Xk)
abbrev Xv:E:=(.var 14)
abbrev Xcx:E:=(.mulL 4 Xv)
abbrev Xe:E:=(.var 0)
abbrev XN:E:=(.mulL 2 Xb)
abbrev Xfl:E:=(.add Xe XN)
abbrev Xbg:E:=(.sub Xfl Xn)
abbrev Xg:E:=(.var 4)
abbrev XeX:A:=(.leaf (.le Xa (.add (.mulL (-2) Xg) Xk)))
abbrev X2:E:=(.mulL 2 Xg)
abbrev Xcp:A:=(.leaf (.le Xa (.sub (.add Xc X2) Xk)))
abbrev XdY:E:=(.neg Xd)
abbrev Xdh:E:=(.mulL 3 Xk)
abbrev XeV:A:=(.leaf (.le Xa (.add (.add (.sub XdY X2) Xdh) Xb)))
abbrev Xb1:A:=(.leaf (.le Xa Xv))
abbrev Xz:E:=(.var 2)
abbrev Xbe:A:=(.leaf (.le Xa Xz))
abbrev Xy:E:=(.var 9)
abbrev Xaf:A:=(.leaf (.le Xa Xy))
abbrev XF:E:=(.var 1)
abbrev XcQ:E:=(.neg XF)
abbrev Xe6:E:=(.mulL 2 Xz)
abbrev XeY:A:=(.leaf (.le Xa (.sub (.add XcQ Xe6) Xk)))
abbrev Xa9:E:=(.mulL 3 Xb)
abbrev Xx:E:=(.var 12)
abbrev Xcn:A:=(.leaf (.le Xa (.add (.add Xe Xa9) Xx)))
abbrev Xo:E:=(.var 10)
abbrev Xam:E:=(.mulL 4 Xo)
abbrev Xd9:E:=(.add Xc Xam)
abbrev Xr:E:=(.var 17)
abbrev Xb6:E:=(.mulL 4 Xx)
abbrev Xea:E:=(.add Xc Xb6)
abbrev XeU:A:=(.leaf (.le Xa (.add Xea Xr)))
abbrev Xag:E:=(.mulL 4 Xb)
abbrev Xd8:E:=(.add (.mulL (-2) XF) Xag)
abbrev Xdg:E:=(.mulL 3 Xn)
abbrev XT:E:=(.mulL 2 Xd)
abbrev Xd6:E:=(.add (.add XT XN) Xam)
abbrev XeT:A:=(.leaf (.le Xa (.add Xd6 Xn)))
abbrev Xff:E:=(.sub (.add XP Xcx) Xdg)
abbrev XhK:E:=(.sub Xd Xk)
abbrev X8:E:=(.mulL 2 Xo)
abbrev Xfj:E:=(.add (.add XhK Xb) X8)
abbrev XaL:E:=(.mulL 2 Xv)
abbrev Xhm:E:=(.add XdY Xk)
abbrev Xhb:E:=(.sub (.sub Xhm Xb) X8)
abbrev Xg6:E:=(.neg Xz)
abbrev XX:F:=(.le Xa Xg6)
abbrev Xhy:F:=(.le Xa (.sub (.sub Xg6 Xy) Xo))
abbrev XhI:E:=(.sub Xg6 Xx)
abbrev Xed:E:=(.add (.sub (.add Xd Xg) Xk) Xo)
abbrev Xi:E:=(.num 2)
abbrev XaM:E:=(.mulL 4 Xg)
abbrev Xd7:E:=(.add (.add (.sub (.add (.add Xi XT) XaM) XP) XN) Xam)
abbrev Xal:E:=(.mulL 2 Xf)
abbrev XcP:E:=(.neg Xe)
abbrev Xe7:E:=(.mulL 4 XM)
abbrev Xfe:E:=(.sub (.add (.add XcP XT) Xam) Xe7)
abbrev XB:E:=(.var 18)
abbrev XbM:E:=(.mulL 2 XB)
abbrev XhJ:E:=(.sub Xe XT)
abbrev Xee:E:=(.add (.sub XhJ Xam) Xe7)
abbrev Xec:E:=(.add (.sub (.add XF XT) Xk) Xam)
abbrev Xm:E:=(.var 19)
abbrev XbD:E:=(.mulL 2 Xm)
abbrev Xeb:E:=(.add (.sub Xhm X8) Xx)
abbrev XD:E:=(.var 20)
abbrev Xef:E:=(.add (.sub XhK Xy) Xo)
abbrev XK:E:=(.var 21)
abbrev XaU:E:=(.neg XB)
abbrev Xb9:E:=(.neg Xm)
abbrev Xew:A:=(.leaf (.alt (.le Xa XaU) (.le Xa Xb9)))
abbrev XfD:F:=(.le Xa (.sub XD XK))
abbrev XA:E:=(.var 13)
abbrev Xac:E:=(.mulL 2 XA)
abbrev Xe4:E:=(.mulL 15 Xe)
abbrev Xb5:E:=(.mulL 3 Xd)
abbrev XdV:E:=(.mulL 6 Xg)
abbrev XH:E:=(.var 8)
abbrev XgZ:E:=(.mulL 2 XH)
abbrev XeZ:A:=(.leaf (.le Xa (.sub (.add (.sub (.add (.add (.add (.sub Xe4 (.mulL 20 Xz)) Xb5) XdV) XP) Xq) (.mulL 50 Xb)) XgZ)))
abbrev Xdj:E:=(.mulL 6 Xz)
abbrev Xe9:E:=(.mulL 5 Xq)
abbrev XE:E:=(.var 22)
abbrev Xfa:E:=(.neg Xo)
abbrev Xj:E:=(.neg Xc)
abbrev XfX:A:=(.leaf (.alt (.le Xa (.sub Xj Xg)) (.le Xa Xg)))
abbrev XC:E:=(.num 8)
abbrev XV:E:=(.neg XC)
abbrev Xg2:E:=(.mulL 3 Xy)
abbrev Xg1:E:=(.mulL 3 Xv)
abbrev Xl:E:=(.num 4)
abbrev XbO:E:=(.mulL 4 Xy)
abbrev Xs:E:=(.neg Xl)
abbrev Xb3:E:=(.mulL 2 Xe)
abbrev XcF:F:=(.le Xa (.sub (.sub (.add Xd Xf) Xb) Xn))
abbrev Xbk:E:=(.neg Xn)
abbrev XbS:F:=(.le Xa Xbk)
abbrev XbQ:E:=(.add (.sub (.sub Xn Xd) Xf) Xb)
abbrev XaZ:F:=(.le Xa (.neg Xf))
abbrev Xen:F:=(.le Xa (.neg Xv))
abbrev Xd3:E:=(.sub Xk X2)
abbrev Xdz:F:=(.le Xa (.sub Xd3 Xc))
abbrev XJ:E:=(.sub Xo Xx)
abbrev XbJ:F:=(.le Xa (.neg XH))
abbrev XfE:F:=(.le Xa (.sub Xb Xc))
abbrev XdX:E:=(.neg Xr)
abbrev Xb7:E:=(.mulL 4 Xn)
abbrev Xax:E:=(.mulL 2 Xn)
abbrev XfJ:A:=(.leaf (.alt (.le Xa (.add Xfa Xj)) (.le Xa (.sub Xo Xa))))
abbrev Xer:F:=(.le Xa (.sub Xo Xc))
abbrev Xeu:A:=(.leaf (.alt (.le Xa (.add Xfa Xa)) Xer))
abbrev Xc4:F:=(.le Xa (.sub Xg Xi))
abbrev XfC:F:=(.le Xa (.sub Xm Xi))
abbrev XdC:F:=(.le Xa (.sub XH Xi))
abbrev XfB:F:=(.le Xa (.sub Xm Xa))
abbrev Xhz:F:=(.le Xa (.sub Xd Xi))
abbrev Xex:A:=(.leaf (.alt (.le Xa XdY) (.alt Xhz (.le Xa (.sub Xq Xc)))))
abbrev Xfx:F:=(.le Xa (.neg Xy))
abbrev Xev:A:=(.leaf (.alt Xen Xfx))
abbrev XdO:A:=(.leaf (.le Xa Xq))
abbrev XhA:E:=(.mulL 1 Xe)
abbrev XgV:E:=(.mulL 1 Xg)
abbrev XY:E:=(.mulL 2 Xq)
abbrev XhG:E:=(.mulL 8 Xg)
abbrev XdS:E:=(.mulL 24 Xb)
abbrev Xe8:E:=(.mulL 4 Xq)
abbrev Xg4:E:=(.mulL 4 XH)
abbrev Xg0:E:=(.mulL 3 XA)
abbrev XhE:E:=(.mulL 5 Xe)
abbrev Xcv:E:=(.mulL 3 XF)
abbrev XhF:E:=(.mulL 7 Xq)
abbrev XgY:E:=(.mulL 13 Xb)
abbrev Xdk:E:=(.mulL 8 XA)
abbrev Xcs:A:=(.leaf (.le Xa (.sub Xb XH)))
abbrev XW:A:=(.leaf (.le Xa XH))
abbrev Xb0:A:=(.leaf (.le Xa (.sub Xc Xq)))
abbrev Xfg:E:=(.sub (.add XhK X8) Xx)
abbrev XhH:E:=(.sub (.add Xhm Xy) Xo)
abbrev Xet:F:=(.le Xa XB)
abbrev XeQ:A:=(.leaf (.alt (.le Xa (.sub XB Xm)) Xet))
abbrev Xes:F:=(.le Xa (.sub Xm XD))
abbrev XeR:A:=(.leaf (.alt Xes (.le Xa (.sub Xm XK))))
abbrev Xem:F:=(.le Xa (.add XcQ XN))
abbrev Xe0:A:=(.leaf (.le Xa (.sub Xf XM)))
abbrev XdN:A:=(.leaf (.le Xa XE))
abbrev XfF:F:=(.le Xa Xo)
abbrev XeK:A:=(.leaf (.alt (.le Xa (.sub Xa Xg)) (.le Xa (.sub Xg Xc))))
abbrev Xfi:E:=(.sub Xe Xd)
abbrev Xfm:E:=(.add Xe Xx)
abbrev XfS:A:=(.leaf (.alt (.le Xa (.sub Xj Xfm)) (.le Xa (.sub Xfm Xa))))
abbrev XeE:A:=(.leaf (.alt (.le Xa (.sub Xa Xfm)) (.le Xa (.sub Xfm Xc))))
abbrev XbH:E:=(.sub Xe XY)
abbrev Xhe:E:=(.sub XJ XaL)
abbrev Xbj:A:=(.leaf (.le Xa (.sub Xc Xv)))
abbrev X0:A:=(.leaf (.le Xa Xf))
abbrev XbN:E:=(.mulL 4 XA)
abbrev Xdo:E:=(.sub Xfl Xf)
abbrev XdM:A:=(.leaf (.le Xa XA))
abbrev XbC:E:=(.mulL 2 Xr)
abbrev Xgz:A:=(.leaf (.le Xa (.add (.sub Xfg Xac) Xm)))
abbrev XgD:A:=(.leaf (.le Xa (.sub (.add XhH XA) XD)))
abbrev Xe2:E:=(.mulL 10 Xz)
abbrev Xdi:E:=(.mulL 3 Xq)
abbrev XgW:E:=(.mulL 10 Xe)
abbrev XhD:E:=(.mulL 49 Xb)
abbrev Xfw:F:=(.le Xa (.add (.neg Xk) X2))
abbrev XR:E:=(.var 25)
abbrev Xbm:E:=(.sub XA Xy)
abbrev XI:E:=(.var 23)
abbrev X4:E:=(.var 24)
abbrev Xcw:E:=(.mulL 4 XJ)
abbrev Xch:F:=(.le Xa XdX)
abbrev Xdw:F:=(.le Xa (.sub Xc XH))
abbrev Xan:E:=(.mulL 4 Xf)
abbrev Xay:E:=(.mulL 4 Xz)
abbrev Xe5:E:=(.mulL 2 XF)
abbrev Xg3:E:=(.mulL 4 Xk)
abbrev XbL:A:=(.leaf (.le Xa XI))
abbrev Xcu:A:=(.leaf (.le Xa X4))
abbrev XeG:A:=(.leaf (.alt (.le Xa (.sub Xa Xaa)) (.le Xa (.sub Xaa Xi))))
abbrev XbE:E:=(.mulL 2 XD)
abbrev XdB:F:=(.le Xa (.sub XH Xc))
abbrev Xbd:A:=(.leaf (.alt (.le Xa (.sub Xa XH)) XdB))
abbrev XcN:E:=(.mulL 3 Xe)
abbrev XcC:E:=(.add (.sub XaM XcN) XY)
abbrev Xu:E:=(.neg Xi)
abbrev XdP:E:=(.mulL 2 (.add Xfi Xq))
abbrev Xg5:E:=(.mulL 8 XH)
abbrev XdQ:E:=(.mulL 2 XM)
abbrev Xe3:E:=(.mulL 12 Xg)
abbrev XgX:E:=(.mulL 12 Xq)
abbrev Xcd:E:=(.sub Xe XP)
abbrev Xdt:E:=(.add (.sub Xg Xo) Xx)
abbrev XcX:E:=(.sub Xe XaM)
abbrev Xfk:E:=(.add XcN Xam)
abbrev XbR:E:=(.add Xe X8)
abbrev XhB:E:=(.mulL 4 XF)
abbrev Xha:E:=(.sub Xb3 XhB)
abbrev Xd4:E:=(.sub Xk XF)
abbrev Xf0:A:=(.leaf (.alt (.le Xa (.sub Xu Xd4)) (.le Xa (.sub Xd4 Xa))))
abbrev Xeo:F:=(.le Xa (.sub Xa XJ))
abbrev XdT:E:=(.mulL 3 Xr)
abbrev Xa5:E:=(.sub Xe Xe6)
abbrev Xad:E:=(.num 12)
abbrev XaH:A:=(.leaf (.le Xa (.sub Xc Xn)))
abbrev XaS:A:=(.leaf (.le Xa Xr))
abbrev Xdp:E:=(.sub Xfl Xr)
abbrev XgE:A:=(.leaf (.le Xa (.sub (.add XhH Xf) XE)))
abbrev XhC:E:=(.mulL 4 Xd)
abbrev XfA:F:=(.le Xa (.sub Xi XI))
abbrev XgQ:A:=(.leaf XfA)
abbrev XQ:E:=(.var 26)
abbrev XgR:A:=(.leaf (.le Xa (.sub Xi XQ)))
abbrev XU:E:=(.num 3)
abbrev Xa3:E:=(.neg XU)
abbrev Xb4:E:=(.mulL 2 XE)
abbrev XaB:E:=(.num 5)
abbrev Xeq:F:=(.le Xa (.sub XaB Xg))
abbrev XL:E:=(.num 6)
abbrev Xas:E:=(.neg XL)
abbrev Xb8:E:=(.neg Xad)
abbrev XdU:E:=(.mulL 4 XI)
abbrev Xdx:F:=(.le Xa (.sub (.sub (.add Xd Xn) Xb) Xr))
abbrev XaY:E:=(.var 30)
abbrev XhL:E:=(.add (.sub Xm XaY) (.mulL (-2) Xm))
abbrev XhM:E:=(.add (.sub Xm XaY) (.mulL (-2) XE))
abbrev Xc2:E:=(.var 31)
abbrev Xhh:E:=(.sub Xf Xy)
abbrev X5:E:=(.var 29)
abbrev XhN:E:=(.add (.sub XK X5) (.mulL (-2) XK))
abbrev Xhk:E:=(.sub XaY XQ)
abbrev Xhx:F:=(.le Xa (.neg Xq))
abbrev XdD:F:=(.le Xa XD)
abbrev Xhi:E:=(.sub Xm Xan)
abbrev Xhj:E:=(.sub Xm XQ)
abbrev XbP:E:=(.add (.add (.sub (.add XJ Xam) Xf) Xy) XI)
abbrev Xg9:E:=(.sub (.mulL 2 XJ) (.mulL 3 XE))
abbrev Xdr:E:=(.sub Xhh XI)
abbrev Xhf:E:=(.sub XJ (.mulL 3 Xdr))
abbrev XcW:E:=(.sub XbH (.mulL 4 Xhh))
abbrev Xgf:A:=(.leaf (.alt (.le Xa (.sub Xa XI)) (.le Xa (.sub XI Xi))))
abbrev XeH:A:=(.leaf (.alt (.le Xa (.sub Xa Xd3)) Xdz))
abbrev Xhc:E:=(.sub (.sub Xcw XcN) XY)
abbrev Xep:F:=(.le Xa (.sub Xa XQ))
abbrev XdI:A:=(.leaf (.alt (.le Xa (.sub Xa XM)) (.le Xa (.sub XM Xc))))
abbrev Xck:A:=(.leaf (.alt (.le Xa (.sub Xa Xn)) (.le Xa (.sub Xn Xc))))
abbrev Xa6:A:=(.leaf (.alt (.le Xa (.sub Xa XA)) (.le Xa (.sub XA Xc))))
abbrev XcS:E:=(.sub (.add Xm XK) X4)
abbrev XO:E:=(.num 16)
abbrev Xbl:E:=(.num 20)
abbrev Xft:A:=(.branch 5 XdO Xb0)
abbrev Xc1:E:=(.var 28)
abbrev XdR:E:=(.mulL 2 Xc1)
abbrev Xd1:E:=(.sub Xfl XdR)
abbrev Xgx:A:=(.leaf (.le Xa (.add (.sub (.add XP Xc) Xd) Xb)))
abbrev Xgw:A:=(.leaf (.le Xa (.add (.add Xdq Xam) Xr)))
abbrev XfP:A:=(.leaf (.alt (.le Xa (.sub (.add (.add Xd Xa9) Xax) Xr)) (.le Xa (.sub (.add (.sub Xag Xf) Xb7) Xr))))
abbrev XfO:A:=(.leaf (.alt (.le Xa (.sub (.add (.add Xd X8) Xb) Xc1)) (.le Xa (.add (.sub (.sub (.add (.add Xd X8) Xb) Xk) XaL) Xn))))
abbrev Xdu:E:=(.add Xk XaL)
abbrev Xgn:A:=(.leaf (.alt (.le Xa (.sub (.sub Xdu Xn) Xc1)) (.le Xa (.sub (.sub (.sub (.sub Xdu Xn) Xb) Xd) X8))))
abbrev XfG:A:=(.leaf (.alt (.le Xa (.add (.add (.sub (.sub (.add Xg (.mulL 2 XI)) Xk) Xv) Xd) Xo)) (.le Xa (.add (.add (.sub (.sub (.add (.add (.sub (.add X2 XdU) Xk) Xd) X8) Xc1) Xf) Xb) Xc))))
abbrev XfL:A:=(.leaf (.alt Xen (.le Xa (.add (.sub (.sub (.add (.add Xd X2) XdU) Xn) Xb) Xf))))
abbrev XgT:A:=(.leaf (.le Xa (.sub (.sub Xc XM) Xb)))
abbrev Xgr:A:=(.leaf (.both (.le XbM (.sub (.sub (.add Xe Xe7) XT) Xam)) (.le (.sub (.sub (.add Xe Xe7) XT) Xam) XbM)))
abbrev Xgt:A:=(.leaf (.both (.le XD (.sub (.sub (.add Xdu Xx) Xd) X8)) (.le (.sub (.sub (.add Xdu Xx) Xd) X8) XD)))
abbrev Xgs:A:=(.leaf (.both (.le XbD (.sub (.sub (.sub Xdu XF) XT) Xam)) (.le (.sub (.sub (.sub Xdu XF) XT) Xam) XbD)))
abbrev Xgu:A:=(.leaf (.both (.le XK (.sub (.sub (.add (.add Xk Xv) Xy) Xd) Xo)) (.le (.sub (.sub (.add (.add Xk Xv) Xy) Xd) Xo) XK)))
abbrev Xgq:A:=(.leaf (.alt (.le Xa (.sub XK XD)) (.le Xa (.sub XK Xm))))
abbrev Xgp:A:=(.leaf (.alt XfD (.le Xa (.sub XD Xm))))
abbrev XfN:A:=(.leaf (.alt XaZ (.alt (.le Xa (.sub XI Xc)) Xfw)))
abbrev XfM:A:=(.leaf (.alt XaZ (.alt (.le Xa (.sub Xv Xc)) (.le Xa (.neg XE)))))
abbrev XfR:A:=(.leaf (.alt (.le Xa (.sub XN XF)) (.le Xa (.sub (.add (.sub (.sub Xax Xk) XaL) XN) XF))))
abbrev XgC:A:=(.leaf (.le Xa (.sub (.add Xdg Xag) Xe5)))
abbrev XbI:E:=(.sub XR Xg)
abbrev Xbn:E:=(.add XR Xg)
abbrev XaJ:E:=(.var 27)
abbrev Xgy:A:=(.leaf (.le Xa (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 6 Xe) XhB) Xe6) Xd) (.mulL 11 Xg)) Xg3) Xq) (.mulL 28 Xb)) (.mulL 6 XH)) (.mulL 3 XR))))
abbrev Xgv:A:=(.leaf (.le Xa (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 12 Xe) XhB) Xe2) Xd) XaM) Xq) XhD) Xg5) (.mulL 4 XR)) X8) Xx) (.mulL 2 X5))))
abbrev XfI:A:=(.leaf (.alt (.le Xa (.add (.add X5 Xm) Xc)) (.le Xa (.add (.add (.sub X5 XK) Xm) Xc))))
abbrev Xfz:F:=(.le Xa (.sub Xfa Xc))
abbrev Xf7:A:=(.leaf (.alt Xfz XfF))
abbrev XcD:E:=(.add Xaa X8)
abbrev Xbc:A:=(.leaf (.alt (.le Xa (.sub Xj Xx)) (.le Xa (.sub Xx Xa))))
abbrev XfW:A:=(.leaf (.alt (.le Xa (.sub Xj Xg)) (.le Xa (.sub Xg Xa))))
abbrev XdA:F:=(.le Xa (.sub Xk Xc))
abbrev Xar:A:=(.leaf (.alt (.le Xa (.sub Xa Xk)) XdA))
abbrev Xba:E:=(.add Xz Xx)
abbrev Xbi:E:=(.sub Xn Xz)
abbrev XfT:A:=(.leaf (.alt (.le Xa (.sub Xj Xbi)) (.le Xa (.sub Xbi Xa))))
abbrev Xao:E:=(.sub (.add XB XD) XaY)
abbrev Xf1:A:=(.leaf (.alt (.le Xa (.sub Xu Xe)) (.le Xa (.sub Xe Xa))))
abbrev Xa0:A:=(.leaf (.alt (.le Xa (.sub Xa Xf)) (.le Xa (.sub Xf Xc))))
abbrev Xgg:A:=(.leaf (.alt (.le Xa (.sub Xa Xb)) XfE))
abbrev Xdy:F:=(.le Xa (.sub XJ Xa))
abbrev XfV:A:=(.leaf (.alt (.le Xa (.sub Xj X5)) (.le Xa (.sub X5 Xa))))
abbrev XcV:E:=(.sub Xcx Xdg)
abbrev Xbh:E:=(.sub XP Xd)
abbrev Xce:E:=(.sub Xz X2)
abbrev Xaj:A:=(.leaf (.alt (.le Xa (.sub Xa Xe)) (.le Xa (.sub Xe Xc))))
abbrev XeJ:A:=(.leaf (.alt (.le Xa (.sub Xa Xx)) (.le Xa (.sub Xx Xc))))
abbrev Xge:A:=(.leaf (.alt (.le Xa (.sub Xa XE)) (.le Xa (.sub XE Xc))))
abbrev Xbf:E:=(.neg XO)
abbrev Xc7:A:=(.leaf (.alt (.le Xa (.sub Xa Xd)) (.le Xa (.sub Xd Xc))))
abbrev Xae:E:=(.add Xam Xn)
abbrev Xgh:A:=(.leaf (.alt (.le Xa (.sub Xc Xae)) (.le Xa (.sub Xae Xi))))
abbrev Xbr:A:=(.leaf (.alt (.le Xa (.sub Xa Xq)) (.le Xa (.sub Xq Xc))))
abbrev Xgk:A:=(.leaf (.alt (.le Xa (.sub Xi Xv)) (.le Xa (.sub Xv XU))))
abbrev Xda:A:=(.leaf (.alt (.le Xa (.sub Xc Xv)) (.le Xa (.sub Xv Xi))))
abbrev Xa7:A:=(.leaf (.alt (.le Xa (.sub Xa Xv)) (.le Xa (.sub Xv Xc))))
abbrev Xf2:A:=(.leaf (.alt (.le Xa (.sub Xa3 Xo)) (.le Xa (.sub Xo Xu))))
abbrev XeP:A:=(.leaf (.alt (.le Xa (.sub XU Xv)) (.le Xa (.sub Xv Xl))))
abbrev Xds:E:=(.add Xam Xd)
abbrev XaF:E:=(.num 10)
abbrev Xgc:A:=(.leaf (.alt (.le Xa (.sub Xa XB)) (.le Xa (.sub XB Xc))))
abbrev Xaq:A:=(.leaf (.alt (.le Xa (.sub Xa Xz)) (.le Xa (.sub Xz Xc))))
abbrev X3:E:=(.num 32)
abbrev Xcy:E:=(.neg XaF)
abbrev Xdm:E:=(.num 22)
abbrev Xcb:E:=(.num 24)
abbrev XaV:E:=(.num 14)
abbrev XaI:E:=(.num 64)
abbrev Xat:E:=(.num 7)
abbrev Xcz:E:=(.num 18)
abbrev Xgd:A:=(.leaf (.alt (.le Xa (.sub Xa Xm)) (.le Xa (.sub Xm Xc))))
abbrev XdW:E:=(.neg Xbl)
abbrev XaW:E:=(.num 9)
abbrev Xg7:E:=(.sub (.add (.sub (.sub Xr Xd) Xn) Xb) XP)
abbrev Xdf:A:=(.leaf (.le Xa Xe))
abbrev XcL:A:=(.leaf (.le Xa XF))
abbrev XaK:A:=(.leaf (.le Xa (.sub (.sub Xc Xe) Xz)))
abbrev Xeh:A:=(.branch 1 Xdf (.branch 2 XcL XaK))
abbrev Xab:A:=(.leaf (.le Xa (.sub Xc Xk)))
abbrev XaT:A:=(.leaf (.le Xa Xg))
abbrev Xbw:A:=(.leaf (.le Xa (.add Xd Xe)))
abbrev Xau:E:=(.sub XT Xq)
abbrev X7:A:=(.leaf (.le Xa (.sub (.add (.sub Xau Xay) XcN) XF)))
abbrev XZ:A:=(.leaf (.both (.le Xo (.add (.sub (.add Xy Xd) Xg) Xq)) (.le (.add (.sub (.add Xy Xd) Xg) Xq) Xo)))
abbrev XaC:A:=(.leaf (.le Xa (.add Xx XB)))
abbrev XaE:A:=(.leaf (.le Xa (.sub Xc XB)))
abbrev Xbz:A:=(.leaf (.le Xa (.sub XC Xr)))
abbrev Xbu:A:=(.leaf (.both (.le Xb Xa) (.le Xa Xb)))
abbrev Xfn:E:=(.add Xg Xe)
abbrev Xfy:F:=(.le Xa (.sub Xfn Xq))
abbrev Xby:A:=(.leaf Xfy)
abbrev Xap:A:=(.leaf (.alt XX Xc4))
abbrev Xbo:A:=(.leaf (.alt (.le Xa (.add (.sub (.add Xx Xd) Xg) Xq)) (.le Xa (.sub (.add (.sub Xx Xd) Xg) Xq))))
abbrev XdL:A:=(.leaf (.le Xa (.add (.add (.add (.add (.sub (.sub (.sub (.add Xx Xo) Xy) XH) XN) Xq) Xg) Xk) Xc)))
abbrev X1:E:=(.sub Xb Xr)
abbrev XgJ:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 92000 Xe) (.mulL 108053 Xz)) (.mulL 30000 Xd)) (.mulL 59300 Xg)) (.mulL 29300 Xk)) (.mulL 3400 Xq)) (.mulL 55225 Xb)) (.mulL 30000 Xx)) (.mulL 2000 X1)))))
abbrev Xp:E:=(.sub Xg Xk)
abbrev Xav:A:=(.leaf (.alt (.le Xa (.sub Xu Xp)) (.le Xa (.sub Xp Xa))))
abbrev XdJ:A:=(.leaf (.alt (.le Xa (.sub Xa Xr)) (.le Xa (.sub Xr XC))))
abbrev XaQ:A:=(.leaf (.alt (.le Xa (.sub Xa Xp)) (.le Xa (.sub Xp Xi))))
abbrev Xhr:A:=(.branch 4 Xab X7)
abbrev Xht:A:=(.branch 8 XaC XaE)
abbrev Xcr:A:=(.leaf (.le Xa (.sub Xb XC)))
abbrev XcB:E:=(.sub Xg Xb)
abbrev XbB:A:=(.leaf (.le Xa XcB))
abbrev XfQ:A:=(.leaf (.alt (.le Xa (.sub (.add Xq Xg) XN)) (.le Xa (.sub Xfn XN))))
abbrev Xhn:A:=(.branch 1 Xdf (.leaf (.le Xa (.sub Xe XF))))
abbrev Xcg:A:=(.branch 2 Xhn (.branch 3 XcL (.branch 4 Xbe XaK)))
abbrev Xa8:A:=(.leaf (.le Xa (.add XA Xe)))
abbrev Xco:A:=(.leaf (.le Xa (.add Xv Xe)))
abbrev XaR:A:=(.leaf (.both (.le Xg (.add Xv Xal)) (.le (.add Xv Xal) Xg)))
abbrev XaG:A:=(.leaf (.both (.le (.add XH XA) (.add XaL Xn)) (.le (.add XaL Xn) (.add XH XA))))
abbrev Xak:A:=(.leaf (.both (.le Xy Xa) (.le Xa Xy)))
abbrev Xhl:E:=(.sub Xg Xq)
abbrev Xbs:A:=(.leaf (.both (.le Xd Xhl) (.le Xhl Xd)))
abbrev Xcm:A:=(.leaf (.both (.le Xo Xa) XfF))
abbrev X6:E:=(.sub XA Xq)
abbrev XdE:A:=(.leaf (.alt (.le Xa (.sub Xu X6)) (.le Xa (.sub X6 Xa))))
abbrev XeD:A:=(.leaf (.alt (.le Xa (.sub Xs X6)) (.le Xa (.sub X6 Xu))))
abbrev Xcj:A:=(.leaf (.alt (.le Xa (.sub Xa X6)) (.le Xa (.sub X6 Xi))))
abbrev XaP:A:=(.leaf (.alt (.le Xa (.sub Xa Xau)) (.le Xa (.sub Xau Xc))))
abbrev XcH:A:=(.leaf (.alt (.le Xa (.sub Xj Xaa)) (.le Xa (.sub Xaa Xa))))
abbrev Xdb:A:=(.leaf (.alt (.le Xa (.sub Xi Xp)) (.le Xa (.sub Xp Xl))))
abbrev Xdv:A:=(.branch 1 Xdf (.branch 2 (.leaf (.le Xa (.sub Xe XF))) XcL))
abbrev Xb2:A:=(.leaf (.le Xa Xk))
abbrev Xel:A:=(.branch 6 Xb2 Xab)
abbrev Xhu:A:=(.branch 8 X7 XW)
abbrev XcR:E:=(.num 11)
abbrev XaA:A:=(.leaf (.alt XX XdA))
abbrev Xbt:A:=(.leaf (.both (.le Xq (.sub (.add XN XH) Xg)) (.le (.sub (.add XN XH) Xg) Xq)))
abbrev XbA:A:=(.leaf (.le Xa (.sub (.sub (.add X2 Xe) Xay) Xq)))
abbrev Xbx:A:=(.leaf (.le Xa (.sub (.add (.add (.sub (.add Xag XaM) XP) XhE) Xi) Xe9)))
abbrev Xbp:A:=(.leaf (.alt XX XdB))
abbrev XaX:E:=(.sub Xg Xd)
abbrev Xbq:A:=(.leaf (.alt (.le Xa (.sub Xa XaX)) (.le Xa (.sub XaX Xc))))
abbrev XaO:E:=(.sub Xo XB)
abbrev Xgm:A:=(.leaf (.alt (.le Xa (.sub XC XaO)) (.le Xa (.sub XaO XaF))))
abbrev XeM:A:=(.leaf (.alt (.le Xa Xdq) (.le Xa (.sub Xf Xi))))
abbrev XbK:A:=(.leaf (.alt (.le Xa (.sub Xj XaX)) (.le Xa (.sub XaX Xa))))
abbrev Xbb:A:=(.leaf (.alt (.le Xa (.sub Xj Xau)) (.le Xa (.sub Xau Xa))))
abbrev XG:E:=(.sub (.add Xx Xo) Xb)
abbrev XbV:A:=(.leaf (.alt (.le Xa (.sub Xj XG)) (.le Xa (.sub XG Xa))))
abbrev XdH:A:=(.leaf (.alt (.le Xa (.sub Xa XG)) (.le Xa (.sub XG Xc))))
abbrev Xc9:A:=(.leaf (.alt (.le Xa (.sub Xc XaX)) (.le Xa (.sub XaX Xi))))
abbrev Xc8:A:=(.leaf (.alt (.le Xa (.sub Xc XG)) (.le Xa (.sub XG Xi))))
abbrev XfZ:A:=(.leaf (.alt (.le Xa (.sub Xu XcB)) (.le Xa (.sub XcB Xj))))
abbrev Xgi:A:=(.leaf (.alt (.le Xa (.sub XaF Xp)) (.le Xa (.sub Xp Xad))))
abbrev XcA:E:=(.num 30)
abbrev Xdc:A:=(.leaf (.alt (.le Xa (.sub XC Xp)) (.le Xa (.sub Xp XaF))))
abbrev Xcc:E:=(.num 48)
abbrev Xfd:E:=(.num 26)
abbrev XcG:A:=(.leaf (.alt XX Xhx))
abbrev XbZ:A:=(.leaf (.le Xa (.sub Xc XD)))
abbrev XcJ:A:=(.leaf (.le Xa (.add (.sub Xm XA) XD)))
abbrev XgG:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 159500 Xe) (.mulL 154033 Xz)) (.mulL 45750 Xd)) (.mulL 77950 Xg)) (.mulL 32200 Xk)) (.mulL 31350 Xq)) (.mulL 45750 Xb)) (.mulL 45750 Xx)) (.mulL 4250 X1)) (.mulL 3600 Xm)))))
abbrev Xa4:E:=(.sub X6 XD)
abbrev XeA:A:=(.leaf (.alt (.le Xa (.sub Xu Xa4)) (.le Xa (.sub Xa4 Xa))))
abbrev XcE:A:=(.branch 1 Xdf XcL)
abbrev Xhq:A:=(.branch 2 XcE (.branch 3 XaK Xhr))
abbrev XcK:A:=(.leaf (.le Xa (.sub (.add X2 Xe) Xq)))
abbrev XfK:A:=(.leaf (.alt (.le Xa Xfa) (.alt (.le Xa (.sub Xfn XN)) (.alt (.le Xa (.add (.sub (.sub Xm XA) Xo) Xc)) (.alt (.le Xa (.add (.add (.add (.sub (.sub XbD Xac) XN) Xg) Xe) Xi)) (.le Xa (.add (.add (.sub Xm X2) Xk) XH)))))))
abbrev XdF:A:=(.leaf (.alt (.le Xa (.sub Xu XaX)) (.le Xa (.sub XaX Xj))))
abbrev XbY:A:=(.leaf (.le Xa (.sub (.add Xfn Xx) Xb)))
abbrev Xei:A:=(.branch 10 Xaf Xa8)
abbrev XbU:A:=(.leaf (.alt XX Xdw))
abbrev Xt:E:=(.sub Xd Xb)
abbrev XfU:A:=(.leaf (.alt (.le Xa (.sub Xj XA)) (.le Xa (.sub XA Xa))))
abbrev Xc0:E:=(.sub Xq Xb)
abbrev XeL:A:=(.leaf (.alt (.le Xa (.sub Xc Xau)) (.le Xa (.sub Xau Xi))))
abbrev Xgj:A:=(.leaf (.alt (.le Xa (.sub Xi Xau)) (.le Xa (.sub Xau XU))))
abbrev Xfb:E:=(.num 13)
abbrev XeN:A:=(.leaf (.alt (.le Xa (.sub Xi XG)) (.le Xa (.sub XG XU))))
abbrev Xho:A:=(.branch 10 X7 XW)
abbrev XbX:A:=(.leaf (.le Xa (.add (.add Xm Xf) Xc)))
abbrev Xci:A:=(.leaf (.alt (.le Xa (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add Xx Xo) Xy) XH) XN) Xq) Xg) Xan) Xk) Xn)) (.le Xa (.sub XG Xm))))
abbrev Xde:A:=(.leaf (.alt (.le Xa (.sub (.sub (.sub (.sub (.add (.sub (.sub (.add (.add Xy XH) XN) Xq) Xg) Xan) Xk) Xn) Xx) Xo)) (.le Xa (.sub (.sub (.sub (.add (.sub (.sub (.add (.add Xy XH) Xb) Xq) Xg) Xan) Xk) Xn) Xm))))
abbrev Xdd:A:=(.leaf (.alt (.le Xa (.sub (.sub (.add Xm Xb) Xx) Xo)) (.le Xa (.add (.add (.sub (.add (.add (.sub (.sub (.sub Xm Xb) Xy) XH) Xq) Xg) Xan) Xk) Xn))))
abbrev XgL:A:=(.leaf (.le Xa (.sub Xj (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1485036 Xe) (.mulL 1406020 Xz)) (.mulL 374585 Xd)) (.mulL 846610 Xg)) (.mulL 353635 Xk)) (.mulL 334454 Xq)) (.mulL 374585 Xb)) (.mulL 374585 Xx)) (.mulL 55774 X1)) (.mulL 59195 XA)) (.mulL 4766 Xm)))))
abbrev XcI:A:=(.leaf (.alt (.le Xa (.sub Xj Xm)) XfB))
abbrev Xc6:A:=(.leaf (.alt (.le Xa (.sub Xu Xm)) XfB))
abbrev Xhs:A:=(.branch 4 XaK Xab)
abbrev Xfs:A:=(.branch 5 XaK Xb2)
abbrev Xek:A:=(.branch 3 Xdv (.branch 4 Xbe Xfs))
abbrev Xfu:A:=(.branch 7 Xab Xhu)
abbrev Xhp:A:=(.branch 15 XaH XaR)
abbrev Xeg:F:=(.alt (.le Xa (.sub Xf Xb)) (.le Xa (.sub (.sub Xb9 Xf) Xc)))
abbrev XbT:A:=(.leaf (.alt (.le Xa (.add (.sub (.sub Xd XH) XN) XY)) (.le Xa (.add (.sub XT Xg) XY))))
abbrev XgO:A:=(.leaf (.le Xa (.sub Xj (.add (.sub (.sub (.add (.add (.sub (.mulL 800 Xe) (.mulL 1452 Xz)) (.mulL 400 Xd)) (.mulL 800 Xg)) (.mulL 400 Xk)) (.mulL 775 Xb)) (.mulL 400 Xx)))))
abbrev Xaw:A:=(.leaf (.le Xa (.sub Xb XO)))
abbrev Xfp:A:=(.branch 2 Xhn (.branch 3 XcL Xbe))
abbrev Xfv:A:=(.branch 7 XaT Xhu)
abbrev Xey:A:=(.leaf (.alt (.le Xa (.sub Xj Xd)) (.le Xa (.sub Xd Xa))))
abbrev Xcl:A:=(.leaf (.alt (.le Xa (.sub XO Xb)) (.le Xa (.sub Xb X3))))
abbrev XeS:A:=(.leaf (.alt XfE (.alt (.le Xa (.sub Xca Xc)) (.alt (.le Xa (.neg Xg)) (.alt Xc4 (.alt Xhx (.le Xa (.sub Xq Xi))))))))
abbrev XgB:A:=(.leaf (.le Xa (.add XD XC)))
abbrev XgM:A:=(.leaf (.le Xa (.sub Xj (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 1294 Xe) (.mulL 1452 Xz)) (.mulL 363 Xd)) (.mulL 888 Xg)) (.mulL 443 Xk)) Xe8) (.mulL 726 Xb)) (.mulL 363 Xx)) (.mulL 41 XA)) (.mulL 363 XD)))))
abbrev Xc3:E:=(.add Xk Xo)
abbrev Xfh:E:=(.sub Xc3 Xy)
abbrev X9:E:=(.sub Xfh XK)
abbrev Xai:E:=(.sub (.sub Xo Xy) XB)
abbrev XcY:E:=(.sub XK XI)
abbrev Xfq:A:=(.branch 3 Xdv (.branch 4 XaK (.branch 5 Xb2 Xab)))
abbrev XfH:A:=(.leaf (.alt (.le Xa (.add (.add (.sub (.sub XM XH) XN) Xq) Xg)) (.le Xa (.add (.add (.sub XdQ XN) Xg) Xe))))
abbrev Xe1:A:=(.leaf (.le Xa XK))
abbrev Xhg:E:=(.sub (.sub XM Xb) X4)
abbrev XS:E:=(.sub (.mulL 3 Xp) XN)
abbrev Xez:A:=(.leaf (.alt (.le Xa (.sub Xu XS)) (.le Xa (.sub XS Xa))))
abbrev XcT:E:=(.sub (.mulL 3 (.sub Xc3 XI)) Xag)
abbrev Xhd:E:=(.sub (.sub Xfh Xb) XK)
abbrev XeC:A:=(.leaf (.alt (.le Xa (.sub Xs XS)) (.le Xa (.sub XS Xu))))
abbrev XeF:A:=(.leaf (.alt (.le Xa (.sub Xa XS)) (.le Xa (.sub XS Xi))))
abbrev XeO:A:=(.leaf (.alt (.le Xa (.sub Xi XS)) (.le Xa (.sub XS Xl))))
abbrev Xhv:A:=(.branch 9 Xbw X7)
abbrev XgK:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.sub (.mulL 2022304 Xe) (.mulL 605536 XF)) (.mulL 1788864 Xz)) (.mulL 692976 Xd)) (.mulL 626336 Xg)) (.mulL 251536 Xk)) (.mulL 246528 Xq)) (.mulL 643743 Xb)) (.mulL 692976 Xx)) (.mulL 159088 Xm)))))
abbrev XbG:E:=(.sub XaX XK)
abbrev Xgb:A:=(.leaf (.alt (.le Xa (.sub Xa Xhl)) (.le Xa (.sub Xhl Xc))))
abbrev XdK:A:=(.leaf (.alt (.le Xa (.sub X3 Xb)) (.le Xa (.sub Xb Xcc))))
abbrev Xdn:E:=(.num 40)
abbrev Xd0:E:=(.num 42)
abbrev XeB:A:=(.leaf (.alt (.le Xa (.sub Xa3 Xau)) (.le Xa (.sub Xau Xu))))
abbrev Xfr:A:=(.branch 4 Xfp (.branch 6 Xfs (.branch 7 Xab XaT)))
abbrev Xbv:A:=(.leaf (.le Xa (.add Xx XA)))
abbrev Xa1:A:=(.leaf (.le Xa (.sub Xc XA)))
abbrev XgI:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 55100 Xe) (.mulL 54813 Xz)) (.mulL 24900 Xd)) (.mulL 20400 Xg)) (.mulL 9100 Xk)) (.mulL 4400 Xq)) (.mulL 23200 Xb)) (.mulL 11300 Xx)) (.mulL 13600 XB)))))
abbrev Xw:E:=(.sub Xfh Xf)
abbrev Xaz:E:=(.sub (.sub Xo Xy) XA)
abbrev XbW:A:=(.leaf (.alt (.le Xa (.sub Xa Xw)) (.le Xa (.sub Xw Xl))))
abbrev Xc5:A:=(.leaf (.alt (.le Xa Xca) (.le Xa (.sub Xb Xn))))
abbrev XeW:A:=(.leaf (.le Xa (.add (.add XB Xm) Xf)))
abbrev Xfo:A:=(.branch 10 Xaf XZ)
abbrev Xd2:E:=(.sub (.sub (.add Xk XM) Xb) XD)
abbrev Xgo:A:=(.leaf (.alt (.le Xa (.sub Xn Xb)) (.le Xa (.sub Xb Xax))))
abbrev Xcf:E:=(.sub Xb Xdg)
abbrev XcO:E:=(.mulL 4 Xm)
abbrev Xah:E:=(.sub (.mulL 3 (.sub Xc3 Xf)) Xag)
abbrev Xf3:A:=(.leaf (.alt (.le Xa (.sub Xs Xah)) (.le Xa (.sub Xah Xa))))
abbrev Xf8:A:=(.leaf (.alt (.le Xa (.sub Xa Xah)) (.le Xa (.sub Xah Xl))))
abbrev XaN:E:=(.sub (.sub (.mulL 3 Xo) Xg0) Xag)
abbrev Xf4:A:=(.leaf (.alt (.le Xa (.sub Xs XaN)) (.le Xa (.sub XaN Xu))))
abbrev Xga:A:=(.leaf (.alt (.le Xa (.sub Xa XaN)) (.le Xa (.sub XaN Xi))))
abbrev XfY:A:=(.leaf (.alt (.le Xa (.sub Xu XaN)) (.le Xa (.sub XaN Xa))))
abbrev Xgl:A:=(.leaf (.alt (.le Xa (.sub Xl Xah)) (.le Xa (.sub Xah XC))))
abbrev Xd5:E:=(.sub XH Xv)
abbrev XeI:A:=(.leaf (.alt (.le Xa (.sub Xa Xd5)) (.le Xa (.sub Xd5 Xi))))
abbrev Xf6:A:=(.leaf (.alt (.le Xa (.sub XV Xah)) (.le Xa (.sub Xah Xs))))
abbrev XbF:E:=(.sub Xb5 XN)
abbrev Xf5:A:=(.leaf (.alt (.le Xa (.sub Xas XaN)) (.le Xa (.sub XaN Xs))))
abbrev XcU:E:=(.sub Xdi Xag)
abbrev Xf9:A:=(.leaf (.alt (.le Xa (.sub Xa XcU)) (.le Xa (.sub XcU Xc))))
abbrev XdG:A:=(.leaf (.alt (.le Xa (.sub Xu Xd5)) (.le Xa (.sub Xd5 Xa))))
abbrev Xhw:A:=(.branch 9 X7 XW)
abbrev Xej:A:=(.branch 11 XZ Xbv)
abbrev XcZ:E:=(.sub Xd Xax)
abbrev XgA:A:=(.leaf (.le Xa (.add XB Xf)))
abbrev XgF:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 5831375680 Xe) (.mulL 5620137451 Xz)) (.mulL 2617931920 Xd)) (.mulL 1993901250 Xg)) (.mulL 700403130 Xk)) (.mulL 1517298430 Xq)) (.mulL 1272229840 Xb)) (.mulL 357210430 XH)) (.mulL 357210430 Xv)) (.mulL 1293498120 Xx)) (.mulL 331108450 Xr)) (.mulL 1324433800 XB)))))
abbrev XgS:A:=(.leaf (.le Xa (.sub XU XK)))
abbrev XgN:A:=(.leaf (.le Xa (.sub Xj (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 29200 Xe) (.mulL 36542 Xz)) (.mulL 16200 Xd)) (.mulL 16200 Xg)) (.mulL 7400 Xk)) (.mulL 2800 Xq)) (.mulL 15425 Xb)) (.mulL 4400 Xx)) (.mulL 2200 XA)) (.mulL 11800 XD)))))
abbrev Xg8:E:=(.sub (.add Xk XM) XE)
abbrev XgH:A:=(.leaf (.le Xa (.sub Xj (.add (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 88552400 Xe) (.mulL 99711623 Xz)) (.mulL 32565225 Xd)) (.mulL 49841075 Xg)) (.mulL 20724950 Xk)) (.mulL 17857075 Xq)) (.mulL 31702950 Xb)) (.mulL 29116125 Xx)) (.mulL 1074725 Xr)) (.mulL 3449100 XB)))))
abbrev Xdl:E:=(.num 128)
abbrev XdZ:E:=(.num 192)
abbrev XgP:A:=(.leaf (.le Xa (.sub Xj (.add (.sub (.sub (.sub (.add (.add (.sub (.mulL 46176 Xe) (.mulL 48400 Xz)) (.mulL 7900 Xd)) (.mulL 32100 Xg)) (.mulL 14381 Xk)) (.mulL 6676 Xq)) (.mulL 17719 Xb)) (.mulL 17719 Xx)))))
abbrev Xfc:E:=(.num 256)
abbrev Ya(x y:E):E:=.sub x y
abbrev Yb(x y:E):F:=.le x y
abbrev Yc(x:F):A:=.leaf x
abbrev Yd(x y:F):F:=.alt x y
abbrev Ye(x y:E):E:=.add x y
abbrev Yf(x y:A):A:=.branch 12 x y
abbrev Yg(x y:A):A:=.branch 13 x y
abbrev Yh(x y:A):A:=.branch 14 x y
abbrev Yi(x y:A):A:=.branch 9 x y
abbrev Yj(x y:A):A:=.branch 11 x y
abbrev Yk(x y:A):A:=.branch 16 x y
abbrev Yl(x y:A):A:=.branch 18 x y
abbrev Ym(x y:A):A:=.branch 15 x y
abbrev Yn(x y:A):A:=.branch 17 x y
abbrev Yo(x y:A):A:=.branch 19 x y
abbrev Yp(x y:A):A:=.branch 6 x y
abbrev Yq(x y:A):A:=.branch 20 x y
abbrev Yr(x y:A):A:=.branch 21 x y
abbrev Ys(x y:A):A:=.branch 22 x y
abbrev Yt(x y:A):A:=.branch 23 x y
abbrev Yu(x y:A):A:=.branch 7 x y
abbrev Yv(x y:A):A:=.branch 8 x y
abbrev Yw(x y:A):A:=.branch 10 x y
abbrev Yx(x y:A):A:=.branch 24 x y
abbrev Yy(x y:A):A:=.branch 25 x y
abbrev Yz(x y:A):A:=.branch 26 x y
abbrev YA(x y:A):A:=.branch 27 x y
abbrev YB(x y:A):A:=.branch 28 x y
abbrev YC(x y:A):A:=.branch 5 x y
abbrev YD(x y:A):A:=.branch 30 x y
abbrev YE(x y:A):A:=.branch 29 x y
abbrev YF(x y:A):A:=.branch 31 x y
abbrev YG(x y:A):A:=.branch 32 x y
abbrev YH(x y:A):A:=.branch 33 x y
abbrev YI(x y:A):A:=.branch 36 x y
abbrev YJ(x y:A):A:=.branch 34 x y
abbrev YK(x y:A):A:=.branch 35 x y
abbrev YL(x y:A):A:=.branch 37 x y
abbrev YM(x y:A):A:=.branch 38 x y
abbrev YN(x y:A):A:=.branch 3 x y
abbrev YO(x y:A):A:=.branch 39 x y
abbrev YP(x y:A):A:=.branch 4 x y
abbrev YQ(x y:A):A:=.branch 40 x y
abbrev YR(x y:A):A:=.branch 42 x y
abbrev YS(x y:A):A:=.branch 41 x y
abbrev YT(x y:A):A:=.branch 43 x y
abbrev YU(x y:A):A:=.branch 48 x y
abbrev YV(x y:A):A:=.branch 45 x y
abbrev YW(x y:A):A:=.branch 44 x y
abbrev YX(x y:A):A:=.branch 46 x y
abbrev YY(x y:A):A:=.branch 47 x y
abbrev YZ(x y:A):A:=.branch 51 x y
abbrev Y0(x y:A):A:=.branch 49 x y
abbrev Y1(x y:A):A:=.branch 50 x y
abbrev Y2(x y:A):A:=.branch 52 x y
abbrev Y3(x y:A):A:=.branch 53 x y
abbrev Y4(x y:A):A:=.branch 54 x y
abbrev Y5(x y:A):A:=.branch 60 x y
abbrev Y6(x y:A):A:=.branch 57 x y
abbrev Y7(x y:A):A:=.branch 55 x y
abbrev Y8(x y:A):A:=.branch 56 x y
abbrev Y9(x y:A):A:=.branch 58 x y
abbrev Yaa(x y:A):A:=.branch 59 x y
abbrev Yab(x y:A):A:=.branch 61 x y
abbrev Yac(x y:A):A:=.branch 2 x y
abbrev Yad(x y:A):A:=.branch 63 x y
abbrev Yae(x y:A):A:=.branch 62 x y
abbrev Yaf(x y:A):A:=.branch 64 x y
abbrev Yag(x y:A):A:=.branch 66 x y
abbrev Yah(x y:A):A:=.branch 65 x y
abbrev Yai(x y:A):A:=.branch 67 x y
abbrev Yaj(x y:A):A:=.branch 72 x y
abbrev Yak(x y:A):A:=.branch 69 x y
abbrev Yal(x y:A):A:=.branch 68 x y
abbrev Yam(x y:A):A:=.branch 70 x y
abbrev Yan(x y:A):A:=.branch 71 x y
abbrev Yao(x y:A):A:=.branch 75 x y
abbrev Yap(x y:A):A:=.branch 73 x y
abbrev Yaq(x y:A):A:=.branch 74 x y
abbrev Yar(x y:A):A:=.branch 76 x y
abbrev Yas(x y:A):A:=.branch 77 x y
abbrev Yat(x y:A):A:=.branch 78 x y
abbrev Yau(x y:A):A:=.branch 79 x y
abbrev Yav(x y:A):A:=.branch 80 x y
abbrev Yaw(x y:A):A:=.branch 84 x y
abbrev Yax(x y:A):A:=.branch 81 x y
abbrev Yay(x y:A):A:=.branch 82 x y
abbrev Yaz(x y:A):A:=.branch 83 x y
abbrev YaA(x y:A):A:=.branch 85 x y
abbrev YaB(x y:A):A:=.branch 87 x y
abbrev YaC(x y:A):A:=.branch 86 x y
abbrev YaD(x y:A):A:=.branch 88 x y
abbrev YaE(x y:A):A:=.branch 89 x y
abbrev YaF(x y:A):A:=.branch 90 x y
abbrev YaG(x y:A):A:=.branch 91 x y
abbrev YaH(x y:A):A:=.branch 92 x y
abbrev YaI(x y:A):A:=.branch 1 x y
abbrev YaJ(x y:A):A:=.branch 93 x y
abbrev YaK(x y:A):A:=.branch 94 x y
abbrev YaL(x y:A):A:=.branch 95 x y
abbrev YaM(x y:A):A:=.branch 98 x y
abbrev YaN(x y:A):A:=.branch 96 x y
abbrev YaO(x y:A):A:=.branch 97 x y
abbrev YaP(x y:A):A:=.branch 101 x y
abbrev YaQ(x y:A):A:=.branch 99 x y
abbrev YaR(x y:A):A:=.branch 100 x y
abbrev YaS(x y:A):A:=.branch 103 x y
abbrev YaT(x y:A):A:=.branch 102 x y
abbrev YaU(x y:A):A:=.branch 104 x y
abbrev YaV(x y:A):A:=.branch 106 x y
abbrev YaW(x y:A):A:=.branch 105 x y
abbrev YaX(x y:A):A:=.branch 108 x y
abbrev YaY(x y:A):A:=.branch 107 x y
abbrev YaZ(x y:A):A:=.branch 109 x y
abbrev Ya0(x y:A):A:=.branch 110 x y
abbrev Ya1(x y:A):A:=.branch 112 x y
abbrev Ya2(x y:A):A:=.branch 111 x y
abbrev Ya3(x y:A):A:=.branch 113 x y
abbrev Ya4(x y:A):A:=.branch 120 x y
abbrev Ya5(x y:A):A:=.branch 115 x y
abbrev Ya6(x y:A):A:=.branch 114 x y
abbrev Ya7(x y:A):A:=.branch 117 x y
abbrev Ya8(x y:A):A:=.branch 116 x y
abbrev Ya9(x y:A):A:=.branch 118 x y
abbrev Yba(x y:A):A:=.branch 119 x y
abbrev Ybb(x y:A):A:=.branch 122 x y
abbrev Ybc(x y:A):A:=.branch 121 x y
abbrev Ybd(x y:A):A:=.branch 123 x y
abbrev Ybe(x y:A):A:=.branch 124 x y
abbrev Ybf(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22:Int):Lean.RArray Int:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.branch 4 (.leaf a3) (.leaf a4)))) (.branch 8 (.branch 6 (.leaf a5) (.branch 7 (.leaf a6) (.leaf a7))) (.branch 9 (.leaf a8) (.branch 10 (.leaf a9) (.leaf a10))))) (.branch 17 (.branch 14 (.branch 12 (.leaf a11) (.branch 13 (.leaf a12) (.leaf a13))) (.branch 15 (.leaf a14) (.branch 16 (.leaf a15) (.leaf a16)))) (.branch 20 (.branch 18 (.leaf a17) (.branch 19 (.leaf a18) (.leaf a19))) (.branch 21 (.leaf a20) (.branch 22 (.leaf a21) (.leaf a22))))))
abbrev Ybg(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21:Int):Lean.RArray Int:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.branch 4 (.leaf a3) (.leaf a4)))) (.branch 8 (.branch 6 (.leaf a5) (.branch 7 (.leaf a6) (.leaf a7))) (.branch 9 (.leaf a8) (.branch 10 (.leaf a9) (.leaf a10))))) (.branch 16 (.branch 13 (.branch 12 (.leaf a11) (.leaf a12)) (.branch 14 (.leaf a13) (.branch 15 (.leaf a14) (.leaf a15)))) (.branch 19 (.branch 17 (.leaf a16) (.branch 18 (.leaf a17) (.leaf a18))) (.branch 20 (.leaf a19) (.branch 21 (.leaf a20) (.leaf a21))))))
abbrev Ybh(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30:Int):Lean.RArray Int:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 5 (.branch 4 (.leaf a3) (.leaf a4)) (.branch 6 (.leaf a5) (.leaf a6)))) (.branch 11 (.branch 9 (.branch 8 (.leaf a7) (.leaf a8)) (.branch 10 (.leaf a9) (.leaf a10))) (.branch 13 (.branch 12 (.leaf a11) (.leaf a12)) (.branch 14 (.leaf a13) (.leaf a14))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf a15) (.leaf a16)) (.branch 18 (.leaf a17) (.leaf a18))) (.branch 21 (.branch 20 (.leaf a19) (.leaf a20)) (.branch 22 (.leaf a21) (.leaf a22)))) (.branch 27 (.branch 25 (.branch 24 (.leaf a23) (.leaf a24)) (.branch 26 (.leaf a25) (.leaf a26))) (.branch 29 (.branch 28 (.leaf a27) (.leaf a28)) (.branch 30 (.leaf a29) (.leaf a30))))))
abbrev Ybi(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18:Int):Lean.RArray Int:=(.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.leaf a3))) (.branch 6 (.branch 5 (.leaf a4) (.leaf a5)) (.branch 7 (.leaf a6) (.branch 8 (.leaf a7) (.leaf a8))))) (.branch 14 (.branch 11 (.branch 10 (.leaf a9) (.leaf a10)) (.branch 12 (.leaf a11) (.branch 13 (.leaf a12) (.leaf a13)))) (.branch 16 (.branch 15 (.leaf a14) (.leaf a15)) (.branch 17 (.leaf a16) (.branch 18 (.leaf a17) (.leaf a18))))))
abbrev Ybj(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20:Int):Lean.RArray Int:=(.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.branch 4 (.leaf a3) (.leaf a4)))) (.branch 7 (.branch 6 (.leaf a5) (.leaf a6)) (.branch 8 (.leaf a7) (.branch 9 (.leaf a8) (.leaf a9))))) (.branch 15 (.branch 12 (.branch 11 (.leaf a10) (.leaf a11)) (.branch 13 (.leaf a12) (.branch 14 (.leaf a13) (.leaf a14)))) (.branch 18 (.branch 16 (.leaf a15) (.branch 17 (.leaf a16) (.leaf a17))) (.branch 19 (.leaf a18) (.branch 20 (.leaf a19) (.leaf a20))))))
abbrev Ybk(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19:Int):Lean.RArray Int:=(.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.branch 4 (.leaf a3) (.leaf a4)))) (.branch 7 (.branch 6 (.leaf a5) (.leaf a6)) (.branch 8 (.leaf a7) (.branch 9 (.leaf a8) (.leaf a9))))) (.branch 15 (.branch 12 (.branch 11 (.leaf a10) (.leaf a11)) (.branch 13 (.leaf a12) (.branch 14 (.leaf a13) (.leaf a14)))) (.branch 17 (.branch 16 (.leaf a15) (.leaf a16)) (.branch 18 (.leaf a17) (.branch 19 (.leaf a18) (.leaf a19))))))
abbrev Ybl(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24:Int):Lean.RArray Int:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf a0) (.branch 2 (.leaf a1) (.leaf a2))) (.branch 4 (.leaf a3) (.branch 5 (.leaf a4) (.leaf a5)))) (.branch 9 (.branch 7 (.leaf a6) (.branch 8 (.leaf a7) (.leaf a8))) (.branch 10 (.leaf a9) (.branch 11 (.leaf a10) (.leaf a11))))) (.branch 18 (.branch 15 (.branch 13 (.leaf a12) (.branch 14 (.leaf a13) (.leaf a14))) (.branch 16 (.leaf a15) (.branch 17 (.leaf a16) (.leaf a17)))) (.branch 21 (.branch 19 (.leaf a18) (.branch 20 (.leaf a19) (.leaf a20))) (.branch 23 (.branch 22 (.leaf a21) (.leaf a22)) (.branch 24 (.leaf a23) (.leaf a24))))))
abbrev Ybm(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17:Int):Lean.RArray Int:=(.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.leaf a3))) (.branch 6 (.branch 5 (.leaf a4) (.leaf a5)) (.branch 7 (.leaf a6) (.branch 8 (.leaf a7) (.leaf a8))))) (.branch 13 (.branch 11 (.branch 10 (.leaf a9) (.leaf a10)) (.branch 12 (.leaf a11) (.leaf a12))) (.branch 15 (.branch 14 (.leaf a13) (.leaf a14)) (.branch 16 (.leaf a15) (.branch 17 (.leaf a16) (.leaf a17))))))
abbrev Ybn(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15:Int):Lean.RArray Int:=(.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.leaf a3))) (.branch 6 (.branch 5 (.leaf a4) (.leaf a5)) (.branch 7 (.leaf a6) (.leaf a7)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a8) (.leaf a9)) (.branch 11 (.leaf a10) (.leaf a11))) (.branch 14 (.branch 13 (.leaf a12) (.leaf a13)) (.branch 15 (.leaf a14) (.leaf a15)))))
end ProximityPrize.SubmissionBinaryLower.ContextRows73

namespace ProximityPrize.SubmissionBinaryLower.IntSum73.Proof
/-- A weighted sum uses seven bits each for the slot width and the count. -/
instance (u:Nat) : OfNat ProximityPrize.SubmissionBinaryLower.IntSum73.Proof u where
 ofNat := .sum ((u / 128) % 128) (u % 128) (u / 16384)
abbrev d := ProximityPrize.SubmissionBinaryLower.IntSum73.Proof.step
end ProximityPrize.SubmissionBinaryLower.IntSum73.Proof

/- Natural-number evaluation for this positional base. The soundness
proof transports every successful check to the original certificate. -/
namespace ProximityPrize.SubmissionBinaryLower.FastIntSum73
open Int.Internal.Linear
open Lean (RArray)
open IntSum73 (Code Formula Store Proof pick project follow direct68 present)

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
theorem hbase : IntSum73.base67 = 4503599627370496 := rfl

/-- `IntSum73.encode` with core arithmetic only. -/
def encode : Expr → Code
 | .num k => ⟨k, iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (52*(i+1))), 1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val, (encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val, Int.mul (iabs k) (encode a).rad⟩

theorem encode_eq (e : Expr) : encode e = IntSum73.encode e := by
 induction e with
 | num k => simp only [encode, IntSum73.encode, IntSum73.atom, iabs_eq]
 | var i =>
   have h : (Int.ofNat (1 <<< (52*(i+1))) : Int) = (4503599627370496:Int)^(i+1) := by
     rw [Nat.shiftLeft_eq, one_mul, Int.ofNat_eq_coe, Nat.cast_pow, pow_mul]; norm_num
   simp only [encode, IntSum73.encode, IntSum73.coeff, hbase, h]
 | add a b iha ihb => simp only [encode, IntSum73.encode, IntSum73.inc, iha, ihb, hadd]
 | sub a b iha ihb => simp only [encode, IntSum73.encode, IntSum73.diff, iha, ihb, hsub, hadd]
 | neg a ih =>
   simp only [encode, IntSum73.encode, IntSum73.mul, ih, hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode, IntSum73.encode, IntSum73.mul, ih, iabs_eq, hmul]
 | mulR a k ih => simp only [encode, IntSum73.encode, IntSum73.mul, ih, iabs_eq, hmul]

theorem rad_nonneg (e : Expr) : 0 ≤ (IntSum73.encode e).rad := by
 induction e with
 | num k => simp [IntSum73.encode, IntSum73.atom]
 | var i => simp [IntSum73.encode, IntSum73.coeff]
 | add a b iha ihb => simp only [IntSum73.encode, IntSum73.inc]; omega
 | sub a b iha ihb => simp only [IntSum73.encode, IntSum73.diff]; omega
 | neg a ih => simp only [IntSum73.encode, IntSum73.mul]; simpa using ih
 | mulL k a ih => simp only [IntSum73.encode, IntSum73.mul]; exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [IntSum73.encode, IntSum73.mul]; exact mul_nonneg (abs_nonneg _) ih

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

theorem rowF_eq (f : Formula) : rowF f = IntSum73.row f := by
 cases f with
 | le a b => simp only [rowF, IntSum73.row, IntSum73.diff, encode_eq, hsub, hadd]
 | lt a b =>
   simp only [rowF, IntSum73.row, IntSum73.diff, IntSum73.inc, IntSum73.atom, encode_eq, hsub, hadd]
   simp
 | alt l r => simp [rowF, IntSum73.row, IntSum73.atom]
 | both l r => simp [rowF, IntSum73.row, IntSum73.atom]

theorem row_rad (f : Formula) : 0 ≤ (IntSum73.row f).rad := by
 cases f with
 | le a b => simp only [IntSum73.row, IntSum73.diff]; have := rad_nonneg a; have := rad_nonneg b; omega
 | lt a b =>
   simp only [IntSum73.row, IntSum73.diff, IntSum73.inc, IntSum73.atom]
   have := rad_nonneg a; have := rad_nonneg b; simp; omega
 | alt l r => simp [IntSum73.row, IntSum73.atom]
 | both l r => simp [IntSum73.row, IntSum73.atom]

theorem rowN_eq (f : Formula) : toCode (rowN f) = IntSum73.row f := by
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
  toCode (addN x a c) = IntSum73.inc (IntSum73.mul (Int.ofNat a) (toCode c)) (toCode x) := by
 simp only [addN, toCode, IntSum73.inc, IntSum73.mul, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring

def overN (x : Acc) : Bool := Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 4503599627370496 x.n)

theorem overN_sound (x : Acc) (h : overN x = true) : IntSum73.over (toCode x) = true := by
 simp only [overN, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int) + ((x.p:Int) - x.n) < IntSum73.base67)) = true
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

def payNLoop (initial g : Store) (mask : Nat) : Nat → Nat → Acc
 | 0, _ => ⟨0,0,0⟩
 | n + 1, pkt =>
   let z := Nat.mod pkt mask
   addN (payNLoop initial g mask n (Nat.div pkt mask)) (Nat.div z 2048)
     (pickRow initial g (Nat.mod (Nat.div z 2) 1024) (Nat.beq (Nat.mod z 2) 1))

def payN (initial g : Store) (bits n k : Nat) : Acc :=
 payNLoop initial g (Nat.pow 2 bits) n k

private theorem can_payNLoop {c : Context} {initial g : Store}
    (hg : IntSum73.known c (direct68 initial g)) (mask : Nat) :
    ∀ (n pkt : Nat), IntSum73.Can c (toCode (payNLoop initial g mask n pkt))
 | 0, _ => by
   simpa [payNLoop, toCode, IntSum73.atom] using IntSum73.zero_ok c
 | n + 1, pkt => by
   simp only [payNLoop]
   rw [addN_eq, pickRow_eq, rowN_eq, Int.ofNat_eq_coe]
   exact IntSum73.combine _ (IntSum73.extract (hg _) _) (can_payNLoop hg mask n (Nat.div pkt mask))

def validN (initial g : Store) : Proof → Bool
 | .sum b n k => overN (payN initial g b n k)
 | .step i p q => validN initial (follow g i false) p && validN initial (follow g i true) q

private theorem validN_false {c : Context} {initial : Store}
    (h0 : IntSum73.known c initial) (p : Proof) :
    ∀ g, IntSum73.known c g → validN initial g p = true → False := by
 induction p with
 | sum b n k =>
   intro g hg ok
   exact IntSum73.excess (can_payNLoop (IntSum73.direct68_known h0 hg) (Nat.pow 2 b) n k) (overN_sound _ ok)
 | step i p q ihp ihq =>
   intro g hg ok
   simp only [validN, Bool.and_eq_true] at ok
   exact (IntSum73.choose hg i).elim (fun l => ihp _ l ok.1) (fun r => ihq _ r ok.2)

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validN t.get t.get p = true) : False :=
 validN_false (IntSum73.load h) p t.get (IntSum73.load h) cert
end ProximityPrize.SubmissionBinaryLower.FastIntSum73
