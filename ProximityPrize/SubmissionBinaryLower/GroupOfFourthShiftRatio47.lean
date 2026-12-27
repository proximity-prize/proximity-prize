import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.all false
set_option Elab.async false
/-! Bounded positional representation of integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.IntSumHigh73
open Int.Internal.Linear
open Lean (RArray)
abbrev base67 : ℤ := 1208925819614629174706176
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

def surplus73 (x : Code) : Bool :=
 decide (0 < x.val) && decide (x.rad + x.val < base67)

theorem excess {c : Context} {x : Code} (p : Can c x) (b : surplus73 x) : False := by
 obtain ⟨f,a,u⟩ := p
 simp only [surplus73,Bool.and_eq_true, decide_eq_true_eq] at b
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
 | .sum b n k => surplus73 (payment (direct68 initial g) b n k)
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
end ProximityPrize.SubmissionBinaryLower.IntSumHigh73

namespace ProximityPrize.SubmissionBinaryLower.ContextRowsHigh73
open ProximityPrize.SubmissionBinaryLower.IntSumHigh73
private abbrev E := Int.Internal.Linear.Expr
private abbrev F := Formula
private abbrev A := Lean.RArray Formula
abbrev Xa:E:=(.num 0)
abbrev Xe:E:=(.var 7)
abbrev Xac:A:=(.leaf (.le Xa Xe))
abbrev Xu:E:=(.var 8)
abbrev Xat:A:=(.leaf (.le Xa Xu))
abbrev Xw:E:=(.var 15)
abbrev Xbm:A:=(.leaf (.le Xa (.add (.neg Xe) Xw)))
abbrev Xc:E:=(.num 1)
abbrev Xcs:E:=(.sub Xc Xw)
abbrev X3:A:=(.leaf (.le Xa Xcs))
abbrev XS:E:=(.var 11)
abbrev Xai:A:=(.leaf (.le Xa XS))
abbrev XbB:A:=(.leaf (.le Xa (.sub (.sub Xc Xe) XS)))
abbrev Xbl:A:=(.leaf (.le Xa (.add (.neg XS) Xw)))
abbrev Xb:E:=(.var 3)
abbrev XbG:A:=(.leaf (.le Xa Xb))
abbrev Xo:E:=(.var 6)
abbrev Xb5:E:=(.sub Xb Xo)
abbrev X5:A:=(.leaf (.le Xa Xb5))
abbrev Xak:A:=(.leaf (.le Xa Xo))
abbrev X4:A:=(.leaf (.le Xa (.sub Xc Xo)))
abbrev Xj:E:=(.var 16)
abbrev Xaj:A:=(.leaf (.le Xa Xj))
abbrev Xi:E:=(.var 5)
abbrev XC:E:=(.mulL 2 Xi)
abbrev Xv:E:=(.var 14)
abbrev X0:A:=(.leaf (.le Xa (.sub (.add XC (.mulL 4 Xv)) Xj)))
abbrev Xd:E:=(.var 0)
abbrev XE:E:=(.mulL 2 Xe)
abbrev X2:A:=(.leaf (.le Xa (.sub (.add Xd XE) Xj)))
abbrev Xf:E:=(.var 4)
abbrev Xbk:A:=(.leaf (.le Xa (.add (.mulL (-2) Xf) Xi)))
abbrev XU:E:=(.mulL 2 Xf)
abbrev X1:A:=(.leaf (.le Xa (.sub (.add Xc XU) Xi)))
abbrev XM:E:=(.var 22)
abbrev Xaz:A:=(.leaf (.le Xa XM))
abbrev Xaa:A:=(.leaf (.le Xa (.sub Xc XM)))
abbrev Xm:E:=(.var 23)
abbrev XaA:A:=(.leaf (.le Xa Xm))
abbrev Xbi:A:=(.leaf (.le Xa (.add (.add (.add (.neg Xb) XC) Xe) XM)))
abbrev Xab:A:=(.leaf (.le Xa Xv))
abbrev XaI:A:=(.leaf (.le Xa (.var 24)))
abbrev Xn:E:=(.var 9)
abbrev X6:A:=(.leaf (.le Xa Xn))
abbrev Xg:E:=(.var 25)
abbrev Xl:E:=(.var 10)
abbrev Xk:E:=(.num 2)
abbrev XJ:E:=(.mulL 2 Xb)
abbrev XH:E:=(.mulL 4 Xl)
abbrev Xs:E:=(.var 12)
abbrev Xah:A:=(.leaf (.le Xa (.add (.add Xd (.mulL 3 Xe)) Xs)))
abbrev XK:E:=(.var 17)
abbrev X9:A:=(.leaf (.le Xa (.add (.add Xc (.mulL 4 Xs)) XK)))
abbrev XbI:E:=(.mulL 2 Xj)
abbrev Xae:E:=(.mulL 4 Xe)
abbrev Xa1:A:=(.leaf (.alt (.le Xa (.sub (.add (.add Xb (.mulL 3 Xe)) XbI) XK)) (.le Xa (.sub (.add (.sub Xae Xw) (.mulL 4 Xj)) XK))))
abbrev Xq:E:=(.var 1)
abbrev Xcr:E:=(.mulL 3 Xj)
abbrev Xbj:A:=(.leaf (.le Xa (.add (.add (.mulL (-2) Xq) Xae) Xcr)))
abbrev XZ:A:=(.leaf (.le Xa (.add (.add (.add XJ XE) XH) Xj)))
abbrev Xt:E:=(.var 2)
abbrev XW:E:=(.neg Xt)
abbrev XaO:F:=(.le Xa XW)
abbrev XaJ:E:=(.mulL 2 Xm)
abbrev XaS:A:=(.leaf (.alt (.le Xa (.add (.sub (.add (.sub (.add Xb Xf) Xi) Xl) Xv) XaJ)) (.le Xa (.add (.sub (.sub (.add (.add (.sub (.add (.add Xk XJ) (.mulL 4 Xf)) XC) XE) XH) (.mulL 2 Xw)) Xj) (.mulL 8 Xm)))))
abbrev Xb8:F:=(.le Xa (.neg Xv))
abbrev XaC:E:=(.mulL 4 Xm)
abbrev XaW:A:=(.leaf (.alt Xb8 (.le Xa (.add (.sub (.add (.sub (.add Xb XU) Xe) Xw) Xj) XaC))))
abbrev Xaw:E:=(.neg Xd)
abbrev Xco:E:=(.mulL 4 XS)
abbrev Xz:E:=(.var 18)
abbrev XT:E:=(.mulL 2 Xz)
abbrev Xbn:A:=(.leaf (.le Xa (.add (.sub (.add (.add Xaw XJ) XH) Xco) XT)))
abbrev Xbw:A:=(.leaf (.le Xa (.sub (.add (.sub (.sub Xd XJ) XH) Xco) XT)))
abbrev XQ:E:=(.mulL 2 Xv)
abbrev Xaf:E:=(.var 19)
abbrev Xcn:E:=(.mulL 2 Xaf)
abbrev Xbq:A:=(.leaf (.le Xa (.add (.sub (.add (.sub (.add Xq XJ) Xi) XH) XQ) Xcn)))
abbrev Xp:E:=(.mulL 2 Xl)
abbrev XA:E:=(.var 20)
abbrev Xbs:A:=(.leaf (.le Xa (.add (.sub (.sub (.add (.sub Xb Xi) Xp) Xs) XQ) XA)))
abbrev XbW:A:=(.leaf (.le Xa (.sub (.add (.add (.sub (.add (.neg Xb) Xi) Xp) Xs) XQ) XA)))
abbrev XB:E:=(.var 21)
abbrev Xbr:A:=(.leaf (.le Xa (.add (.sub (.add (.sub (.sub Xb Xi) Xn) Xl) Xv) XB)))
abbrev Xbv:A:=(.leaf (.le Xa (.sub (.add (.sub (.add (.add (.neg Xb) Xi) Xn) Xl) Xv) XB)))
abbrev Xbc:A:=(.leaf (.alt (.le Xa (.sub Xz Xaf)) (.le Xa Xz)))
abbrev Xbe:A:=(.leaf (.alt (.le Xa (.sub Xaf XA)) (.le Xa (.sub Xaf XB))))
abbrev XaB:E:=(.mulL 3 Xg)
abbrev Xag:E:=(.var 26)
abbrev XbE:A:=(.leaf (.le Xa Xag))
abbrev Xbz:A:=(.leaf (.le Xa (.sub Xc Xag)))
abbrev XD:E:=(.var 27)
abbrev XbF:A:=(.leaf (.le Xa XD))
abbrev XbA:A:=(.leaf (.le Xa (.sub Xc XD)))
abbrev Xx:E:=(.neg Xk)
abbrev XaT:A:=(.leaf (.alt (.le Xa (.add (.sub Xx XA) XD)) (.le Xa (.sub XA XD))))
abbrev Xy:E:=(.neg Xc)
abbrev XaV:A:=(.leaf (.alt Xb8 (.le Xa (.add Xy Xv))))
abbrev XaU:A:=(.leaf (.alt (.le Xa (.neg XS)) (.le Xa (.add Xy XS))))
abbrev XbN:A:=(.leaf (.alt (.le Xa (.neg Xag)) (.le Xa (.add Xy Xag))))
abbrev XaL:E:=(.add Xx Xd)
abbrev Xa5:A:=(.leaf (.alt (.le Xa (.sub Xaw XE)) (.le Xa (.add XaL XE))))
abbrev Xad:E:=(.mulL 2 Xs)
abbrev XN:E:=(.num 4)
abbrev XV:E:=(.neg XN)
abbrev Xba:A:=(.leaf (.alt (.le Xa (.sub (.sub (.sub Xaw XC) Xae) Xp)) (.le Xa (.add (.add (.add (.add XV Xd) XC) Xae) Xp))))
abbrev Xb3:E:=(.mulL 2 Xn)
abbrev Xa3:A:=(.leaf (.alt (.le Xa (.sub (.add (.sub (.sub (.sub Xaw XC) Xb3) Xp) XQ) (.mulL 2 Xag))) (.le Xa (.add (.sub (.add (.add (.add (.add XV Xd) XC) Xb3) Xp) XQ) (.mulL 2 Xag)))))
abbrev Xbb:A:=(.leaf (.alt (.le Xa (.sub (.sub (.sub Xd XJ) XaC) (.mulL 2 XD))) (.le Xa (.add (.add (.add (.sub XV Xd) XJ) XaC) (.mulL 2 XD)))))
abbrev XaQ:A:=(.leaf (.alt (.le Xa (.add (.add (.add Xaw XU) Xz) XD)) (.le Xa (.sub (.sub (.sub XaL XU) Xz) XD))))
abbrev Xa9:A:=(.leaf (.alt (.le Xa (.sub (.sub (.add Xb Xw) Xe) Xj)) (.alt (.le Xa (.neg Xj)) (.alt (.le Xa (.sub (.sub (.add (.add (.sub (.add Xd XE) Xj) Xo) Xw) Xe) Xk)) (.le Xa (.sub Xa (.sub (.add (.add (.sub (.add Xd XE) Xj) Xo) Xw) Xe)))))))
abbrev XbY:A:=(.leaf (.le Xa (.sub Xc Xe)))
abbrev XaG:F:=(.le Xa (.neg Xw))
abbrev Xca:A:=(.leaf (.alt XaG (.alt Xb8 (.le Xa (.sub XM Xc)))))
abbrev Xb6:E:=(.sub Xi XU)
abbrev XaP:F:=(.le Xa (.sub Xb6 Xc))
abbrev XaY:A:=(.leaf (.alt XaG (.alt (.le Xa (.neg Xm)) XaP)))
abbrev Xa0:A:=(.leaf (.alt XaG (.alt (.le Xa (.sub Xm Xc)) (.le Xa (.add (.neg Xi) XU)))))
abbrev XaR:A:=(.leaf (.alt (.le Xa (.add (.neg Xaf) Xa)) (.le Xa (.sub Xaf Xc))))
abbrev XbM:A:=(.leaf (.alt (.le Xa (.add (.neg Xb5) Xk)) (.le Xa (.sub Xb5 XN))))
abbrev XP:E:=(.sub Xg Xf)
abbrev Xaq:E:=(.sub XP XaJ)
abbrev XaK:E:=(.sub Xl Xs)
abbrev XR:E:=(.num 16)
abbrev Xa7:A:=(.leaf (.alt (.le Xa (.sub Xa XaK)) (.le Xa (.sub XaK XR))))
abbrev Xa6:A:=(.leaf (.alt (.le Xa (.sub Xa (.add Xp XaJ))) (.le Xa (.sub (.add Xp XaJ) Xk))))
abbrev Xb7:E:=(.add (.add (.sub Xn (.mulL 1 Xv)) Xm) Xag)
abbrev XbQ:A:=(.leaf (.alt (.le Xa (.sub Xx Xb7)) (.le Xa (.sub Xb7 Xa))))
abbrev Xax:E:=(.num 6)
abbrev XbT:A:=(.leaf (.alt (.le Xa (.sub XN (.add (.sub Xd (.mulL 1 Xz)) XD))) (.le Xa (.sub (.add (.sub Xd (.mulL 1 Xz)) XD) Xax))))
abbrev XG:E:=(.mulL 2 Xg)
abbrev XbR:A:=(.leaf (.alt (.le Xa (.sub XV Xb7)) (.le Xa (.sub Xb7 Xx))))
abbrev X7:E:=(.num 8)
abbrev Xb9:F:=(.le Xa (.sub Xa Xm))
abbrev Xa8:A:=(.leaf (.alt Xb9 (.le Xa (.sub Xm Xk))))
abbrev XaH:F:=(.le Xa (.neg Xb))
abbrev XbO:A:=(.leaf (.alt XaH (.alt (.le Xa (.sub Xb Xk)) (.le Xa (.sub Xo Xc)))))
abbrev XbS:A:=(.leaf (.alt (.le Xa (.sub Xc Xb)) (.alt (.le Xa (.sub Xb (.num 3))) (.le Xa (.neg Xo)))))
abbrev XbL:E:=(.add Xi XQ)
abbrev Xa2:A:=(.leaf (.alt (.le Xa (.sub (.add XC (.mulL 4 Xv)) Xcr)) (.both (.le Xa (.sub (.sub (.sub (.sub XbL Xj) Xe) Xb) Xp)) (.le Xa (.add (.add (.add (.add (.sub (.neg Xi) XQ) Xj) Xe) Xb) Xp)))))
abbrev XaX:A:=(.leaf (.alt Xb8 (.le Xa (.neg Xn))))
abbrev XbD:A:=(.leaf (.le Xa (.sub Xw Xe)))
abbrev Xbx:A:=(.leaf (.le Xa (.sub (.add Xd XE) (.mulL 2 (.var 29)))))
abbrev Xby:A:=(.leaf (.le Xa (.sub (.mulL 2 (.var 29)) Xj)))
abbrev Xcm:A:=(.leaf (.le Xa Xb6))
abbrev Xbo:A:=(.leaf (.le Xa (.add (.sub (.add XC Xc) Xb) Xe)))
abbrev Xbp:A:=(.leaf (.le Xa (.add (.sub (.add XC XM) Xb) Xe)))
abbrev Xbt:A:=(.leaf (.le Xa (.add (.sub (.sub XK (.mulL 4 Xj)) Xae) Xw)))
abbrev Xck:A:=(.leaf (.le Xa (.add (.add Xcs XH) XK)))
abbrev Xav:E:=(.mulL 4 Xt)
abbrev Xcd:A:=(.leaf (.alt XaO (.le Xa (.sub (.add XK Xc) Xav))))
abbrev Xcc:A:=(.leaf (.alt XaO (.alt (.le Xa (.sub (.sub XK (.mulL 4 (.var 24))) Xav)) (.le Xa (.sub (.sub (.add (.neg Xi) XU) (.mulL 4 Xs)) Xav)))))
abbrev Xch:A:=(.leaf (.alt (.le Xa (.sub (.sub (.add (.add Xcs Xe) Xi) XU) Xc)) (.alt (.le Xa (.sub Xb Xj)) (.le Xa (.sub (.sub (.add XC XM) Xb) XbI)))))
abbrev XbZ:A:=(.leaf (.le Xa (.sub (.sub Xc XS) Xe)))
abbrev XbC:A:=(.leaf (.le Xa (.sub Xw XS)))
abbrev XbV:A:=(.leaf (.both (.le XT (.sub (.sub (.add Xd Xco) XJ) XH)) (.le (.sub (.sub (.add Xd Xco) XJ) XH) XT)))
abbrev Xbg:A:=(.leaf (.both (.le XA (.sub (.sub (.add XbL Xs) Xb) Xp)) (.le (.sub (.sub (.add XbL Xs) Xb) Xp) XA)))
abbrev Xbf:A:=(.leaf (.both (.le Xcn (.sub (.sub (.sub XbL Xq) XJ) XH)) (.le (.sub (.sub (.sub XbL Xq) XJ) XH) Xcn)))
abbrev Xbh:A:=(.leaf (.both (.le XB (.sub (.sub (.add (.add Xi Xv) Xn) Xb) Xl)) (.le (.sub (.sub (.add (.add Xi Xv) Xn) Xb) Xl) XB)))
abbrev Xcb:A:=(.leaf (.alt (.le Xa (.neg Xz)) (.le Xa (.neg Xaf))))
abbrev Xbd:A:=(.leaf (.alt (.le Xa (.sub Xaf Xz)) (.le Xa Xaf)))
abbrev XbU:A:=(.leaf (.alt (.le Xa (.sub XA XB)) (.le Xa (.sub XA Xaf))))
abbrev XaZ:A:=(.leaf (.alt XaG (.alt (.le Xa (.sub Xv Xc)) (.le Xa (.neg XM)))))
abbrev Xa4:A:=(.leaf (.alt (.le Xa (.sub XE Xq)) (.le Xa (.sub (.add (.sub (.sub XbI Xi) XQ) XE) Xq))))
abbrev XbH:E:=(.mulL 2 Xq)
abbrev Xbu:A:=(.leaf (.le Xa (.sub (.add Xcr Xae) XbH)))
abbrev Xb1:A:=(.leaf (.le Xa (.sub Xe Xu)))
abbrev Xcl:A:=(.leaf (.le Xa XP))
abbrev Xar:E:=(.var 31)
abbrev Xb2:A:=(.leaf (.le Xa Xar))
abbrev XX:E:=(.num 32)
abbrev X8:E:=(.var 30)
abbrev XL:E:=(.sub XaK Xar)
abbrev Xb0:A:=(.leaf (.le Xa (.sub XL X8)))
abbrev Xcj:A:=(.leaf (.alt (.le Xa (.sub X8 Xa)) (.le Xa (.add (.sub (.neg XX) Xl) Xs))))
abbrev Xan:E:=(.num 64)
abbrev Xb4:E:=(.num 128)
abbrev Xam:E:=(.mulL 3 Xd)
abbrev Xcg:A:=(.leaf (.alt (.le Xa (.sub Xa Xar)) (.le Xa (.sub Xar XX))))
abbrev XbP:A:=(.leaf (.alt (.le Xa (.sub Xy Xf)) (.le Xa (.sub Xf Xa))))
abbrev Xcq:F:=(.le Xa (.sub XR Xm))
abbrev Xcf:A:=(.leaf (.alt (.le Xa (.sub Xy Xl)) (.le Xa (.sub Xl Xa))))
abbrev XbX:A:=(.leaf (.le Xa (.sub (.add (.sub (.add (.sub (.neg Xq) XJ) Xi) XH) XQ) Xcn)))
abbrev Xce:A:=(.leaf (.alt (.le Xa (.sub (.add (.add Xb Xp) Xe) (.var 29))) (.le Xa (.add (.sub (.sub (.add (.add Xb Xp) Xe) Xi) XQ) Xj))))
abbrev Xci:A:=(.leaf (.alt (.le Xa (.sub XB XA)) (.le Xa (.sub XB Xaf))))
abbrev XF:E:=(.var 32)
abbrev XI:E:=(.sub (.add (.add Xd (.mulL 2 Xb6)) Xp) XaJ)
abbrev XY:F:=(.le Xa (.neg Xu))
abbrev Xr:E:=(.var 13)
abbrev Xas:F:=(.le Xa (.sub Xe Xc))
abbrev Xau:E:=(.mulL 38 Xf)
abbrev Xal:E:=(.mulL 1 Xl)
abbrev Xay:E:=(.add Xt (.mulL 3 Xl))
abbrev XaE:E:=(.sub XL (.mulL 3 XF))
abbrev XaD:E:=(.sub (.add (.add Xd XC) Xp) XaJ)
abbrev Xct:E:=(.sub XL (.mulL 3 Xm))
abbrev XO:E:=(.sub (.add Xt Xs) Xl)
abbrev XbK:E:=(.sub Xd XG)
abbrev XaN:E:=(.add Xl Xv)
abbrev XbJ:E:=(.sub XQ XaJ)
abbrev Xao:E:=(.sub (.sub Xv Xn) Xag)
abbrev XaF:E:=(.sub Xt (.mulL 3 Xv))
abbrev Xap:E:=(.sub (.sub Xz XaC) XD)
abbrev Xcp:E:=(.sub (.sub Xd (.mulL 2 Xo)) XT)
abbrev XaM:E:=(.add (.sub XC XbH) (.mulL 6 Xg))
abbrev Ya(x y:E):E:=.sub x y
abbrev Yb(x y:E):F:=.le x y
abbrev Yc(x y:E):E:=.add x y
abbrev Yd(x:F):A:=.leaf x
abbrev Ye(x y:F):F:=.alt x y
abbrev Yf(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31:Int):Lean.RArray Int:=(.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.leaf a3))) (.branch 6 (.branch 5 (.leaf a4) (.leaf a5)) (.branch 7 (.leaf a6) (.leaf a7)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a8) (.leaf a9)) (.branch 11 (.leaf a10) (.leaf a11))) (.branch 14 (.branch 13 (.leaf a12) (.leaf a13)) (.branch 15 (.leaf a14) (.leaf a15))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf a16) (.leaf a17)) (.branch 19 (.leaf a18) (.leaf a19))) (.branch 22 (.branch 21 (.leaf a20) (.leaf a21)) (.branch 23 (.leaf a22) (.leaf a23)))) (.branch 28 (.branch 26 (.branch 25 (.leaf a24) (.leaf a25)) (.branch 27 (.leaf a26) (.leaf a27))) (.branch 30 (.branch 29 (.leaf a28) (.leaf a29)) (.branch 31 (.leaf a30) (.leaf a31))))))
abbrev Yg(a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32:Int):Lean.RArray Int:=(.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf a0) (.leaf a1)) (.branch 3 (.leaf a2) (.leaf a3))) (.branch 6 (.branch 5 (.leaf a4) (.leaf a5)) (.branch 7 (.leaf a6) (.leaf a7)))) (.branch 12 (.branch 10 (.branch 9 (.leaf a8) (.leaf a9)) (.branch 11 (.leaf a10) (.leaf a11))) (.branch 14 (.branch 13 (.leaf a12) (.leaf a13)) (.branch 15 (.leaf a14) (.leaf a15))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf a16) (.leaf a17)) (.branch 19 (.leaf a18) (.leaf a19))) (.branch 22 (.branch 21 (.leaf a20) (.leaf a21)) (.branch 23 (.leaf a22) (.leaf a23)))) (.branch 28 (.branch 26 (.branch 25 (.leaf a24) (.leaf a25)) (.branch 27 (.leaf a26) (.leaf a27))) (.branch 30 (.branch 29 (.leaf a28) (.leaf a29)) (.branch 31 (.leaf a30) (.branch 32 (.leaf a31) (.leaf a32)))))))
end ProximityPrize.SubmissionBinaryLower.ContextRowsHigh73

namespace ProximityPrize.SubmissionBinaryLower.IntSumHigh73.Proof
/-- A weighted sum uses seven bits each for the slot width and the count. -/
instance (u:Nat) : OfNat ProximityPrize.SubmissionBinaryLower.IntSumHigh73.Proof u where
 ofNat := .sum ((u / 128) % 128) (u % 128) (u / 16384)
abbrev d := ProximityPrize.SubmissionBinaryLower.IntSumHigh73.Proof.step
end ProximityPrize.SubmissionBinaryLower.IntSumHigh73.Proof

/- Natural-number evaluation for this positional base. The soundness
proof transports every successful check to the original certificate. -/
namespace ProximityPrize.SubmissionBinaryLower.FastIntSumHigh73
open Int.Internal.Linear
open Lean (RArray)
open IntSumHigh73 (Code Formula Store Proof pick project follow direct68 present)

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
theorem hbase : IntSumHigh73.base67 = 1208925819614629174706176 := rfl

/-- `IntSumHigh73.encode` with core arithmetic only. -/
def encode : Expr → Code
 | .num k => ⟨k, iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (80*(i+1))), 1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val, Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val, (encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val, Int.mul (iabs k) (encode a).rad⟩

theorem encode_eq (e : Expr) : encode e = IntSumHigh73.encode e := by
 induction e with
 | num k => simp only [encode, IntSumHigh73.encode, IntSumHigh73.atom, iabs_eq]
 | var i =>
   have h : (Int.ofNat (1 <<< (80*(i+1))) : Int) = (1208925819614629174706176:Int)^(i+1) := by
     rw [Nat.shiftLeft_eq, one_mul, Int.ofNat_eq_coe, Nat.cast_pow, pow_mul]; norm_num
   simp only [encode, IntSumHigh73.encode, IntSumHigh73.coeff, hbase, h]
 | add a b iha ihb => simp only [encode, IntSumHigh73.encode, IntSumHigh73.inc, iha, ihb, hadd]
 | sub a b iha ihb => simp only [encode, IntSumHigh73.encode, IntSumHigh73.diff, iha, ihb, hsub, hadd]
 | neg a ih =>
   simp only [encode, IntSumHigh73.encode, IntSumHigh73.mul, ih, hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode, IntSumHigh73.encode, IntSumHigh73.mul, ih, iabs_eq, hmul]
 | mulR a k ih => simp only [encode, IntSumHigh73.encode, IntSumHigh73.mul, ih, iabs_eq, hmul]

theorem rad_nonneg (e : Expr) : 0 ≤ (IntSumHigh73.encode e).rad := by
 induction e with
 | num k => simp [IntSumHigh73.encode, IntSumHigh73.atom]
 | var i => simp [IntSumHigh73.encode, IntSumHigh73.coeff]
 | add a b iha ihb => simp only [IntSumHigh73.encode, IntSumHigh73.inc]; omega
 | sub a b iha ihb => simp only [IntSumHigh73.encode, IntSumHigh73.diff]; omega
 | neg a ih => simp only [IntSumHigh73.encode, IntSumHigh73.mul]; simpa using ih
 | mulL k a ih => simp only [IntSumHigh73.encode, IntSumHigh73.mul]; exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [IntSumHigh73.encode, IntSumHigh73.mul]; exact mul_nonneg (abs_nonneg _) ih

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

theorem rowF_eq (f : Formula) : rowF f = IntSumHigh73.row f := by
 cases f with
 | le a b => simp only [rowF, IntSumHigh73.row, IntSumHigh73.diff, encode_eq, hsub, hadd]
 | lt a b =>
   simp only [rowF, IntSumHigh73.row, IntSumHigh73.diff, IntSumHigh73.inc, IntSumHigh73.atom, encode_eq, hsub, hadd]
   simp
 | alt l r => simp [rowF, IntSumHigh73.row, IntSumHigh73.atom]
 | both l r => simp [rowF, IntSumHigh73.row, IntSumHigh73.atom]

theorem row_rad (f : Formula) : 0 ≤ (IntSumHigh73.row f).rad := by
 cases f with
 | le a b => simp only [IntSumHigh73.row, IntSumHigh73.diff]; have := rad_nonneg a; have := rad_nonneg b; omega
 | lt a b =>
   simp only [IntSumHigh73.row, IntSumHigh73.diff, IntSumHigh73.inc, IntSumHigh73.atom]
   have := rad_nonneg a; have := rad_nonneg b; simp; omega
 | alt l r => simp [IntSumHigh73.row, IntSumHigh73.atom]
 | both l r => simp [IntSumHigh73.row, IntSumHigh73.atom]

theorem rowN_eq (f : Formula) : toCode (rowN f) = IntSumHigh73.row f := by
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
  toCode (addN x a c) = IntSumHigh73.inc (IntSumHigh73.mul (Int.ofNat a) (toCode c)) (toCode x) := by
 simp only [addN, toCode, IntSumHigh73.inc, IntSumHigh73.mul, Int.ofNat_eq_coe, Nat.add_eq, Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring

def overN (x : Acc) : Bool := Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 1208925819614629174706176 x.n)

theorem overN_sound (x : Acc) (h : overN x = true) : IntSumHigh73.surplus73 (toCode x) = true := by
 simp only [overN, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int) + ((x.p:Int) - x.n) < IntSumHigh73.base67)) = true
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
  toCode (payN initial g bits n k) = IntSumHigh73.payment (direct68 initial g) bits n k := by
 induction n with
 | zero => simp [payN, IntSumHigh73.payment, toCode, IntSumHigh73.atom]
 | succ n ih =>
   change toCode (addN (payN initial g bits n k) _ _) = IntSumHigh73.inc (IntSumHigh73.packetTerm68 (direct68 initial g) bits k n) (IntSumHigh73.payment (direct68 initial g) bits n k)
   rw [addN_eq, ih, pickRow_eq, rowN_eq]
   rfl

def validN (initial g : Store) : Proof → Bool
 | .sum b n k => overN (payN initial g b n k)
 | .step i p q => validN initial (follow g i false) p && validN initial (follow g i true) q

theorem validN_sound (initial : Store) (p : Proof) :
  ∀ g, validN initial g p = true → IntSumHigh73.valid initial g p = true := by
 induction p with
 | sum b n k =>
   intro g h
   simp only [validN] at h
   simp only [IntSumHigh73.valid, ← payN_eq]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   intro g h
   simp only [validN, Bool.and_eq_true] at h
   simp only [IntSumHigh73.valid, Bool.and_eq_true]
   exact ⟨ihp _ h.1, ihq _ h.2⟩

theorem sumFalse (c : Context) (t : RArray Formula) (p : Proof)
 (h : present c t) (cert : validN t.get t.get p = true) : False :=
 IntSumHigh73.sumFalse c t p h (validN_sound _ p _ cert)
end ProximityPrize.SubmissionBinaryLower.FastIntSumHigh73
