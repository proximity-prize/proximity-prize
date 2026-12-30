import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
/-! Bounded positional representation of integer linear forms. -/
namespace ProximityPrize.SubmissionBinaryLower.uAYu
open Int.Internal.Linear
open Lean (RArray)
abbrev A4w:ℤ:=536870912
abbrev Vec:=ℕ→ℤ
abbrev BmJ:=Vec→ℤ
def D19 (x:Vec):Vec:=fun i=>x (i+1)

inductive ALE:ℤ→ℤ→BmJ→Prop
 | done {r:ℤ} (h:0≤r):ALE 0 r (fun _=>0)
 | put {p r:ℤ} {f:BmJ} (a:ℤ) (ha: |a| ≤r) (h:ALE p r f):
   ALE (a+A4w*p) r (fun x=>a*x 0+f (D19 x))

theorem ALE.nonnegative {p r f} (u:ALE p r f):0≤r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact (abs_nonneg _).trans ha

theorem ALE.weaken {p r s f} (u:ALE p r f) (h:r≤s):ALE p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)

theorem ALE.total {p q r t f g} (u:ALE p r f) (v:ALE q t g):
 ALE (p+q) (r+t) (fun x=>f x+g x):=by
 induction u generalizing q g t with
 | done h=>
   simp only [zero_add]
   exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih=>
   cases v with
   | done ht=>
     simp only [add_zero]
     exact (ALE.put a ha u).weaken (le_add_of_nonneg_right ht)
   | @put q t g b hb v=>
     have h:=ALE.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
     rw [show a+A4w*p+(b+A4w*q)=a+b+A4w*(p+q) by ring]
     convert h using 1
     funext x
     ring

theorem ALE.scale {p r f} (k:ℤ) (u:ALE p r f):
 ALE (k*p) (|k| *r) (fun x=>k*f x):=by
 induction u with
 | done h=>
   simp only [mul_zero]
   exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih=>
   have h:=ALE.put (k*a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
   rw [show k*(a+A4w*p)=k*a+A4w*(k*p) by ring]
   convert h using 1
   funext x
   ring

theorem ALE.zero {p r f} (u:ALE p r f) (bound:r<A4w) (balance:p=0)
 (x:Vec):f x=0:=by
 induction u generalizing x with
 | done=>rfl
 | @put p r f a ha _ ih=>
   have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
   have z:a=0∧p=0:=by unfold A4w at*;omega
   simp only [z.1,zero_mul,zero_add]
   exact ih bound z.2 _

structure Code where
 val:ℤ
 rad:ℤ

def coeff (i:ℕ):Code:=⟨A4w ^ i,1⟩
def inc (u v:Code):Code:=⟨u.val+v.val,u.rad+v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a*u.val, |a| *u.rad⟩
def atom (n:ℤ):Code:=⟨n,|n|⟩
def diff (u v:Code):Code:=⟨u.val -v.val,u.rad+v.rad⟩

abbrev Agv (q:Code) (f:BmJ):=ALE q.val q.rad f

theorem Dz2 (i:ℕ):Agv (coeff i) (fun x=>x i):=by
 induction i with
 | zero=>
   have a:=ALE.put 1 (show |(1:ℤ)| ≤1 by decide) (.done (by decide))
   simpa [Agv,coeff] using a
 | succ i ih=>
   have a:=ALE.put 0 (show |(0:ℤ)| ≤(coeff i).rad by simp [coeff]) ih
   simpa [Agv,coeff,D19,pow_succ',A4w] using a

theorem Bo3 (n:ℤ):Agv (atom n) (fun x=>n*x 0):=by
 have h:=ALE.put n le_rfl (.done (abs_nonneg _))
 simpa [Agv,atom] using h

theorem BmQ {u v f g} (a:Agv u f) (b:Agv v g):
 Agv (diff u v) (fun x=>f x -g x):=by
 simpa [diff,Agv,sub_eq_add_neg] using a.total (b.scale (-1))

def encode:Expr→Code
 | .num k=>atom k
 | .var i=>coeff (i+1)
 | .add a b=>inc (encode a) (encode b)
 | .sub a b=>diff (encode a) (encode b)
 | .neg a=>mul (-1) (encode a)
 | .mulL k a | .mulR a k=>mul k (encode a)

def eval:Expr→BmJ
 | .num k=>fun x=>k*x 0
 | .var i=>fun x=>x (i+1)
 | .add a b=>fun x=>eval a x+eval b x
 | .sub a b=>fun x=>eval a x -eval b x
 | .neg a=>fun x=> -eval a x
 | .mulL k a | .mulR a k=>fun x=>k*eval a x

theorem CWx (e:Expr):Agv (encode e) (eval e):=by
 induction e with
 | num k=>exact Bo3 k
 | var i=>exact Dz2 _
 | add _ _ a b=>exact a.total b
 | sub _ _ a b=>exact BmQ a b
 | neg _ a=>simpa [Agv,eval,encode,mul] using a.scale (-1)
 | mulL k _ a | mulR _ k a=>exact a.scale k

def inputs (c:Context):Vec
 | 0=>1
 | i+1=>c.get i

theorem DEe (c:Context) (e:Expr):eval e (inputs c)=e.denote c:=by
 induction e<;>simp [eval,inputs,Expr.denote,Var.denote, *,mul_comm]
inductive Lh where
 | le (a b:Expr)
 | lt (a b:Expr)
 | alt (l r:Lh)
 | both (l r:Lh)

def seen (c:Context):Lh→Prop
 | .le a b=>a.denote c≤b.denote c
 | .lt a b=>a.denote c<b.denote c
 | .alt p q=>seen c p∨seen c q
 | .both p q=>seen c p∧seen c q

def pick (s:Bool):Lh→Lh
 | .alt p q=>bif s then q else p
 | p=>p
def project (s:Bool):Lh→Lh
 | .both p q=>bif s then q else p
 | p=>p

def row:Lh→Code
 | .le a b=>diff (encode a) (encode b)
 | .lt a b=>diff (inc (encode a) (atom 1)) (encode b)
 | _=>atom 0

def Can (c:Context) (q:Code):=∃ f,Agv q f∧f (inputs c)≤0
theorem BDq (c:Context):Can c (atom 0):=
 ⟨_,Bo3 0,by simp⟩

abbrev AZV:=Nat→Lh
def known (c:Context) (g:AZV):Prop:=∀ i,seen c (g i)
def follow (g:AZV) (i:Nat) (s:Bool):AZV:=
 fun j=>bif Nat.beq j i then pick s (g i) else g j

theorem choose {c:Context} {g:AZV} (h:known c g) (i:Nat):
  known c (follow g i false)∨known c (follow g i true):=by
 have step (s:Bool) (hs:seen c (pick s (g i))):known c (follow g i s):=by
  intro j
  by_cases e:j=i
  ·simpa [follow,e] using hs
  ·simpa [follow,e] using h j
 have split:seen c (pick false (g i))∨seen c (pick true (g i)):=by
  have u:=h i
  cases eq:g i<;>rw [eq] at u<;>simp_all only [pick,seen,Bool.cond_false,Bool.cond_true,or_self]
  tauto
 exact split.imp (step false) (step true)

theorem extract {c:Context} {u:Lh} (h:seen c u) (s:Bool):
 Can c (row (project s u)):=by
 have a:seen c (project s u):=by
  cases u<;>cases s<;>simp [project,seen] at* <;>tauto
 generalize project s u=v at a ⊢
 cases v with
 | le x y=>
   refine ⟨_,BmQ (CWx x) (CWx y),?_⟩
   simp only [DEe]
   exact sub_nonpos.mpr a
 | lt x y=>
   have step:Agv (inc (encode x) (atom 1)) (fun v=>eval x v+1*v 0):=
    (CWx x).total (Bo3 1)
   refine ⟨_,BmQ step (CWx y),?_⟩
   simp only [DEe,inputs,one_mul]
   exact sub_nonpos.mpr (Int.add_one_le_of_lt a)
 | alt | both=>exact BDq _

theorem combine {c:Context} {x y:Code} (m:ℕ) (p:Can c x) (q:Can c y):
 Can c (inc (mul m x) y):=by
 obtain ⟨f,a,u⟩:=p
 obtain ⟨g,b,v⟩:=q
 exact ⟨_,(a.scale (m:ℤ)).total b,
   add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) u) v⟩

def over (x:Code):Bool:=
 decide (0<x.val) && decide (x.rad+x.val<A4w)

theorem AKg {c:Context} {x:Code} (p:Can c x) (b:over x):False:=by
 obtain ⟨f,a,u⟩:=p
 simp only [over,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=BmQ a (Bo3 x.val)
 have small:(diff x (atom x.val)).rad<A4w:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq:=d.zero small (sub_self _) (inputs c)
 simp only [inputs,mul_one,sub_eq_zero] at eq
 exact b.1.not_ge (eq ▸ u)

/--The low eleven bits in a AsB select a hypothesis and projection.
The remaining bits give the Ayv. The soundness proof IzN for
every AK2 and does not assume any property of the encoding. -/
def uq0 (g:AZV) (bits AK2 i:Nat):Code:=
 let z:=AK2>>>(i*bits)
 let a:=(z % (1<<<bits))/2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z/2 % 1024))))

noncomputable def CRW (g:AZV) (bits n AK2:Nat):Code:=
 Nat.rec (motive:=fun _=>Code) (atom 0)
  (fun i acc=>inc (uq0 g bits AK2 i) acc) n

theorem nonpos {c:Context} {g:AZV} (h:known c g) (b n k:Nat):
 Can c (CRW g b n k):=by
 induction n with
 | zero=>exact BDq _
 | succ n ih=>
   change Can c (inc (uq0 g b k n) (CRW g b n k))
   unfold uq0
   exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i:Nat) (l r:Proof)
 | sum (bits n k:Nat)
/--A proof can also cite an original assumption directly. The first 512
positions of the initial context have a second address,starting at 512.
Both contexts contain true formulas,so soundness is independent of the
choice of address. -/
def uqs (initial g:AZV):AZV:=
 fun i=>bif Nat.ble 512 i then initial (i-512) else g i

theorem u1y {c:Context} {initial g:AZV}
 (h₀:known c initial) (h:known c g):
 known c (uqs initial g):=by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 ·exact h i
 ·exact h₀ (i-512)

noncomputable def valid (initial g:AZV):Proof→Bool
 | .sum b n k=>over (CRW (uqs initial g) b n k)
 | .step i p q=>valid initial (follow g i false) p && valid initial (follow g i true) q

theorem impossible {c:Context} {initial g:AZV} (h₀:known c initial)
 (t:Proof) (h:known c g) (check:valid initial g t):False:=by
 induction t generalizing g with
 | sum b n k=>
   exact AKg (nonpos (u1y h₀ h) b n k) check
 | step i p q ih jh=>
   rw [valid,Bool.and_eq_true] at check
   exact (choose h i).elim (fun l=>ih l check.1) (fun r=>jh r check.2)

def present (c:Context):RArray Lh→Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a∧present c b

theorem load {c:Context} {t:RArray Lh} (h:present c t):
 known c t.get:=by
 intro i
 induction t with
 | leaf f=>exact h
 | branch n a b l r=>
   change present c a∧present c b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   ·rw [← RArray.get_eq_getImpl];exact l h.1
   ·rw [← RArray.get_eq_getImpl];exact r h.2

theorem WO (c:Context) (t:RArray Lh) (p:Proof)
 (h:present c t) (cert:valid t.get t.get p):False:=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.uAYu
