import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.nRx
open Int.Internal.Linear
open Lean (RArray)
abbrev apH:ℤ:=536870912
abbrev Vec:=ℕ->ℤ
abbrev axx:=Vec->ℤ
def bH0(x:Vec):Vec:=fun i=>x (i+1)
inductive SL:ℤ->ℤ->axx->Prop
 | done {r:ℤ}(h:0<=r):SL 0 r (fun _=>0)
 | put {p r:ℤ}{f:axx}(a:ℤ)(ha: |a| <= r)(h:SL p r f):
  SL (a+apH*p) r (fun x=>a*x 0+f (bH0 x))
lemma SL.nonnegative{p r f}(u:SL p r f):0<=r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact(abs_nonneg _).trans ha
lemma SL.weaken{p r s f}(u:SL p r f)(h:r<=s):SL p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
lemma SL.total{p q r t f g}(u:SL p r f)(v:SL q t g):
 SL (p+q) (r+t) (fun x=>f x+g x):=by
 induction u generalizing q g t with
 | done h=>
  simp only[zero_add]
  exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih=>
  cases v with
  | done ht=>
   simp only[add_zero]
   exact(SL.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v=>
   have h:=SL.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
   rw[show a+apH*p+(b+apH*q)=a+b+apH*(p+q) by ring]
   convert h using 1
   funext x
   ring
lemma SL.scale{p r f}(k:ℤ)(u:SL p r f):
 SL (k*p) (|k| *r) (fun x=>k*f x):=by
 induction u with
 | done h=>
  simp only[mul_zero]
  exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih=>
  have h:=SL.put (k*a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw[show k*(a+apH*p)=k*a+apH*(k*p) by ring]
  convert h using 1
  funext x
  ring
lemma SL.zero{p r f}(u:SL p r f)(bound:r < apH)(b:p=0)
 (x:Vec):f x=0:=by
 induction u generalizing x with
 | done=>rfl
 | @put p r f a ha _ ih=>
  have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
  have z:a=0/\p=0:=by unfold apH at *;omega
  simp only[z.1,zero_mul,zero_add]
  exact ih bound z.2 _
structure Code where
 val:ℤ
 rad:ℤ
inductive jE where
 | le (a b:Expr)
 | lt (a b:Expr)
 | alt (l r:jE)
 | both (l r:jE)
inductive Proof where
 | step (i:Nat)(l r:Proof)
 | sum (bits n k:Nat)
