import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ
open Int.Internal.Linear
open Lean (RArray)
abbrev zHh:ℤ :=4503599627370496
abbrev Vec:= ℕ -> ℤ
abbrev zHF:=Vec-> ℤ
def qvR (x:Vec):Vec:=fun i => x (i+1)
inductive Fits:ℤ -> ℤ ->zHF->Prop
 | done {r:ℤ} (h:0<=r):Fits 0 r (fun _ => 0)
 | put {p r:ℤ} {f:zHF} (a:ℤ) (ha : |a| <=r) (h:Fits p r f) :
   Fits (a+zHh*p) r (fun x => a*x 0+f (qvR x))
theorem Fits.nonnegative {p r f} (u:Fits p r f):0<=r:=by
 cases u with
 | done h => exact h
 | put a ha => exact (abs_nonneg _).trans ha
theorem Fits.weaken {p r s f} (u:Fits p r f) (h:r<=s):Fits p s f:=by
 induction u with
 | done hn => exact .done (hn.trans h)
 | put a ha _ ih => exact .put a (ha.trans h) (ih h)
theorem Fits.total {p q r t f g} (u:Fits p r f) (v:Fits q t g) :
 Fits (p+q) (r+t) (fun x => f x+g x):=by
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
     have h:=Fits.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
     rw [show a+zHh*p+(b+zHh*q)=a+b+zHh*(p+q) by ring]
     convert h using 1
     funext x
     ring
theorem Fits.scale {p r f} (k:ℤ) (u:Fits p r f) :
 Fits (k*p) (|k| *r) (fun x => k*f x):=by
 induction u with
 | done h =>
   simp only [mul_zero]
   exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih =>
   have h:=Fits.put (k*a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
   rw [show k*(a+zHh*p)=k*a+zHh*(k*p) by ring]
   convert h using 1
   funext x
   ring
theorem Fits.zero {p r f} (u:Fits p r f) (bound:r < zHh) (balance:p=0)
 (x:Vec):f x=0:=by
 induction u generalizing x with
 | done => rfl
 | @put p r f a ha _ ih =>
   have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
   have z:a=0/\p=0:=by unfold zHh at *;omega
   simp only [z.1,zero_mul,zero_add]
   exact ih bound z.2 _
structure Code where
 val:ℤ
 rad:ℤ
def coeff (i:ℕ):Code:=⟨zHh ^ i,1⟩
def inc (u v:Code):Code:=⟨u.val+v.val,u.rad+v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a*u.val,|a| * u.rad⟩
def atom (n:ℤ):Code:=⟨n,|n|⟩
def diff (u v:Code):Code:=⟨u.val - v.val,u.rad+v.rad⟩
abbrev zH7 (q:Code) (f:zHF):=Fits q.val q.rad f
theorem coeff_ok (i:ℕ):zH7 (coeff i) (fun x => x i):=by
 induction i with
 | zero =>
   have a:=Fits.put 1 (show |(1:ℤ)| <=1 by decide) (.done (by decide))
   simpa [zH7,coeff] using a
 | succ i ih =>
   have a:=Fits.put 0 (show |(0:ℤ)| <=(coeff i).rad by simp [coeff]) ih
   simpa [zH7,coeff,qvR,pow_succ',zHh] using a
theorem atom_ok (n:ℤ):zH7 (atom n) (fun x => n*x 0):=by
 have h:=Fits.put n le_rfl (.done (abs_nonneg _))
 simpa [zH7,atom] using h
theorem diff_ok {u v f g} (a:zH7 u f) (b:zH7 v g) :
 zH7 (diff u v) (fun x => f x - g x):=by
 simpa [diff,zH7,sub_eq_add_neg] using a.total (b.scale (-1))
def encode:Expr->Code
 | .num k => atom k
 | .var i => coeff (i+1)
 | .add a b => inc (encode a) (encode b)
 | .sub a b => diff (encode a) (encode b)
 | .neg a => mul (-1) (encode a)
 | .mulL k a | .mulR a k => mul k (encode a)
def eval:Expr->zHF
 | .num k => fun x => k*x 0
 | .var i => fun x => x (i+1)
 | .add a b => fun x => eval a x+eval b x
 | .sub a b => fun x => eval a x - eval b x
 | .neg a => fun x => -eval a x
 | .mulL k a | .mulR a k => fun x => k*eval a x
theorem enc_ok (e:Expr):zH7 (encode e) (eval e):=by
 induction e with
 | num k => exact atom_ok k
 | var i => exact coeff_ok _
 | add _ _ a b => exact a.total b
 | sub _ _ a b => exact diff_ok a b
 | neg _ a => simpa [zH7,eval,encode,mul] using a.scale (-1)
 | mulL k _ a|mulR _ k a => exact a.scale k
def inputs (c:Context):Vec
 | 0 => 1
 | i+1 => c.get i
theorem eval_ok (c:Context) (e:Expr):eval e (inputs c)=e.denote c:=by
 induction e <;> simp [eval,inputs,Expr.denote,Var.denote, *,mul_comm]
inductive Formula where
 | le (a b:Expr)
 | lt (a b:Expr)
 | alt (l r:Formula)
 | both (l r:Formula)
def seen (c:Context):Formula->Prop
 | .le a b => a.denote c<=b.denote c
 | .lt a b => a.denote c < b.denote c
 | .alt p q => seen c p\/seen c q
 | .both p q => seen c p/\seen c q
def pick (s:Bool):Formula->Formula
 | .alt p q => bif s then q else p
 | p => p
def project (s:Bool):Formula->Formula
 | .both p q => bif s then q else p
 | p => p
def row:Formula->Code
 | .le a b => diff (encode a) (encode b)
 | .lt a b => diff (inc (encode a) (atom 1)) (encode b)
 | _ => atom 0
def Can (c:Context) (q:Code):= ∃ f,zH7 q f/\f (inputs c)<=0
theorem zero_ok (c:Context):Can c (atom 0):=
 ⟨_,atom_ok 0,by simp⟩
abbrev Store:=Nat->Formula
def known (c:Context) (g:Store):Prop:= ∀ i,seen c (g i)
def follow (g:Store) (i:Nat) (s:Bool):Store:=
 fun j => bif Nat.beq j i then pick s (g i) else g j
theorem choose {c:Context} {g:Store} (h:known c g) (i:Nat) :
  known c (follow g i false)\/known c (follow g i true):=by
 have step (s:Bool) (hs:seen c (pick s (g i))):known c (follow g i s):=by
  intro j
  by_cases e:j=i
  ·simpa [follow,e] using hs
  ·simpa [follow,e] using h j
 have split:seen c (pick false (g i))\/seen c (pick true (g i)):=by
  have u:=h i
  cases eq:g i <;> rw [eq] at u <;> simp_all only [pick,seen,Bool.cond_false,Bool.cond_true,or_self]
  tauto
 exact split.imp (step false) (step true)
theorem extract {c:Context} {u:Formula} (h:seen c u) (s:Bool) :
 Can c (row (project s u)):=by
 have a:seen c (project s u):=by
  cases u <;> cases s <;> simp [project,seen] at * <;> tauto
 generalize project s u=v at a ⊢
 cases v with
 | le x y =>
   refine ⟨_,diff_ok (enc_ok x) (enc_ok y),?_⟩
   simp only [eval_ok]
   exact sub_nonpos.mpr a
 | lt x y =>
   have step:zH7 (inc (encode x) (atom 1)) (fun v => eval x v+1*v 0):=
    (enc_ok x).total (atom_ok 1)
   refine ⟨_,diff_ok step (enc_ok y),?_⟩
   simp only [eval_ok,inputs,one_mul]
   exact sub_nonpos.mpr (Int.add_one_le_of_lt a)
 | alt|both => exact zero_ok _
theorem combine {c:Context} {x y:Code} (m:ℕ) (p:Can c x) (q:Can c y) :
 Can c (inc (mul m x) y):=by
 obtain ⟨f,a,u⟩:=p
 obtain ⟨g,b,v⟩:=q
 exact ⟨_,(a.scale (m:ℤ)).total b,
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) u) v⟩
def over (x:Code):Bool:=
 decide (0 < x.val) && decide (x.rad+x.val < zHh)
theorem excess {c:Context} {x:Code} (p:Can c x) (b:over x):False:=by
 obtain ⟨f,a,u⟩:=p
 simp only [over,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=diff_ok a (atom_ok x.val)
 have small:(diff x (atom x.val)).rad < zHh:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq:=d.zero small (sub_self _) (inputs c)
 simp only [inputs,mul_one,sub_eq_zero] at eq
 exact b.1.not_ge (eq ▸ u)
def uq0 (g:Store) (bits packet i:Nat):Code:=
 let z:=packet >>> (i*bits)
 let a:=(z % (1 <<< bits)) / 2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z / 2 % 1024))))
noncomputable def payment (g:Store) (bits n packet:Nat):Code:=
 Nat.rec (motive:=fun _ => Code) (atom 0)
  (fun i acc => inc (uq0 g bits packet i) acc) n
theorem nonpos {c:Context} {g:Store} (h:known c g) (b n k:Nat) :
 Can c (payment g b n k):=by
 induction n with
 | zero => exact zero_ok _
 | succ n ih =>
   change Can c (inc (uq0 g b k n) (payment g b n k))
   unfold uq0
   exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i:Nat) (l r:Proof)
 | sum (bits n k:Nat)
def uqs (initial g:Store):Store:=
 fun i => bif Nat.ble 512 i then initial (i-512) else g i
theorem u1y {c:Context} {initial g:Store}
 (h₀ : known c initial) (h:known c g) :
 known c (uqs initial g):=by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 ·exact h i
 ·exact h₀ (i-512)
noncomputable def valid (initial g:Store):Proof->Bool
 | .sum b n k => over (payment (uqs initial g) b n k)
 | .step i p q => valid initial (follow g i false) p && valid initial (follow g i true) q
theorem impossible {c:Context} {initial g:Store} (h₀ : known c initial)
 (t:Proof) (h:known c g) (check:valid initial g t):False:=by
 induction t generalizing g with
 | sum b n k =>
   exact excess (nonpos (u1y h₀ h) b n k) check
 | step i p q ih jh =>
   rw [valid,Bool.and_eq_true] at check
   exact (choose h i).elim (fun l => ih l check.1) (fun r => jh r check.2)
def present (c:Context):RArray Formula->Prop
 | .leaf f => seen c f
 | .branch _ a b => present c a/\present c b
theorem load {c:Context} {t:RArray Formula} (h:present c t) :
 known c t.get:=by
 intro i
 induction t with
 | leaf f => exact h
 | branch n a b l r =>
   change present c a/\present c b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   ·rw [← RArray.get_eq_getImpl];exact l h.1
   ·rw [← RArray.get_eq_getImpl];exact r h.2
theorem qvs (c:Context) (t:RArray Formula) (p:Proof)
 (h:present c t) (cert:valid t.get t.get p):False:=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.FastSum73
open Int.Internal.Linear
open Lean (RArray)
open ugQ (Code Formula Store Proof pick project follow uqs present)
def iabs:Int->Int
 | .ofNat n => .ofNat n
 | .negSucc n => .ofNat (n+1)
theorem iabs_eq (a:Int):iabs a = |a| :=by
 cases a with
 | ofNat n => simp [iabs]
 | negSucc n =>
   show Int.ofNat (n+1) = |Int.negSucc n|
   rw [abs_of_neg (Int.negSucc_lt_zero n),Int.negSucc_eq,Int.ofNat_eq_coe]
   push_cast;ring
theorem hadd (a b:Int):Int.add a b=a+b:=rfl
theorem hsub (a b:Int):Int.sub a b=a - b:=rfl
theorem hmul (a b:Int):Int.mul a b=a*b:=rfl
theorem hneg (a:Int):Int.neg a = -a:=rfl
theorem hbase:ugQ.zHh=4503599627370496:=rfl
def encode:Expr->Code
 | .num k => ⟨k,iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (52*(i+1))),1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val,(encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val,Int.mul (iabs k) (encode a).rad⟩
theorem encode_eq (e:Expr):encode e=ugQ.encode e:=by
 induction e with
 | num k => simp only [encode,ugQ.encode,ugQ.atom,iabs_eq]
 | var i =>
   have h:(Int.ofNat (1 <<< (52*(i+1))):Int)=(4503599627370496:Int)^(i+1):=by
     rw [Nat.shiftLeft_eq,one_mul,Int.ofNat_eq_coe,Nat.cast_pow,pow_mul];norm_num
   simp only [encode,ugQ.encode,ugQ.coeff,hbase,h]
 | add a b iha ihb => simp only [encode,ugQ.encode,ugQ.inc,iha,ihb,hadd]
 | sub a b iha ihb => simp only [encode,ugQ.encode,ugQ.diff,iha,ihb,hsub,hadd]
 | neg a ih =>
   simp only [encode,ugQ.encode,ugQ.mul,ih,hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode,ugQ.encode,ugQ.mul,ih,iabs_eq,hmul]
 | mulR a k ih => simp only [encode,ugQ.encode,ugQ.mul,ih,iabs_eq,hmul]
theorem rad_nonneg (e:Expr):0<=(ugQ.encode e).rad:=by
 induction e with
 | num k => simp [ugQ.encode,ugQ.atom]
 | var i => simp [ugQ.encode,ugQ.coeff]
 | add a b iha ihb => simp only [ugQ.encode,ugQ.inc];omega
 | sub a b iha ihb => simp only [ugQ.encode,ugQ.diff];omega
 | neg a ih => simp only [ugQ.encode,ugQ.mul];simpa using ih
 | mulL k a ih => simp only [ugQ.encode,ugQ.mul];exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [ugQ.encode,ugQ.mul];exact mul_nonneg (abs_nonneg _) ih
structure Acc where
 p:Nat
 n:Nat
 r:Nat
def zHz (x:Acc):Code:=⟨(x.p:Int) - x.n,x.r⟩
def qvS (c:Code):Acc:=⟨c.val.toNat,(Int.neg c.val).toNat,c.rad.toNat⟩
def qvt:Formula->Code
 | .le a b => ⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .lt a b => ⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
              Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _ => ⟨0,0⟩
def qul (f:Formula):Acc:=qvS (qvt f)
theorem qwy (f:Formula):qvt f=ugQ.row f:=by
 cases f with
 | le a b => simp only [qvt,ugQ.row,ugQ.diff,encode_eq,hsub,hadd]
 | lt a b =>
   simp only [qvt,ugQ.row,ugQ.diff,ugQ.inc,ugQ.atom,encode_eq,hsub,hadd]
   simp
 | alt l r => simp [qvt,ugQ.row,ugQ.atom]
 | both l r => simp [qvt,ugQ.row,ugQ.atom]
theorem row_rad (f:Formula):0<=(ugQ.row f).rad:=by
 cases f with
 | le a b => simp only [ugQ.row,ugQ.diff];have:=rad_nonneg a;have:=rad_nonneg b;omega
 | lt a b =>
   simp only [ugQ.row,ugQ.diff,ugQ.inc,ugQ.atom]
   have:=rad_nonneg a;have:=rad_nonneg b;simp;omega
 | alt l r => simp [ugQ.row,ugQ.atom]
 | both l r => simp [ugQ.row,ugQ.atom]
theorem qwz (f:Formula):zHz (qul f)=ugQ.row f:=by
 have h:=row_rad f
 rw [← qwy] at h ⊢
 simp only [qul,qvS,zHz]
 congr 1
 · exact Int.toNat_sub_toNat_neg _
 · exact Int.toNat_of_nonneg h
def qyB (s:Bool):Formula->Acc
 | .le a b => qul (.le a b)
 | .lt a b => qul (.lt a b)
 | .alt _ _ => ⟨0,0,0⟩
 | .both p q => bif s then qul q else qul p
theorem qwA (s:Bool) (f:Formula):qyB s f=qul (project s f):=by
 cases f <;> cases s <;> rfl
def atN {α : Type} (g:Nat-> α) (a:Nat) : α :=
 Nat.rec (motive:=fun _ => α) (g 0) (fun m _ => g (Nat.succ m)) a
theorem qyC {α : Type} (g:Nat-> α) (a:Nat):atN g a=g a:=by
 cases a <;> rfl
def qwB (x:Acc) (a:Nat) (c:Acc):Acc:=
 ⟨Nat.add x.p (Nat.mul a c.p),Nat.add x.n (Nat.mul a c.n),Nat.add x.r (Nat.mul a c.r)⟩
theorem qwC (x:Acc) (a:Nat) (c:Acc) :
  zHz (qwB x a c)=ugQ.inc (ugQ.mul (Int.ofNat a) (zHz c)) (zHz x):=by
 simp only [qwB,zHz,ugQ.inc,ugQ.mul,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring
def qvT (x:Acc):Bool:=Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 4503599627370496 x.n)
theorem quI (x:Acc) (h:qvT x=true):ugQ.over (zHz x)=true:=by
 simp only [qvT,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int)+((x.p:Int) - x.n) < ugQ.zHh))=true
 rw [hbase]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 omega
def qvq (initial g:Store) (a:Nat) (s:Bool):Acc:=
 bif Nat.ble 512 a then atN (fun j => qyB s (initial j)) (a - 512) else atN (fun j => qyB s (g j)) a
def qvr (initial g:Store) (a:Nat) (s:Bool):Acc:=
 bif s then qvq initial g a true else qvq initial g a false
theorem qva (initial g:Store) (a:Nat) (s:Bool) :
  qvr initial g a s=qul (project s (uqs initial g a)):=by
 have h:qvq initial g a s=qul (project s (uqs initial g a)):=by
  unfold qvq uqs
  cases Nat.ble 512 a <;> simp only [cond,qyC,qwA]
 cases s <;> exact h
def qwD (initial g:Store) (bits n k:Nat):Acc:=
 Nat.rec (motive:=fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
  let z:=k >>> (i*bits)
  qwB acc ((z % (1 <<< bits)) / 2048) (qvr initial g (z/2 % 1024) (Nat.beq (z%2) 1))) n
theorem qwE (initial g:Store) (bits n k:Nat) :
  zHz (qwD initial g bits n k)=ugQ.payment (uqs initial g) bits n k:=by
 induction n with
 | zero => simp [qwD,ugQ.payment,zHz,ugQ.atom]
 | succ n ih =>
   change zHz (qwB (qwD initial g bits n k) _ _)=ugQ.inc (ugQ.uq0 (uqs initial g) bits k n) (ugQ.payment (uqs initial g) bits n k)
   rw [qwC,ih,qva,qwz]
   rfl
def qtH (g:Store) (i:Nat) (s:Bool):Store:=
 fun j => @Bool.rec (fun _ => Formula) (g j) (pick s (g i)) (Nat.beq j i)
theorem qtJ (g:Store) (i:Nat) (s:Bool):qtH g i s=follow g i s:=by
 funext j;unfold qtH follow;cases Nat.beq j i <;> rfl
def zIc (initial g:Store):Proof->Bool
 | .sum b n k => qvT (qwD initial g b n k)
 | .step i p q => zIc initial (qtH g i false) p && zIc initial (qtH g i true) q
theorem qum (initial:Store) (p:Proof) :
  ∀ g,zIc initial g p=true->ugQ.valid initial g p=true:=by
 induction p with
 | sum b n k =>
   intro g h
   simp only [zIc] at h
   simp only [ugQ.valid,← qwE]
   exact quI _ h
 | step i p q ihp ihq =>
   intro g h
   simp only [zIc,Bool.and_eq_true] at h
   simp only [ugQ.valid,Bool.and_eq_true]
   rw [← qtJ g i false,← qtJ g i true]
   exact ⟨ihp _ h.1,ihq _ h.2⟩
theorem sumFalse (c:Context) (t:RArray Formula) (p:Proof)
 (h:present c t) (cert:zIc t.get t.get p=true):False:=
 ugQ.qvs c t p h (qum _ p _ cert)
end ProximityPrize.SubmissionBinaryLower.FastSum73
namespace ProximityPrize.SubmissionBinaryLower.ugQ
theorem sumFalse (c:Int.Internal.Linear.Context) (t:Lean.RArray Formula) (p:Proof)
 (h:present c t) (cert:FastSum73.zIc t.get t.get p=true):False:=
 FastSum73.sumFalse c t p h cert
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev jI (h k:Nat):Proof:=
 Proof.sum (11+(h >>> 17)+1) (h%128) (kLr 11 h k)
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
noncomputable section
open Lean (RArray)
open Int.Internal.Linear
private abbrev B {α : Type}:= @RArray.branch α
private abbrev L {α : Type}:= @RArray.leaf α
private abbrev V:=Expr.var
private abbrev K:=Expr.num
private abbrev M:=Expr.mulL
private abbrev A:=Expr.add
private abbrev S:=Expr.sub
private abbrev N:=Expr.neg
private abbrev F:=Formula.le
private abbrev T:=Formula.lt
private abbrev O:=Formula.alt
private abbrev P:=Formula.both
private abbrev Q:=Formula.le (.num 0)
private abbrev H (e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev C (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev D (i:ℕ):=Expr.neg (.var i)
abbrev qvu:=L (Q (V 7))
abbrev jSC:=V 15
abbrev qwF:=S (K 1) jSC
abbrev zHV:=L (Q qwF)
abbrev quJ:=L (Q (V 11))
abbrev qwG:=S (K 1) (V 7)
abbrev qwH:=L (Q (S qwG (V 11)))
abbrev jSg:=S (V 3) (V 6)
abbrev qvb:=L (Q jSg)
abbrev jSH:=V 16
abbrev qts:=L (Q jSH)
abbrev jSk:=C 2 5
abbrev qwI:=A jSk (C 4 14)
abbrev qyD:=L (Q (S qwI jSH))
abbrev jST:=C 2 7
abbrev qwJ:=A (V 0) jST
abbrev qvc:=S qwJ jSH
abbrev qvU:=L (Q (A (C (-2) 4) (V 5)))
abbrev jS0:=C 2 4
abbrev qvd:=L (Q (S (A (K 1) jS0) (V 5)))
abbrev qvV:=L (Q (A (A (S (D 3) jS0) (C 3 5)) (V 7)))
abbrev jSL:=V 14
abbrev quK:=L (Q jSL)
abbrev qtt:=L (Q (V 2))
abbrev jSh:=L (Q (V 9))
abbrev qvW:=L (Q (S (A (D 1) (C 2 2)) (V 5)))
abbrev jSK:=V 12
abbrev quL:=L (Q (A (A (V 0) (C 3 7)) jSK))
abbrev jSr:=C 4 10
abbrev jSN:=V 17
abbrev qvX:=A (K 1) (C 4 12)
abbrev qwK:=L (Q (A qvX jSN))
abbrev zIx:=C 4 7
abbrev qvY:=A (C (-2) 1) zIx
abbrev qup:=C 3 16
abbrev jSc:=C 2 3
abbrev qvZ:=A (A jSc jST) jSr
abbrev qwL:=L (Q (A qvZ jSH))
abbrev jSl:=C 2 10
abbrev qyE:=A (A (S (V 3) (V 5)) (V 7)) jSl
abbrev zIA:=C 2 14
abbrev qyF:=S (S (A (D 3) (V 5)) (V 7)) jSl
abbrev jSs:=Q (D 2)
abbrev jSJ:=V 10
abbrev qyG:=S (S (D 2) (V 9)) jSJ
abbrev qyH:=A (S (A (V 3) (V 4)) (V 5)) jSJ
abbrev zJ1:=C 4 4
abbrev qyI:=A (A (S (A (A (K 2) jSc) zJ1) jSk) jST) jSr
abbrev jS6:=C 2 15
abbrev qw0:=S (A (A (D 0) jSc) jSr) (C 4 11)
abbrev quq:=C 2 18
abbrev qw1:=A (S (S (V 0) jSc) jSr) (C 4 11)
abbrev qyJ:=A (S (A (V 1) jSc) (V 5)) jSr
abbrev qu1:=C 2 19
abbrev qyK:=A (S (A (D 3) (V 5)) jSl) jSK
abbrev jSM:=V 20
abbrev qyL:=A (S (S (V 3) (V 5)) (V 9)) jSJ
abbrev jSS:=V 21
abbrev qwM:=O (Q (D 18)) (Q (D 19))
abbrev qyM:=Q (S jSM jSS)
abbrev qyN:=Q (A (D 19) jSM)
abbrev jSt:=C 2 13
abbrev qw2:=L (Q (S (A (S (A (A (A (S (C 15 0) (C 20 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 50 7)) (C 2 8)))
abbrev jSU:=V 22
abbrev jSA:=N (K 1)
abbrev qwN:=O (Q (S jSA (V 4))) (Q (V 4))
abbrev jSY:=N (K 8)
abbrev jSO:=V 18
abbrev jSF:=N (K 4)
abbrev qw3:=Q (S (S (A (V 3) jSC) (V 7)) jSH)
abbrev quN:=Q (D 16)
abbrev qBl:=S (A (A qvc (V 6)) jSC) (V 7)
abbrev qve:=A (S (S jSH (V 3)) jSC) (V 7)
abbrev zJ2:=Q (D 15)
abbrev qwO:=S (V 5) jS0
abbrev qw4:=Q (S qwO (K 1))
abbrev jSP:=S jSJ jSK
abbrev qur:=Q (D 8)
abbrev qwP:=Q (S (V 7) (K 1))
abbrev zIG:=C 2 16
abbrev qwQ:=O (Q (A (D 10) jSA)) (Q (S jSJ (K 0)))
abbrev qw5:=Q (S jSJ (K 1))
abbrev qw6:=O (Q (A (D 10) (K 0))) qw5
abbrev qwR:=Q (S (V 4) (K 2))
abbrev qyO:=L (O (Q (A (D 4) (K 1))) qwR)
abbrev jSG:=V 19
abbrev qwS:=S jSG (K 2)
abbrev qwT:=S (V 8) (K 2)
abbrev qyP:=Q (S jSF jSG)
abbrev qwU:=Q (S jSG (K 0))
abbrev qBm:=A (S jSJ (C 1 12)) jSU
abbrev qyQ:=Q (S (V 3) (K 2))
abbrev qw7:=O (Q (D 3)) (O qyQ (Q (S (V 6) (K 1))))
abbrev qwV:=O (Q (D 14)) (Q (D 9))
abbrev qvv:=L (Q (V 6))
abbrev jSd:=C 2 6
abbrev quO:=L (Q (S (V 7) (V 8)))
abbrev jSV:=L (Q (V 8))
abbrev qu3:=L (Q (S (K 1) (V 6)))
abbrev qyR:=S (A (S (V 3) (V 5)) jSl) jSK
abbrev qyS:=S (A (A (D 3) (V 5)) (V 9)) jSJ
abbrev qwW:=O (Q (S jSO jSG)) (Q jSO)
abbrev qwX:=Q (S jSG jSM)
abbrev qwY:=O qwX (Q (S jSG jSS))
abbrev qyT:=L (O jSs (Q (A (A (C (-2) 2) (V 1)) (V 5))))
abbrev qw8:=A (D 1) jST
abbrev qwZ:=L (Q (S jSC (V 11)))
abbrev qw9:=L (Q jSU)
abbrev qx0:=O (Q (S (K 0) (V 4))) (Q (S (V 4) (K 1)))
abbrev qBn:=O (Q (S jSA (S (V 0) (V 3)))) (Q (S (S (V 0) (V 3)) (K 0)))
abbrev jSQ:=V 13
abbrev qx1:=A (V 0) jSK
abbrev qx2:=O (Q (S jSA qx1)) (Q (S qx1 (K 0)))
abbrev qx3:=O (Q (S (K 0) qx1)) (Q (S qx1 (K 1)))
abbrev qtu:=S (V 0) jSd
abbrev qx4:=S jSP zIA
abbrev qBo:=O (Q (S (K 2) jSg)) (Q (S jSg (K 4)))
abbrev zJ3:=L (Q (S (K 1) jSL))
abbrev jSW:=L (Q jSC)
abbrev qyU:=A jSk (C 4 13)
abbrev qx5:=S qwJ jSC
abbrev qwa:=L (Q jSQ)
abbrev qu4:=C 2 17
abbrev qBp:=Q (A (S qyJ jSt) quq)
abbrev qBq:=S (A (S (D 1) jSc) (V 5)) jSr
abbrev qBr:=Q (S (A qBq jSt) quq)
abbrev qx6:=L (Q (A (S qyR jSt) jSG))
abbrev qx7:=L (Q (S (A qyS jSQ) jSM))
abbrev qBs:=A (S (S (A (A (S (S (C 9 0) (V 1)) (C 10 2)) jSc) zJ1) (V 5)) (C 3 6)) (C 31 7)
abbrev qwb:=A (D 5) jS0
abbrev qus:=S jSQ (V 9)
abbrev jSa:=V 23
abbrev qBt:=A (S qus jSa) (M (-2) qus)
abbrev qBu:=A (S jSN (V 24)) (M 2 jSP)
abbrev qx8:=A (S jSU jSQ) (V 9)
abbrev qBv:=Q (A (A qx8 jSM) (V 24))
abbrev qBw:=A (A (S (A qx8 jSM) jSO) jSN) (V 25)
abbrev quP:=M 4 jSP
abbrev qBx:=A (S (A jSN jSG) quP) (C 8 13)
abbrev qBy:=Q (A (S (A (K 1) jSr) jSL) jSH)
abbrev qBz:=O (Q (S qyU (C 3 15))) (P (Q (A (S qyE jSt) jSC)) (Q (S (A qyF jSt) jSC)))
abbrev qBA:=O (Q (A qyH jSQ)) (Q (S (S (A qyI (C 8 13)) zIA) jSC))
abbrev qBB:=Q (S (A qyK jSt) jSG)
abbrev qBC:=Q (A (S qyL jSQ) jSM)
abbrev qvf:=Q (D 17)
abbrev qBD:=O qwX (Q (A (D 18) jSG))
abbrev qBE:=S (S (A (V 3) jSL) (V 7)) jSC
abbrev qBF:=S (A (A qx5 (V 6)) jSL) (V 7)
abbrev qBG:=O (Q qBE) (O zJ2 (O (Q (S qBF (K 2))) (Q (S (K 0) qBF))))
abbrev qBH:=S (A (S (S jSC (V 3)) jSL) (V 7)) (K 0)
abbrev qBI:=O (Q qBE) (O zJ2 (O (Q (S qBH (K 2))) (Q (S (K 0) qBH))))
abbrev qx9:=Q (S (K 1) (V 8))
abbrev qyV:=A (A (D 16) (C 3 7)) (V 3)
abbrev jS3:=C 4 15
abbrev qBJ:=S (A (A (D 16) jS3) zIx) jSL
abbrev qBK:=O (Q qyV) (O (Q qBJ) (Q (A (A (A (A (D 16) jS6) (V 3)) jST) (V 7))))
abbrev qBL:=O (Q (S jSN jSO)) (Q jSN)
abbrev qBM:=O (Q (A (D 17) jSO)) (Q jSO)
abbrev qBN:=O (Q (S jSO jSG)) (Q (S jSO jSM))
abbrev qBO:=S (S (S jS0 (V 5)) (C 4 12)) (C 4 2)
abbrev qBP:=O jSs (O (Q (S (S jSH (C 4 9)) (C 4 2))) (Q qBO))
abbrev qBQ:=O (Q qBJ) (Q (A (S (A (A (A (D 16) jS6) jSc) jST) (C 3 5)) jS0))
abbrev qBR:=A (A (A (S (A (S (S (A (A (S (S (C 15 0) (C 3 1)) (C 13 2)) (C 5 3)) (C 13 4)) (C 7 5)) (C 3 6)) (C 50 7)) (C 24 8)) (C 13 9)) (C 3 10)) (C 23 11)
abbrev qBS:=A (S (A (S (S (A (A (S (S (C 8 0) (C 1 1)) (C 8 2)) (C 3 3)) (C 9 4)) (C 4 5)) (C 5 6)) (C 31 7)) (C 17 8)) jSl
abbrev qBT:=A (A (S (A (S (S (A (A (S (S (C 17 0) (C 3 1)) (C 16 2)) (C 5 3)) (C 10 4)) (C 5 5)) (C 6 6)) (C 59 7)) (C 16 8)) jSl) (C 7 11)
abbrev qu5:=L (Q jSa)
abbrev quQ:=L (Q (V 24))
abbrev qBU:=O (Q (S jSA (S jSC (V 2)))) (Q (S (S jSC (V 2)) (K 0)))
abbrev qBV:=O (Q (S jSA (S (V 0) jSC))) (Q (S (S (V 0) jSC) (K 0)))
abbrev qxa:=O (Q (S (K 0) jSg)) (Q (S jSg (K 2)))
abbrev qBW:=O (Q (S jSF (S jSP (C 2 20)))) (Q (S (S jSP (C 2 20)) (K 0)))
abbrev qBX:=O (Q (S jSF qus)) (Q (S qus (K 0)))
abbrev qxb:=Q (S (V 8) (K 1))
abbrev zJ4:=L (O (Q (S (K 0) (V 8))) qxb)
abbrev quR:=A (S zJ1 (C 3 0)) jSd
abbrev jSI:=N (K 2)
abbrev qxc:=M 2 (A (S (V 0) (V 3)) (V 6))
abbrev qBY:=O (Q (S jSF qxc)) (Q (S qxc (K 0)))
abbrev qBZ:=A (S jSN (C 4 20)) jSG
abbrev qCa:=O (Q (S jSI (S jSg zJ1))) (Q (S (S jSg zJ1) (K 0)))
abbrev qCb:=S (S (C 4 13) jSN) jSO
abbrev qCc:=O (Q (S jSF qCb)) (Q (S qCb (K 0)))
abbrev qCd:=O (Q (S jSI (S zJ1 (C 6 1)))) (Q (S (S zJ1 (C 6 1)) (K 0)))
abbrev qCe:=O (Q (S jSF (S jSt jSO))) (Q (S (S jSt jSO) (K 0)))
abbrev qCf:=Q (A (S (V 1) (C 2 2)) (V 5))
abbrev quS:=S (V 0) jSk
abbrev qvw:=A (S (V 4) jSJ) jSK
abbrev qvx:=S (V 0) zJ1
abbrev qCg:=O (Q (S jSA qvx)) (Q (S qvx (K 0)))
abbrev qxd:=A (C 3 0) jSr
abbrev qCh:=S (A (S (V 0) (V 2)) jSK) jSJ
abbrev qxe:=A (V 0) jSl
abbrev qxf:=S (C 2 0) (C 4 1)
abbrev qxg:=S (V 5) (V 1)
abbrev qyW:=L (O (Q (S jSI qxg)) (Q (S qxg (K 0))))
abbrev qxh:=S (K 0) jSP
abbrev qyX:=Q (S jSP (K 8))
abbrev qCi:=S (S (V 0) (C 4 20)) jSd
abbrev qCj:=S (S (C 2 20) jSO) jSN
abbrev qtv:=S (V 0) (C 2 2)
abbrev qCk:=O (Q (S jSA (V 1))) (Q (S (V 1) (K 0)))
abbrev jS7:=L (Q (S (K 1) jSH))
abbrev jS8:=L (Q jSN)
abbrev qxi:=A jSk jS3
abbrev qxj:=S qwJ jSN
abbrev qCl:=O (Q (A qyH jSC)) (Q (S (S (A qyI (C 8 15)) zIG) jSN))
abbrev qCm:=Q (A (S qyJ jS6) (C 2 20))
abbrev qCn:=Q (S (A qBq jS6) (C 2 20))
abbrev qyY:=A (S qyR jS6) jSS
abbrev qCo:=Q (S (A qyK jS6) jSS)
abbrev qCp:=Q (A (S qyL jSC) jSU)
abbrev qxk:=L (Q (S (A qyS jSC) jSU))
abbrev qCq:=O qyM (Q (S jSM jSU))
abbrev qCr:=S (A (A (K 2) (V 9)) jSQ) jSC
abbrev qCs:=Q (A (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 2 1)) (C 10 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 34 7)) (C 2 8)) (C 4 9)) (V 11)) jSt)
abbrev qCt:=A (A (S (A (S (A (A (S (S (C 3 0) (V 1)) (C 3 2)) jSc) jS0) (C 3 6)) (C 13 7)) (V 8)) (C 6 9)) (C 3 13)
abbrev qCu:=A (A (S (A (S (A (A (S (C 13 0) (C 20 2)) (C 6 3)) (C 12 4)) (C 4 6)) (C 52 7)) (C 8 8)) (C 16 9)) (C 8 13)
abbrev qxl:=L (Q (S (K 2) jSa))
abbrev qCv:=A (S (A (V 9) jSQ) jSC) jSa
abbrev qyZ:=Q (S (K 2) (V 24))
abbrev jSX:=V 26
abbrev qxm:=L (Q (S (K 2) jSX))
abbrev qCw:=O (Q (S (D 0) jSc)) (Q (A (A jSF (V 0)) jSc))
abbrev qCx:=A (S (A jSF (V 9)) jSC) jSa
abbrev qCy:=Q (S (A (D 9) jSC) jSa)
abbrev qCz:=O (Q (D 7)) (Q (A jSA (V 7)))
abbrev qCA:=Q (A (S (V 9) jSC) jSa)
abbrev qCB:=S (A (S jSF (V 9)) jSC) jSa
abbrev zJ6:=N (K 3)
abbrev qCC:=O (Q (S (K 1) (V 4))) (Q (A jSI (V 4)))
abbrev qCD:=A (A (S jSY jSJ) jSK) (C 2 22)
abbrev qCE:=S (S (A (K 4) jSJ) jSK) (C 2 22)
abbrev qz0:=Q (S (K 5) (V 4))
abbrev zII:=N (K 6)
abbrev quV:=N (K 12)
abbrev qxn:=S (S (A (V 3) jSH) (V 7)) jSN
abbrev qCF:=S (A (A qxj (V 6)) jSH) (V 7)
abbrev qCG:=O (Q qxn) (O qvf (O (Q (S qCF (K 2))) (Q (S (K 0) qCF))))
abbrev qxo:=S jSG (V 30)
abbrev qCH:=A (S jSU (V 31)) (M (-2) (S jSC (V 9)))
abbrev qCI:=A (S jSS (V 29)) (C (-2) 21)
abbrev qxp:=S (V 30) jSX
abbrev qCJ:=A (S jSG (C 1 24)) (V 29)
abbrev qCK:=Q (A (S (A (K 1) jSr) jSH) jSO)
abbrev qCL:=L (O (Q (D 19)) (Q (D 20)))
abbrev qCM:=O (Q (S jSS jSU)) (Q (A (D 20) jSS))
abbrev qz1:=A (S (S jSN (V 3)) jSH) (V 7)
abbrev qCN:=O (Q qxn) (O qvf (O (Q (S (S qz1 (K 0)) (K 2))) (Q (S (K 0) (S qz1 (K 0))))))
abbrev qCO:=L (O quN (O zJ2 qw4))
abbrev qz2:=A (A (D 18) (C 3 7)) (V 3)
abbrev qCP:=S (A (A (D 18) (C 4 17)) zIx) jSH
abbrev qCQ:=O (Q qz2) (O (Q qCP) (Q (A (A (A (A (D 18) qu4) (V 3)) jST) (V 7))))
abbrev qCR:=O jSs (O (Q (S (S jSO (C 4 9)) (C 4 2))) (Q qBO))
abbrev qCS:=O (Q qCP) (Q (A (S (A (A (A (D 18) qu4) jSc) jST) (C 3 5)) jS0))
abbrev qxq:=A (S jSQ jSC) (V 9)
abbrev qxr:=S jSG jS3
abbrev qxs:=S jSG jSX
abbrev qu6:=A (A (S (A jSP jSr) jSC) (V 9)) jSa
abbrev qxt:=S (M 2 jSP) (C 3 22)
abbrev qwc:=S (S jSC (V 9)) jSa
abbrev qxu:=S jSP (M 3 qwc)
abbrev quW:=S qtu (M 4 (S jSC (V 9)))
abbrev qz3:=Q (S (K 0) jSa)
abbrev qxv:=O qz3 (Q (S jSa (K 2)))
abbrev qxw:=O (Q (S (K 0) qwO)) qw4
abbrev qxx:=S (S quP (C 3 0)) jSd
abbrev qxy:=S (K 0) jSX
abbrev qz4:=L (O (Q (S (K 3) (V 4))) (Q (S (V 4) (K 4))))
abbrev qCT:=O (Q (S (K 4) qwc)) (Q (S qwc (K 8)))
abbrev qz5:=Q (S (V 11) (K 1))
abbrev qwd:=O (Q (S (K 0) (V 11))) qz5
abbrev quX:=L (O (Q (S (K 0) jSH)) (Q (S jSH (K 1))))
abbrev zIf:=L (O (Q (S (K 0) jSQ)) (Q (S jSQ (K 1))))
abbrev qvy:=S (A jSG jSS) (V 24)
abbrev qCU:=O (Q (S (K 4) qvy)) (Q (S qvy (K 8)))
abbrev jSZ:=K 16
abbrev qCV:=S (A (A jSP jSG) jSS) (V 25)
abbrev qCW:=O (Q (S (K 1) quS)) (Q (S quS (K 2)))
abbrev qz6:=Q (S jSC (V 7))
abbrev qCX:=B 2 (B 1 qvu (L qz6)) (B 3 zHV qvb)
abbrev qz7:=B 5 qvv qu3
abbrev qxz:=S qwJ (C 2 28)
abbrev qz8:=Q (A (S (A jSk (K 1)) (V 3)) (V 7))
abbrev qz9:=Q (A (S (A jSk jSU) (V 3)) (V 7))
abbrev qza:=Q (A (S (S jSN (C 4 16)) zIx) jSC)
abbrev qzb:=A (A qwF jSr) jSN
abbrev qCY:=S (A (S zIx jSC) (C 4 16)) jSN
abbrev qzc:=O (Q (S (A (A (V 3) (C 3 7)) zIG) jSN)) (Q qCY)
abbrev qCZ:=O (Q (S (A (V 3) (C 3 7)) jSN)) (O (Q qCY) (Q (S (S (S (A (A zIG jSc) jST) jSk) jSU) jSN)))
abbrev qzd:=Q (S (K 1) jSU)
abbrev qze:=L (O (Q (S (A (A (V 3) jSl) (V 7)) (V 28))) (Q (A (S (S (A (A (V 3) jSl) (V 7)) (V 5)) zIA) jSH)))
abbrev qxA:=A (V 5) zIA
abbrev qzf:=L (O (Q (S (S qxA jSH) (V 28))) (Q (S (S (S (S qxA jSH) (V 7)) (V 3)) jSl)))
abbrev qzg:=O jSs (Q (S (A jSN (K 1)) (C 4 2)))
abbrev qzh:=L (O jSs (O (Q (S (S jSN (C 4 24)) (C 4 2))) (Q (S (S qwb (C 4 12)) (C 4 2)))))
abbrev qzi:=L (O jSs (O (Q (S (S (D 24) jSJ) (V 2))) (Q (S (S (D 23) jSK) (V 2)))))
abbrev qzj:=O (Q (A (A (S (S (A (V 4) (C 2 23)) (V 5)) jSL) (V 3)) jSJ)) (Q (A (A (S (S (A (A (S (A jS0 (C 4 23)) (V 5)) (V 3)) jSl) (V 28)) jSC) (V 7)) (K 1)))
abbrev qzk:=O (Q (D 14)) (Q (A (S (S (A (A (V 3) jS0) (C 4 23)) jSH) (V 7)) jSC))
abbrev qzl:=O (Q (S (S (A (A qwF (V 7)) (V 5)) jS0) (K 1))) (O (Q (S (V 3) jSH)) (Q (S (S (A jSk jSU) (V 3)) zIG)))
abbrev qzm:=L (O qw3 (Q (S qve (K 2))))
abbrev qzn:=S (S (K 1) (V 11)) (V 7)
abbrev qDa:=S (S (A (V 0) (C 4 11)) jSc) jSr
abbrev qzo:=P (F quq qDa) (F qDa quq)
abbrev qDb:=S (S (A qxA jSK) (V 3)) jSl
abbrev qzp:=P (F jSM qDb) (F qDb jSM)
abbrev qDc:=S (S (S qxA (V 1)) jSc) jSr
abbrev qzq:=P (F qu1 qDc) (F qDc qu1)
abbrev qDd:=S (S (A (A (V 5) jSL) (V 9)) (V 3)) jSJ
abbrev qzr:=P (F jSS qDd) (F qDd jSS)
abbrev qzs:=O (Q (S jSG jSO)) (Q jSG)
abbrev qzt:=L (O (Q (S jSS jSM)) (Q (S jSS jSG)))
abbrev qzu:=O qyM (Q (S jSM jSG))
abbrev qzv:=Q (S jSa (K 1))
abbrev qzw:=L (O zJ2 (O qzv (Q qwb)))
abbrev qzx:=L (O zJ2 (O (Q (S jSL (K 1))) (Q (D 22))))
abbrev qzy:=O (Q (S jST (V 1))) (Q (S (A (S (S zIG (V 5)) zIA) jST) (V 1)))
abbrev qzz:=S (A qup zIx) (C 2 1)
abbrev qwe:=S (V 25) (V 4)
abbrev qut:=A (V 25) (V 4)
abbrev qzA:=O (Q (S qwe zIA)) (Q (S qwe (C 2 23)))
abbrev qzB:=O (Q (A (A (S (V 25) jSL) (V 7)) jSJ)) (Q (A (S (A (A (S (A (S (C 2 25) (V 5)) (V 3)) jSU) (V 7)) jSl) (V 28)) (K 1)))
abbrev qDe:=P (F jSX (S jSP (V 27))) (F (S jSP (V 27)) jSX)
abbrev qzC:=A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) (V 3)) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25)
abbrev qzD:=A (A (S (A (S (A (S (A (A (S (S (C 12 0) (C 4 1)) (C 10 2)) (V 3)) zJ1) (V 6)) (C 49 7)) (C 8 8)) (C 4 25)) jSl) jSK) (C 2 29)
abbrev qzE:=A (A (S (A (A (A (S (S (S (C 7 0) (C 3 1)) (C 6 2)) (V 4)) jSk) (C 24 7)) (C 3 25)) jSl) (C 2 11)) (C 2 29)
abbrev qzF:=Q (A (V 29) (V 30))
abbrev qzG:=Q (S (K 1) (V 30))
abbrev qDf:=A (A (S (V 29) jSS) jSG) (K 1)
abbrev qzH:=O (Q (A (A (V 29) jSG) (K 1))) (Q qDf)
abbrev qzI:=Q (S (D 10) (K 1))
abbrev qzJ:=O qzI (Q jSJ)
abbrev qxB:=O (Q (S (K 0) jSO)) (Q (S jSO (K 1)))
abbrev qzK:=L (O (Q (S jSA (V 4))) (Q (S (V 4) (K 0))))
abbrev qzL:=L (O (Q (S jSA (V 29))) (Q (S (V 29) (K 0))))
abbrev zIJ:=S (A jSO jSM) (V 30)
abbrev qtM:=L (O (Q (S (K 0) (V 6))) (Q (S (V 6) (K 1))))
abbrev qzM:=Q (S jSP (K 0))
abbrev qDg:=O (Q (S jSI jSP)) qzM
abbrev qDh:=O (Q (S (K 0) zIJ)) (Q (S zIJ (K 2)))
abbrev zIK:=L (O (Q (S (K 0) jSL)) (Q (S jSL (K 1))))
abbrev jSf:=L (O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 1))))
abbrev qvz:=S jSk (V 3)
abbrev qDi:=O (Q (S (K 0) qvz)) (Q (S qvz (K 1)))
abbrev qvA:=O (Q (S (K 0) (V 3))) (Q (S (V 3) (K 1)))
abbrev zIh:=L (O (Q (S (K 0) jSC)) (Q (S jSC (K 1))))
abbrev qDj:=O (Q (S (K 0) (V 25))) (Q (S (V 25) (K 1)))
abbrev qDk:=O (Q (S (K 0) qxe)) (Q (S qxe (K 1)))
abbrev qzN:=O (Q (S (K 0) qvc)) (Q (S qvc (K 1)))
abbrev qDl:=O (Q (S jSA (S (V 0) jSH))) (Q (S (S (V 0) jSH) (K 0)))
abbrev qxC:=A jSr (V 3)
abbrev qzO:=L (O (Q (S (K 0) jSU)) (Q (S jSU (K 1))))
abbrev jSi:=L (O (Q (S (K 0) (V 2))) (Q (S (V 2) (K 1))))
abbrev quu:=N jSZ
abbrev qzP:=O (Q (S jSI (V 0))) (Q (S (V 0) (K 0)))
abbrev quY:=S jSH (V 2)
abbrev qzQ:=L (O (Q (S jSA quY)) (Q (S quY (K 0))))
abbrev zIM:=A jSr jSH
abbrev qDm:=O (Q (S jSA zIM)) (Q (S zIM (K 0)))
abbrev qDn:=O (Q (S (K 2) jSa)) (Q (S jSa (K 4)))
abbrev qDo:=O (Q (S (K 0) zIM)) (Q (S zIM (K 1)))
abbrev qzR:=L (O (Q (S (K 0) (V 7))) qwP)
abbrev qxD:=Q (S (V 5) (K 1))
abbrev jSm:=L (O (Q (S (K 0) (V 5))) qxD)
abbrev qvB:=A (V 2) jSK
abbrev qDp:=O (Q (S (K 1) quY)) (Q (S quY (K 2)))
abbrev qzS:=L (O (Q (S (K 1) zIM)) (Q (S zIM (K 2))))
abbrev qDq:=O (Q (S jSA qvB)) (Q (S qvB (K 0)))
abbrev qxE:=O (Q (S (K 3) jSL)) (Q (S jSL (K 4)))
abbrev qzT:=L (O (Q (S zJ6 jSJ)) (Q (S jSJ jSI)))
abbrev qDr:=O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 2)))
abbrev qDs:=B 7 qts (B 8 qyD (L (Q qvc)))
abbrev qDt:=B 11 (B 10 (L (Q qxz)) (L (Q (S (C 2 28) jSH)))) (B 12 (L (Q qwO)) qvd)
abbrev qDu:=S (A (A jSA (V 0)) jST) jSH
abbrev qDv:=A (S (A (S (A (S (A (A (S (S (C 34 0) (C 10 1)) (C 36 2)) (C 12 3)) (C 12 4)) (C 12 6)) (C 115 7)) (C 12 8)) (C 12 25)) (C 9 10)) (C 10 29)
abbrev qxF:=S (C 4 14) qup
abbrev qDw:=O (Q (S jSA qxF)) (Q (S qxF (K 0)))
abbrev qDx:=O (Q (S (K 2) zIM)) (Q (S zIM (K 3)))
abbrev quv:=N (K 10)
abbrev qxG:=S (V 2) jS0
abbrev qDy:=O (Q (S jSF jSJ)) (Q (S jSJ zJ6))
abbrev qDz:=O (Q (S (K 4) jSL)) (Q (S jSL (K 5)))
abbrev qzU:=L (O (Q (S (K 2) jSL)) (Q (S jSL (K 3))))
abbrev qvC:=O (Q (S (K 1) jSL)) (Q (S jSL (K 2)))
abbrev qDA:=O (Q (S (K 5) jSL)) (Q (S jSL (K 6)))
abbrev qDB:=O (Q (S (N (K 5)) jSJ)) (Q (S jSJ jSF))
abbrev qzV:=Q (S (K 0) jSG)
abbrev qxH:=O qzV (Q (S jSG (K 1)))
abbrev qvD:=N (K 20)
abbrev qxI:=S qz1 jSk
abbrev qvg:=L (Q (V 0))
abbrev quZ:=L (Q (V 1))
abbrev zIP:=L (Q (S (S (K 1) (V 0)) (V 2)))
abbrev qwf:=B 1 qvg (B 2 quZ zIP)
abbrev jSn:=L (Q (S (K 1) (V 5)))
abbrev qar:=L (Q (V 4))
abbrev qv0:=L (Q (A (V 3) (V 0)))
abbrev qDC:=B 4 jSn (B 5 qar qv0)
abbrev jS1:=S jSc (V 6)
abbrev jSj:=L (Q (S (A (S jS1 (C 4 2)) (C 3 0)) (V 1)))
abbrev qDD:=A (S (A (V 9) (V 3)) (V 4)) (V 6)
abbrev jSb:=L (P (F jSJ qDD) (F qDD jSJ))
abbrev jS4:=L (Q (A jSK jSO))
abbrev jS2:=L (Q (S (K 1) jSO))
abbrev qtw:=L (Q (S (K 8) jSN))
abbrev qtP:=L (P (F (V 7) (K 0)) (Q (V 7)))
abbrev qzW:=Q (S (A (V 4) (V 0)) (V 6))
abbrev qtQ:=L qzW
abbrev qzX:=O (Q (V 6)) (Q (A (V 3) (V 6)))
abbrev jSo:=L (O jSs qwR)
abbrev qDE:=O (Q (V 6)) (Q (S (A (V 3) (V 6)) (K 1)))
abbrev qtx:=L (O (Q (A (S (A jSK (V 3)) (V 4)) (V 6))) (Q (S (A (S jSK (V 3)) (V 4)) (V 6))))
abbrev qDF:=A (A (S (S (S (A jSK jSJ) (V 9)) (V 8)) jST) (V 6)) (V 4)
abbrev qvE:=L (Q (A (A qDF (V 5)) (K 1)))
abbrev zIi:=S (V 7) jSN
abbrev qxJ:=L (Q (S jSA (A (A (S (S (S (A (A (S (C 92000 0) (C 108053 2)) (C 30000 3)) (C 59300 4)) (C 29300 5)) (C 3400 6)) (C 55225 7)) (C 30000 12)) (M 2000 zIi))))
abbrev jSD:=S (V 4) (V 5)
abbrev jSp:=L (O (Q (S jSI jSD)) (Q (S jSD (K 0))))
abbrev qvF:=O (Q (S (K 0) jSN)) (Q (S jSN (K 8)))
abbrev qzY:=L (O (Q (S quu zIi)) (Q (S zIi (K 0))))
abbrev jS9:=L (O (Q (S (K 0) jSD)) (Q (S jSD (K 2))))
abbrev qzZ:=B 4 jSn jSj
abbrev qAa:=B 8 jS4 jS2
abbrev quy:=L (Q (S (V 7) (K 8)))
abbrev quz:=S (V 4) (V 7)
abbrev qty:=L (Q quz)
abbrev qDG:=Q (S (A (V 4) (V 0)) jST)
abbrev qxK:=O (Q (S (A (V 6) (V 4)) jST)) qDG
abbrev qAb:=L (Q (S (V 0) (V 1)))
abbrev qAc:=B 1 qvg qAb
abbrev qv2:=B 2 qAc (B 3 quZ (B 4 qtt zIP))
abbrev qDH:=B 8 jSj (B 9 jSV jSh)
abbrev zIj:=L (Q (A jSQ (V 0)))
abbrev quA:=L (Q (A jSL (V 0)))
abbrev qAd:=B 14 qts jS7
abbrev zIQ:=L (P (F (V 4) (A jSL jS6)) (F (A jSL jS6) (V 4)))
abbrev zHW:=L (P (F (A (V 8) jSQ) (A zIA jSH)) (F (A zIA jSH) (A (V 8) jSQ)))
abbrev jSe:=L (P (F (V 9) (K 0)) (Q (V 9)))
abbrev qxL:=S (V 4) (V 6)
abbrev qtA:=L (P (F (V 3) qxL) (F qxL (V 3)))
abbrev quB:=L (P (F jSJ (K 0)) (Q jSJ))
abbrev jSu:=S jSQ (V 6)
abbrev qvG:=O (Q (S jSI jSu)) (Q (S jSu (K 0)))
abbrev qwg:=O (Q (S jSF jSu)) (Q (S jSu jSI))
abbrev quC:=L (O (Q (S (K 0) jSu)) (Q (S jSu (K 2))))
abbrev zHR:=L (O (Q (S (K 0) jS1)) (Q (S jS1 (K 1))))
abbrev qv3:=L (O (Q (S jSA jSg)) (Q (S jSg (K 0))))
abbrev qvh:=L (O (Q (S (K 2) jSD)) (Q (S jSD (K 4))))
abbrev qvH:=B 1 qvg (B 2 qAb quZ)
abbrev qvi:=L (Q (V 5))
abbrev qxM:=B 6 qvi jSn
abbrev qAe:=B 8 jSj jSV
abbrev qAf:=O (Q (S (K 7) (V 7))) (O (Q (S (V 7) (K 9))) (O qz0 (O (Q (S (V 4) (K 7))) (O (Q (S (K 9) (V 6))) (O (Q (S (V 6) (K 11))) (O (Q (S (K 4) (V 3))) (O (Q (S (V 3) (K 6))) (O (Q (S (V 0) (K 1))) (O (Q (S (D 0) (K 1))) (O qxb (O (Q (S (D 8) (K 1))) (O qxD (O (Q (S (D 5) (K 1))) (Q (S jSQ (K 3))))))))))))))))
abbrev jSv:=L (O jSs qxD)
abbrev qtB:=L (P (F (V 6) (S (A jST (V 8)) (V 4))) (F (S (A jST (V 8)) (V 4)) (V 6)))
abbrev qtC:=L (Q (S (S (A jS0 (V 0)) (C 4 2)) (V 6)))
abbrev qtD:=L (Q (S (A (A (S (A zIx zJ1) jSk) (C 5 0)) (K 2)) (C 5 6)))
abbrev qtE:=L (O jSs qxb)
abbrev qAg:=L (O (Q (S (K 0) zIi)) (Q (S zIi jSZ)))
abbrev zHU:=S (V 4) (V 3)
abbrev qtF:=L (O (Q (S (K 0) zHU)) (Q (S zHU (K 1))))
abbrev qiL:=L (O (Q (S jSA jSK)) (Q (S jSK (K 0))))
abbrev qtG:=S jSJ jSO
abbrev qxN:=O (Q (S (K 8) qtG)) (Q (S qtG (K 10)))
abbrev qAh:=L (O (Q (S zII jSu)) (Q (S jSu jSF)))
abbrev qwh:=O (Q qwF) (Q (S jSC (K 2)))
abbrev qAi:=L (O (Q (S (K 4) jSD)) (Q (S jSD (K 6))))
abbrev qtR:=L (O (Q (S jSA zHU)) (Q (S zHU (K 0))))
abbrev zIT:=L (O (Q (S jSA jS1)) (Q (S jS1 (K 0))))
abbrev jSR:=S (A jSK jSJ) (V 7)
abbrev qAj:=L (O (Q (S jSI jSR)) (Q (S jSR jSA)))
abbrev qu9:=L (O (Q (S jSA jSR)) (Q (S jSR (K 0))))
abbrev qvI:=O (Q (S (K 0) jSR)) (Q (S jSR (K 1)))
abbrev qvj:=L (O (Q (S (K 1) zHU)) (Q (S zHU (K 2))))
abbrev qvk:=L (O (Q (S (K 1) jSR)) (Q (S jSR (K 2))))
abbrev qxO:=O (Q (S jSI quz)) (Q (S quz jSA))
abbrev qxP:=O (Q (S (K 10) jSD)) (Q (S jSD (K 12)))
abbrev qAk:=L (O (Q (S (K 30) qtG)) (Q (S qtG (K 32))))
abbrev qAl:=L (O (Q (S jSZ zIi)) (Q (S zIi (K 32))))
abbrev qvl:=L (O (Q (S (K 8) jSD)) (Q (S jSD (K 10))))
abbrev qAm:=L (O (Q (S (K 14) jSD)) (Q (S jSD jSZ)))
abbrev qAn:=L (O (Q (S (K 9) jSR)) (Q (S jSR (K 10))))
abbrev qAo:=L (O (Q (S (K 32) zIi)) (Q (S zIi (K 48))))
abbrev qDI:=O (Q (S (K 24) jSD)) (Q (S jSD (K 26)))
abbrev qAp:=L (O (Q (S (K 5) jSR)) (Q (S jSR (K 6))))
abbrev qv4:=L (O jSs (Q (D 6)))
abbrev qua:=L (Q (S (K 1) jSM))
abbrev qv5:=L (Q (A (S jSG jSQ) jSM))
abbrev qxQ:=L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 159500 0) (C 154033 2)) (C 45750 3)) (C 77950 4)) (C 32200 5)) (C 31350 6)) (C 45750 7)) (C 45750 12)) (M 4250 zIi)) (C 3600 19))))
abbrev zIU:=S jSu jSM
abbrev qwi:=O (Q (S jSI zIU)) (Q (S zIU (K 0)))
abbrev qxR:=B 1 qvg quZ
abbrev qAq:=B 2 qxR (B 3 zIP qzZ)
abbrev qDJ:=B 8 jSb (B 9 jS4 jS2)
abbrev qDK:=O qzW (Q (S (S (A (V 6) (V 4)) jST) (V 8)))
abbrev qv6:=L (Q (S (A jS0 (V 0)) (V 6)))
abbrev qxS:=O (Q (D 10)) (O qDG (O (Q (A (S (S jSG jSQ) jSJ) (K 1))) (O (Q (A (A (A (S (S qu1 jSt) jST) (V 4)) (V 0)) (K 2))) (Q (A (A (S jSG jS0) (V 5)) (V 8))))))
abbrev qvJ:=O (Q (S jSI zHU)) (Q (S zHU jSA))
abbrev qAr:=L (O (Q (S (K 6) jSD)) (Q (S jSD (K 8))))
abbrev qub:=L (Q (S (A (A (V 4) (V 0)) jSK) (V 7)))
abbrev qDL:=B 6 qvi (B 7 jSn jSj)
abbrev qxT:=B 10 jSh zIj
abbrev qDM:=B 8 qDL (B 9 jSV qxT)
abbrev qDN:=B 15 zIQ (B 16 zHW jSb)
abbrev quc:=L (O jSs qx9)
abbrev qAs:=O (Q (S (K 2) jSC)) (Q (S jSC (K 3)))
abbrev jSB:=S (V 3) (V 7)
abbrev qDO:=O (Q (S jSI jSB)) (Q (S jSB jSA))
abbrev qxU:=O (Q (S jSA jSQ)) (Q (S jSQ (K 0)))
abbrev qDP:=O (Q (S jSA jSB)) (Q (S jSB (K 0)))
abbrev qAt:=O (Q (S (K 3) jSC)) (Q (S jSC (K 4)))
abbrev qvK:=S (V 6) (V 7)
abbrev qwj:=O (Q (S (K 1) jS1)) (Q (S jS1 (K 2)))
abbrev qAu:=O qx9 (Q qwT)
abbrev qDQ:=O (Q (S zII zIU)) (Q (S zIU jSF))
abbrev qAv:=L (O (Q (S (K 30) jSD)) (Q (S jSD (K 32))))
abbrev qDR:=O (Q (S (K 48) zIi)) (Q (S zIi (K 64)))
abbrev qxV:=O (Q (S (K 2) jS1)) (Q (S jS1 (K 3)))
abbrev qAw:=O (Q (S (K 5) jSC)) (Q (S jSC (K 6)))
abbrev qAx:=L (O (Q (S (K 4) jS1)) (Q (S jS1 (K 5))))
abbrev qDS:=O (Q (S (N (K 7)) jSB)) (Q (S jSB zII))
abbrev qwk:=O (Q (S (K 2) jSR)) (Q (S jSR (K 3)))
abbrev qDT:=O (Q (S (K 8) jSC)) (Q (S jSC (K 9)))
abbrev qAy:=B 10 jSj jSV
abbrev qud:=L (Q (A (A jSG jSC) (K 1)))
abbrev quD:=L (O (Q (A (A (S qDF jS3) (V 5)) jSH)) (Q (S jSR jSG)))
abbrev qvm:=L (O (Q (S (S (S (S (A (S (S (A (A (V 9) (V 8)) jST) (V 6)) (V 4)) jS3) (V 5)) jSH) jSK) jSJ)) (Q (S (S (S (A (S (S (A (A (V 9) (V 8)) (V 7)) (V 6)) (V 4)) jS3) (V 5)) jSH) jSG)))
abbrev qvn:=L (O (Q (S (S (A jSG (V 7)) jSK) jSJ)) (Q (A (A (S (A (A (S (S (S jSG (V 7)) (V 9)) (V 8)) (V 6)) (V 4)) jS3) (V 5)) jSH)))
abbrev qxW:=L (Q (S jSA (A (S (A (A (S (S (S (A (A (S (C 1485036 0) (C 1406020 2)) (C 374585 3)) (C 846610 4)) (C 353635 5)) (C 334454 6)) (C 374585 7)) (C 374585 12)) (M 55774 zIi)) (C 59195 13)) (C 4766 19))))
abbrev qDU:=O (Q (S jSI qtG)) (Q (S qtG (K 0)))
abbrev qv7:=L (O (Q (S jSA jSG)) qwU)
abbrev qvo:=L (O (Q (S jSI jSG)) qwU)
abbrev qAz:=L (O (Q (S (K 2) jSu)) (Q (S jSu (K 4))))
abbrev qAA:=B 4 zIP jSn
abbrev qDV:=B 13 (B 12 zIQ zHW) (B 14 jSb jS4)
abbrev qDW:=B 2 qxR (B 3 qtt zIP)
abbrev qxX:=B 5 zIP qvi
abbrev qwl:=B 3 qvH (B 4 qtt qxX)
abbrev qxY:=B 7 jSn qAe
abbrev qAB:=B 15 jS7 zIQ
abbrev qDX:=O (Q (S jSY jSu)) (Q (S jSu zII))
abbrev qxZ:=O qz6 (Q (S (S (D 19) jSC) (K 1)))
abbrev qDY:=O (Q (S (K 2) jSG)) (Q (S jSG (K 4)))
abbrev qAC:=O qyP (Q (S jSG jSI))
abbrev qDZ:=O (Q (S zII jSG)) (Q (S jSG jSF))
abbrev qAD:=O (Q (S (K 6) jSC)) (Q (S jSC (K 7)))
abbrev qE2:=O (Q (S jSC (K 8))) (O (Q (S (K 6) jSC)) qxZ)
abbrev qEa:=O (Q (S (K 11) jSC)) (Q (S jSC (K 12)))
abbrev qEb:=O (Q (S (K 7) jSL)) (Q (S jSL (K 8)))
abbrev qAE:=L (O (Q (S jSY jSG)) (Q (S jSG zII)))
abbrev qEc:=O (Q (S (K 6) jSL)) (Q (S jSL (K 7)))
abbrev qEd:=O (Q (S (K 4) jSG)) (Q (S jSG (K 6)))
abbrev que:=L (O (Q (A (S (S (V 3) (V 8)) jST) jSd)) (Q (A (S jSc (V 4)) jSd)))
abbrev qy0:=L (Q (S jSA (A (S (S (A (A (S (C 800 0) (C 1452 2)) (C 400 3)) (C 800 4)) (C 400 5)) (C 775 7)) (C 400 12))))
abbrev jSw:=L (Q (S (V 7) jSZ))
abbrev qy1:=B 2 qAc (B 3 quZ qtt)
abbrev qAF:=B 7 qar qAe
abbrev qwm:=O (Q (S jSA (V 3))) (Q (S (V 3) (K 0)))
abbrev qy2:=Q (S (V 7) (K 32))
abbrev quE:=L (O (Q (S jSZ (V 7))) qy2)
abbrev qEe:=B 7 jSn (B 8 qar qv0)
abbrev qEf:=B 14 zIQ (B 15 zHW jSb)
abbrev qwn:=O qwP (O (Q (S (D 7) (K 1))) (O (Q (D 4)) (O qwR (O (Q (D 6)) (Q (S (V 6) (K 2)))))))
abbrev qAG:=Q (S (K 15) jSS)
abbrev qAH:=Q (S (K 1) jSa)
abbrev qy3:=L (Q (A jSM (K 8)))
abbrev qEg:=O (Q (S jSS (K 8))) (Q (A jSM (K 4)))
abbrev qEh:=A (S (S jSc (K 2)) (V 4)) jSd
abbrev qAI:=L (O jSs (O (Q (A (S (V 3) (K 1)) jSd)) (Q qEh)))
abbrev qEi:=O jSs (O (Q (S (S (K 1) jSd) (V 3))) (Q qEh))
abbrev qy4:=L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 1294 0) (C 1452 2)) (C 363 3)) (C 888 4)) (C 443 5)) (C 4 6)) (C 726 7)) (C 363 12)) (C 41 13)) (C 363 20))))
abbrev qwo:=A (V 5) jSJ
abbrev qy5:=S qwo (V 9)
abbrev zHY:=S qy5 jSS
abbrev qEj:=O (Q (S quu zHY)) (Q (S zHY (K 0)))
abbrev jSx:=S (S jSJ (V 9)) jSO
abbrev qEk:=O (Q (S jSI jSx)) (Q (S jSx (K 0)))
abbrev qvL:=S jSS jSa
abbrev qEl:=O (Q (S (K 12) qvL)) (Q (S qvL jSZ))
abbrev qEm:=O (Q (S jSA (V 6))) (Q (S (V 6) (K 0)))
abbrev qAJ:=Q (S (K 0) zHY)
abbrev qAK:=Q (S zHY jSZ)
abbrev qAL:=B 3 qvH (B 4 zIP (B 5 qvi jSn))
abbrev qy6:=O (Q (A (A (S (S (V 11) (V 8)) jST) (V 6)) (V 4))) (Q (A (A (S (C 2 11) jST) (V 4)) (V 0)))
abbrev qwp:=L (Q jSS)
abbrev qEn:=A (S (S jSM (V 11)) (V 5)) jSU
abbrev qy7:=S (S (V 11) (V 7)) (V 24)
abbrev qEo:=S (S (A (V 11) (V 5)) (V 7)) jSU
abbrev qEp:=O (Q (S (K 0) jSg)) (Q (S jSg (K 1)))
abbrev jSq:=S (M 3 jSD) jST
abbrev qwq:=O (Q (S jSI jSq)) (Q (S jSq (K 0)))
abbrev qv8:=S (M 3 (S qwo jSa)) zIx
abbrev qy8:=S (S qy5 (V 7)) jSS
abbrev qwr:=O (Q (S jSF jSq)) (Q (S jSq jSI))
abbrev qws:=O (Q (S (K 0) jSq)) (Q (S jSq (K 2)))
abbrev qwt:=O (Q (S (K 2) jSq)) (Q (S jSq (K 4)))
abbrev qAM:=B 9 qv0 jSj
abbrev qy9:=S (K 1) jSS
abbrev qya:=L (Q (S jSA (A (A (S (S (S (A (A (S (S (C 2022304 0) (C 605536 1)) (C 1788864 2)) (C 692976 3)) (C 626336 4)) (C 251536 5)) (C 246528 6)) (C 643743 7)) (C 692976 12)) (C 159088 19))))
abbrev qv9:=S zHU jSS
abbrev qAN:=L (O (Q (S (K 0) qv9)) (Q (S qv9 (K 2))))
abbrev qyb:=O (Q (S (K 0) qxL)) (Q (S qxL (K 1)))
abbrev qyc:=O (Q (S (K 0) jSK)) (Q (S jSK (K 1)))
abbrev qEq:=O (Q (S (K 6) jSR)) (Q (S jSR (K 7)))
abbrev qvM:=O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 48)))
abbrev qAO:=O (Q (S (K 48) (V 7))) (Q (S (V 7) (K 64)))
abbrev qEr:=O (Q (S (K 40) jSD)) (Q (S jSD (K 42)))
abbrev qAP:=O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 80)))
abbrev qEs:=O (Q (S (K 80) (V 7))) (Q (S (V 7) (K 96)))
abbrev qEt:=O (Q (S (K 20) jSD)) (Q (S jSD (K 22)))
abbrev qEu:=O (Q (S (K 4) jSR)) (Q (S jSR (K 5)))
abbrev qEv:=O (Q (S (K 3) jSR)) (Q (S jSR (K 4)))
abbrev qEw:=O (Q (S (N (K 15)) jSB)) (Q (S jSB (N (K 14))))
abbrev qEx:=O (Q (S (K 13) jSR)) (Q (S jSR (K 14)))
abbrev qEy:=O (Q (S jSA jSL)) (Q (S jSL (K 0)))
abbrev qwu:=O (Q (S zJ6 jS1)) (Q (S jS1 jSI))
abbrev qEz:=O (Q (S (K 0) (V 1))) (Q (S (V 1) (K 1)))
abbrev qyd:=B 4 qy1 (B 6 qxX (B 7 jSn qar))
abbrev qug:=L (Q (A jSK jSQ))
abbrev qto:=L (Q (S (K 1) jSQ))
abbrev qEA:=B 19 (B 18 zHV qtP) (B 20 qtQ jSo)
abbrev qEB:=S (S (S (V 9) (V 5)) jSJ) (K 1)
abbrev qEC:=S (A (A jSO (V 5)) jSJ) (V 9)
abbrev qED:=O (Q qy5) (Q (A (A (S (S jSO (V 5)) jSJ) (V 9)) (K 2)))
abbrev qye:=L (Q (S jSA (A (A (S (S (S (A (A (S (C 55100 0) (C 54813 2)) (C 24900 3)) (C 20400 4)) (C 9100 5)) (C 4400 6)) (C 23200 7)) (C 11300 12)) (C 13600 18))))
abbrev jSE:=S qy5 jSC
abbrev qAQ:=L (O (Q (S jSF jSE)) (Q (S jSE (K 0))))
abbrev jSy:=S (S jSJ (V 9)) jSQ
abbrev quh:=L (O (Q (S (K 0) jSE)) (Q (S jSE (K 4))))
abbrev qAR:=B 2 qxR (B 3 zIP jSn)
abbrev qEE:=B 6 (B 5 jSj jSV) (B 7 qug qto)
abbrev qvp:=L (O (Q (D 7)) (Q (S (V 7) jSH)))
abbrev qAS:=S jSH (C 8 19)
abbrev qwv:=L (Q (A (A jSO jSG) jSC))
abbrev qEF:=B 4 qDW (B 6 (B 5 qvi jSn) qAF)
abbrev qyf:=B 10 jSh jSb
abbrev qEG:=O qzI (O (Q (D 11)) (Q (A (A (S jSO (V 11)) jSG) jSM)))
abbrev qyg:=S (S (A (V 5) (V 11)) (V 7)) jSM
abbrev qEH:=O (Q (S jSI qyg)) (Q (S qyg (K 0)))
abbrev qEI:=B 17 jSW (B 18 zHV jSw)
abbrev qAT:=Q (S jSH jSZ)
abbrev qyh:=O (Q (S jSH (V 7))) (Q (S (V 7) zIG))
abbrev qvN:=S (V 7) qup
abbrev qEJ:=O (Q (S (S (S (V 7) (V 5)) jSJ) jSO)) (Q (S (S (A qwo jSO) (V 7)) qu1))
abbrev qEK:=O (Q (S (S (S (A (V 7) qu1) (V 5)) jSJ) jSO)) (Q (S (S (A qwo jSO) (V 7)) (C 4 19)))
abbrev qAU:=L (O (Q (S (K 6) jSq)) (Q (S jSq (K 8))))
abbrev qAV:=L (O (Q (S (K 4) jSq)) (Q (S jSq (K 6))))
abbrev jSz:=S (M 3 (S qwo jSC)) zIx
abbrev qyi:=O (Q (S jSF jSz)) (Q (S jSz (K 0)))
abbrev qyj:=O (Q (S (K 0) jSz)) (Q (S jSz (K 4)))
abbrev qAW:=L (O (Q (S quV jSz)) (Q (S jSz jSY)))
abbrev jS5:=S (S (C 3 10) (C 3 13)) zIx
abbrev qyk:=O (Q (S jSF jS5)) (Q (S jS5 jSI))
abbrev qyl:=O (Q (S (K 0) jS5)) (Q (S jS5 (K 2)))
abbrev qym:=O (Q (S jSI jS5)) (Q (S jS5 (K 0)))
abbrev qyn:=O (Q (S (K 4) jSz)) (Q (S jSz (K 8)))
abbrev qvO:=S (V 8) jSL
abbrev qww:=O (Q (S (K 0) qvO)) (Q (S qvO (K 2)))
abbrev qEL:=O (Q (S (K 12) jSE)) (Q (S jSE jSZ))
abbrev qyo:=O (Q (S jSY jSz)) (Q (S jSz jSF))
abbrev qyp:=S (C 3 3) jST
abbrev qAX:=L (O (Q (S jSA qyp)) (Q (S qyp (K 0))))
abbrev qyq:=O (Q (S zII jS5)) (Q (S jS5 jSF))
abbrev qEM:=O (Q (S (K 14) jSy)) (Q (S jSy jSZ))
abbrev qyr:=S (C 3 6) zIx
abbrev qAY:=L (O (Q (S jSA qyr)) (Q (S qyr (K 0))))
abbrev qys:=O (Q (S (K 0) qyr)) (Q (S qyr (K 1)))
abbrev qAZ:=L (O (Q (S (K 10) jSq)) (Q (S jSq (K 12))))
abbrev qBa:=L (O (Q (S (K 8) jSq)) (Q (S jSq (K 10))))
abbrev qEN:=O (Q (S (N (K 36)) jSz)) (Q (S jSz (N (K 32))))
abbrev qBb:=L (O (Q (S (K 12) jSq)) (Q (S jSq (K 14))))
abbrev qEO:=B 7 qar (B 8 qv0 jSj)
abbrev qEP:=B 6 qAL (B 9 qEO (B 11 (B 10 jSV jSb) (B 12 qug qto)))
abbrev qyt:=L (Q (S jSA (A (A (S (A (S (S (S (A (A (S (S (C 18302038941 0) (C 9437893904 1)) (C 15299719616 2)) (C 4718946952 3)) (C 8136035797 4)) (C 3417088845 5)) (C 3172846107 6)) (C 4718946952 7)) (C 241933251 8)) (C 241933251 14)) (C 4718946952 12)) (C 569129893 17))))
abbrev qvP:=O (Q (S jSI qvO)) (Q (S qvO (K 0)))
abbrev qBc:=B 9 jSj jSV
abbrev qEQ:=B 5 qv2 (B 7 qxM qDH)
abbrev qwx:=B 11 jSb qug
abbrev qER:=B 13 qwa (B 14 qto quK)
abbrev qBd:=L (O (Q (S jSH (V 7))) (O (Q qvN) (Q (S jSN (V 7)))))
abbrev qBe:=Q (A (S jSN (V 7)) jSH)
abbrev qES:=O (Q (S (K 0) (S (C 3 4) jST))) (Q (S (S (C 3 4) jST) (K 1)))
abbrev qvQ:=S (V 3) zIG
abbrev qET:=O (Q (S jSA qvQ)) (Q (S qvQ (K 0)))
abbrev qEU:=O (Q (S (K 0) qvN)) (Q (S qvN jSZ))
abbrev qEV:=O (Q (S (K 20) jSE)) (Q (S jSE (K 24)))
abbrev qBf:=L (O (Q (S (K 0) qyp)) (Q (S qyp (K 1))))
abbrev qEW:=O (Q (S zJ6 jSB)) (Q (S jSB jSI))
abbrev qyu:=L (Q (A jSO jSC))
abbrev qyv:=L (Q (S jSA (A (A (A (S (A (S (S (S (A (A (S (C 5831375680 0) (C 5620137451 2)) (C 2617931920 3)) (C 1993901250 4)) (C 700403130 5)) (C 1517298430 6)) (C 1272229840 7)) (C 357210430 8)) (C 357210430 14)) (C 1293498120 12)) (C 331108450 17)) (C 1324433800 18))))
abbrev qEX:=O (Q (S jSA jSO)) (Q (S jSO (K 0)))
abbrev qyw:=L (Q (S (K 3) jSS))
abbrev qBg:=Q (A jSM jSS)
abbrev qyx:=L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 29200 0) (C 36542 2)) (C 16200 3)) (C 16200 4)) (C 7400 5)) (C 2800 6)) (C 15425 7)) (C 4400 12)) (C 2200 13)) (C 11800 20))))
abbrev qBh:=L (O (Q (S (K 0) jSx)) (Q (S jSx (K 2))))
abbrev qEY:=O (Q (S (K 4) zHY)) (Q (S zHY (K 8)))
abbrev qEZ:=O (Q (S jSA qvK)) (Q (S qvK (K 0)))
abbrev qBi:=O qAJ (Q (S zHY (K 4)))
abbrev qFa:=O (Q (S (K 8) zHY)) (Q (S zHY (K 12)))
abbrev qyy:=S (A (V 5) (V 11)) jSU
abbrev qyz:=L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 88552400 0) (C 99711623 2)) (C 32565225 3)) (C 49841075 4)) (C 20724950 5)) (C 17857075 6)) (C 31702950 7)) (C 29116125 12)) (C 1074725 17)) (C 3449100 18))))
abbrev qBj:=L (P (F jSH (C 4 19)) (F (C 4 19) jSH))
abbrev qyA:=L (Q (S jSA (A (S (S (S (A (A (S (C 46176 0) (C 48400 2)) (C 7900 3)) (C 32100 4)) (C 14381 5)) (C 6676 6)) (C 17719 7)) (C 17719 12))))
abbrev jNA:=B 48 (B 24 (B 12 (B 6 (B 3 (B 1 qvu (B 2 (L (Q (A (D 7) jSC))) zHV)) (B 4 quJ (B 5 qwH (L (Q (V 3)))))) (B 9 (B 7 qvb (B 8 qts qyD)) (B 10 (L (Q qvc)) (B 11 qvU qvd)))) (B 18 (B 15 (B 13 qvV (B 14 quK qtt)) (B 16 jSh (B 17 qvW quL))) (B 21 (B 19 (L (Q (A (S (A (K 1) jSr) jSC) jSN))) (B 20 qwK (L (Q (A qvY qup))))) (B 22 qwL (B 23 (L (O (Q (S qwI qup)) (P (Q (A (S qyE zIA) jSH)) (Q (S (A qyF zIA) jSH))))) (L (O jSs (O (Q qyG) (Q (S (S (D 2) jSK) jSL)))))))))) (B 36 (B 30 (B 27 (B 25 (L (O (Q (A qyH jSL)) (Q (S (S (A qyI (C 8 14)) jS6) jSH)))) (B 26 (L (Q (A qw0 quq))) (L (Q (S qw1 quq))))) (B 28 (L (Q (A (S qyJ zIA) qu1))) (B 29 (L (Q (S (A qyK zIA) jSM))) (L (Q (A (S qyL jSL) jSS)))))) (B 33 (B 31 (L qwM) (B 32 (L (O qyM qyN)) (L (Q (A (S (S (K 2) jSJ) jSK) jSt))))) (B 34 qw2 (B 35 (L (Q (A (A (S (S (A (A (S (S (C 27 0) (V 1)) (C 6 2)) (C 9 3)) (C 6 4)) (C 3 5)) (C 5 6)) (C 86 7)) (C 28 13)))) (L (Q (S (K 2) jSU))))))) (B 42 (B 39 (B 37 (L (Q (A (A (S (D 10) jSK) jSt) jSU))) (B 38 (L qwN) (L (O (Q (A (A (A (S (S jSY (C 3 9)) jSJ) jSK) (C 3 14)) jSU)) (Q (S (S (S (A (A (K 4) (C 3 9)) jSJ) jSK) (C 3 14)) jSU)))))) (B 40 (L (O (Q (S (A (S jSY (C 4 9)) (C 4 14)) jSO)) (Q (A (S (A (K 4) (C 4 9)) (C 4 14)) jSO)))) (B 41 (L (O (Q (A (A (A (S (S jSF (C 3 9)) jSJ) jSK) (C 3 14)) jSU)) (Q (S (S (S (A (C 3 9) jSJ) jSK) (C 3 14)) jSU)))) (L (Q (A (A (A (S (A (A (S (C 2 0) (V 2)) (V 3)) (V 4)) (V 6)) (C 7 7)) (V 9)) jSt)))))) (B 45 (B 43 (L (Q (A (S (A (S (A (A (A (S (A (S (C 253 0) (C 254 2)) (C 260 3)) (C 180 4)) (C 234 5)) (C 180 6)) (C 660 7)) (C 240 8)) (C 50 9)) (C 100 11)) (C 100 13)))) (B 44 (L (Q (A (A (A (S (A (S (C 2 0) (V 2)) (V 3)) (V 4)) (V 5)) (C 6 7)) jSt))) (L (O qw3 (O quN (O (Q (S qBl (K 2))) (Q (S (K 0) qBl)))))))) (B 46 (L (O qw3 (O quN (O (Q (S (S qve (K 0)) (K 2))) (Q (S (K 0) (S qve (K 0)))))))) (B 47 (L (O zJ2 (O (Q (D 14)) qw4))) (L (O (Q (A (N jSP) (K 2))) (Q (S jSP (K 4))))))))))) (B 72 (B 60 (B 54 (B 51 (B 49 (L (O qur qwP)) (B 50 (L (O (Q (A (A (D 17) (C 3 7)) (V 3))) (O (Q (S (A (A (D 17) (C 4 16)) zIx) jSC)) (Q (A (A (A (A (D 17) zIG) (V 3)) jST) (V 7)))))) (L (O (Q (D 22)) (Q (S jSU (K 2))))))) (B 52 (L qwQ) (B 53 (L qw6) qyO))) (B 57 (B 55 (L (O (Q (A (D 19) (K 0))) (Q qwS))) (B 56 (L (O (Q qwT) (O qur (O quN (Q (S qvc (K 1))))))) (L (O qyP qwU)))) (B 58 (L (O (Q (S (K 0) qBm)) (Q (S qBm (K 4))))) (B 59 (L (O (Q (S jSF jSO)) (Q (S jSO (K 0))))) (L qw7))))) (B 66 (B 63 (B 61 (L qwV) (B 62 qvv (L (Q (A (A (A (A (A (C 1 0) (C 1 3)) (C 1 4)) (C 1 6)) (C 1 7)) (C 1 13)))))) (B 64 (L (Q (A (A (A (S (C 1 0) (C 1 2)) (C 1 4)) jSd) (C 1 7)))) (B 65 (L (Q (A (S (A (A (A (C 1 0) (C 1 4)) jSd) (C 3 7)) (C 2 8)) (C 1 13)))) (L (Q (A (A (S (A (A (S (A (A (A (S (C 14 0) (C 9 1)) (C 12 2)) (C 10 3)) (C 8 4)) (C 11 5)) (C 24 6)) (C 24 7)) (C 12 8)) (C 12 11)) (C 12 13))))))) (B 69 (B 67 (L (Q (A (S (A (A (A (S (A (C 2 0) jSc) jS0) (C 1 5)) (C 4 6)) (C 6 7)) (C 4 8)) (C 3 13)))) (B 68 (L (Q (A (A (S (A (A (A (S (A (A (S (C 5 0) (C 3 1)) (C 6 2)) (C 3 3)) (C 8 4)) jSk) (C 7 6)) (C 13 7)) (C 4 8)) (C 4 11)) (C 8 13)))) quO)) (B 70 jSV (B 71 qu3 (L (Q (A (S qyR zIA) jSM)))))))) (B 84 (B 78 (B 75 (B 73 (L (Q (S (A qyS jSL) jSS))) (B 74 (L qwW) (L (O (Q (A (D 20) jSS)) (Q (A (D 19) jSS)))))) (B 76 (L qwY) (B 77 qyT (L (O (Q qw8) (Q (S (S (S (A zIG jST) (V 5)) zIA) (V 1)))))))) (B 81 (B 79 qwZ (B 80 qw9 (L (O qur (O (Q (D 3)) (O qyQ (O (Q (A (V 0) (K 1))) (Q jSJ)))))))) (B 82 (L (T (A (S (A (A (A (S (A (A (C 60 0) (C 21 2)) (C 23 3)) (C 52 4)) (C 54 5)) (C 39 6)) (C 749 7)) (C 594 8)) (C 118 13)) (K 0))) (B 83 (L (O (Q (S (K 0) (S jSP jSU))) (Q (S (S jSP jSU) (K 4))))) (L qx0))))) (B 90 (B 87 (B 85 (L (O (Q (S jSA (A (V 0) jSt))) (Q (S (A (V 0) jSt) (K 0))))) (B 86 (L qBn) (L (O (Q (S jSA (A jSJ jSt))) (Q (S (A jSJ jSt) (K 0))))))) (B 88 (L (O (Q (S jSA (S jSK jSQ))) (Q (S (S jSK jSQ) (K 0))))) (B 89 (L qx2) (L (O (Q (S (K 0) (S jSL (V 9)))) (Q (S (S jSL (V 9)) (K 4)))))))) (B 93 (B 91 (L qx3) (B 92 (L (O (Q (S (K 0) qtu)) (Q (S qtu (K 4))))) (L (O (Q (S (K 0) qx4)) (Q (S qx4 (K 1))))))) (B 94 (L (O (Q (S jSA qx4)) (Q (S qx4 (K 0))))) (B 95 (L qBo) (L (O (Q (S jSA (A (V 0) jSQ))) (Q (S (A (V 0) jSQ) (K 0)))))))))))
abbrev jNB:=B 52 (B 26 (B 13 (B 6 (B 3 (B 1 jSV (B 2 (L (Q (A (D 7) jSL))) zJ3)) (B 4 quJ (B 5 qwH (L (Q (A (D 11) jSL)))))) (B 9 (B 7 qvb (B 8 qvv qu3)) (B 11 (B 10 jSW (L (Q (S qyU jSC)))) (B 12 (L (Q qx5)) qvU)))) (B 19 (B 16 (B 14 qvd (B 15 qvV qwa)) (B 17 jSh (B 18 qvW quL))) (B 22 (B 20 (L (O (Q qw8) (Q (A (S (A (S (D 1) (V 5)) jST) jSt) jS6)))) (B 21 (L (Q (A qvZ jSC))) (L (Q (A qw0 qu4))))) (B 24 (B 23 (L (Q (S qw1 qu4))) (L qBp)) (B 25 (L qBr) qx6))))) (B 39 (B 32 (B 29 (B 27 qx7 (B 28 (L (Q (A qBs (C 3 11)))) (L (O (Q (S (V 9) jSQ)) (Q (A (S jSF (V 9)) jSQ)))))) (B 30 (L (Q (A (A (S (A (S (S (A (A (S (C 10 0) (C 6 1)) (C 3 3)) zJ1) (C 6 5)) (C 11 6)) (C 49 7)) (C 21 8)) jSl) (C 9 11)))) (B 31 (L (O (Q (D 14)) (O (Q qwb) (Q (S jSQ (K 1)))))) (L (Q (A (A (A (S (S (D 3) jSl) jSG) (V 5)) jSt) jSK)))))) (B 35 (B 33 (L (Q (S (S (S (A (A (V 3) jSJ) jSM) (V 5)) jSQ) (V 9)))) (B 34 (L (Q qwG)) (L (O (Q (A (S (V 25) jSO) jSY)) (Q (S (S jSO (V 25)) (K 0))))))) (B 37 (B 36 (L (O (Q (S jSY qBt)) (Q (S qBt (K 0))))) (L (O (Q (S jSY qBu)) (Q (S qBu (K 0)))))) (B 38 (L (Q (S (K 4) jSa))) (L (Q (S (K 4) (V 24)))))))) (B 45 (B 42 (B 40 (L (Q (S (K 4) (V 25)))) (B 41 (L (O (Q (D 24)) (Q (S (V 24) (K 4))))) (L (Q (A qx8 jSa))))) (B 43 (L qBv) (B 44 (L (Q qBw)) (L (O (Q (S (K 0) (A qtu zIx))) (Q (S (A qtu zIx) (K 4)))))))) (B 48 (B 46 (L (O (Q (S (K 0) qBx)) (Q (S qBx (K 8))))) (B 47 (L qBy) (L (Q (A qvX jSH))))) (B 50 (B 49 (L (Q (A qvY (C 3 15)))) (L qBz)) (B 51 (L (O jSs (O (Q qyG) (Q (S (S (D 2) jSK) jSQ))))) (L qBA))))))) (B 78 (B 65 (B 58 (B 55 (B 53 (L qBB) (B 54 (L qBC) (L (O qvf (Q (D 18)))))) (B 56 (L qBD) (B 57 qw2 (L qBG)))) (B 61 (B 59 (L qBI) (B 60 (L qx9) (L (O qur qwP)))) (B 63 (B 62 (L qBK) (L qw6)) (B 64 qyO (L (O (Q qwT) (O qur (O zJ2 (Q (S qx5 (K 1))))))))))) (B 71 (B 68 (B 66 (L qw7) (B 67 quO qu3)) (B 69 qx6 (B 70 qx7 (L qBL)))) (B 74 (B 72 (L qBM) (B 73 (L qBN) qyT)) (B 76 (B 75 (L qBP) (L (O (Q qyV) qBQ))) (B 77 (L (Q (A (S (A (A (S (A (S (A (S (C 2 0) (C 2 1)) (C 1 2)) (C 1 3)) (C 1 4)) (C 1 6)) (C 8 7)) (C 2 9)) (C 1 10)) (C 1 22)))) (L (Q qBR))))))) (B 91 (B 84 (B 81 (B 79 (L (Q (A qBS (C 24 11)))) (B 80 (L (Q qBT)) qu5)) (B 82 quQ (B 83 (L (Q (V 25))) (L (Q (S (K 4) (V 25))))))) (B 87 (B 85 (L (Q (A qx8 jSa))) (B 86 (L qBv) (L (Q qBw)))) (B 89 (B 88 (L (T (A (A (A (S (A (S (A (S (C 118 0) (C 74 1)) (C 20 3)) (C 54 5)) (C 1392 7)) (C 1180 8)) (C 1888 9)) (C 1888 11)) (C 19 22)) (K 0))) (L qBU)) (B 90 (L qBV) (L qxa))))) (B 98 (B 94 (B 92 (L qBW) (B 93 (L qBX) zJ4)) (B 96 (B 95 (L (O (Q (S (K 4) quR)) (Q (S quR (K 8))))) (L (O (Q (S jSI (S (S (V 1) (V 5)) (V 0)))) (Q (S (S (S (V 1) (V 5)) (V 0)) (K 0)))))) (B 97 (L (O (Q (S jSI (S jSg quP))) (Q (S (S jSg quP) (K 0))))) (L qBY)))) (B 101 (B 99 (L (O (Q (S jSY qBZ)) (Q (S qBZ (K 0))))) (B 100 (L qCa) (L (O (Q (S jSI (S (V 0) jSN))) (Q (S (S (V 0) jSN) (K 0))))))) (B 103 (B 102 (L qCc) (L (O (Q (S jSF (S jSP jSM))) (Q (S (S jSP jSM) (K 0)))))) (B 104 (L qCd) (L qCe)))))))
abbrev jNC:=B 57 (B 28 (B 14 (B 7 (B 3 (B 1 quJ (B 2 qvb qvv)) (B 5 (B 4 qu3 jSW) (B 6 (L (Q (S qyU jSC))) (L (Q qx5))))) (B 10 (B 8 qvd (B 9 qvV (L (O (Q (D 13)) (Q (D 9)))))) (B 12 (B 11 (L (O jSs qCf)) quL) (B 13 (L (Q (A qvZ jSC))) (L (Q (A qw0 qu4))))))) (B 21 (B 17 (B 15 (L (Q (S qw1 qu4))) (B 16 (L qBp) qx6)) (B 19 (B 18 qx7 qw2) (B 20 (L (Q (A qBs (C 3 11)))) (L (O (Q (S (A (A jSF (V 0)) jSd) jSN)) (Q (A (S (D 0) jSd) jSN))))))) (B 24 (B 22 (L (O (Q (A (S (K 0) jSQ) (V 9))) (Q (S qus (K 8))))) (B 23 qvu (L (Q (A (D 7) jSL))))) (B 26 (B 25 zJ3 qvU) (B 27 qwa jSh))))) (B 42 (B 35 (B 31 (B 29 qvW (B 30 (L qBy) (L (Q (A qvX jSH))))) (B 33 (B 32 (L (Q (A qvY (C 3 15)))) (L qBz)) (B 34 (L qBA) (L qBB)))) (B 38 (B 36 (L qBC) (B 37 (L (O qvf (Q (D 18)))) (L qBD))) (B 40 (B 39 (L qwN) (L qBG)) (B 41 (L qBI) (L (O (Q (D 14)) (O (Q (D 13)) qw4))))))) (B 49 (B 45 (B 43 (L qBK) (B 44 (L qwQ) (L qw6))) (B 47 (B 46 qyO (L qw7)) (B 48 quO jSV))) (B 53 (B 51 (B 50 qu3 (L qBr)) (B 52 qx6 qx7)) (B 55 (B 54 (L qBL) (L qBM)) (B 56 (L qBN) (L (O (Q qw8) (Q (S (S (S (A jS6 jST) (V 5)) jSt) (V 1))))))))))) (B 85 (B 71 (B 64 (B 60 (B 58 (L qBP) (B 59 (L (Q (S jSL (V 11)))) (L (O (Q qyV) qBQ)))) (B 62 (B 61 (L (Q (A (A (S (A (S (A (A (S (C 7 0) (C 9 2)) jSc) (C 3 4)) jSd) (C 24 7)) (C 8 8)) (C 1 10)) (C 2 11)))) (L (Q qBR))) (B 63 (L (Q (A qBS (C 24 11)))) (L (Q qBT))))) (B 67 (B 65 (L (T (A (A (S (A (S (A (S (C 9 0) (C 12 2)) jSc) (C 12 4)) (C 8 5)) (C 12 6)) (C 40 7)) (C 144 11)) (K 0))) (B 66 (L (O (Q (S jSA quS)) (Q (S quS (K 0))))) (L qBn))) (B 69 (B 68 (L qBU) (L (O (Q (S jSA (S (V 2) (V 0)))) (Q (S (S (V 2) (V 0)) (K 0)))))) (B 70 (L (O (Q (S jSA qvw)) (Q (S qvw (K 0))))) (L qCd))))) (B 78 (B 74 (B 72 (L qBV) (B 73 (L qBW) (L (O (Q (S jSF (S qus jSM))) (Q (S (S qus jSM) (K 0))))))) (B 76 (B 75 (L qx2) (L qCg)) (B 77 (L (O (Q (S jSA qxd)) (Q (S qxd (K 0))))) (L (O (Q (S jSA qCh)) (Q (S qCh (K 0)))))))) (B 81 (B 79 (L qCa) (B 80 (L (O (Q (S jSA qxe)) (Q (S qxe (K 0))))) (L qBY))) (B 83 (B 82 (L (O (Q (S jSA (S (V 4) jSM))) (Q (S (S (V 4) jSM) (K 0))))) (L (O (Q (S (K 0) qxc)) (Q (S qxc (K 4)))))) (B 84 (L qBX) (L (O qyP qwU))))))) (B 99 (B 92 (B 88 (B 86 (L (O (Q (S (K 0) quR)) (Q (S quR (K 4))))) (B 87 (L (O (Q (S jSY qus)) (Q (S qus (K 0))))) (L (O (Q (S (K 0) qxf)) (Q (S qxf (K 4))))))) (B 90 (B 89 (L (O (Q (S jSF quR)) (Q (S quR (K 0))))) qyW) (B 91 (L (O (Q qxh) qyX)) (L (O (Q (S jSF (S jSN quP))) (Q (S (S jSN quP) (K 0)))))))) (B 95 (B 93 (L (O (Q (S jSY (S qtu zJ1))) (Q (S (S qtu zJ1) jSF)))) (B 94 (L (O (Q (S (K 0) qvw)) (Q (S qvw (K 1))))) (L qCc))) (B 97 (B 96 (L (O (Q (S (K 0) (S (C 2 0) (C 3 17)))) (Q (S (S (C 2 0) (C 3 17)) (K 4))))) (L (O (Q (S jSI (S jSk (C 3 0)))) (Q (S (S jSk (C 3 0)) (K 0)))))) (B 98 (L (O (Q (S jSF qCi)) (Q (S qCi (K 0))))) (L (O (Q (S (K 0) (S jS0 (C 2 20)))) (Q (S (S jS0 (C 2 20)) (K 2))))))))) (B 106 (B 102 (B 100 (L (O (Q (S jSA (A (V 0) jSr))) (Q (S (A (V 0) jSr) (K 0))))) (B 101 (L (O (Q (S jSF qCj)) (Q (S qCj (K 0))))) (L (O (Q (S jSA qtv)) (Q (S qtv (K 0))))))) (B 104 (B 103 (L (O (Q (S jSF qxf)) (Q (S qxf (K 0))))) (L (O (Q (S jSF qtu)) (Q (S qtu (K 0)))))) (B 105 (L (O (Q (S jSF (A (M 2 qxg) qu4))) (Q (S (A (M 2 qxg) qu4) (K 0))))) (L (O (Q (S jSA (S (V 0) jSc))) (Q (S (S (V 0) jSc) (K 0)))))))) (B 110 (B 108 (B 107 (L (O (Q (S jSY (A jSP quq))) (Q (S (A jSP quq) (K 0))))) (L (O (Q (S jSA (S (C 2 0) (C 3 3)))) (Q (S (S (C 2 0) (C 3 3)) (K 0)))))) (B 109 (L (O (Q (S jSI qvx)) (Q (S qvx (K 0))))) (L qCe))) (B 112 (B 111 (L qCk) (L (O (Q (S jSI qvw)) (Q (S qvw jSA))))) (B 113 (L (O (Q (S (K 8) quR)) (Q (S quR (K 12))))) (L (O (Q (S jSF (A qxd jSd))) (Q (S (A qxd jSd) (K 0)))))))))))
abbrev jND:=B 80 (B 40 (B 20 (B 10 (B 5 (B 2 (B 1 qvu (L (Q (A (D 7) jSH)))) (B 3 jS7 (B 4 quJ qwH))) (B 7 (B 6 (L (Q (V 3))) qvb) (B 8 qvv (B 9 qu3 jS8)))) (B 15 (B 12 (B 11 (L (Q (S qxi jSN))) (L (Q qxj))) (B 13 qvU (B 14 qvd qvV))) (B 17 (B 16 jSW qtt) (B 18 jSh (B 19 qvW (L (O jSs qCf))))))) (B 30 (B 25 (B 22 (B 21 quL (L (O (Q qw8) (Q (A (S (A (S (D 1) (V 5)) jST) jS6) qu4))))) (B 23 (L (Q (A qvY (C 3 17)))) (B 24 (L (Q (A qvZ jSN))) (L qCl)))) (B 27 (B 26 (L (Q (A qw0 qu1))) (L (Q (S qw1 qu1)))) (B 28 (L qCm) (B 29 (L qCn) (L (Q qyY)))))) (B 35 (B 32 (B 31 (L qCo) (L qCp)) (B 33 qxk (B 34 (L (O qwX (Q jSG))) (L qCq)))) (B 37 (B 36 (L (Q qCr)) qw2) (B 38 (L qCs) (B 39 (L (Q (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 7 1)) (V 2)) (C 4 3)) (C 9 4)) (C 7 5)) jSd) (C 39 7)) (C 6 8)) (C 10 9)) (C 5 13)))) (L (Q qCt)))))))) (B 60 (B 50 (B 45 (B 42 (B 41 (L (Q (A (A (S (A (S (A (A (S (C 11 0) (C 16 2)) (C 4 3)) (C 8 4)) jSd) (C 40 7)) (C 4 8)) (C 8 9)) (C 4 13)))) (L (Q qCu))) (B 43 qu5 (B 44 qxl (L (Q qCv))))) (B 47 (B 46 quQ (L qyZ)) (B 48 (L (Q jSX)) (B 49 qxm (L (O (Q (S (V 9) jSC)) (Q (A (S jSI (V 9)) jSC)))))))) (B 55 (B 52 (B 51 (L qwN) (L (O jSs (Q (A jSA (V 2)))))) (B 53 (L qCw) (B 54 (L (O (Q (D 4)) (Q (A jSA (V 4))))) (L (O (Q (S (S jSF (V 0)) jSd)) (Q (A (V 0) jSd))))))) (B 57 (B 56 (L (O (Q qCx) qCy)) (L qCz)) (B 58 (L (O qCA (Q qCB))) (B 59 (L (O (Q (S (K 2) (V 4))) (Q (A zJ6 (V 4))))) (L qCC)))))) (B 70 (B 65 (B 62 (B 61 (L (O (Q (S (A (S (A (S jSF jSJ) jSK) jSS) (V 24)) jSX)) (Q (A (S (A jSP jSS) (V 24)) jSX)))) (L (O (Q qCD) (Q qCE)))) (B 63 (L (O qz0 (Q (A zII (V 4))))) (B 64 (L (O (Q (A (S (K 8) (V 0)) jSd)) (Q (S (A quV (V 0)) jSd)))) (L (O (Q (A (S (K 4) (V 0)) jSc)) (Q (S (A jSY (V 0)) jSc))))))) (B 67 (B 66 (L (O (Q (S (A (S (S (A (A (S (C (-4) 9) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)) (Q (A (S (A (A (S (S (A (A jSF (C 4 9)) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)))) (L qCG)) (B 68 (L (O (Q (A (D 2) (K 1))) (Q (S (V 2) (K 2))))) (B 69 (L (O (Q (A (N jSP) (K 4))) qyX)) (L (O (Q (A (N (A qxo (C (-2) 19))) jSF)) (Q (S (A qxo (C (-2) 19)) (K 0))))))))) (B 75 (B 72 (B 71 (L (O (Q (A (N (A qxo (C (-2) 22))) jSF)) (Q (S (A qxo (C (-2) 22)) (K 0))))) (L (O quN (O (Q qwb) (Q (S jSC (K 1))))))) (B 73 (L (O (Q (A (N qCH) jSF)) (Q (S qCH (K 0))))) (B 74 (L (O (Q (A (N qCI) jSF)) (Q (S qCI (K 0))))) (L (O (Q (A (N qxp) jSF)) (Q (S qxp (K 0)))))))) (B 77 (B 76 (L (O (Q (A (N qxp) (K 0))) (Q (S qxp (K 4))))) (L (Q qwG))) (B 78 (L qx9) (B 79 (L (O (Q qwT) (O qur (O qvf (Q (S qxj (K 1))))))) (L (O (Q (A (S (V 31) jSU) (K 4))) (Q (S (S jSU (V 31)) (K 8)))))))))))) (B 120 (B 100 (B 90 (B 85 (B 82 (B 81 (L (O (Q (S (K 0) qCJ)) (Q (S qCJ (K 4))))) (L (Q (S (K 2) (V 29))))) (B 83 (L (Q (S (K 2) (V 30)))) (B 84 (L (Q (S (K 2) (V 31)))) (L (O (Q (D 31)) (Q (S (V 31) (K 2)))))))) (B 87 (B 86 (L (Q (V 29))) (L (Q (V 30)))) (B 88 (L (Q (V 31))) (B 89 (L qw7) (L (O (Q (S (K 1) (V 3))) (O (Q (S (V 3) (K 3))) (Q (D 6))))))))) (B 95 (B 92 (B 91 (L (O (Q (S qxi (C 3 17))) (P (Q (S (S (S (S (A (V 5) jS6) jSN) (V 7)) (V 3)) jSl)) (Q (A (A (A (A (S (D 5) jS6) jSN) (V 7)) (V 3)) jSl))))) (L qCK)) (B 93 (L (Q (A qvX jSO))) (B 94 qCL (L qCM)))) (B 97 (B 96 (L qCN) qCO) (B 98 (L qCQ) (B 99 (L qwQ) (L qw6)))))) (B 110 (B 105 (B 102 (B 101 (L (O zJ2 (Q (D 9)))) quO) (B 103 jSV (B 104 qu3 (L (Q qyY))))) (B 107 (B 106 qxk (L (O qyN (Q jSM)))) (B 108 (L qCR) (B 109 (L (Q (S jSH (V 11)))) (L (O zJ2 (Q (S (A (S (A (A (V 3) jS0) jS3) (V 7)) jSH) jSN)))))))) (B 115 (B 112 (B 111 (L (O (Q qz2) qCS)) (L (Q (A qxq jSa)))) (B 113 qu5 (B 114 qxl quQ))) (B 117 (B 116 (L qyZ) (L (Q (V 25)))) (B 118 (L (Q (S (K 2) (V 25)))) (B 119 (L (Q jSX)) qxm)))))) (B 140 (B 130 (B 125 (B 122 (B 121 (L (T (A (A (S (A (S (S (A (A (S (C 23 0) (C 17 1)) (C 21 3)) (C 90 4)) (C 51 5)) (C 7 6)) (C 138 7)) (C 72 8)) (C 161 9)) (C 10 13)) (K 0))) (L (O (Q (S jSI (S (V 0) (C 2 22)))) (Q (S (S (V 0) (C 2 22)) (K 0)))))) (B 123 (L (O (Q (S jSI qxr)) (Q (S qxr (K 0))))) (B 124 (L (O (Q (S jSF (S qxs jS3))) (Q (S (S qxs jS3) (K 0))))) (L (O (Q (S (K 0) qu6)) (Q (S qu6 (K 4)))))))) (B 127 (B 126 (L (O (Q (S jSI qxt)) (Q (S qxt (K 0))))) (L (O (Q (S (K 0) qxu)) (Q (S qxu (K 4)))))) (B 128 (L (O (Q (S (K 0) quW)) (Q (S quW (K 4))))) (B 129 (L qxv) (L (O (Q (S jSI (S (V 0) jS3))) (Q (S (S (V 0) jS3) (K 0))))))))) (B 135 (B 132 (B 131 (L (O (Q (S jSF qu6)) (Q (S qu6 (K 0))))) (L qxw)) (B 133 (L (O (Q (S jSF qxt)) (Q (S qxt jSI)))) (B 134 (L (O (Q (S jSF qxx)) (Q (S qxx (K 0))))) (L (O (Q (S jSF (A (S jS3 jSG) jSX))) (Q (S (A (S jS3 jSG) jSX) (K 0)))))))) (B 137 (B 136 (L (O (Q (S (K 4) qxu)) (Q (S qxu (K 8))))) (L (O (Q qxy) (Q (S jSX (K 2)))))) (B 138 (L (O (Q (S jSF qxr)) (Q (S qxr jSI)))) (B 139 qz4 (L (O (Q (S (K 4) quW)) (Q (S quW (K 8)))))))))) (B 150 (B 145 (B 142 (B 141 (L (O (Q (S (K 0) qxx)) (Q (S qxx (K 4))))) (L (O (Q (S (K 2) (S (V 0) (C 4 13)))) (Q (S (S (V 0) (C 4 13)) (K 4)))))) (B 143 (L (O (Q (S (K 8) quW)) (Q (S quW (K 12))))) (B 144 (L qCT) (L (O (Q (S jSI (S (C 2 22) (V 0)))) (Q (S (S (C 2 22) (V 0)) (K 0)))))))) (B 147 (B 146 (L (O (Q (S jSF quW)) (Q (S quW (K 0))))) (L (O (Q (S (K 0) (S quP (M 3 qtu)))) (Q (S (S quP (M 3 qtu)) (K 4)))))) (B 148 (L qx3) (B 149 (L (O (Q (S jSY qu6)) (Q (S qu6 jSF)))) (L qwd))))) (B 155 (B 152 (B 151 quX (L (O (Q (S (K 0) (M 2 (S (V 0) jSG)))) (Q (S (M 2 (S (V 0) jSG)) (K 4)))))) (B 153 zIf (B 154 (L qCU) (L (O (Q (S jSZ qCV)) (Q (S qCV (K 20)))))))) (B 157 (B 156 (L (O (Q (S (K 4) qu6)) (Q (S qu6 (K 8))))) (L (O (Q (S (K 8) qwc)) (Q (S qwc (K 12)))))) (B 158 (L qCW) (B 159 (L (O (Q (S (K 8) qu6)) (Q (S qu6 (K 12))))) (L qx2))))))))
abbrev jNE:=B 70 (B 35 (B 17 (B 8 (B 4 qCX (B 6 qz7 (B 7 qts qyD))) (B 12 (B 10 (B 9 (L (Q qvc)) (L (Q qxz))) (B 11 (L (Q (S (C 2 28) jSH))) (L (Q (S (A jSH (K 1)) (C 2 28)))))) (B 14 (B 13 (L (Q qwO)) qvd) (B 15 (L qz8) (B 16 (L qz9) (L qza)))))) (B 26 (B 21 (B 19 (B 18 quK qtt) (B 20 quL qwK)) (B 23 (B 22 (L (Q qzb)) (L qzc)) (B 24 (L qCZ) (B 25 qw9 (L qzd))))) (B 30 (B 28 (B 27 qze qwL) (B 29 qzf (L qzg))) (B 32 (B 31 qzh qzi) (B 33 quQ (B 34 qu5 (L qzj))))))) (B 52 (B 43 (B 39 (B 37 (B 36 (L qzk) (L qzl)) (B 38 qzm quJ)) (B 41 (B 40 (L (Q qzn)) qwZ) (B 42 (L qzo) (L qzp)))) (B 47 (B 45 (B 44 (L qzq) (L qzr)) (B 46 (L qwM) (L qzs))) (B 49 (B 48 (L qwW) (L qwY)) (B 50 qzt (B 51 (L qzu) qzw))))) (B 61 (B 56 (B 54 (B 53 qzx jSh) (B 55 (L qwV) (L qzy))) (B 58 (B 57 (L (Q qzz)) jSV) (B 59 quO (B 60 (L (Q qwe)) (L (Q qut)))))) (B 65 (B 63 (B 62 (L qzA) (L qzB)) (B 64 (L (Q (S (K 8) (V 27)))) (L (Q (V 27))))) (B 67 (B 66 (L qDe) (L (Q qzC))) (B 68 (L (Q qzD)) (B 69 (L (Q (A (A (A (A (S (A (S (A (S (S (A (A (S (S (C 15 0) (C 8 1)) (C 11 2)) (V 3)) (C 13 4)) (V 5)) (V 6)) (C 66 7)) (C 21 8)) (C 11 25)) (C 6 10)) (C 38 11)) (C 2 12)) (C 7 29)) jSX))) (L (Q qzE))))))))) (B 105 (B 87 (B 78 (B 74 (B 72 (B 71 (L qzF) (L (Q (V 30)))) (B 73 (L qzG) (L qzH))) (B 76 (B 75 (L (O (Q (A (A (V 29) jSO) (K 1))) (Q qDf))) (L (Q (S jSA (A (A (A (A (S (A (A (S (A (A (A (S (S (C 98 0) (C 35 1)) (C 113 2)) (C 45 3)) (C 56 4)) (C 25 5)) (C 45 6)) (C 392 7)) (C 106 25)) (C 59 10)) (C 42 11)) (C 28 12)) (C 60 29)) (C 9 26)))))) (B 77 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) (K 8))))) (L (O (Q qxh) qyX))))) (B 82 (B 80 (B 79 (L qzJ) (L qxv)) (B 81 (L qxB) (L (O (Q qxy) (Q (S jSX jSZ)))))) (B 84 (B 83 qzK qzL) (B 85 (L (O (Q (S jSI zIJ)) (Q (S zIJ (K 0))))) (B 86 (L (O (Q (S jSA jSM)) (Q (S jSM (K 0))))) qtM))))) (B 96 (B 91 (B 89 (B 88 (L qCk) (L qDg)) (B 90 (L qwd) (L qDh))) (B 93 (B 92 (L qx3) zIK) (B 94 jSf (B 95 (L qDi) (L qvA))))) (B 100 (B 98 (B 97 (L (O (Q (S (K 0) jSN)) (Q (S jSN (K 1))))) zIh) (B 99 (L qDj) (L qDk))) (B 102 (B 101 (L qzN) (L (O (Q (S jSA (V 0))) (Q (S (V 0) (K 0)))))) (B 103 (L qDl) (B 104 (L (O (Q (S (K 0) qxC)) (Q (S qxC (K 1))))) qzO)))))) (B 122 (B 113 (B 109 (B 107 (B 106 (L (O (Q (S (K 0) (A (C 2 12) zIG))) (Q (S (A (C 2 12) zIG) (K 1))))) (L (O (Q (S (K 0) (A jSH jSK))) (Q (S (A jSH jSK) (K 1)))))) (B 108 (L (O (Q (S jSY jSP)) qzM)) jSi)) (B 111 (B 110 (L (O (Q (S quu jSX)) (Q (S jSX (K 0))))) (L qzP)) (B 112 qzQ (L qDm)))) (B 117 (B 115 (B 114 (L qDn) (L qDo)) (B 116 qzR (L (O (Q (S (K 2) qut)) (Q (S qut (K 4))))))) (B 119 (B 118 (L qxa) jSm) (B 120 (L (O (Q (S jSF qtv)) (Q (S qtv jSI)))) (B 121 (L (O (Q (S zJ6 qvB)) (Q (S qvB jSI)))) (L (O (Q (S zII qtv)) (Q (S qtv jSF))))))))) (B 131 (B 126 (B 124 (B 123 (L qDp) (L (O (Q (S jSI jSJ)) (Q (S jSJ jSA))))) (B 125 (L qxw) qzS)) (B 128 (B 127 (L qx0) (L qDq)) (B 129 (L (O (Q (S (K 1) qvz)) (Q (S qvz (K 2))))) (B 130 (L (O (Q (S (K 1) qxC)) (Q (S qxC (K 2))))) (L (O qw3 (O quN (O (Q (S (K 2) qve)) (Q (S qve (K 4))))))))))) (B 135 (B 133 (B 132 (L qxE) (L (O (Q (S (K 0) qxz)) (Q (S qxz (K 2)))))) (B 134 (L (O (Q (S jSI (A jSg jSl))) (Q (S (A jSg jSl) jSA)))) qzT)) (B 137 (B 136 (L (O (Q (S jSA qvz)) (Q (S qvz (K 0))))) (L (O (Q (S (K 2) zIJ)) (Q (S zIJ (K 4)))))) (B 138 (L (O (Q (S (K 4) zIJ)) (Q (S zIJ (K 6))))) (B 139 (L (O (Q (S (K 4) jSg)) (Q (S jSg (K 6))))) (L qDr))))))))
abbrev jNF:=B 73 (B 36 (B 18 (B 9 (B 4 qCX (B 6 qz7 qDs)) (B 13 qDt (B 15 (B 14 (L qz8) (L qz9)) (B 16 (L qza) (B 17 quK qtt))))) (B 27 (B 22 (B 20 (B 19 quL qwK) (B 21 (L (Q qzb)) (L qzc))) (B 24 (B 23 qw9 (L qzd)) (B 25 qze (B 26 qwL qzf)))) (B 31 (B 29 (B 28 (L qzg) qzh) (B 30 qzi quQ)) (B 33 (B 32 qu5 (L qzj)) (B 34 (L qzk) (B 35 (L qzl) qzm)))))) (B 54 (B 45 (B 40 (B 38 (B 37 quJ (L (Q qzn))) (B 39 qwZ (L qzo))) (B 42 (B 41 (L qzp) (L qzq)) (B 43 (L qzr) (B 44 (L qwM) (L qzs))))) (B 49 (B 47 (B 46 (L qwW) (L qwY)) (B 48 qzt (L qzu))) (B 51 (B 50 qzw qzx) (B 52 jSh (B 53 (L qwV) (L qzy)))))) (B 63 (B 58 (B 56 (B 55 (L (Q qzz)) jSV) (B 57 quO (L (O qur (O (Q (A jSA (V 3))) (Q qDu)))))) (B 60 (B 59 (L (O qur (O quN (Q qDu)))) (L (Q qwe))) (B 61 (L (Q qut)) (B 62 (L qzA) (L qzB))))) (B 68 (B 65 (B 64 (L (Q (S jSZ (V 27)))) (L qDe)) (B 66 (L (Q qzC)) (B 67 (L (Q qzD)) (L (O qur (O (Q (D 3)) (O qyQ (O (Q (A (V 0) (K 1))) (O (Q (S (D 0) (K 3))) (Q jSJ)))))))))) (B 70 (B 69 (L (Q qDv)) (L (Q qzE))) (B 71 (L qzF) (B 72 (L (Q (V 30))) (L qzG)))))))) (B 109 (B 91 (B 82 (B 77 (B 75 (B 74 (L qzH) (L (Q (S jSA (A (A (A (S (A (S (A (S (S (A (A (S (S (C 104 0) (C 25 1)) (C 89 2)) (C 25 3)) (C 49 4)) (C 19 5)) (C 25 6)) (C 351 7)) (C 32 8)) (C 11 25)) jSr) (C 8 12)) (C 6 29)) (C 4 26)))))) (B 76 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) jSZ)))) (L (O (Q (N jSg)) (Q (S jSg (K 2))))))) (B 79 (B 78 (L qzJ) zIK) (B 80 (L (O qz3 qzv)) (B 81 (L qxv) (L (O (Q qxh) (Q (S jSP jSZ)))))))) (B 86 (B 84 (B 83 (L qvA) jSm) (B 85 qzK (L qxw))) (B 88 (B 87 (L qx0) qzO) (B 89 (L (O (Q (S (K 0) (V 29))) (Q (S (V 29) (K 1))))) (B 90 (L qDk) qzR))))) (B 100 (B 95 (B 93 (B 92 zIh qzQ) (B 94 (L (O (Q (S (K 0) qut)) (Q (S qut (K 2))))) (L qDq))) (B 97 (B 96 (L qDl) (L qDw)) (B 98 (L qzP) (B 99 (L qDh) (L qwd))))) (B 104 (B 102 (B 101 qzL (L qDg)) (B 103 (L (O (Q (S (N (K 32)) jSX)) (Q (S jSX (K 0))))) (L qDx))) (B 106 (B 105 (L (O (Q (S (K 4) jSa)) (Q (S jSa (K 6))))) (L (O (Q qxy) (Q (S jSX (K 1)))))) (B 107 (L (O (Q (S jSI zIM)) (Q (S zIM jSA)))) (B 108 (L (O (Q (S quv qtv)) (Q (S qtv jSY)))) (L (O qw3 (O quN (O (Q (S (K 20) qve)) (Q (S qve (K 22))))))))))))) (B 127 (B 118 (B 113 (B 111 (B 110 (L (O (Q (S (K 20) zIJ)) (Q (S zIJ (K 22))))) (L (O (Q (S (K 22) zIJ)) (Q (S zIJ (K 24)))))) (B 112 (L qDo) (L (O (Q qxy) (Q (S jSX (K 32))))))) (B 115 (B 114 (L (O (Q (S (K 14) jSa)) (Q (S jSa jSZ)))) (L (O (Q (S (K 32) jSX)) (Q (S jSX (K 64)))))) (B 116 (L qDm) (B 117 (L qDn) (L (O (Q (S (K 2) qxG)) (Q (S qxG (K 3))))))))) (B 122 (B 120 (B 119 (L (O (Q (S quV qtv)) (Q (S qtv quv)))) (L (O (Q (S (K 6) (V 4))) (Q (S (V 4) (K 7)))))) (B 121 qzS (L (O (Q (S (K 1) (V 4))) qwR)))) (B 124 (B 123 qzT (L (O (Q (S (N (K 5)) qvB)) (Q (S qvB jSF))))) (B 125 (L qDy) (B 126 (L qDz) (L (O (Q (S (K 2) (V 4))) (Q (S (V 4) (K 3)))))))))) (B 136 (B 131 (B 129 (B 128 (L qxE) qz4) (B 130 qzU (L (O (Q (S (K 4) (V 4))) (Q (S (V 4) (K 5))))))) (B 133 (B 132 (L qvC) (L (O qz0 (Q (S (V 4) (K 6)))))) (B 134 (L qDA) (B 135 (L (O (Q (S jSF zIM)) (Q (S zIM zJ6)))) (L (O (Q (S (K 3) qxG)) (Q (S qxG (K 4))))))))) (B 141 (B 138 (B 137 (L (O (Q (S (K 3) zIM)) (Q (S zIM (K 4))))) (L qDp)) (B 139 (L (O (Q (S (K 3) quY)) (Q (S quY (K 4))))) (B 140 (L qzN) qtM))) (B 143 (B 142 (L qBo) qyW) (B 144 (L (O (Q (S jSZ zIJ)) (Q (S zIJ (K 18))))) (B 145 (L (O (Q (S (N (K 32)) jSP)) (Q (S jSP quu)))) (L qDB))))))))
abbrev jNG:=B 55 (B 27 (B 13 (B 6 (B 3 (B 1 qvu (B 2 (L qz6) zHV)) (B 4 qvb qz7)) (B 9 qDs qDt)) (B 20 (B 16 (B 14 (L qz8) (B 15 (L qz9) (L qza))) (B 18 (B 17 quK qtt) (B 19 quL qwK))) (B 23 (B 21 (L (Q qzb)) (B 22 (L qzc) (L qCZ))) (B 25 (B 24 qw9 (L qzd)) (B 26 qze qwL))))) (B 41 (B 34 (B 30 (B 28 qzf (B 29 (L qzg) qzh)) (B 32 (B 31 qzi quQ) (B 33 qu5 (L qzj)))) (B 37 (B 35 (L qzk) (B 36 (L qzl) qzm)) (B 39 (B 38 quJ (L (Q qzn))) (B 40 qwZ (L qzo))))) (B 48 (B 44 (B 42 (L qzp) (B 43 (L qzq) (L qzr))) (B 46 (B 45 (L qwM) (L qzs)) (B 47 (L qwW) (L qwY)))) (B 51 (B 49 qzt (B 50 (L qzu) qzw)) (B 53 (B 52 qzx jSh) (B 54 (L qwV) (L qzy))))))) (B 82 (B 68 (B 61 (B 58 (B 56 (L (Q qzz)) (B 57 jSV quO)) (B 59 (L (Q qwe)) (B 60 (L (Q qut)) (L qzA)))) (B 64 (B 62 (L qzB) (B 63 (L (Q qzC)) (L (Q qzD)))) (B 66 (B 65 (L (Q qDv)) (L (Q qzE))) (B 67 (L qzF) (L qzG))))) (B 75 (B 71 (B 69 (L qzH) (B 70 (L (Q (S jSA (A (A (S (A (A (S (A (A (A (S (S (C 14 0) (C 5 1)) (C 19 2)) (C 7 3)) (C 6 4)) (C 3 5)) (C 7 6)) (C 49 7)) (C 12 25)) (C 8 10)) (C 6 11)) (C 8 29))))) (L (O (Q (S (N (K 32)) jSP)) qzM)))) (B 73 (B 72 (L (O (Q qxh) (Q (S jSP (K 32))))) (L qzJ)) (B 74 qzL (L qxv)))) (B 78 (B 76 (L (O (Q (S (K 0) (S qwI qup))) (Q (S (S qwI qup) (K 1))))) (B 77 (L qxw) qtM)) (B 80 (B 79 (L qDw) jSi) (B 81 (L qzN) (L qxH)))))) (B 96 (B 89 (B 85 (B 83 (L (O (Q (S (K 0) qxF)) (Q (S qxF (K 1))))) (B 84 jSm qyW)) (B 87 (B 86 (L qDj) qzQ) (B 88 (L qzP) zIh))) (B 92 (B 90 quX (B 91 zIK (L (O (Q (S (N (K 22)) qtv)) (Q (S qtv qvD)))))) (B 94 (B 93 qzK (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 64)))))) (B 95 (L (O (Q (S jSA (V 5))) (Q (S (V 5) (K 0))))) (L (O (Q (S (K 8) jSa)) (Q (S jSa (K 10))))))))) (B 103 (B 99 (B 97 (L qDx) (B 98 (L (O (Q (S quv jSJ)) (Q (S jSJ (N (K 9)))))) (L (O (Q (S (K 9) quY)) (Q (S quY (K 10))))))) (B 101 (B 100 qzO (L (O (Q (S (K 20) qut)) (Q (S qut (K 22)))))) (B 102 (L qxa) (L qDi)))) (B 106 (B 104 (L qx2) (B 105 qzR (L qx0))) (B 108 (B 107 qzS (L (O (Q (S (K 0) jSJ)) qw5))) (B 109 (L qwd) (L qDr)))))))
abbrev jNH:=B 62 (B 31 (B 15 (B 7 (B 3 (B 1 qvu (B 2 jSV (L (Q (A (D 7) jSH))))) (B 5 (B 4 jS7 quJ) (B 6 qwH (L (Q (V 3)))))) (B 11 (B 9 (B 8 qvb qvv) (B 10 qu3 jS8)) (B 13 (B 12 (L (Q (S qxi jSN))) (L (Q qxj))) (B 14 qvU qvd)))) (B 23 (B 19 (B 17 (B 16 qvV jSW) (B 18 jSh qvW)) (B 21 (B 20 quL (L (Q (A qvY (C 3 17))))) (B 22 (L (O (Q (S qxi (C 3 17))) (P (Q (A (S qyE jS6) jSN)) (Q (S (A qyF jS6) jSN))))) (L (O jSs (O (Q qyG) (Q (S (S (D 2) jSK) jSC)))))))) (B 27 (B 25 (B 24 (L qCl) (L (Q (A qw0 qu1)))) (B 26 (L (Q (S qw1 qu1))) (L qCm))) (B 29 (B 28 (L qCn) (L qCp)) (B 30 qxk (L (O qyN (Q jSM)))))))) (B 46 (B 38 (B 34 (B 32 (L (Q qCr)) (B 33 qw2 (L qCs))) (B 36 (B 35 (L (Q qCt)) (L (Q qCu))) (B 37 qxl (L (Q qCv))))) (B 42 (B 40 (B 39 qxm (L (Q (S (K 2) (V 27))))) (B 41 (L (O (Q (D 20)) (Q (A jSI jSM)))) (L qwN))) (B 44 (B 43 (L (O (Q (A (D 19) jSX)) (Q (S (A jSF jSG) jSX)))) (L (O (Q (A (S jSF (V 0)) jSd)) (Q qtu)))) (B 45 (L qCw) (L (O (Q (D 23)) (Q (A jSI jSa)))))))) (B 54 (B 50 (B 48 (B 47 (L (O (Q qCx) qCy)) (L qCz)) (B 49 (L (O qCA (Q qCB))) (L qCC))) (B 52 (B 51 (L (O (Q (D 26)) (Q (A jSI jSX)))) (L (O (Q (S jSY jSr)) (Q (A (K 4) jSr))))) (B 53 (L (O (Q (A (A (S jSF jSJ) jSK) (C 2 22))) (Q (S jSP (C 2 22))))) (L (O (Q qCD) (Q qCE)))))) (B 58 (B 56 (B 55 (L (O (Q (A (S (K 4) (C 5 10)) jSK)) (Q (S (A jSY (C 5 10)) jSK)))) (L (O (Q (S (S (K 8) (V 0)) jSd)) (Q (A (A quV (V 0)) jSd))))) (B 57 (L (O (Q (A (S (S (A (S (K 4) (C 4 9)) jS3) jSG) (C 4 23)) jSX)) (Q (S (A (A (S (A jSY (C 4 9)) jS3) jSG) (C 4 23)) jSX)))) (L qCG))) (B 60 (B 59 (L (O (Q qxn) (O qvf (O (Q (S qxI (K 6))) (Q (S (K 4) qxI)))))) (L (O (Q qxn) (O qvf (O (Q (S qxI (K 8))) (Q (S (K 6) qxI))))))) (B 61 qCO (L (O (Q qwb) qw4)))))))) (B 93 (B 77 (B 69 (B 65 (B 63 (L (Q qwG)) (B 64 (L (Q (A (S (A qxq jSU) jSG) jSX))) (L (Q (A (S (A qxq jSU) jSM) (V 27)))))) (B 67 (B 66 (L qw7) (L (Q (A (A (A (S (A (S (S (A (A (S (C 2 0) (C 3 2)) jSc) (C 6 4)) jSk) jSd) (C 13 7)) (C 4 8)) (C 2 9)) (C 3 11)) jSQ)))) (B 68 qtt (L qCK)))) (B 73 (B 71 (B 70 (L (Q (A qvX jSO))) (L (Q (A qvZ jSN)))) (B 72 (L qCo) qCL)) (B 75 (B 74 (L qCM) (L qCN)) (B 76 (L qCQ) (L qwQ))))) (B 85 (B 81 (B 79 (B 78 (L qw6) (L (O zJ2 (Q (D 9))))) (B 80 quO jSV)) (B 83 (B 82 qu3 (L (Q qyY))) (B 84 qxk (L (O qwX (Q jSG)))))) (B 89 (B 87 (B 86 (L qCq) qyT) (B 88 (L (O (Q qw8) (Q (S (S (S (A qu4 jST) (V 5)) jS6) (V 1))))) (L qCR))) (B 91 (B 90 (L (Q (S jSH (V 11)))) (L (O (Q qz2) qCS))) (B 92 (L (Q (A (A (A (S (A (S (A (A (S (S (C 5 0) (C 2 1)) (C 6 2)) (C 4 3)) (C 7 4)) (C 4 6)) (C 21 7)) (C 1 8)) (C 14 9)) (C 6 11)) (C 7 13)))) (L (Q (A (A (S (A (S (S (A (A (S (S (C 59 0) (C 42 1)) (C 15 2)) (C 20 3)) (C 34 4)) (C 17 5)) (C 5 6)) (C 244 7)) (C 42 8)) (C 52 9)) (C 26 13))))))))) (B 109 (B 101 (B 97 (B 95 (B 94 (L (Q (A qxq jSa))) qu5) (B 96 qxl quQ)) (B 99 (B 98 (L qyZ) (L (Q jSX))) (B 100 qxm (L (T (A (A (A (S (A (A (A (S (C 25 0) (C 50 2)) (C 23 3)) (C 42 4)) (C 4 5)) (C 23 6)) (C 100 7)) (C 74 9)) (C 37 13)) (K 0)))))) (B 105 (B 103 (B 102 (L (O (Q (S (K 2) quS)) (Q (S quS (K 3))))) (L qDy)) (B 104 (L qCT) (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 36))))))) (B 107 (B 106 qzT (L (O (Q (S jSZ qxs)) (Q (S qxs (K 20)))))) (B 108 (L (O (Q (S (K 20) qvy)) (Q (S qvy (K 24))))) (L (O (Q (S (K 28) jSP)) (Q (S jSP (K 32))))))))) (B 117 (B 113 (B 111 (B 110 (L qxa) (L qCg)) (B 112 zIf (L (O (Q (S (K 8) qvy)) (Q (S qvy (K 12))))))) (B 115 (B 114 (L (O (Q (S (K 0) (V 24))) (Q (S (V 24) (K 2))))) (L qCU)) (B 116 (L (O (Q (S (K 0) qvx)) (Q (S qvx (K 1))))) qz4))) (B 121 (B 119 (B 118 (L (O (Q (S (K 0) quS)) (Q (S quS (K 1))))) (L qwd)) (B 120 (L qx3) (L (O (Q (S (K 4) jSQ)) (Q (S jSQ (K 5))))))) (B 123 (B 122 (L qCW) (L qDB)) (B 124 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L (O (Q (S (N (K 7)) jSJ)) (Q (S jSJ zII))))))))))
abbrev jNI:=B 12 (B 6 (B 3 qwf qDC) (B 9 (B 7 jSj (B 8 jSV jSb)) (B 10 jS4 (B 11 jS2 qtw)))) (B 18 (B 15 (B 13 qtP (B 14 qtQ (L qzX))) (B 16 jSo (B 17 (L (O jSs qDE)) qtx))) (B 21 (B 19 qvE (B 20 qxJ jSp)) (B 22 (L qvF) (B 23 qzY jS9))))
abbrev jNJ:=B 7 (B 3 qwf (B 5 qzZ (B 6 jSV jSb))) (B 11 (B 9 qAa (B 10 qtw quy)) (B 13 (B 12 qty (L qxK)) (B 14 qvE qxJ)))
abbrev jNK:=B 20 (B 10 (B 5 qv2 (B 7 (B 6 jSn qar) qDH)) (B 15 (B 12 (B 11 zIj quA) (B 13 jSW qAd)) (B 17 (B 16 zIQ zHW) (B 18 jSb (B 19 qtw quy))))) (B 30 (B 25 (B 22 (B 21 jSe qtA) (B 23 quB (B 24 jSo qvE))) (B 27 (B 26 qxJ jS9) (B 28 (L qvG) (B 29 zIh (L qwg))))) (B 35 (B 32 (B 31 zIf jSp) (B 33 zIK (B 34 quC qtM))) (B 37 (B 36 jSf zHR) (B 38 qv3 (B 39 jSi qvh)))))
abbrev jNL:=B 31 (B 15 (B 7 (B 3 qvH (B 5 (B 4 qtt zIP) qxM)) (B 11 (B 9 qAe (B 10 jSh jSW)) (B 13 (B 12 qts jS7) (B 14 zIQ zHW)))) (B 23 (B 19 (B 17 (B 16 jSb jS4) (B 18 jS2 jS8)) (B 21 (B 20 qtw (L qAf)) (B 22 quy jSe))) (B 27 (B 25 (B 24 jSv qtB) (B 26 qtC qtD)) (B 29 (B 28 qtE qxJ) (B 30 qAg qtF))))) (B 46 (B 38 (B 34 (B 32 qiL (B 33 jSi (L qvC))) (B 36 (B 35 (L qxN) qAh) (B 37 (L qwh) (L qvG)))) (B 42 (B 40 (B 39 zIh zJ4) (B 41 qAi zHR)) (B 44 (B 43 jSf jSm) (B 45 qtR zIT)))) (B 54 (B 50 (B 48 (B 47 qAj qu9) (B 49 (L qvI) qvj)) (B 52 (B 51 qvk (L qxO)) (B 53 (L qxP) (L qvF)))) (B 58 (B 56 (B 55 qAk qAl) (B 57 qvl qAm)) (B 60 (B 59 qAn qAo) (B 61 (L qDI) qAp)))))
abbrev jNM:=B 12 (B 6 (B 3 qwf qDC) (B 9 (B 7 jSj (B 8 zIj jS4)) (B 10 jS2 (B 11 qtw qtP)))) (B 18 (B 15 (B 13 qtQ (B 14 (L qzX) jSo)) (B 16 qv4 (B 17 qtx qua))) (B 21 (B 19 qv5 (B 20 qxQ jSp)) (B 23 (B 22 (L qvF) (L qwi)) (B 24 qzY jS9))))
abbrev jNN:=B 10 (B 5 qAq (B 7 (B 6 jSh zIj) qDJ)) (B 15 (B 12 (B 11 qtw quy) (B 13 qty (B 14 (L qDK) qv6))) (B 18 (B 16 qua (B 17 qv5 (L qxS))) (B 19 qxQ (B 20 (L qvJ) qAr))))
abbrev jNO:=B 13 (B 6 (B 3 qwf (B 4 jSn (B 5 qar jSj))) (B 9 (B 7 jSh (B 8 zIj jSb)) (B 11 (B 10 qtw quy) (B 12 jSe jSv)))) (B 20 (B 16 (B 14 qtA (B 15 qub jSo)) (B 18 (B 17 qua qv5) (B 19 qxQ jSp))) (B 23 (B 21 (L qwi) (B 22 zIT qu9)) (B 25 (B 24 jS9 qv3) (B 26 (L qxH) qtM))))
abbrev jNP:=B 46 (B 23 (B 11 (B 5 qv2 qDM) (B 17 (B 14 (B 12 quA (B 13 qts jS7)) qDN) (B 20 (B 18 jS4 (B 19 jS2 jS8)) (B 21 qtw (B 22 (L qAf) quy))))) (B 34 (B 28 (B 25 (B 24 jSe jSv) (B 26 qtB (B 27 qtC qtD))) (B 31 (B 29 qtE (B 30 quc (L (Q jSM)))) (B 32 qua (B 33 qv5 (L qxS))))) (B 40 (B 37 (B 35 qxQ (B 36 qAg (L qxO))) (B 38 qiL (B 39 qu9 jSm))) (B 43 (B 41 (L qAs) (B 42 (L qxN) jSf)) (B 44 zJ4 (B 45 zIK qtF)))))) (B 69 (B 57 (B 51 (B 48 (B 47 zHR qAi) (B 49 qtR (B 50 jSi quX))) (B 54 (B 52 (L qvI) (B 53 (L qDO) (L qvJ))) (B 55 (L qxU) (B 56 qvk (L qvC))))) (B 63 (B 60 (B 58 (L qwh) (B 59 (L qDP) (L qAt))) (B 61 qvl (B 62 qAl (L qvF)))) (B 66 (B 64 qAm (B 65 (L (O (Q (S (K 1) qvK)) (Q (S qvK (K 2))))) qvj)) (B 67 zIT (B 68 (L (O (Q (S (K 3) jSG)) (Q (S jSG (K 4))))) zIf))))) (B 81 (B 75 (B 72 (B 70 (L qwj) (B 71 (L qAu) (L qDQ))) (B 73 (L qxP) (B 74 qAk (L (O (Q (S (K 26) jSD)) (Q (S jSD (K 28)))))))) (B 78 (B 76 qAo (B 77 (L qDI) qAn)) (B 79 qAv (B 80 (L qDR) (L (O (Q (S (K 17) jSR)) (Q (S jSR (K 18))))))))) (B 87 (B 84 (B 82 (L (O (Q (S (K 46) jSD)) (Q (S jSD (K 48))))) (B 83 (L (O (Q (S (K 64) zIi)) (Q (S zIi (K 80))))) (L qxV))) (B 85 (L qAw) (B 86 (L (O (Q (S (K 13) jSC)) (Q (S jSC (K 14))))) qAx))) (B 90 (B 88 (L qDS) (B 89 (L qwk) qAp)) (B 91 (L qDT) (B 92 (L qwi) zIh))))))
abbrev jNQ:=B 22 (B 11 (B 5 qv2 (B 8 (B 6 qvi (B 7 jSn qar)) (B 9 qv0 qAy))) (B 16 (B 13 (B 12 jSh zIj) (B 14 quA (B 15 jSW jS7))) (B 19 (B 17 zIQ (B 18 zHW jSb)) (B 20 jS4 (B 21 jS2 qtw))))) (B 33 (B 27 (B 24 (B 23 qtP qtQ) (B 25 (L qzX) (B 26 jSo qv4))) (B 30 (B 28 qtx (B 29 qud quD)) (B 31 qvm (B 32 qvn qxW)))) (B 38 (B 35 (B 34 (L qvF) qzY) (B 36 jSp (B 37 quC (L qDU)))) (B 41 (B 39 qv7 (B 40 jS9 qvo)) (B 42 (L (O (Q (S (K 0) (V 9))) (Q (S (V 9) (K 8))))) (B 43 jSm qAz)))))
abbrev jNR:=B 15 (B 7 (B 3 qvH (B 5 qAA (B 6 jSj jSV))) (B 11 (B 9 (B 8 jSh zIj) (B 10 jSW jS7)) qDV)) (B 23 (B 19 (B 17 (B 16 jS2 qtw) (B 18 quy jSe)) (B 21 (B 20 qty (L (O qzW (Q (S (S (A jST (V 8)) (V 6)) (V 4)))))) (B 22 qv6 qud))) (B 27 (B 25 (B 24 qvm qvn) (B 26 qxW zIf)) (B 29 (B 28 qvo (L (O (Q (S (K 1) jSQ)) (Q (S jSQ (K 2)))))) (B 30 (L qwh) qAr))))
abbrev jNS:=B 16 (B 8 (B 4 qDW (B 6 (B 5 jSn qar) (B 7 jSj jSV))) (B 12 (B 10 (B 9 jSh zIj) (B 11 jSW jS7)) (B 14 (B 13 zIQ zHW) (B 15 jSb qtw)))) (B 24 (B 20 (B 18 (B 17 quy jSe) (B 19 qtA qub)) (B 22 (B 21 quB jSo) (B 23 qud quD))) (B 28 (B 26 (B 25 qvn qxW) (B 27 jSp quC)) (B 30 (B 29 qv7 qvo) (B 31 zHR (B 32 jS9 qtM)))))
abbrev jNT:=B 53 (B 26 (B 13 (B 6 qwl (B 9 qxY (B 11 qxT (B 12 quA jSW)))) (B 19 (B 16 (B 14 qts qAB) (B 17 zHW (B 18 jSb jS4))) (B 22 (B 20 jS2 (B 21 jS8 qtw)) (B 24 (B 23 (L qAf) quy) (B 25 jSe jSv))))) (B 39 (B 32 (B 29 (B 27 qtB (B 28 qtC qtD)) (B 30 qtE (B 31 quc qud))) (B 35 (B 33 quD (B 34 qvm qvn)) (B 37 (B 36 qxW qAg) (B 38 qiL (L (O qzV (Q qwS))))))) (B 46 (B 42 (B 40 (L qAs) (B 41 qtF jSi)) (B 44 (B 43 (L qDX) (L (O (Q (S jSC (K 4))) (O (Q (S (K 2) jSC)) qxZ)))) (B 45 jSf zJ4))) (B 49 (B 47 zIK (B 48 zHR (L qDY))) (B 51 (B 50 (L qxH) qtR) (B 52 (L qDO) zIf)))))) (B 80 (B 66 (B 59 (B 56 (B 54 qAi (B 55 (L qvI) (L qvC))) (B 57 qu9 (B 58 (L qxO) qv7))) (B 62 (B 60 qvo (B 61 jSm (L qxN))) (B 64 (B 63 (L qwh) qzU) (B 65 qvj (L qAu))))) (B 73 (B 69 (B 67 qvk (B 68 zIT (L qvJ))) (B 71 (B 70 (L qDP) qAh) (B 72 quX (L qwg)))) (B 76 (B 74 (L qxU) (B 75 (L qvF) qAm)) (B 78 (B 77 (L qAC) (L qAw)) (B 79 (L (O (Q (S jSC (K 6))) (O (Q (S (K 4) jSC)) qxZ))) (L qDZ)))))) (B 93 (B 86 (B 83 (B 81 (L qDA) (B 82 qAl (L qAt))) (B 84 (L qDz) (B 85 (L qDT) (L (O (Q (S (K 10) jSL)) (Q (S jSL (K 11)))))))) (B 89 (B 87 (L (O (Q (S quv jSG)) (Q (S jSG jSY)))) (B 88 (L (O (Q (S jSC (K 10))) (O (Q (S (K 8) jSC)) qxZ))) qAo)) (B 91 (B 90 qAk (L qAD)) (B 92 (L qE2) (L qEa))))) (B 100 (B 96 (B 94 (L qDR) (B 95 (L (O (Q (S (N (K 14)) jSG)) (Q (S jSG quV)))) (L qEb))) (B 98 (B 97 (L (O (Q (S (K 8) jSL)) (Q (S jSL (K 9))))) (L (O (Q (S (K 13) jSL)) (Q (S jSL (K 14)))))) (B 99 (L (O (Q (S quV jSG)) (Q (S jSG quv)))) qAE))) (B 103 (B 101 (L qEc) (B 102 (L qxE) (L qxV))) (B 105 (B 104 (L qwj) (L qDS)) (B 106 (L qEd) qAp))))))
abbrev jNU:=B 10 (B 5 (B 2 qxR (B 3 zIP (B 4 jSn qar))) (B 7 (B 6 qv0 jSj) (B 8 jSV (B 9 jSb jS4)))) (B 15 (B 12 (B 11 jS2 que) (B 13 qtP (B 14 qtQ jSo))) (B 17 (B 16 (L (O jSs qDE)) qtx) (B 18 qvE (B 19 qy0 jSp))))
abbrev jNV:=B 6 (B 3 qwf (B 4 jSn (B 5 jSj jSV))) (B 9 (B 7 jSb qAa) (B 11 (B 10 jSw qty) (B 12 qvE qy0)))
abbrev jNW:=B 19 (B 9 (B 4 qy1 (B 6 (B 5 zIP jSn) qAF)) (B 14 (B 11 qxT (B 12 quA (B 13 jSW qts))) (B 16 qAB (B 17 zHW (B 18 jSb jSw))))) (B 29 (B 24 (B 21 (B 20 qtA quB) (B 22 jSo (B 23 qvE qy0))) (B 26 (B 25 jS9 (L qvG)) (B 27 zIh (B 28 jSp (L qwg))))) (B 34 (B 31 (B 30 zIf zIK) (B 32 quC (B 33 (L qwm) jSf))) (B 36 (B 35 qtM zHR) (B 37 qv3 (B 38 jSi qvh)))))
abbrev jNX:=B 12 (B 6 (B 3 (B 1 qvg (B 2 quZ qtt)) (B 4 zIP (B 5 jSn jSj))) (B 9 (B 7 jSV qAa) (B 10 jSw (B 11 qtB qtC)))) (B 18 (B 15 (B 13 qtD (B 14 qtE qy0)) (B 16 qvj (B 17 jSm zIT))) (B 21 (B 19 jSf (B 20 qvl quE)) (B 22 qtF (B 23 zHR qtR))))
abbrev jNY:=B 27 (B 13 (B 6 qwl (B 9 qEe (B 11 qAy (B 12 jSW jS7)))) (B 20 (B 16 qEf (B 18 (B 17 jS4 (L (Q jSO))) (B 19 jS2 que))) (B 23 (B 21 (L qwn) (B 22 qtP qtQ)) (B 25 (B 24 jSo qv4) (B 26 qtx (L qAG)))))) (B 40 (B 33 (B 30 (B 28 qu5 (B 29 (L qAH) qy3)) (B 31 (L qEg) (B 32 (L (O (Q (S jSS (K 4))) (Q jSM))) qAI))) (B 36 (B 34 (L qEi) (B 35 qy4 (L qEj))) (B 38 (B 37 jS9 (L qEk)) (B 39 (L qEl) qvh)))) (B 47 (B 43 (B 41 (L (O (Q (S zII jSx)) (Q (S jSx jSF)))) (B 42 qtM jSi)) (B 45 (B 44 (L qEm) quC) (B 46 zIK jSf))) (B 50 (B 48 (L qvA) (B 49 qAz jSp)) (B 52 (B 51 quX (L (O (Q (S (K 6) jSx)) (Q (S jSx (K 8)))))) (B 53 (L (O qAJ qAK)) (L (O (Q (S (K 2) jSx)) (Q (S jSx (K 4))))))))))
abbrev jNZ:=B 10 (B 5 qAq (B 7 (B 6 jSV jSW) (B 8 jS7 (B 9 zIQ zHW)))) (B 15 (B 12 (B 11 jSb jS4) (B 13 jS2 (B 14 (L qy2) jSe))) (B 17 (B 16 qty qy3) (B 18 qud (B 19 quD qy4))))
abbrev jNa:=B 27 (B 13 (B 6 qAL (B 9 qAF (B 11 qxT (B 12 jSW jS7)))) (B 20 (B 16 qEf (B 18 (B 17 (L qy2) jSe) (B 19 jSv qtA))) (B 23 (B 21 qub (B 22 (L qy6) quB)) (B 25 (B 24 jSo qwp) (B 26 (L qAG) qw9))))) (B 41 (B 34 (B 30 (B 28 (L (Q (S (K 15) jSU))) (B 29 quQ (L (Q (S (K 1) (V 24)))))) (B 32 (B 31 qu5 (L qAH)) (B 33 qy3 (L (Q qEn))))) (B 37 (B 35 (L (O (Q (S (K 13) jSU)) (Q (S qEn (K 12))))) (B 36 (L (Q (A (S jSK (V 11)) (V 24)))) (L (O (Q (D 24)) (Q (S (S (V 11) (K 1)) jSK)))))) (B 39 (B 38 qud quD) (B 40 qy4 (L (O (Q (S jSI qy7)) (Q (S qy7 (K 0))))))))) (B 48 (B 44 (B 42 (L (O (Q (S quu qEo)) (Q (S qEo (K 0))))) (B 43 (L (O (Q (S quu (S (A jSK jSk) (V 7)))) (Q (S (S (A jSK jSk) (V 7)) (K 0))))) (L qvG))) (B 46 (B 45 (L (O (Q (S jSF qy7)) (Q (S qy7 jSI)))) (L (O qAJ qAK))) (B 47 (L (O (Q (S (K 0) qvL)) (Q (S qvL (K 4))))) (L qEp)))) (B 51 (B 49 jSf (B 50 jSi qAr)) (B 53 (B 52 (L qEj) jS9) (B 54 jSp quC)))))
abbrev jNb:=B 34 (B 17 (B 8 (B 4 qy1 (B 6 qxX (B 7 jSn jSj))) (B 12 (B 10 (B 9 jSV jSh) (B 11 zIj jSW)) (B 14 (B 13 qts jS7) qDN))) (B 25 (B 21 (B 19 (B 18 jS4 jS2) (B 20 (L qy2) jSe)) (B 23 (B 22 jSv qtB) (B 24 qtC qtD))) (B 29 (B 27 (B 26 qtE quc) (B 28 (L qAG) qu5)) (B 31 (B 30 (L qAH) qy3) (B 32 (L qEg) (B 33 qud qvm)))))) (B 51 (B 42 (B 38 (B 36 (B 35 qvn qy4) (B 37 (L qwq) (L (O (Q (S jSF qv8)) (Q (S qv8 (K 0))))))) (B 40 (B 39 (L (O (Q (S (K 0) qy8)) (Q (S qy8 jSZ)))) jSf) (B 41 qtF (L (O (Q (S (K 0) qv8)) (Q (S qv8 (K 4)))))))) (B 46 (B 44 (B 43 jSm (L qwr)) (B 45 (L (O qz3 qzv)) zJ4)) (B 48 (B 47 qtR zIK) (B 49 (L (O (Q (S (K 8) qvL)) (Q (S qvL (K 12))))) (B 50 (L (O (Q (S quu qy8)) (Q (S qy8 (K 0))))) (L (O (Q (S jSY qv8)) (Q (S qv8 jSF))))))))) (B 59 (B 55 (B 53 (B 52 zHR (L qws)) (B 54 qv7 qvo)) (B 57 (B 56 (L qwt) zIT) (B 58 (L (O (Q (S (K 7) jSC)) (Q (S jSC (K 8))))) (L qE2)))) (B 63 (B 61 (B 60 qAE (L (O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 64)))))) (B 62 qvj jSi)) (B 65 (B 64 (L qAC) (L qEc)) (B 66 (L qvJ) (B 67 (L (O (Q (S (K 4) qv8)) (Q (S qv8 (K 8))))) (L qEl)))))))
abbrev jNc:=B 20 (B 10 (B 5 qv2 (B 7 qxM (B 8 qar qAM))) (B 15 (B 12 (B 11 jSV zIj) (B 13 quA qAd)) (B 17 (B 16 zIQ zHW) (B 18 jS4 (B 19 jS2 que))))) (B 30 (B 25 (B 22 (B 21 (L qwn) qwp) (B 23 (L (Q qy9)) (B 24 qtP qtQ))) (B 27 (B 26 jSo qv4) (B 28 qtx (B 29 (L (Q jSM)) qua)))) (B 35 (B 32 (B 31 qv5 qya) (B 33 jSp (B 34 (L qwi) qAN))) (B 37 (B 36 jS9 zIh) (B 38 (L (O (Q (S (K 0) zIU)) (Q (S zIU (K 2))))) (B 39 qiL qv7)))))
abbrev jNd:=B 15 (B 7 (B 3 qvH (B 5 qAA (B 6 qv0 jSj))) (B 11 (B 9 (B 8 jSh zIj) (B 10 qts jS7)) qDV)) (B 23 (B 19 (B 17 (B 16 jS2 jSw) (B 18 jSe qty)) (B 21 (B 20 (L qxK) (L qDK)) (B 22 qv6 qua))) (B 27 (B 25 (B 24 qv5 (L qxS)) (B 26 qya zIh)) (B 29 (B 28 jSi (L qyb)) (B 30 (L qxN) quE))))
abbrev jNe:=B 20 (B 10 (B 5 (B 2 qAc (B 3 quZ qAA)) (B 7 (B 6 jSj zIj) qDJ)) (B 15 (B 12 (B 11 qwp (L (Q qy9))) (B 13 jSw (B 14 jSe jSv))) (B 17 (B 16 qtA qub) (B 18 quB (B 19 jSo qua))))) (B 30 (B 25 (B 22 (B 21 qv5 qya) (B 23 qv7 (B 24 jSi (L (O (Q (S zJ6 jSg)) (Q (S jSg jSI))))))) (B 27 (B 26 (L qDU) (L (O (Q (S (K 0) quz)) (Q (S quz (K 1)))))) (B 28 quE (B 29 (L qyc) (L (O (Q (S quv zIU)) (Q (S zIU jSY)))))))) (B 35 (B 32 (B 31 (L (O (Q (S jSI jSg)) (Q (S jSg jSA)))) (L (O (Q (S (K 6) qv9)) (Q (S qv9 (K 8)))))) (B 33 (L (O (Q (S jSY zIU)) (Q (S zIU zII)))) (B 34 qv3 (L qDQ)))) (B 38 (B 36 (L qEp) (B 37 (L (O (Q (S jSF zIU)) (Q (S zIU jSI)))) qAN)) (B 39 jS9 (B 40 (L qwi) qvh)))))
abbrev jNf:=B 45 (B 22 (B 11 (B 5 qv2 qDM) (B 16 (B 13 (B 12 quA qts) (B 14 jS7 (B 15 zIQ zHW))) (B 19 (B 17 jSb (B 18 jS4 jS2)) (B 20 qwp (B 21 (L (Q qy9)) (L (O (Q (D 7)) (O (Q (S (D 5) (K 1))) (O qxD (O (Q (S (D 8) (K 1))) (O qxb (O (Q (S (V 4) jST)) (O (Q (S (V 3) (V 4))) (O (Q (D 21)) (Q (S jSQ (K 2))))))))))))))))) (B 33 (B 27 (B 24 (B 23 jSw jSe) (B 25 jSv (B 26 qtB qtC))) (B 30 (B 28 qtD (B 29 qtE quc)) (B 31 (L (Q jSM)) (B 32 qua qv5)))) (B 39 (B 36 (B 34 (L qxS) (B 35 qya (L (O (Q (S (K 2) qv9)) (Q (S qv9 (K 4))))))) (B 37 qu9 (B 38 (L (O (Q (S (K 0) jSS)) (Q (S jSS (K 1))))) qiL))) (B 42 (B 40 zHR (B 41 (L qxP) qAN)) (B 43 qvl (B 44 quE (L qxU))))))) (B 67 (B 56 (B 50 (B 47 (B 46 zIK jSf) (B 48 (L qEq) (B 49 qAn (L (O (Q (S jSI qv9)) (Q (S qv9 (K 0)))))))) (B 53 (B 51 (L qvM) (B 52 qAv (L qAO))) (B 54 (L qEr) (B 55 (L qAP) (L (O (Q (S (K 25) jSR)) (Q (S jSR (K 26))))))))) (B 61 (B 58 (B 57 (L qEs) zIT) (B 59 zJ4 (B 60 (L qwj) (L qAw)))) (B 64 (B 62 (L (O (Q (S qvD zIU)) (Q (S zIU (N (K 18)))))) (B 63 (L (O (Q (S (K 11) jSG)) (Q (S jSG (K 12))))) quX)) (B 65 (L qEt) (B 66 zIf jSi))))) (B 78 (B 72 (B 69 (B 68 (L qEu) (L qEv)) (B 70 qAx (B 71 (L qEa) (L qEw)))) (B 75 (B 73 (L (O (Q (S (K 40) qtG)) (Q (S qtG (K 42))))) (B 74 (L qwk) (L qEx))) (B 76 (L (O (Q (S (K 8) jSR)) (Q (S jSR (K 9))))) (B 77 (L qEy) (L qwu))))) (B 84 (B 81 (B 79 (L qEz) (B 80 (L (O (Q (S jSI jS1)) (Q (S jS1 jSA)))) (L qxV))) (B 82 qvk (B 83 (L qAD) jSm))) (B 87 (B 85 qtF (B 86 (L qxB) (L (O (Q (S (K 62) qtG)) (Q (S qtG (K 64))))))) (B 88 (L (O (Q (S (K 42) jSD)) (Q (S jSD (K 44))))) (B 89 (L (O (Q (S jSZ qtG)) (Q (S qtG (K 18))))) (L qvC)))))))
abbrev jNg:=B 17 (B 8 qyd (B 12 (B 10 qAM (B 11 jSV jSb)) (B 14 (B 13 qug qto) (B 15 que (B 16 (L qwn) jSW))))) (B 25 (B 21 qEA (B 23 (B 22 qv4 qtx) (B 24 qAI (L (O (Q qEB) (Q qEC)))))) (B 29 (B 27 (B 26 (L qED) qye) (B 28 qAQ qvh)) (B 31 (B 30 (L (O (Q (S jSY jSE)) (Q (S jSE jSF)))) (L (O (Q (S zII jSy)) (Q (S jSy jSF))))) (B 32 jSi (B 33 quh jSp)))))
abbrev jNh:=B 8 (B 4 qAR qEE) (B 12 (B 10 (B 9 que zHV) (B 11 jSw qty)) (B 14 (B 13 (L qxK) qvp) (B 15 (L (Q qAS)) (B 16 qwv qye))))
abbrev jNi:=B 19 (B 9 qEF (B 14 (B 11 qyf (B 12 qug (B 13 qto jSW))) (B 16 (B 15 zHV jSw) (B 17 jSe (B 18 jSv qtA))))) (B 28 (B 23 (B 21 (B 20 qub (L qz5)) (B 22 (L qy6) jSo)) (B 25 (B 24 qvp qua) (B 26 (L (Q qAS)) (B 27 (L (O qw5 qEG)) qye)))) (B 33 (B 30 (B 29 jS9 (L qEH)) (B 31 quh (B 32 jSp qu9))) (B 35 (B 34 jSm jSf) (B 36 (L qvA) (B 37 qvh (L (O (Q (S jSF qyg)) (Q (S qyg jSI)))))))))
abbrev jNj:=B 45 (B 22 (B 11 (B 5 qv2 (B 8 qDL (B 9 jSV qyf))) (B 16 (B 13 (B 12 qug qwa) (B 14 qto (B 15 quK zJ3))) (B 19 qEI (B 20 jSe (B 21 jSv qtB))))) (B 33 (B 27 (B 24 (B 23 qtC qtD) (B 25 qtE (B 26 quc (L qAT)))) (B 30 (B 28 qvp (B 29 (L qyh) (L (O (Q (S zIG (V 7))) (Q qvN))))) (B 31 (L (Q (S jSG (K 1)))) (B 32 (L (Q qAS)) (L (O (Q (S (C 8 19) jSH)) (Q (S jSH (C 16 19))))))))) (B 39 (B 36 (B 34 qwv (B 35 (L qEJ) (L qEK))) (B 37 qye (B 38 qAU qiL))) (B 42 (B 40 zIh (B 41 qAV zIT)) (B 43 (L qwt) (B 44 jSf (L qyi))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L qwr) (L qyj)) (B 48 qAj (B 49 jSm qAW))) (B 53 (B 51 (L qyk) (B 52 (L qyl) (L qwq))) (B 54 qtR (B 55 (L qym) (L qyn))))) (B 62 (B 59 (B 57 (L qww) (B 58 zJ4 (L qws))) (B 60 zHR (B 61 quE qtF))) (B 65 (B 63 (L qEL) (B 64 (L qvI) (L qyo))) (B 66 qAX (B 67 (L qyq) (L (O (Q (S quu jSz)) (Q (S jSz quV))))))))) (B 79 (B 73 (B 70 (B 69 qu9 (L qEM)) (B 71 (L qwk) (B 72 (L qwj) (L qvM)))) (B 76 (B 74 jSi (B 75 qvk (L (O (Q (S (N (K 24)) jSz)) (Q (S jSz qvD)))))) (B 77 qAY (B 78 (L (O (Q (S jSI jSO)) (Q (S jSO jSA)))) (L (O (Q (S (K 1) jSG)) (Q qwS))))))) (B 85 (B 82 (B 80 (L qyc) (B 81 zIf (L qys))) (B 83 qAZ (B 84 qBa (L qEu)))) (B 88 (B 86 (L qEN) (B 87 (L qAO) (L (O (Q (S (K 14) jSq)) (Q (S jSq jSZ)))))) (B 89 (L qEq) (B 90 qBb (L qAP)))))))
abbrev jNk:=B 13 qEP (B 19 (B 16 (B 14 que (B 15 zJ3 jSW)) (B 17 zHV (B 18 qtP qtQ))) (B 22 (B 20 jSo (B 21 qtx jS8)) (B 24 (B 23 qyt quh) (B 25 jSp (L qvP)))))
abbrev jNl:=B 7 (B 3 (B 1 qvg (B 2 qAb zIP)) (B 5 qzZ (B 6 jSV qug))) (B 10 (B 8 qto (B 9 zJ3 jSw)) (B 12 (B 11 qty qv6) (B 13 jS8 qyt)))
abbrev jNm:=B 16 (B 8 qyd (B 12 (B 10 qBc (B 11 jSh jSb)) (B 14 (B 13 zJ3 jSW) (B 15 zHV jSe)))) (B 24 (B 20 (B 18 (B 17 jSv qtA) (B 19 qub quB)) (B 22 (B 21 jSo jS8) (B 23 qyt quh))) (B 28 (B 26 (B 25 jSp qu9) (B 27 jS9 jSm)) (B 30 (B 29 (L qwm) qv3) (B 31 jSf (L qvP)))))
abbrev jNn:=B 40 (B 20 (B 10 qEQ (B 15 (B 12 qwx qER) (B 17 (B 16 zJ3 jSW) (B 18 zHV (B 19 jSw jSe))))) (B 30 (B 25 (B 22 (B 21 jSv qtB) (B 23 qtC (B 24 qtD qtE))) (B 27 (B 26 quc (L qAT)) (B 28 (L qyh) (B 29 qBd jS8)))) (B 35 (B 32 (B 31 (L qBe) (L (P (F jSH jSZ) (F jSZ jSH)))) (B 33 qyt (B 34 (L qws) (L qyo)))) (B 37 (B 36 zIT (L qEz)) (B 38 zIh (B 39 (L qwq) qiL)))))) (B 60 (B 50 (B 45 (B 42 (B 41 jSf qAW) (B 43 jSm (B 44 (L qww) zJ4))) (B 47 (B 46 (L qyi) (L qyq)) (B 48 (L qvP) (B 49 (L qwr) zIf)))) (B 55 (B 52 (B 51 (L (O (Q (S jSY jS5)) (Q (S jS5 zII)))) (L qES)) (B 53 (L qyk) (B 54 qAY (L qyj)))) (B 57 (B 56 qtF (L qyl)) (B 58 (L qym) (B 59 qvl (L qET)))))) (B 70 (B 65 (B 62 (B 61 (L qEU) (L (O (Q (S (K 10) qvQ)) (Q (S qvQ (K 11)))))) (B 63 (L (O (Q (S jSZ qvN)) (Q (S qvN (K 32))))) (B 64 (L qyn) qtR))) (B 67 (B 66 (L (O (Q (S (K 4) jS5)) (Q (S jS5 (K 6))))) (L qvJ)) (B 68 (L (O (Q (S (K 8) jSz)) (Q (S jSz (K 12))))) (B 69 zHR (L qEV))))) (B 75 (B 72 (B 71 (L (O (Q (S (K 2) jS5)) (Q (S jS5 (K 4))))) qBf) (B 73 (L (O (Q (S (K 2) qvO)) (Q (S qvO (K 4))))) (B 74 zIK jSi))) (B 78 (B 76 (L qwt) (B 77 qvk (L (O (Q (S jSZ jSE)) (Q (S jSE (K 20))))))) (B 79 qAX (B 80 (L qys) (L qEW)))))))
abbrev jNo:=B 14 (B 7 (B 3 qvH (B 5 (B 4 zIP qvi) (B 6 jSn qar))) (B 10 (B 8 qv0 qBc) (B 12 qwx (B 13 qto que)))) (B 21 (B 17 (B 15 (L qwn) (B 16 zJ3 jSW)) qEA) (B 25 (B 23 (B 22 qtx jS8) (B 24 qyu qyv)) (B 27 (B 26 quh jSp) (B 28 qAQ (L qvP)))))
abbrev jNp:=B 8 (B 4 qAR qEE) (B 12 (B 10 (B 9 zJ3 zHV) (B 11 jSw qty)) (B 14 (B 13 qv6 jS8) (B 15 qyu qyv)))
abbrev jNq:=B 16 (B 8 qyd (B 12 (B 10 qBc (B 11 jSb zJ3)) (B 14 (B 13 zHV jSw) (B 15 jSv qtA)))) (B 24 (B 20 (B 18 (B 17 qub jSo) (B 19 jS8 qyu)) (B 22 (B 21 qyv quh) (B 23 jSp jS9))) (B 28 (B 26 (B 25 (L qEX) qAQ) (B 27 jSf qtM)) (B 30 (B 29 (L qwm) (L qvP)) (B 31 zHR (B 32 qv3 jSi)))))
abbrev jNr:=B 43 (B 21 (B 10 qEQ (B 15 (B 12 qwx qER) (B 18 (B 16 zJ3 (B 17 jSW zHV)) (B 19 jSw (B 20 jSe jSv))))) (B 32 (B 26 (B 23 (B 22 qtB qtC) (B 24 qtD (B 25 qtE quc))) (B 29 (B 27 (L qAT) (B 28 qvp (L qyh))) (B 30 qBd (B 31 jS8 (L qBe))))) (B 37 (B 34 (B 33 qyu (L (O (Q (S (S jSH (V 7)) (K 1))) (O (Q (S (S (V 7) jSH) (K 1))) (O (Q (S (S (A jSH (K 1)) (V 5)) jSJ)) (Q (S (A (A quq jSk) jSl) qup))))))) (B 35 qyv (B 36 (L qwq) (L qyj)))) (B 40 (B 38 (L qyk) (B 39 (L qyi) jSf)) (B 41 (L qwr) (B 42 jSm (L qyo))))))) (B 64 (B 53 (B 48 (B 45 (B 44 (L qvP) (L qEX)) (B 46 (L qww) (B 47 (L qyq) qiL))) (B 50 (B 49 zJ4 qtF) (B 51 zIh (B 52 (L qym) zIf)))) (B 58 (B 55 (B 54 (L (O (Q (S (K 0) qvQ)) (Q (S qvQ (K 1))))) (L qEU)) (B 56 (L (O (Q (S jSA (S (V 4) zIG))) (Q (S (S (V 4) zIG) (K 0))))) (B 57 (L qyl) (L qws)))) (B 61 (B 59 zIT (B 60 qAW (L qET))) (B 62 (L qwt) (B 63 (L qys) jSi))))) (B 75 (B 69 (B 66 (B 65 zHR qBf) (B 67 qtR (B 68 qAX qAV))) (B 72 (B 70 (L qvI) (B 71 qu9 quE)) (B 73 (L qyc) (B 74 qAj (L qwu))))) (B 80 (B 77 (B 76 (L qEM) qAU) (B 78 (L qEL) (B 79 qBb (L qvM)))) (B 83 (B 81 (L (O (Q (S (K 30) jSy)) (Q (S jSy (K 32))))) (B 82 qAZ qBa)) (B 84 qAY (B 85 (L qES) (L qyn)))))))
abbrev jNs:=B 32 (B 16 (B 8 qyd (B 12 (B 10 qAM (B 11 jSV zIj)) (B 14 (B 13 quA jSW) (B 15 qts jS7)))) (B 24 (B 20 (B 18 (B 17 zIQ zHW) (B 19 jSb jS4)) (B 22 (B 21 (L (Q jSO)) jS2) (B 23 que (L qwn)))) (B 28 (B 26 (B 25 qtP qtQ) (B 27 jSo qv4)) (B 30 (B 29 qtx qyw) (B 31 (L qBg) qAI))))) (B 48 (B 40 (B 36 (B 34 (B 33 (L qEi) quD) (B 35 qvm qvn)) (B 38 (B 37 qyx (L (O (Q (S jSF zHY)) (Q (S zHY (K 0)))))) (B 39 quC jS9))) (B 44 (B 42 (B 41 (L qEk) jSi) (B 43 (L qEm) (L (O (Q (S jSY zHY)) (Q (S zHY jSF)))))) (B 46 (B 45 (L (O (Q (S jSF jSx)) (Q (S jSx jSI)))) (L qvG)) (B 47 zIf zIK)))) (B 56 (B 52 (B 50 (B 49 jSf zIh) (B 51 (L qxB) zJ4)) (B 54 (B 53 qtM (L qvA)) (B 55 jSp qBh))) (B 60 (B 58 (B 57 qiL quX) (B 59 jSm (L (O (Q (S (K 6) jSu)) (Q (S jSu (K 8))))))) (B 62 (B 61 (L (O (Q (S (K 4) jSu)) (Q (S jSu (K 6))))) (L qwm)) (B 63 qv3 (B 64 (L qyb) qAz))))))
abbrev jNt:=B 21 (B 10 (B 5 qv2 (B 7 qxM (B 8 jSj (B 9 jSV jSW)))) (B 15 (B 12 (B 11 jS7 zIQ) (B 13 zHW (B 14 jSb jS4))) (B 18 (B 16 jS2 (B 17 jSw jSe)) (B 19 jSv (B 20 qty (L qxK)))))) (B 32 (B 26 (B 23 (B 22 qv6 qyw) (B 24 (L qBg) (B 25 qud quD))) (B 29 (B 27 qvm (B 28 qyx (L qEY))) (B 30 (L qyb) (B 31 jSf qiL)))) (B 37 (B 34 (B 33 jSm (L qEZ)) (B 35 (L qBi) (B 36 qBh zHR))) (B 40 (B 38 jSi (B 39 (L qwh) (L (O (Q (S (K 4) jSx)) (Q (S jSx (K 6))))))) (B 41 (L qFa) (B 42 (L qAs) (L (O (Q (S (K 8) jSx)) (Q (S jSx (K 10))))))))))
abbrev jNu:=B 27 (B 13 (B 6 qwl (B 9 qEe (B 11 qAy (B 12 jSh zIj)))) (B 20 (B 16 (B 14 jSW qAB) (B 18 (B 17 zHW jSb) (B 19 jSw jSe))) (B 23 (B 21 jSv (B 22 qtA qub)) (B 25 (B 24 (L qz5) (L qy6)) (B 26 quB jSo))))) (B 41 (B 34 (B 30 (B 28 qwp (B 29 qyw (L (Q (S (K 3) jSU))))) (B 32 (B 31 (L (O qw5 (O qzI (Q (S (A jSM jSU) (V 11)))))) qud) (B 33 quD qyx))) (B 37 (B 35 jSf (B 36 jSp quC)) (B 39 (B 38 (L qBi) jS9) (B 40 qtM qvo)))) (B 48 (B 44 (B 42 (L (O (Q (S (K 12) qyy)) (Q (S qyy jSZ)))) (B 43 (L qvG) zIK)) (B 46 (B 45 zIh qv3) (B 47 jSm qvh))) (B 51 (B 49 quE (B 50 (L (O (Q (S (K 28) qyy)) (Q (S qyy (K 32))))) (L qvM))) (B 53 (B 52 qv7 (L qwm)) (B 54 (L qwg) zIT)))))
abbrev jNv:=B 51 (B 25 (B 12 (B 6 qwl (B 9 qxY (B 10 jSh (B 11 zIj quA)))) (B 18 (B 15 (B 13 jSW qAd) (B 16 zIQ (B 17 zHW jSb))) (B 21 (B 19 jS4 (B 20 jS2 jSw)) (B 23 (B 22 jSe jSv) (B 24 qtB qtC))))) (B 38 (B 31 (B 28 (B 26 qtD (B 27 qtE quc)) (B 29 qyw (B 30 (L qBg) qud))) (B 34 (B 32 quD (B 33 qvm qvn)) (B 36 (B 35 qyx qvj) (B 37 qiL (L qDY))))) (B 44 (B 41 (B 39 (L (O (Q (S (K 2) jSS)) (Q (S jSS (K 3))))) (B 40 (L (O (Q (S zJ6 jSM)) (Q (S jSM jSI)))) qvl)) (B 42 zIf (B 43 zJ4 zHR))) (B 47 (B 45 jSm (B 46 quE zIK)) (B 49 (B 48 (L (O (Q (S jSZ zHY)) (Q (S zHY (K 20))))) qtF) (B 50 jSf (L qvC))))))) (B 76 (B 63 (B 57 (B 54 (B 52 (L qwk) (B 53 (L qEd) (L qyc))) (B 55 (L qEy) (B 56 (L (O qzV (Q qwS))) (L (O (Q (S (K 12) zHY)) qAK))))) (B 60 (B 58 (L (O (Q (S zJ6 quz)) (Q (S quz jSI)))) (B 59 (L qDX) (L qFa))) (B 61 quC (B 62 (L qxO) (L (O (Q (S jSA quz)) (Q (S quz (K 0))))))))) (B 69 (B 66 (B 64 (L qEY) (B 65 (L qEZ) (L qBi))) (B 67 qBh (B 68 (L qyb) qAh))) (B 72 (B 70 (L qAC) (B 71 (L qwg) qvk)) (B 74 (B 73 qzU quX) (B 75 (L qvI) (L (O (Q (S (K 2) zHU)) (Q (S zHU (K 3)))))))))) (B 89 (B 82 (B 79 (B 77 (L qxP) (B 78 qtR (L qxU))) (B 80 (L qwu) (B 81 (L qxB) (L qxH)))) (B 85 (B 83 qv7 (B 84 (L qEv) qvo)) (B 87 (B 86 (L qAt) qAE) (B 88 zIT (L (O (Q (S jSI jSM)) (Q (S jSM jSA)))))))) (B 95 (B 92 (B 90 (L (O (Q qy9) (Q (S jSS (K 2))))) (B 91 (L qDZ) (L qAD))) (B 93 (L qvM) (B 94 (L qEb) (L qxE)))) (B 98 (B 96 jSi (B 97 (L (O (Q (S quv jSu)) (Q (S jSu jSY)))) (L (O (Q (S (K 40) jSx)) (Q (S jSx (K 42))))))) (B 100 (B 99 (L (O (Q (S (K 2) qvK)) (Q (S qvK (K 3))))) (L (O (Q (S jSZ jSx)) (Q (S jSx (K 18)))))) (B 101 (L (O (Q (S quV jSu)) (Q (S jSu quv)))) (L qAu)))))))
abbrev jNw:=B 13 qEP (B 20 (B 16 (B 14 que (B 15 jSW zHV)) (B 18 (B 17 qtP qtQ) (B 19 jSo qv4))) (B 23 (B 21 qtx (B 22 jS8 (L (O (Q qEB) (Q qEC))))) (B 25 (B 24 (L qED) qyz) (B 26 quh jSp))))
abbrev jNx:=B 8 (B 4 qAR (B 6 (B 5 jSj qug) (B 7 qto zHV))) (B 12 (B 10 (B 9 jSw qty) (B 11 qv6 qvp)) (B 14 (B 13 jS8 qBj) (B 15 qwv qyz)))
abbrev jNy:=B 18 (B 9 qEF (B 13 (B 11 qyf (B 12 jSW zHV)) (B 15 (B 14 jSw jSe) (B 16 jSv (B 17 qtA qub))))) (B 27 (B 22 (B 20 (B 19 (L qy6) quB) (B 21 jSo qvp)) (B 24 (B 23 jS8 (L (Q (S jSH (K 64))))) (B 25 qua (B 26 qBj qwv)))) (B 32 (B 29 (B 28 (L (O qw5 qEG)) qyz) (B 30 (L qEH) (B 31 quh jSp))) (B 34 (B 33 qu9 jS9) (B 35 jSm (B 36 jSf (L qvA))))))
abbrev jNz:=B 39 (B 19 (B 9 (B 4 qy1 (B 6 qxX qxY)) (B 14 (B 11 qyf (B 12 qug (B 13 qwa qto))) (B 16 (B 15 quK zJ3) qEI))) (B 29 (B 24 (B 21 (B 20 jSe jSv) (B 22 qtB (B 23 qtC qtD))) (B 26 (B 25 qtE quc) (B 27 qvp (B 28 (L qyh) qBd)))) (B 34 (B 31 (B 30 jS8 (L qBe)) (B 32 (L (Q (S jSH (K 64)))) (B 33 (L (O (Q (S qup (V 7))) (Q (S (V 7) (C 4 16))))) qBj))) (B 36 (B 35 qwv (L qEJ)) (B 37 (L qEK) (B 38 qyz qAV)))))) (B 58 (B 48 (B 43 (B 41 (B 40 jSf zIh) (B 42 qiL (L (O (Q (S qvD jSz)) (Q (S jSz quu)))))) (B 45 (B 44 (L qwt) jSm) (B 46 (L (O (Q (S qvD jS5)) (Q (S jS5 (N (K 18)))))) (B 47 (L qww) zJ4)))) (B 53 (B 50 (B 49 (L (O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 128))))) (L qws)) (B 51 (L qwu) (B 52 qAU qBb))) (B 55 (B 54 zIT qAZ) (B 56 (L (O (Q (S (K 6) zHU)) (Q (S zHU (K 7))))) (B 57 (L (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 192))))) zIf))))) (B 68 (B 63 (B 60 (B 59 (L qEN) zHR) (B 61 qBa (B 62 (L (O (Q (S (N (K 36)) jS5)) (Q (S jS5 (N (K 34)))))) (L (O (Q (S jSZ jSq)) (Q (S jSq (K 18)))))))) (B 65 (B 64 jSi (L qyj)) (B 66 (L qwq) (B 67 (L qyk) (L qyi))))) (B 73 (B 70 (B 69 (L qyq) (L qyo)) (B 71 (L qwr) (B 72 qtF (L qym)))) (B 75 (B 74 qBf qtR) (B 76 (L qys) (B 77 (L qyl) (L qyn)))))))
abbrev jN0:=B 12 (B 6 qAL (B 9 qEO (B 10 jSV qwx))) (B 18 (B 15 (B 13 qto (B 14 que jSW)) (B 16 (L zJ2) (B 17 qtP qtQ))) (B 21 (B 19 jSo (B 20 qv4 qtx)) (B 22 qyA (B 23 quh jSp))))
abbrev jN1:=B 5 qAq (B 8 (B 6 qug (B 7 qto jSw)) (B 9 qty (B 10 qv6 qyA)))
abbrev jN2:=B 7 (B 3 (B 1 qvg (B 2 quZ jSn)) (B 5 (B 4 qar jSj) (B 6 jSb jSW))) (B 11 (B 9 (B 8 (L zJ2) jSe) (B 10 jSv qtA)) (B 13 (B 12 qub quB) (B 14 qyA quh)))
abbrev jN3:=B 101 (B 50 (B 25 (B 12 (B 6 qwl (B 9 qxY (B 10 jSh qwx))) (B 18 (B 15 (B 13 qto (B 14 quK zJ3)) (B 16 jSW (B 17 (L zJ2) jSw))) (B 21 (B 19 jSe (B 20 jSv qtB)) (B 23 (B 22 qtC qtD) (B 24 qtE quc))))) (B 37 (B 31 (B 28 (B 26 qyA (B 27 qtF jSm)) (B 29 zIf (B 30 qiL (L qwj)))) (B 34 (B 32 (L qEV) (B 33 jSf qtR)) (B 35 quE (B 36 (L (O (Q (S (K 40) jSE)) (Q (S jSE (K 44))))) (L qvM))))) (B 43 (B 40 (B 38 zHR (B 39 (L (O (Q (S (K 62) jSy)) (Q (S jSy (K 64))))) (L qAO))) (B 41 (L (O (Q (S (K 84) jSE)) (Q (S jSE (K 88))))) (B 42 (L qAP) (L (O (Q (S (K 104) jSE)) (Q (S jSE (K 108)))))))) (B 46 (B 44 (L qEs) (B 45 (L (O (Q (S (K 126) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 96) (V 7))) (Q (S (V 7) (K 112))))))) (B 48 (B 47 (L (O (Q (S (K 148) jSE)) (Q (S jSE (K 152))))) (L (O (Q (S (K 112) (V 7))) (Q (S (V 7) (K 128)))))) (B 49 (L (O (Q (S (K 168) jSE)) (Q (S jSE (K 172))))) (L (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 144))))))))))) (B 75 (B 62 (B 56 (B 53 (B 51 (L (O (Q (S (K 190) jSy)) (Q (S jSy (K 192))))) (B 52 (L (O (Q (S (K 144) (V 7))) (Q (S (V 7) (K 160))))) (L (O (Q (S (K 212) jSE)) (Q (S jSE (K 216))))))) (B 54 (L (O (Q (S (K 160) (V 7))) (Q (S (V 7) (K 176))))) (B 55 (L (O (Q (S (K 232) jSE)) (Q (S jSE (K 236))))) (L (O (Q (S (K 176) (V 7))) (Q (S (V 7) (K 192)))))))) (B 59 (B 57 (L (O (Q (S (K 254) jSy)) (Q (S jSy (K 256))))) (B 58 (L (O (Q (S (K 192) (V 7))) (Q (S (V 7) (K 208))))) (L (O (Q (S (K 276) jSE)) (Q (S jSE (K 280))))))) (B 60 (L (O (Q (S (K 208) (V 7))) (Q (S (V 7) (K 224))))) (B 61 (L (O (Q (S (K 296) jSE)) (Q (S jSE (K 300))))) (L (O (Q (S (K 224) (V 7))) (Q (S (V 7) (K 240))))))))) (B 68 (B 65 (B 63 (L (O (Q (S (K 318) jSy)) (Q (S jSy (K 320))))) (B 64 (L (O (Q (S (K 240) (V 7))) (Q (S (V 7) (K 256))))) (L (O (Q (S (K 340) jSE)) (Q (S jSE (K 344))))))) (B 66 (L (O (Q (S (K 256) (V 7))) (Q (S (V 7) (K 272))))) (B 67 (L (O (Q (S (K 360) jSE)) (Q (S jSE (K 364))))) (L (O (Q (S (K 272) (V 7))) (Q (S (V 7) (K 288)))))))) (B 71 (B 69 (L (O (Q (S (K 382) jSy)) (Q (S jSy (K 384))))) (B 70 (L (O (Q (S (K 288) (V 7))) (Q (S (V 7) (K 304))))) (L (O (Q (S (K 404) jSE)) (Q (S jSE (K 408))))))) (B 73 (B 72 (L (O (Q (S (K 304) (V 7))) (Q (S (V 7) (K 320))))) (L (O (Q (S (K 424) jSE)) (Q (S jSE (K 428)))))) (B 74 (L (O (Q (S (K 320) (V 7))) (Q (S (V 7) (K 336))))) (L (O (Q (S (K 446) jSy)) (Q (S jSy (K 448)))))))))) (B 88 (B 81 (B 78 (B 76 (L (O (Q (S (K 336) (V 7))) (Q (S (V 7) (K 352))))) (B 77 (L (O (Q (S (K 468) jSE)) (Q (S jSE (K 472))))) (L (O (Q (S (K 352) (V 7))) (Q (S (V 7) (K 368))))))) (B 79 (L (O (Q (S (K 488) jSE)) (Q (S jSE (K 492))))) (B 80 (L (O (Q (S (K 368) (V 7))) (Q (S (V 7) (K 384))))) (L qxV)))) (B 84 (B 82 (L qww) (B 83 zJ4 (L (O (Q (S (K 64) jSE)) (Q (S jSE (K 68))))))) (B 86 (B 85 (L (O (Q (S (K 128) jSE)) (Q (S jSE (K 132))))) (L (O (Q (S (K 192) jSE)) (Q (S jSE (K 196)))))) (B 87 (L (O (Q (S (K 256) jSE)) (Q (S jSE (K 260))))) (L qvJ))))) (B 94 (B 91 (B 89 (L (O (Q (S jSF jSB)) (Q (S jSB zJ6)))) (B 90 qAx (L (O (Q (S (N (K 9)) jSB)) (Q (S jSB jSY)))))) (B 92 qAv (B 93 (L (O (Q (S (K 62) jSD)) (Q (S jSD (K 64))))) (L (O (Q (S (K 94) jSD)) (Q (S jSD (K 96)))))))) (B 97 (B 95 (L (O (Q (S (K 126) jSD)) (Q (S jSD (K 128))))) (B 96 (L (O (Q (S (K 158) jSD)) (Q (S jSD (K 160))))) (L (O (Q (S (K 190) jSD)) (Q (S jSD (K 192))))))) (B 99 (B 98 (L (O (Q (S (K 222) jSD)) (Q (S jSD (K 224))))) (L (O (Q (S (K 254) jSD)) (Q (S jSD (K 256)))))) (B 100 (L (O (Q (S (K 384) (V 7))) (Q (S (V 7) (K 400))))) (L (O (Q (S (K 532) jSE)) (Q (S jSE (K 536)))))))))))) (B 151 (B 126 (B 113 (B 107 (B 104 (B 102 (L (O (Q (S (K 400) (V 7))) (Q (S (V 7) (K 416))))) (B 103 (L (O (Q (S (K 552) jSE)) (Q (S jSE (K 556))))) (L (O (Q (S (K 416) (V 7))) (Q (S (V 7) (K 432))))))) (B 105 (L (O (Q (S (K 286) jSD)) (Q (S jSD (K 288))))) (B 106 (L (O (Q (S (K 432) (V 7))) (Q (S (V 7) (K 448))))) (L (O (Q (S (K 596) jSE)) (Q (S jSE (K 600)))))))) (B 110 (B 108 (L (O (Q (S (K 448) (V 7))) (Q (S (V 7) (K 464))))) (B 109 (L (O (Q (S (K 616) jSE)) (Q (S jSE (K 620))))) (L (O (Q (S (K 464) (V 7))) (Q (S (V 7) (K 480))))))) (B 111 (L (O (Q (S (K 318) jSD)) (Q (S jSD (K 320))))) (B 112 (L (O (Q (S (K 480) (V 7))) (Q (S (V 7) (K 496))))) (L (O (Q (S (K 660) jSE)) (Q (S jSE (K 664))))))))) (B 119 (B 116 (B 114 (L (O (Q (S (K 496) (V 7))) (Q (S (V 7) (K 512))))) (B 115 (L (O (Q (S (K 680) jSE)) (Q (S jSE (K 684))))) (L (O (Q (S (K 512) (V 7))) (Q (S (V 7) (K 528))))))) (B 117 (L (O (Q (S (K 350) jSD)) (Q (S jSD (K 352))))) (B 118 (L (O (Q (S (K 528) (V 7))) (Q (S (V 7) (K 544))))) (L (O (Q (S (K 724) jSE)) (Q (S jSE (K 728)))))))) (B 122 (B 120 (L (O (Q (S (K 544) (V 7))) (Q (S (V 7) (K 560))))) (B 121 (L (O (Q (S (K 744) jSE)) (Q (S jSE (K 748))))) (L (O (Q (S (K 560) (V 7))) (Q (S (V 7) (K 576))))))) (B 124 (B 123 (L (O (Q (S (K 382) jSD)) (Q (S jSD (K 384))))) (L (O (Q (S (K 576) (V 7))) (Q (S (V 7) (K 592)))))) (B 125 (L (O (Q (S (K 788) jSE)) (Q (S jSE (K 792))))) (L (O (Q (S (K 592) (V 7))) (Q (S (V 7) (K 608)))))))))) (B 138 (B 132 (B 129 (B 127 (L (O (Q (S (K 808) jSE)) (Q (S jSE (K 812))))) (B 128 (L (O (Q (S (K 608) (V 7))) (Q (S (V 7) (K 624))))) (L (O (Q (S (K 414) jSD)) (Q (S jSD (K 416))))))) (B 130 (L (O (Q (S (K 624) (V 7))) (Q (S (V 7) (K 640))))) (B 131 (L (O (Q (S (K 852) jSE)) (Q (S jSE (K 856))))) (L (O (Q (S (K 640) (V 7))) (Q (S (V 7) (K 656)))))))) (B 135 (B 133 (L (O (Q (S (K 872) jSE)) (Q (S jSE (K 876))))) (B 134 (L (O (Q (S (K 656) (V 7))) (Q (S (V 7) (K 672))))) (L (O (Q (S (K 446) jSD)) (Q (S jSD (K 448))))))) (B 136 (L (O (Q (S (K 672) (V 7))) (Q (S (V 7) (K 688))))) (B 137 (L (O (Q (S (K 916) jSE)) (Q (S jSE (K 920))))) (L (O (Q (S (K 688) (V 7))) (Q (S (V 7) (K 704))))))))) (B 144 (B 141 (B 139 zIT (B 140 qvl (L (O (Q (S quv jSB)) (Q (S jSB (N (K 9)))))))) (B 142 (L qEr) (B 143 (L (O (Q (S (N (K 26)) jSB)) (Q (S jSB (N (K 25)))))) (L (O (Q (S (K 72) jSD)) (Q (S jSD (K 74)))))))) (B 147 (B 145 (L (O (Q (S (N (K 42)) jSB)) (Q (S jSB (N (K 41)))))) (B 146 (L (O (Q (S (K 104) jSD)) (Q (S jSD (K 106))))) (L (O (Q (S (N (K 58)) jSB)) (Q (S jSB (N (K 57)))))))) (B 149 (B 148 (L (O (Q (S (K 136) jSD)) (Q (S jSD (K 138))))) (L (O (Q (S (N (K 74)) jSB)) (Q (S jSB (N (K 73))))))) (B 150 (L (O (Q (S (K 168) jSD)) (Q (S jSD (K 170))))) (L (O (Q (S (N (K 90)) jSB)) (Q (S jSB (N (K 89)))))))))))) (B 176 (B 163 (B 157 (B 154 (B 152 (L (O (Q (S (K 200) jSD)) (Q (S jSD (K 202))))) (B 153 (L (O (Q (S (N (K 106)) jSB)) (Q (S jSB (N (K 105)))))) (L (O (Q (S (K 232) jSD)) (Q (S jSD (K 234))))))) (B 155 (L (O (Q (S (N (K 122)) jSB)) (Q (S jSB (N (K 121)))))) (B 156 (L (O (Q (S (K 264) jSD)) (Q (S jSD (K 266))))) (L (O (Q (S (N (K 138)) jSB)) (Q (S jSB (N (K 137))))))))) (B 160 (B 158 (L (O (Q (S (K 296) jSD)) (Q (S jSD (K 298))))) (B 159 (L (O (Q (S (N (K 154)) jSB)) (Q (S jSB (N (K 153)))))) (L (O (Q (S (K 328) jSD)) (Q (S jSD (K 330))))))) (B 161 (L (O (Q (S (N (K 170)) jSB)) (Q (S jSB (N (K 169)))))) (B 162 (L (O (Q (S qvD jSB)) (Q (S jSB (N (K 19)))))) (L (O (Q (S (N (K 25)) jSB)) (Q (S jSB (N (K 24)))))))))) (B 169 (B 166 (B 164 (L (O (Q (S (N (K 36)) jSB)) (Q (S jSB (N (K 35)))))) (B 165 (L (O (Q (S (N (K 41)) jSB)) (Q (S jSB (N (K 40)))))) (L (O (Q (S (N (K 52)) jSB)) (Q (S jSB (N (K 51)))))))) (B 167 (L (O (Q (S (N (K 57)) jSB)) (Q (S jSB (N (K 56)))))) (B 168 (L (O (Q (S (N (K 68)) jSB)) (Q (S jSB (N (K 67)))))) (L (O (Q (S (N (K 73)) jSB)) (Q (S jSB (N (K 72))))))))) (B 172 (B 170 (L (O (Q (S (N (K 84)) jSB)) (Q (S jSB (N (K 83)))))) (B 171 (L (O (Q (S (N (K 89)) jSB)) (Q (S jSB (N (K 88)))))) (L (O (Q (S (N (K 100)) jSB)) (Q (S jSB (N (K 99)))))))) (B 174 (B 173 (L (O (Q (S (N (K 105)) jSB)) (Q (S jSB (N (K 104)))))) (L (O (Q (S zJ6 zHU)) (Q (S zHU jSI))))) (B 175 (L (O (Q (S (K 6) jS1)) (Q (S jS1 (K 7))))) (L (O (Q (S (N (K 19)) jSB)) (Q (S jSB (N (K 18))))))))))) (B 189 (B 182 (B 179 (B 177 (L (O (Q (S (N (K 24)) jSB)) (Q (S jSB (N (K 23)))))) (B 178 (L (O (Q (S (N (K 35)) jSB)) (Q (S jSB (N (K 34)))))) (L (O (Q (S (N (K 40)) jSB)) (Q (S jSB (N (K 39)))))))) (B 180 (L (O (Q (S (N (K 51)) jSB)) (Q (S jSB (N (K 50)))))) (B 181 (L (O (Q (S (N (K 56)) jSB)) (Q (S jSB (N (K 55)))))) (L (O (Q (S jSF zHU)) (Q (S zHU zJ6))))))) (B 185 (B 183 (L (O (Q (S jSY jSB)) (Q (S jSB (N (K 7)))))) (B 184 (L qEW) (L (O (Q (S (K 3) jS1)) (Q (S jS1 (K 4))))))) (B 187 (B 186 (L qEt) (L (O (Q (S (K 52) jSD)) (Q (S jSD (K 54)))))) (B 188 (L (O (Q (S (K 84) jSD)) (Q (S jSD (K 86))))) jSi)))) (B 195 (B 192 (B 190 (L qEw) (B 191 (L (O (Q (S (N (K 31)) jSB)) (Q (S jSB (N (K 30)))))) (L (O (Q (S (N (K 47)) jSB)) (Q (S jSB (N (K 46)))))))) (B 193 (L (O (Q (S (N (K 63)) jSB)) (Q (S jSB (N (K 62)))))) (B 194 qvj (L qwk)))) (B 198 (B 196 (L qEx) (B 197 (L (O (Q (S (K 18) jSR)) (Q (S jSR (K 19))))) (L (O (Q (S (K 29) jSR)) (Q (S jSR (K 30))))))) (B 200 (B 199 (L (O (Q (S (K 34) jSR)) (Q (S jSR (K 35))))) (L (O (Q (S (K 45) jSR)) (Q (S jSR (K 46)))))) (B 201 (L (O (Q (S (K 50) jSR)) (Q (S jSR (K 51))))) (L qwu))))))))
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
abbrev nAc:=jI 2151444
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
abbrev nBo:=jI 4605074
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
abbrev nB2:=jI 1836051
abbrev nB3:=jI 1967123
abbrev nB4:=jI 2151441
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
abbrev nCn:=jI 2020372
abbrev nCo:=jI 2151442
abbrev nCp:=jI 2426128
abbrev nCq:=jI 263560
abbrev nCr:=jI 2827535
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
abbrev nDZ:=jI 4465937
abbrev nDa:=jI 4596626
abbrev nDb:=jI 4605202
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
abbrev nD6:=jI 1967124
abbrev nD7:=jI 2012696
abbrev nD8:=jI 2012697
abbrev nD9:=jI 2020369
abbrev nEA:=jI 2020371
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
abbrev nEt:=jI 1885203
abbrev nEu:=jI 2012694
abbrev nEv:=jI 2020370
abbrev nEw:=jI 2020887
abbrev nEx:=jI 2020889
abbrev nEy:=jI 2098196
abbrev nEz:=jI 2147864
abbrev nE0:=jI 2155536
abbrev nE1:=jI 2155537
abbrev nE2:=jI 2283034
abbrev nE3:=jI 2291224
abbrev nE4:=jI 2417934
abbrev nE5:=jI 2417937
abbrev nE6:=jI 2549006
abbrev nE7:=jI 2549264
abbrev nE8:=jI 2622739
abbrev nE9:=jI 263302
abbrev nFA:=jI 263689
abbrev nFB:=jI 2758158
abbrev nFC:=jI 3236881
abbrev nFD:=jI 3363858
abbrev nFE:=jI 398855
abbrev nFF:=jI 398986
abbrev nFG:=jI 4596625
abbrev nFH:=jI 787984
abbrev nFI:=jI 787987
abbrev nFJ:=jI 787988
abbrev nFK:=jI 787989
abbrev nFL:=jI 804112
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
abbrev nF3:=jI 2282769
abbrev nF4:=jI 2290708
abbrev nF5:=jI 2360337
abbrev nF6:=jI 2413965
abbrev nF7:=jI 2414093
abbrev nF8:=jI 2417936
abbrev nF9:=jI 2418200
abbrev nGA:=jI 2426131
abbrev nGB:=jI 2561168
abbrev nGC:=jI 2757647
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
abbrev nGN:=jI 394127
abbrev nGO:=jI 394255
abbrev nGP:=jI 394380
abbrev nGQ:=jI 4465809
abbrev nGR:=jI 4604818
abbrev nGS:=jI 4728081
abbrev nGT:=jI 4736145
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
abbrev nHS:=jI 1836308
abbrev nHT:=jI 1881370
abbrev nHU:=jI 1885204
abbrev nHV:=jI 1885205
abbrev nHW:=jI 1885721
abbrev nHX:=jI 1967380
abbrev nHY:=jI 2012180
abbrev nHZ:=jI 2098451
abbrev nHa:=jI 2151700
abbrev nHb:=jI 2151961
abbrev nHc:=jI 2155793
abbrev nHd:=jI 2156055
abbrev nHe:=jI 2229522
abbrev nHf:=jI 2286864
abbrev nHg:=jI 2287122
abbrev nHh:=jI 2287129
abbrev nHi:=jI 2290705
abbrev nHj:=jI 2290963
abbrev nHk:=jI 2360339
abbrev nHl:=jI 2364300
abbrev nHm:=jI 2417681
abbrev nHn:=jI 2421779
abbrev nHo:=jI 2422033
abbrev nHp:=jI 2425874
abbrev nHq:=jI 2503818
abbrev nHr:=jI 2626446
abbrev nHs:=jI 2627087
abbrev nHt:=jI 263176
abbrev nHu:=jI 263439
abbrev nHv:=jI 263564
abbrev nHw:=jI 2696720
abbrev nHx:=jI 2827537
abbrev nHy:=jI 2888846
abbrev nHz:=jI 2889101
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
abbrev nIE:=jI 4334734
abbrev nIF:=jI 4461712
abbrev nIG:=jI 4465808
abbrev nIH:=jI 4596879
abbrev nII:=jI 4596880
abbrev nIJ:=jI 4605458
abbrev nIK:=jI 4736274
abbrev nIL:=jI 525073
abbrev nIM:=jI 526088
abbrev nIN:=jI 533768
abbrev nIO:=jI 534157
abbrev nIP:=jI 656656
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
abbrev nJa:=jI 1750290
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
abbrev nJq:=jI 2098193
abbrev nJr:=jI 2098453
abbrev nJs:=jI 2151699
abbrev nJt:=jI 2151962
abbrev nJu:=jI 2155663
abbrev nJv:=jI 2279058
abbrev nJw:=jI 2286608
abbrev nJx:=jI 2287126
abbrev nJy:=jI 2290960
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
abbrev nJ9:=jI 2627086
abbrev nKA:=jI 263304
abbrev nKB:=jI 263434
abbrev nKC:=jI 263562
abbrev nKD:=jI 264072
abbrev nKE:=jI 2688017
abbrev nKF:=jI 2696465
abbrev nKG:=jI 2757903
abbrev nKH:=jI 2758159
abbrev nKI:=jI 2827282
abbrev nKJ:=jI 2827408
abbrev nKK:=jI 2831635
abbrev nKL:=jI 2889102
abbrev nKM:=jI 2962706
abbrev nKN:=jI 2962959
abbrev nKO:=jI 2966803
abbrev nKP:=jI 3093523
abbrev nKQ:=jI 3097870
abbrev nKR:=jI 3101714
abbrev nKS:=jI 3236882
abbrev nKT:=jI 3372050
abbrev nKU:=jI 3503122
abbrev nKV:=jI 3638291
abbrev nKW:=jI 3896723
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
abbrev nKh:=jI 4335122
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
abbrev nL8:=jI 1610771
abbrev nL9:=jI 1611031
abbrev nMA:=jI 1611159
abbrev nMB:=jI 1611410
abbrev nMC:=jI 1611412
abbrev nMD:=jI 1615379
abbrev nME:=jI 1734036
abbrev nMF:=jI 1734038
abbrev nMG:=jI 1738135
abbrev nMH:=jI 1741843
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
abbrev nMT:=jI 1836053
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
abbrev nMn:=jI 2098197
abbrev nMo:=jI 2102668
abbrev nMp:=jI 2143635
abbrev nMq:=jI 2147349
abbrev nMr:=jI 2147861
abbrev nMs:=jI 2151958
abbrev nMt:=jI 2156057
abbrev nMu:=jI 2229268
abbrev nMv:=jI 2229520
abbrev nMw:=jI 2233739
abbrev nMx:=jI 2278804
abbrev nMy:=jI 2278933
abbrev nMz:=jI 2282646
abbrev nM0:=jI 2282903
abbrev nM1:=jI 2283032
abbrev nM2:=jI 2286607
abbrev nM3:=jI 2287120
abbrev nM4:=jI 2287124
abbrev nM5:=jI 2287127
abbrev nM6:=jI 2287130
abbrev nM7:=jI 2291225
abbrev nM8:=jI 2360464
abbrev nM9:=jI 2360465
abbrev nNA:=jI 2360594
abbrev nNB:=jI 2413583
abbrev nNC:=jI 2413837
abbrev nND:=jI 2421780
abbrev nNE:=jI 2421904
abbrev nNF:=jI 2422035
abbrev nNG:=jI 2422295
abbrev nNH:=jI 2425875
abbrev nNI:=jI 2425876
abbrev nNJ:=jI 2425999
abbrev nNK:=jI 2426002
abbrev nNL:=jI 2426127
abbrev nNM:=jI 2426130
abbrev nNN:=jI 2491666
abbrev nNO:=jI 2499856
abbrev nNP:=jI 2549007
abbrev nNQ:=jI 2553105
abbrev nNR:=jI 2557202
abbrev nNS:=jI 2557465
abbrev nNT:=jI 2561042
abbrev nNU:=jI 2626573
abbrev nNV:=jI 2626574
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
abbrev nNq:=jI 2905102
abbrev nNr:=jI 2905358
abbrev nNs:=jI 2937875
abbrev nNt:=jI 2958355
abbrev nNu:=jI 2962705
abbrev nNv:=jI 2966672
abbrev nNw:=jI 2966802
abbrev nNx:=jI 3097875
abbrev nNy:=jI 3101969
abbrev nNz:=jI 3101970
abbrev nN0:=jI 3359761
abbrev nN1:=jI 3367952
abbrev nN2:=jI 3499026
abbrev nN3:=jI 394122
abbrev nN4:=jI 394509
abbrev nN5:=jI 395016
abbrev nN6:=jI 398217
abbrev nN7:=jI 398348
abbrev nN8:=jI 398606
abbrev nN9:=jI 398733
abbrev nOA:=jI 398862
abbrev nOB:=jI 398984
abbrev nOC:=jI 4199186
abbrev nOD:=jI 4334866
abbrev nOE:=jI 4334867
abbrev nOF:=jI 4465936
abbrev nOG:=jI 4597009
abbrev nOH:=jI 4597137
abbrev nOI:=jI 4597265
abbrev nOJ:=jI 4605330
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
abbrev nQP:=jI 1836052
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
abbrev nQe:=jI 1967375
abbrev nQf:=jI 1967502
abbrev nQg:=jI 2000279
abbrev nQh:=jI 2004118
abbrev nQi:=jI 2004499
abbrev nQj:=jI 2008468
abbrev nQk:=jI 2008598
abbrev nQl:=jI 2008719
abbrev nQm:=jI 2012436
abbrev nQn:=jI 2012438
abbrev nQo:=jI 2012690
abbrev nQp:=jI 2016273
abbrev nQq:=jI 2016537
abbrev nQr:=jI 2020627
abbrev nQs:=jI 2020890
abbrev nQt:=jI 2143254
abbrev nQu:=jI 2151566
abbrev nQv:=jI 2151705
abbrev nQw:=jI 2151954
abbrev nQx:=jI 2151959
abbrev nQy:=jI 2151960
abbrev nQz:=jI 2155661
abbrev nQ0:=jI 2155662
abbrev nQ1:=jI 2155797
abbrev nQ2:=jI 2155927
abbrev nQ3:=jI 2156051
abbrev nQ4:=jI 2156054
abbrev nQ5:=jI 2156056
abbrev nQ6:=jI 2156060
abbrev nQ7:=jI 2229134
abbrev nQ8:=jI 2229265
abbrev nQ9:=jI 2233228
abbrev nRA:=jI 2237709
abbrev nRB:=jI 2270744
abbrev nRC:=jI 2274454
abbrev nRD:=jI 2282513
abbrev nRE:=jI 2282515
abbrev nRF:=jI 2282516
abbrev nRG:=jI 2282902
abbrev nRH:=jI 2283029
abbrev nRI:=jI 2283031
abbrev nRJ:=jI 2286865
abbrev nRK:=jI 2286867
abbrev nRL:=jI 2286996
abbrev nRM:=jI 2291219
abbrev nRN:=jI 2291226
abbrev nRO:=jI 2360338
abbrev nRP:=jI 2360849
abbrev nRQ:=jI 2364171
abbrev nRR:=jI 2368910
abbrev nRS:=jI 2369039
abbrev nRT:=jI 2409875
abbrev nRU:=jI 2413581
abbrev nRV:=jI 2413719
abbrev nRW:=jI 2413973
abbrev nRX:=jI 2417682
abbrev nRY:=jI 2418192
abbrev nRZ:=jI 2421776
abbrev nRa:=jI 2422036
abbrev nRb:=jI 2422296
abbrev nRc:=jI 2422297
abbrev nRd:=jI 2491930
abbrev nRe:=jI 2495632
abbrev nRf:=jI 2507660
abbrev nRg:=jI 2540814
abbrev nRh:=jI 2553107
abbrev nRi:=jI 2556690
abbrev nRj:=jI 2556945
abbrev nRk:=jI 2556946
abbrev nRl:=jI 2557201
abbrev nRm:=jI 2561043
abbrev nRn:=jI 2626577
abbrev nRo:=jI 2627089
abbrev nRp:=jI 2663179
abbrev nRq:=jI 2688019
abbrev nRr:=jI 2688531
abbrev nRs:=jI 2696718
abbrev nRt:=jI 2819343
abbrev nRu:=jI 2823704
abbrev nRv:=jI 2827279
abbrev nRw:=jI 2827409
abbrev nRx:=jI 2827534
abbrev nRy:=jI 2827793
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
abbrev nSD:=jI 3019662
abbrev nSE:=jI 3085328
abbrev nSF:=jI 3094034
abbrev nSG:=jI 3097617
abbrev nSH:=jI 3097618
abbrev nSI:=jI 3097741
abbrev nSJ:=jI 3097872
abbrev nSK:=jI 3159314
abbrev nSL:=jI 3228691
abbrev nSM:=jI 3237139
abbrev nSN:=jI 3363857
abbrev nSO:=jI 3368210
abbrev nSP:=jI 3372306
abbrev nSQ:=jI 3499282
abbrev nSR:=jI 3765521
abbrev nSS:=jI 3905042
abbrev nST:=jI 4027283
abbrev nSU:=jI 4068882
abbrev nSV:=jI 4199442
abbrev nSW:=jI 4330639
abbrev nSX:=jI 4330897
abbrev nSY:=jI 4331025
abbrev nSZ:=jI 4334609
abbrev nSa:=jI 4466065
abbrev nSb:=jI 4596882
abbrev nSc:=jI 4597138
abbrev nSd:=jI 4727826
end ProximityPrize.SubmissionBinaryLower.ugQ
