import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubP
open Int.Internal.Linear
open Lean (RArray)
abbrev zGR:ℤ :=0x100000000000000000000
abbrev Vec:= ℕ -> ℤ
abbrev zHd:=Vec-> ℤ
def qui (x:Vec):Vec:=fun i => x (i+1)
inductive Fits:ℤ -> ℤ ->zHd->Prop
 | done {r:ℤ} (h:0<=r):Fits 0 r (fun _ => 0)
 | put {p r:ℤ} {f:zHd} (a:ℤ) (ha : |a| <=r) (h:Fits p r f) :
   Fits (a+zGR*p) r (fun x => a*x 0+f (qui x))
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
     rw [show a+zGR*p+(b+zGR*q)=a+b+zGR*(p+q) by ring]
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
   rw [show k*(a+zGR*p)=k*a+zGR*(k*p) by ring]
   convert h using 1
   funext x
   ring
theorem Fits.zero {p r f} (u:Fits p r f) (bound:r < zGR) (balance:p=0)
 (x:Vec):f x=0:=by
 induction u generalizing x with
 | done => rfl
 | @put p r f a ha _ ih =>
   have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
   have z:a=0/\p=0:=by unfold zGR at *;omega
   simp only [z.1,zero_mul,zero_add]
   exact ih bound z.2 _
structure Code where
 val:ℤ
 rad:ℤ
def coeff (i:ℕ):Code:=⟨zGR ^ i,1⟩
def inc (u v:Code):Code:=⟨u.val+v.val,u.rad+v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a*u.val,|a| * u.rad⟩
def atom (n:ℤ):Code:=⟨n,|n|⟩
def diff (u v:Code):Code:=⟨u.val - v.val,u.rad+v.rad⟩
abbrev zGP (q:Code) (f:zHd):=Fits q.val q.rad f
theorem coeff_ok (i:ℕ):zGP (coeff i) (fun x => x i):=by
 induction i with
 | zero =>
   have a:=Fits.put 1 (show |(1:ℤ)| <=1 by decide) (.done (by decide))
   simpa [zGP,coeff] using a
 | succ i ih =>
   have a:=Fits.put 0 (show |(0:ℤ)| <=(coeff i).rad by simp [coeff]) ih
   simpa [zGP,coeff,qui,pow_succ',zGR] using a
theorem atom_ok (n:ℤ):zGP (atom n) (fun x => n*x 0):=by
 have h:=Fits.put n le_rfl (.done (abs_nonneg _))
 simpa [zGP,atom] using h
theorem diff_ok {u v f g} (a:zGP u f) (b:zGP v g) :
 zGP (diff u v) (fun x => f x - g x):=by
 simpa [diff,zGP,sub_eq_add_neg] using a.total (b.scale (-1))
def encode:Expr->Code
 | .num k => atom k
 | .var i => coeff (i+1)
 | .add a b => inc (encode a) (encode b)
 | .sub a b => diff (encode a) (encode b)
 | .neg a => mul (-1) (encode a)
 | .mulL k a | .mulR a k => mul k (encode a)
def eval:Expr->zHd
 | .num k => fun x => k*x 0
 | .var i => fun x => x (i+1)
 | .add a b => fun x => eval a x+eval b x
 | .sub a b => fun x => eval a x - eval b x
 | .neg a => fun x => -eval a x
 | .mulL k a | .mulR a k => fun x => k*eval a x
theorem enc_ok (e:Expr):zGP (encode e) (eval e):=by
 induction e with
 | num k => exact atom_ok k
 | var i => exact coeff_ok _
 | add _ _ a b => exact a.total b
 | sub _ _ a b => exact diff_ok a b
 | neg _ a => simpa [zGP,eval,encode,mul] using a.scale (-1)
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
def Can (c:Context) (q:Code):= ∃ f,zGP q f/\f (inputs c)<=0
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
   have step:zGP (inc (encode x) (atom 1)) (fun v => eval x v+1*v 0):=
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
def uzV (x:Code):Bool:=
 decide (0 < x.val) && decide (x.rad+x.val < zGR)
theorem excess {c:Context} {x:Code} (p:Can c x) (b:uzV x):False:=by
 obtain ⟨f,a,u⟩:=p
 simp only [uzV,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=diff_ok a (atom_ok x.val)
 have small:(diff x (atom x.val)).rad < zGR:=by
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
 | .sum b n k => uzV (payment (uqs initial g) b n k)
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
theorem qtL (c:Context) (t:RArray Formula) (p:Proof)
 (h:present c t) (cert:valid t.get t.get p):False:=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.FastSumHigh73
open Int.Internal.Linear
open Lean (RArray)
open ubP (Code Formula Store Proof pick project follow uqs present)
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
theorem hbase:ubP.zGR=0x100000000000000000000:=rfl
def encode:Expr->Code
 | .num k => ⟨k,iabs k⟩
 | .var i => ⟨Int.ofNat (1 <<< (80*(i+1))),1⟩
 | .add a b => ⟨Int.add (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .sub a b => ⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .neg a => ⟨Int.neg (encode a).val,(encode a).rad⟩
 | .mulL k a | .mulR a k => ⟨Int.mul k (encode a).val,Int.mul (iabs k) (encode a).rad⟩
theorem encode_eq (e:Expr):encode e=ubP.encode e:=by
 induction e with
 | num k => simp only [encode,ubP.encode,ubP.atom,iabs_eq]
 | var i =>
   have h:(Int.ofNat (1 <<< (80*(i+1))):Int)=(0x100000000000000000000:Int)^(i+1):=by
     rw [Nat.shiftLeft_eq,one_mul,Int.ofNat_eq_coe,Nat.cast_pow,pow_mul];norm_num
   simp only [encode,ubP.encode,ubP.coeff,hbase,h]
 | add a b iha ihb => simp only [encode,ubP.encode,ubP.inc,iha,ihb,hadd]
 | sub a b iha ihb => simp only [encode,ubP.encode,ubP.diff,iha,ihb,hsub,hadd]
 | neg a ih =>
   simp only [encode,ubP.encode,ubP.mul,ih,hneg]
   congr 1 <;> simp
 | mulL k a ih => simp only [encode,ubP.encode,ubP.mul,ih,iabs_eq,hmul]
 | mulR a k ih => simp only [encode,ubP.encode,ubP.mul,ih,iabs_eq,hmul]
theorem rad_nonneg (e:Expr):0<=(ubP.encode e).rad:=by
 induction e with
 | num k => simp [ubP.encode,ubP.atom]
 | var i => simp [ubP.encode,ubP.coeff]
 | add a b iha ihb => simp only [ubP.encode,ubP.inc];omega
 | sub a b iha ihb => simp only [ubP.encode,ubP.diff];omega
 | neg a ih => simp only [ubP.encode,ubP.mul];simpa using ih
 | mulL k a ih => simp only [ubP.encode,ubP.mul];exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih => simp only [ubP.encode,ubP.mul];exact mul_nonneg (abs_nonneg _) ih
structure Acc where
 p:Nat
 n:Nat
 r:Nat
def toCode (x:Acc):Code:=⟨(x.p:Int) - x.n,x.r⟩
def ofCode (c:Code):Acc:=⟨c.val.toNat,(Int.neg c.val).toNat,c.rad.toNat⟩
def qtN:Formula->Code
 | .le a b => ⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .lt a b => ⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
              Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _ => ⟨0,0⟩
def zHL (f:Formula):Acc:=ofCode (qtN f)
theorem qFT (f:Formula):qtN f=ubP.row f:=by
 cases f with
 | le a b => simp only [qtN,ubP.row,ubP.diff,encode_eq,hsub,hadd]
 | lt a b =>
   simp only [qtN,ubP.row,ubP.diff,ubP.inc,ubP.atom,encode_eq,hsub,hadd]
   simp
 | alt l r => simp [qtN,ubP.row,ubP.atom]
 | both l r => simp [qtN,ubP.row,ubP.atom]
theorem row_rad (f:Formula):0<=(ubP.row f).rad:=by
 cases f with
 | le a b => simp only [ubP.row,ubP.diff];have:=rad_nonneg a;have:=rad_nonneg b;omega
 | lt a b =>
   simp only [ubP.row,ubP.diff,ubP.inc,ubP.atom]
   have:=rad_nonneg a;have:=rad_nonneg b;simp;omega
 | alt l r => simp [ubP.row,ubP.atom]
 | both l r => simp [ubP.row,ubP.atom]
theorem rowN_eq (f:Formula):toCode (zHL f)=ubP.row f:=by
 have h:=row_rad f
 rw [← qFT] at h ⊢
 simp only [zHL,ofCode,toCode]
 congr 1
 · exact Int.toNat_sub_toNat_neg _
 · exact Int.toNat_of_nonneg h
def rowS (s:Bool):Formula->Acc
 | .le a b => zHL (.le a b)
 | .lt a b => zHL (.lt a b)
 | .alt _ _ => ⟨0,0,0⟩
 | .both p q => bif s then zHL q else zHL p
theorem rowS_eq (s:Bool) (f:Formula):rowS s f=zHL (project s f):=by
 cases f <;> cases s <;> rfl
def atN {α : Type} (g:Nat-> α) (a:Nat) : α :=
 Nat.rec (motive:=fun _ => α) (g 0) (fun m _ => g (Nat.succ m)) a
theorem atN_eq {α : Type} (g:Nat-> α) (a:Nat):atN g a=g a:=by
 cases a <;> rfl
def addN (x:Acc) (a:Nat) (c:Acc):Acc:=
 ⟨Nat.add x.p (Nat.mul a c.p),Nat.add x.n (Nat.mul a c.n),Nat.add x.r (Nat.mul a c.r)⟩
theorem addN_eq (x:Acc) (a:Nat) (c:Acc) :
  toCode (addN x a c)=ubP.inc (ubP.mul (Int.ofNat a) (toCode c)) (toCode x):=by
 simp only [addN,toCode,ubP.inc,ubP.mul,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq,
   Nat.abs_cast]
 congr 1 <;> push_cast <;> ring
def overN (x:Acc):Bool:=Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 0x100000000000000000000 x.n)
theorem overN_sound (x:Acc) (h:overN x=true):ubP.uzV (toCode x)=true:=by
 simp only [overN,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
 show (decide (0 < ((x.p:Int) - x.n)) && decide ((x.r:Int)+((x.p:Int) - x.n) < ubP.zGR))=true
 rw [hbase]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 omega
def qtq (initial g:Store) (a:Nat) (s:Bool):Acc:=
 bif Nat.ble 512 a then atN (fun j => rowS s (initial j)) (a - 512) else atN (fun j => rowS s (g j)) a
def qtr (initial g:Store) (a:Nat) (s:Bool):Acc:=
 bif s then qtq initial g a true else qtq initial g a false
theorem zIs (initial g:Store) (a:Nat) (s:Bool) :
  qtr initial g a s=zHL (project s (uqs initial g a)):=by
 have h:qtq initial g a s=zHL (project s (uqs initial g a)):=by
  unfold qtq uqs
  cases Nat.ble 512 a <;> simp only [cond,atN_eq,rowS_eq]
 cases s <;> exact h
def qFU (initial g:Store) (bits n k:Nat):Acc:=
 Nat.rec (motive:=fun _ => Acc) ⟨0,0,0⟩ (fun i acc =>
  let z:=k >>> (i*bits)
  addN acc ((z % (1 <<< bits)) / 2048) (qtr initial g (z/2 % 1024) (Nat.beq (z%2) 1))) n
theorem qFV (initial g:Store) (bits n k:Nat) :
  toCode (qFU initial g bits n k)=ubP.payment (uqs initial g) bits n k:=by
 induction n with
 | zero => simp [qFU,ubP.payment,toCode,ubP.atom]
 | succ n ih =>
   change toCode (addN (qFU initial g bits n k) _ _)=ubP.inc (ubP.uq0 (uqs initial g) bits k n) (ubP.payment (uqs initial g) bits n k)
   rw [addN_eq,ih,zIs,rowN_eq]
   rfl
def followN (g:Store) (i:Nat) (s:Bool):Store:=
 fun j => @Bool.rec (fun _ => Formula) (g j) (pick s (g i)) (Nat.beq j i)
theorem followN_eq (g:Store) (i:Nat) (s:Bool):followN g i s=follow g i s:=by
 funext j;unfold followN follow;cases Nat.beq j i <;> rfl
def zHg (initial g:Store):Proof->Bool
 | .sum b n k => overN (qFU initial g b n k)
 | .step i p q => zHg initial (followN g i false) p && zHg initial (followN g i true) q
theorem zHM (initial:Store) (p:Proof) :
  ∀ g,zHg initial g p=true->ubP.valid initial g p=true:=by
 induction p with
 | sum b n k =>
   intro g h
   simp only [zHg] at h
   simp only [ubP.valid,← qFV]
   exact overN_sound _ h
 | step i p q ihp ihq =>
   intro g h
   simp only [zHg,Bool.and_eq_true] at h
   simp only [ubP.valid,Bool.and_eq_true]
   rw [← followN_eq g i false,← followN_eq g i true]
   exact ⟨ihp _ h.1,ihq _ h.2⟩
theorem sumFalse (c:Context) (t:RArray Formula) (p:Proof)
 (h:present c t) (cert:zHg t.get t.get p=true):False:=
 ubP.qtL c t p h (zHM _ p _ cert)
end ProximityPrize.SubmissionBinaryLower.FastSumHigh73
namespace ProximityPrize.SubmissionBinaryLower.ubP
theorem sumFalse (c:Int.Internal.Linear.Context) (t:Lean.RArray Formula) (p:Proof)
 (h:present c t) (cert:FastSumHigh73.zHg t.get t.get p=true):False:=
 FastSumHigh73.sumFalse c t p h cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
abbrev jI (h k:Nat):Proof:=
 Proof.sum (11+(h >>> 17)+1) (h%128) (kLr 11 h k)
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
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
abbrev jSm:=L (Q (V 7))
abbrev jSv:=L (Q (V 8))
abbrev jSO:=V 15
abbrev qFX:=L (Q (A (D 7) jSO))
abbrev jSB:=K 1
abbrev jSZ:=L (Q (S jSB jSO))
abbrev jSn:=L (Q (V 11))
abbrev quk:=L (Q (S (S jSB (V 7)) (V 11)))
abbrev qFZ:=L (Q (A (D 11) jSO))
abbrev jSD:=V 3
abbrev qGa:=L (Q jSD)
abbrev qun:=S jSD (V 6)
abbrev jSf:=L (Q qun)
abbrev qHF:=B 7 qFZ (B 8 qGa jSf)
abbrev jSo:=L (Q (V 6))
abbrev jSa:=L (Q (S jSB (V 6)))
abbrev jSI:=V 16
abbrev jSp:=L (Q jSI)
abbrev jSL:=C 2 5
abbrev jSb:=L (Q (S (A jSL (C 4 14)) jSI))
abbrev jSF:=V 0
abbrev jSW:=C 2 7
abbrev jSc:=L (Q (S (A jSF jSW) jSI))
abbrev quG:=L (Q (A (C (-2) 4) (V 5)))
abbrev jSg:=C 2 4
abbrev jSh:=L (Q (S (A jSB jSg) (V 5)))
abbrev jSz:=L (Q (V 22))
abbrev jSq:=L (Q (S jSB (V 22)))
abbrev qHG:=B 16 jSh (B 17 jSz jSq)
abbrev jSC:=V 23
abbrev jSw:=L (Q jSC)
abbrev quH:=L (Q (A (A (A (D 3) jSL) (V 7)) (V 22)))
abbrev jSX:=V 14
abbrev jSi:=L (Q jSX)
abbrev jS0:=L (Q (V 24))
abbrev jSj:=L (Q (V 9))
abbrev qHH:=B 23 jSj (L (Q (A (D 4) (V 25))))
abbrev jSH:=V 10
abbrev jSE:=K 2
abbrev jSY:=C 2 3
abbrev jSV:=C 4 10
abbrev qHI:=O (Q (A (S (A (V 7) jSH) jSX) (V 25))) (Q (A (S (S (A (A (S (A jSE jSY) jSL) jSW) jSV) jSI) (C 2 22)) (C 4 25)))
abbrev jSM:=V 12
abbrev jSt:=L (Q (A (A jSF (C 3 7)) jSM))
abbrev qHJ:=B 25 (L (Q (A (V 4) (V 25)))) (B 26 (L qHI) jSt)
abbrev jSk:=L (Q (A (A jSB (C 4 12)) (V 17)))
abbrev qHK:=Q (S (A (S (C 4 7) jSO) (C 4 16)) (V 17))
abbrev quM:=O (Q (S (A (A jSD (C 3 7)) (C 2 16)) (V 17))) qHK
abbrev quT:=L (Q (A (A (C (-2) 1) (C 4 7)) (C 3 16)))
abbrev jSd:=L (Q (A (A (A jSY jSW) jSV) jSI))
abbrev qGR:=O (Q (D 2)) (O (Q (S (S (D 2) jSH) (V 24))) (Q (S (S (D 2) jSM) jSC)))
abbrev jSr:=C 2 23
abbrev qv1:=O (Q (A (S (A (S (A jSD (V 4)) (V 5)) jSH) jSX) jSr)) (Q (A (S (S (A (A (S (A (A jSE jSY) (C 4 4)) jSL) jSW) jSV) (C 2 15)) jSI) (C 8 23)))
abbrev qBk:=O (Q (D 14)) (Q (A (S (A (S (A jSD jSg) (V 7)) jSO) jSI) (C 4 23)))
abbrev jSx:=C 2 18
abbrev qFb:=L (Q (A (S (A (A (D 0) jSY) jSV) (C 4 11)) jSx))
abbrev qFc:=L (Q (S (A (S (S jSF jSY) jSV) (C 4 11)) jSx))
abbrev jSS:=C 2 14
abbrev qFd:=L (Q (A (S (A (S (A (V 1) jSY) (V 5)) jSV) jSS) (C 2 19)))
abbrev jSG:=C 2 10
abbrev qFe:=L (Q (A (S (S (A (S jSD (V 5)) jSG) jSM) jSS) (V 20)))
abbrev qGf:=L (Q (S (A (A (S (A (D 3) (V 5)) jSG) jSM) jSS) (V 20)))
abbrev jSQ:=V 21
abbrev qFf:=L (Q (A (S (A (S (S jSD (V 5)) (V 9)) jSH) jSX) jSQ))
abbrev qFg:=L (Q (S (A (S (A (A (D 3) (V 5)) (V 9)) jSH) jSX) jSQ))
abbrev qFh:=O (Q (S (V 18) (V 19))) (Q (V 18))
abbrev qFi:=O (Q (S (V 19) (V 20))) (Q (S (V 19) jSQ))
abbrev qGT:=L (Q (A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) jSD) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25)))
abbrev qFj:=L (Q (V 26))
abbrev qFk:=L (Q (S jSB (V 26)))
abbrev qFl:=L (Q (V 27))
abbrev qFm:=L (Q (S jSB (V 27)))
abbrev jSJ:=N jSE
abbrev qFn:=O (Q (A (S jSJ (V 20)) (V 27))) (Q (S (V 20) (V 27)))
abbrev jSN:=N jSB
abbrev qFo:=O (Q (D 14)) (Q (A jSN jSX))
abbrev qFp:=O (Q (D 11)) (Q (A jSN (V 11)))
abbrev qGg:=O (Q (D 26)) (Q (A jSN (V 26)))
abbrev qFq:=O (Q (S (D 0) jSW)) (Q (A (A jSJ jSF) jSW))
abbrev qGU:=O (Q (S (S (S (S (S (D 4) jSG) (C 2 12)) jSx) (C 2 20)) (V 25))) (Q (A (A (A (A (A (A jSJ (V 4)) jSG) (C 2 12)) jSx) (C 2 20)) (V 25)))
abbrev jSe:=N (K 4)
abbrev qFs:=O (Q (S (S (S (D 0) jSL) (C 4 7)) jSG)) (Q (A (A (A (A jSe jSF) jSL) (C 4 7)) jSG))
abbrev qFt:=O (Q (S (A (S (S (S (D 0) jSL) (C 2 9)) jSG) jSS) (C 2 26))) (Q (A (S (A (A (A (A jSe jSF) jSL) (C 2 9)) jSG) jSS) (C 2 26)))
abbrev qGV:=O (Q (A (A (D 0) (V 18)) (C 5 20))) (Q (S (S (A jSJ jSF) (V 18)) (C 5 20)))
abbrev qFu:=O (Q (S (S (S jSF jSY) (C 4 23)) (C 2 27))) (Q (A (A (A (S jSe jSF) jSY) (C 4 23)) (C 2 27)))
abbrev qFv:=O (Q (A (A (A (D 0) jSg) (V 18)) (V 27))) (Q (S (S (S (A jSJ jSF) jSg) (V 18)) (V 27)))
abbrev qHL:=Q (S (S (A jSD jSO) (V 7)) jSI)
abbrev qHM:=S (A (A (S (A jSF jSW) jSI) (V 6)) jSO) (V 7)
abbrev jSA:=K 0
abbrev qFw:=O qHL (O (Q (D 16)) (O (Q (S qHM jSE)) (Q (S jSA qHM))))
abbrev qGh:=L (Q (S jSB (V 7)))
abbrev qFx:=Q (D 15)
abbrev qGi:=O qFx (O (Q (D 14)) (Q (S (V 22) jSB)))
abbrev qGj:=S (V 5) jSg
abbrev qGW:=Q (S qGj jSB)
abbrev jS1:=O qFx (O (Q (D 23)) qGW)
abbrev jS2:=O qFx (O (Q (S jSC jSB)) (Q (A (D 5) jSg)))
abbrev qFy:=O (Q (A (D 19) jSA)) (Q (S (V 19) jSB))
abbrev qGX:=O (Q (A (D 2) jSA)) (Q (S (V 2) jSB))
abbrev qGk:=O (Q (A (N qun) jSE)) (Q (S qun (K 4)))
abbrev jSs:=S (V 25) (V 4)
abbrev qGY:=O (Q (S jSs jSS)) (Q (S jSs jSr))
abbrev jSy:=S jSH jSM
abbrev jSR:=K 16
abbrev qFz:=O (Q (S jSA jSy)) (Q (S jSy jSR))
abbrev qFA:=O (Q (S jSA (A jSG jSr))) (Q (S (A jSG jSr) jSE))
abbrev qGm:=A (A (S (V 9) (C 1 14)) jSC) (V 26)
abbrev qGn:=O (Q (S jSJ qGm)) (Q (S qGm jSA))
abbrev qHN:=A (S jSF (C 1 18)) (V 27)
abbrev qGo:=O (Q (S (K 4) qHN)) (Q (S qHN (K 6)))
abbrev qHO:=S (A (C (-2) 4) (C 2 21)) (C 2 25)
abbrev qHa:=O (Q (S jSA qHO)) (Q (S qHO jSE))
abbrev qGp:=O (Q (S jSe qGm)) (Q (S qGm jSJ))
abbrev qHP:=A (A (C (-1) 18) (C 2 25)) (V 27)
abbrev qHb:=O (Q (S (K 6) qHP)) (Q (S qHP (K 8)))
abbrev qHc:=O (Q (S jSA jSs)) (Q (S jSs jSE))
abbrev qGq:=Q (S jSA jSC)
abbrev qFB:=O qGq (Q (S jSC jSE))
abbrev qGr:=O (Q (D 3)) (O (Q (S jSD jSE)) (Q (S (V 6) jSB)))
abbrev qGs:=O (Q (S jSB jSD)) (O (Q (S jSD (K 3))) (Q (D 6)))
abbrev qFC:=O (Q (S (A jSL (C 4 14)) (C 3 16))) (P (Q (S (S (S (S (A (V 5) jSS) jSI) (V 7)) jSD) jSG)) (Q (A (A (A (A (S (D 5) jSS) jSI) (V 7)) jSD) jSG)))
abbrev qFD:=O (Q (D 14)) (Q (D 9))
abbrev jS3:=L (Q (S jSO (V 7)))
abbrev jS4:=L (Q (S (A jSF jSW) (C 2 29)))
abbrev jS5:=L (Q (S (C 2 29) jSI))
abbrev qGt:=L (Q qGj)
abbrev jS6:=L (Q (A (S (A jSL jSB) jSD) (V 7)))
abbrev jS7:=L (Q (A (S (A jSL (V 22)) jSD) (V 7)))
abbrev jS8:=L (Q (A (S (S (V 17) (C 4 16)) (C 4 7)) jSO))
abbrev qGu:=L (Q (A (A (S jSB jSO) jSV) (V 17)))
abbrev qGv:=O (Q (D 2)) (Q (S (A (V 17) jSB) (C 4 2)))
abbrev qGw:=O (Q (D 2)) (O (Q (S (S (V 17) (C 4 24)) (C 4 2))) (Q (S (S (A (D 5) jSg) (C 4 12)) (C 4 2))))
abbrev qGx:=O (Q (S (S (A (A (S jSB jSO) (V 7)) (V 5)) jSg) jSB)) (O (Q (S jSD jSI)) (Q (S (S (A jSL (V 22)) jSD) (C 2 16))))
abbrev qHQ:=O qHL (Q (S (A (S (S jSI jSD) jSO) (V 7)) jSE))
abbrev qFE:=L (Q (S (S jSB (V 11)) (V 7)))
abbrev jS9:=L (Q (S jSO (V 11)))
abbrev qHR:=S (S (A jSF (C 4 11)) jSY) jSV
abbrev qFF:=P (F jSx qHR) (F qHR jSx)
abbrev qHS:=S (S (A (A (V 5) jSS) jSM) jSD) jSG
abbrev qtS:=P (F (V 20) qHS) (F qHS (V 20))
abbrev qHT:=S (S (S (A (V 5) jSS) (V 1)) jSY) jSV
abbrev qtT:=P (F (C 2 19) qHT) (F qHT (C 2 19))
abbrev qHU:=S (S (A (A (V 5) jSX) (V 9)) jSD) jSH
abbrev qtU:=P (F jSQ qHU) (F qHU jSQ)
abbrev qGy:=O (Q (D 18)) (Q (D 19))
abbrev qtV:=O (Q (S (V 19) (V 18))) (Q (V 19))
abbrev qFG:=O (Q (S (V 20) jSQ)) (Q (S (V 20) (V 19)))
abbrev qtW:=O qFx (O (Q (S jSX jSB)) (Q (D 22)))
abbrev qtX:=O (Q (S jSW (V 1))) (Q (S (A (S (S (C 2 16) (V 5)) jSS) jSW) (V 1)))
abbrev qtY:=L (Q (S (A (C 3 16) (C 4 7)) (C 2 1)))
abbrev qFH:=L (Q (S (V 7) (V 8)))
abbrev qGz:=L (Q jSs)
abbrev qFI:=A (V 25) (V 4)
abbrev qFJ:=L (Q (V 31))
abbrev qHd:=Q (S (K 32) (V 31))
abbrev qHV:=A (A (S (V 30) jSH) jSM) (V 31)
abbrev jST:=S jSy (V 31)
abbrev qFK:=L (Q (S jST (V 30)))
abbrev qGA:=O (Q (S (V 30) jSA)) (Q (A (S (N (K 32)) jSH) jSM))
abbrev qHW:=O (Q (S (V 30) (K 64))) (Q (A (S (K 32) jSH) jSM))
abbrev qHX:=O (Q (S (V 30) (K 128))) (Q (A (S (K 96) jSH) jSM))
abbrev qGB:=O (Q (S jSA (V 31))) (Q (S (V 31) (K 32)))
abbrev qFL:=O (Q (S jSN (V 4))) (Q (S (V 4) jSA))
abbrev qHe:=L (O (Q (S jSJ (A qFI jSG))) (Q (S (A qFI jSG) jSA)))
abbrev qHf:=L (O (Q (S jSA jSO)) (Q (S jSO jSB)))
abbrev qHg:=Q (S jSR jSC)
abbrev qGC:=O (Q (S jSN jSH)) (Q (S jSH jSA))
abbrev qGD:=L (Q (S (A (S (A (S (D 1) jSY) (V 5)) jSV) jSS) (C 2 19)))
abbrev qGE:=O (Q (S (A (A jSD jSG) (V 7)) (V 29))) (Q (A (S (S (A (A jSD jSG) (V 7)) (V 5)) jSS) jSI))
abbrev qGF:=O (Q (S jSQ (V 20))) (Q (S jSQ (V 19)))
abbrev jSK:=V 32
abbrev qHY:=L (T (A (A (S (S (A (A (S (C 1 0) (C 1 1)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 4 7)) (C 3 32)) jSA)
abbrev qHh:=O (Q (S jSA jST)) (Q (S jST (K 64)))
abbrev qHZ:=B 1 jSm (B 2 jSv qFX)
abbrev jSP:=S (A (A jSF (M 2 qGj)) jSG) jSr
abbrev qIa:=Q (A (S (A jSB jSV) jSO) (V 17))
abbrev qIb:=S (A (A jSN jSF) jSW) jSI
abbrev qIc:=L (O (Q (D 8)) (O (Q (D 16)) (Q qIb)))
abbrev qId:=L (O (Q (D 8)) (O (Q (D 3)) (O (Q (A jSJ jSD)) (O (Q (A jSB jSF)) (Q jSH)))))
abbrev qGG:=S (A (A jSB (V 9)) (V 13)) jSX
abbrev qIe:=B 24 (B 12 (B 6 (B 3 qHZ (B 4 jSZ (B 5 jSn quk))) (B 9 qHF (B 10 jSo (B 11 jSa jSp)))) (B 18 (B 15 (B 13 jSb (B 14 jSc quG)) qHG) (B 21 (B 19 jSw (B 20 quH jSi)) (B 22 jS0 qHH)))) (B 36 (B 30 (B 27 qHJ (B 28 (L qIa) (B 29 jSk (L quM)))) (B 33 (B 31 quT (B 32 jSd qIc)) (B 34 qId (B 35 (L qGR) (L qv1))))) (B 42 (B 39 (B 37 (L qBk) (B 38 qFb qFc)) (B 40 qFd (B 41 qGD qFe))) (B 45 (B 43 qGf (B 44 qFf qFg)) (B 47 (B 46 (L qFh) (L qFi)) (B 48 (L (Q qGG)) (L (Q (A qGG jSQ))))))))
abbrev qHi:=S (A (V 9) (V 13)) jSX
abbrev qIf:=Q (A (A qHi jSQ) (V 27))
abbrev qIg:=B 55 (B 52 (B 50 qGT (B 51 qFj qFk)) (B 53 (L (Q (A qHi (V 26)))) (B 54 qFl qFm))) (B 58 (B 56 (L qIf) (B 57 (L qFn) (L qFo))) (B 59 (L qFp) (B 60 (L qGg) (L qFq))))
abbrev qIh:=B 62 (L qGU) (B 63 (L qFs) (L qFt))
abbrev qIi:=B 65 (L qGV) (B 66 (L qFu) (L qFv))
abbrev qIj:=B 68 (L qFw) (B 69 qGh (L (Q (S jSB (V 8)))))
abbrev qHj:=Q (S (V 7) jSB)
abbrev qHk:=L (O (Q (D 8)) qHj)
abbrev qIk:=B 75 (L qFy) (B 76 (L qGX) (L qGk))
abbrev qIl:=B 78 (L qGY) (B 79 (L qFz) (L qFA))
abbrev qIm:=B 81 (L qGn) (B 82 (L qGo) (L qHa))
abbrev qIn:=B 84 (L qGp) (B 85 (L qHb) (L qHc))
abbrev qIo:=L (O qFx (O qHj (O (Q (D 3)) (O (Q (S jSD jSE)) (O (Q (S jSB jSI)) (O (Q (D 22)) (O qGW (Q (S (V 5) jSI)))))))))
abbrev qIp:=B 87 (L qFB) (B 88 qIo (L qGr))
abbrev qIq:=B 90 (L qGs) (B 91 (L qFC) (L qFD))
abbrev qIr:=A (S (A (S (A (S (A (A (A (S (S (C 74 0) (C 8 1)) (C 92 2)) (C 24 3)) (C 38 4)) (C 6 5)) (C 24 6)) (C 265 7)) (C 56 8)) (C 50 9)) (C 3 10)) (C 25 13)
abbrev qIs:=A (S (A (A (S (A (S (A (A (S (S (C 21 0) (C 4 1)) (C 24 2)) (C 4 3)) (C 11 4)) (C 4 6)) (C 74 7)) (C 8 8)) (C 8 9)) (C 3 25)) jSG) (C 4 13)
abbrev qHl:=A (S (A (A (S (A (S (S (A (A (S (S (C 38 0) (C 6 1)) (C 44 2)) (C 10 3)) (C 22 4)) (C 4 5)) (C 10 6)) (C 131 7)) (C 15 8)) (C 8 9)) (C 6 25)) (C 1 10)) (C 4 13)
abbrev qIt:=A (A (S (A (A (S (A (S (A (A (A (S (S (C 3 0) (C 1 1)) (C 4 2)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 18 7)) (C 7 8)) (C 2 9)) (C 2 25)) (C 1 10)) (C 5 11)) (C 1 13)
abbrev qIu:=A (A (S (A (A (S (A (S (S (A (A (S (S (C 67 0) (C 11 1)) (C 77 2)) (C 18 3)) (C 38 4)) (C 8 5)) (C 18 6)) (C 234 7)) (C 54 8)) (C 10 9)) (C 12 25)) (C 1 10)) (C 58 11)) (C 5 13)
abbrev qIv:=B 96 (L (Q qIt)) (L (Q qIu))
abbrev qHm:=A (A (A (S (A (S (S (A (A (S (S (C 70 0) (C 13 1)) (C 76 2)) (C 19 3)) (C 38 4)) (C 11 5)) (C 19 6)) (C 242 7)) (C 31 8)) (C 4 9)) (C 12 25)) (C 2 13)
abbrev qHn:=O (Q (S (A jSD (C 3 7)) (V 17))) (O qHK (Q (S (S (S (A (A (C 2 16) jSY) jSW) jSL) (V 22)) (V 17))))
abbrev qHo:=L (O (Q (D 8)) (O (Q (A jSN jSD)) (Q qIb)))
abbrev qGH:=A (V 2) (C 3 10)
abbrev qIw:=O (Q (S jSN qGH)) (Q (S qGH jSA))
abbrev jSu:=S jST (C 3 32)
abbrev qGI:=S (A (A jSF jSL) jSG) jSr
abbrev qIx:=O (Q (S jSe qGI)) (Q (S qGI jSA))
abbrev qIy:=O (Q (S jSe jSP)) (Q (S jSP jSA))
abbrev qHp:=L (O (Q (S jSA (V 4))) (Q (S (V 4) jSB)))
abbrev qHq:=L (O (Q (S jSA (V 7))) qHj)
abbrev jSU:=S (A (V 2) jSM) jSH
abbrev qIz:=O (Q (S jSB jSU)) (Q (S jSU jSE))
abbrev qGJ:=S jSF (C 2 25)
abbrev qIA:=O (Q (S jSJ qGJ)) (Q (S qGJ jSA))
abbrev qIB:=O (Q (S jSA (S jSF (C 4 23)))) (Q (S (S jSF (C 4 23)) jSE))
abbrev qIC:=O (Q (S jSA qGH)) (Q (S qGH jSB))
abbrev qID:=O (Q (S jSA qGj)) qGW
abbrev qIE:=O (Q (S jSA jSP)) (Q (S jSP (K 4)))
abbrev qGK:=A jSH jSX
abbrev qIF:=O (Q (S jSN qGK)) (Q (S qGK jSA))
abbrev qGL:=S jSS jSr
abbrev qIG:=O (Q (S jSJ qGL)) (Q (S qGL jSA))
abbrev qIH:=O (Q (S jSN (S (C 2 1) (C 3 0)))) (Q (S (S (C 2 1) (C 3 0)) jSA))
abbrev qII:=O (Q (S jSA qGI)) (Q (S qGI (K 4)))
abbrev qHr:=L (O (Q (S jSA (A jSF jSM))) (Q (S (A jSF jSM) jSB)))
abbrev qHs:=L (O (Q (S jSA (S jSs jSr))) (Q (S (S jSs jSr) jSE)))
abbrev qIJ:=B 93 (L (Q qIr)) (L (Q qIs))
abbrev jSl:=S (S jSX (V 9)) (V 26)
abbrev qtZ:=S (V 2) (C 3 14)
abbrev qIK:=O (Q (S jSA qtZ)) (Q (S qtZ jSB))
abbrev qu0:=S (S (V 18) (C 4 23)) (V 27)
abbrev qIL:=O (Q (S jSJ qu0)) (Q (S qu0 jSA))
abbrev qGM:=S (S jSF (C 2 6)) jSx
abbrev qIM:=O (Q (S jSA qu0)) (Q (S qu0 jSE))
abbrev qu2:=A (S jSL (C 2 1)) (C 6 25)
abbrev qIN:=A (A jSF jSL) (C 2 12)
abbrev qIO:=S (S (A (V 5) jSM) (V 27)) (V 6)
abbrev jHA:=B 72 (B 36 (B 18 (B 9 (B 4 (B 2 (B 1 jSm jSv) (B 3 qFX jSZ)) (B 6 (B 5 jSn quk) qHF)) (B 13 (B 11 (B 10 jSo jSa) (B 12 jSp jSb)) (B 15 (B 14 jSc quG) qHG))) (B 27 (B 22 (B 20 (B 19 jSw quH) (B 21 jSi jS0)) (B 24 qHH qHJ)) (B 31 (B 29 (B 28 jSk (L quM)) (B 30 quT jSd)) (B 33 (B 32 (L qGR) (L qv1)) (B 34 (L qBk) (B 35 qFb qFc)))))) (B 54 (B 45 (B 40 (B 38 (B 37 qFd qFe) (B 39 qGf qFf)) (B 42 (B 41 qFg (L qFh)) (B 43 (L qFi) (B 44 qGT qFj)))) (B 49 (B 47 (B 46 qFk qFl) (B 48 qFm (L qFn))) (B 51 (B 50 (L qFo) (L qFp)) (B 52 (L qGg) (B 53 (L qFq) (L qGU)))))) (B 63 (B 58 (B 56 (B 55 (L qFs) (L qFt)) (B 57 (L qGV) (L qFu))) (B 60 (B 59 (L qFv) (L qFw)) (B 61 qGh (B 62 (L qGi) (L jS1))))) (B 67 (B 65 (B 64 (L jS2) (L qFy)) (B 66 (L qGX) (L qGk))) (B 69 (B 68 (L qGY) (L qFz)) (B 70 (L qFA) (B 71 (L qGn) (L qGo)))))))) (B 108 (B 90 (B 81 (B 76 (B 74 (B 73 (L qHa) (L qGp)) (B 75 (L qHb) (L qHc))) (B 78 (B 77 (L qFB) (L qGr)) (B 79 (L qGs) (B 80 (L qFC) (L qFD))))) (B 85 (B 83 (B 82 jSm jS3) (B 84 jSZ jSf)) (B 87 (B 86 jSo jSa) (B 88 jSp (B 89 jSb jSc))))) (B 99 (B 94 (B 92 (B 91 jS4 jS5) (B 93 qGt jSh)) (B 96 (B 95 jS6 jS7) (B 97 jS8 (B 98 (L (Q (V 2))) jSt)))) (B 103 (B 101 (B 100 jSk qGu) (B 102 jSz jSq)) (B 105 (B 104 jSd (L qGv)) (B 106 (L qGw) (B 107 jS0 jSw)))))) (B 126 (B 117 (B 112 (B 110 (B 109 (L qGx) (L qHQ)) (B 111 jSn qFE)) (B 114 (B 113 jS9 (L qFF)) (B 115 (L qtS) (B 116 (L qtT) (L qtU))))) (B 121 (B 119 (B 118 (L qGy) (L qtV)) (B 120 (L qFG) (L qtW))) (B 123 (B 122 jSj (L qtX)) (B 124 qtY (B 125 jSv qFH))))) (B 135 (B 130 (B 128 (B 127 qGz (L (Q qFI))) (B 129 qFJ (L qHd))) (B 132 (B 131 (L (Q qHV)) qFK) (B 133 (L qGA) (B 134 (L qHW) (L qHX))))) (B 139 (B 137 (B 136 (L (T (A (A (A (A (S (A (A (S (C 3 0) (C 4 2)) (C 3 3)) (C 3 4)) (C 3 6)) (C 14 7)) (C 3 25)) (C 2 12)) (C 1 30)) jSA)) (L qGB)) (B 138 (L (O qGq (Q (S jSC jSR)))) (L qFL))) (B 141 (B 140 (L (O (Q (S jSN (A jSI jSM))) (Q (S (A jSI jSM) jSA)))) qHe) (B 142 qHf (B 143 (L (O qHg (Q (S jSC (K 32))))) (L qGC))))))))
abbrev jHB:=B 45 (B 22 (B 11 (B 5 (B 2 (B 1 jSm qFX) (B 3 jSZ (B 4 jSn quk))) (B 8 (B 6 qFZ (B 7 qGa jSf)) (B 9 jSo (B 10 jSa jSp)))) (B 16 (B 13 (B 12 jSb jSc) (B 14 quG (B 15 jSh jSq))) (B 19 (B 17 quH (B 18 jSi jSj)) (B 20 jSt (B 21 jSk (L quM)))))) (B 33 (B 27 (B 24 (B 23 quT jSd) (B 25 (L qv1) (B 26 (L qBk) qFb))) (B 30 (B 28 qFc (B 29 qFd qGD)) (B 31 qFe (B 32 qFf qFg)))) (B 39 (B 36 (B 34 (L qFh) (B 35 (L qFi) qFj)) (B 37 qFk (B 38 qFl qFm))) (B 42 (B 40 (L qFn) (B 41 (L qFo) (L qFp))) (B 43 (L qFq) (B 44 (L qFs) (L qFt))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L qFu) (L qFv)) (B 48 (L qFw) (B 49 (L jS1) (L jS2)))) (B 53 (B 51 (L qFy) (B 52 (L qFz) (L qFA))) (B 54 (L qFB) (B 55 (L qFC) (L qFD))))) (B 62 (B 59 (B 57 jS3 (B 58 jSZ jSf)) (B 60 jSa (B 61 jSb jSc))) (B 65 (B 63 jS4 (B 64 jS5 jSh)) (B 66 jS6 (B 67 jS7 jS8))))) (B 79 (B 73 (B 70 (B 69 jSi (L qGE)) (B 71 jSd (B 72 jS9 (L qtS)))) (B 76 (B 74 (L qtT) (B 75 (L qtU) (L qtV))) (B 77 (L qGF) (B 78 (L qtW) jSj)))) (B 85 (B 82 (B 80 (L qtX) (B 81 qtY qFJ)) (B 83 qFK (B 84 (L qGA) (L (Q (S (A jSK jSE) jSC)))))) (B 88 (B 86 (L (Q jSK)) (B 87 qHY (L qHh))) (B 89 (L qGB) (B 90 (L qGC) (L qFL)))))))
abbrev jHC:=B 56 (B 28 (B 14 (B 7 (B 3 qHZ (B 5 (B 4 jSZ jSn) (B 6 quk qFZ))) (B 10 (B 8 qGa (B 9 jSf jSo)) (B 12 (B 11 jSa jSp) (B 13 jSb jSc)))) (B 21 (B 17 (B 15 quG (B 16 jSh jSq)) (B 19 (B 18 quH jSi) (B 20 jSj jSt))) (B 24 (B 22 jSk (B 23 (L quM) quT)) (B 26 (B 25 jSd (L qv1)) (B 27 (L qBk) qFb))))) (B 42 (B 35 (B 31 (B 29 qFc (B 30 qFd qGD)) (B 33 (B 32 qFe qGf) (B 34 qFf qFg))) (B 38 (B 36 (L qFh) (B 37 (L qFi) qFj)) (B 40 (B 39 qFk qFl) (B 41 qFm (L qFn))))) (B 49 (B 45 (B 43 (L qFo) (B 44 (L qFp) (L qGg))) (B 47 (B 46 (L qFq) (L qFs)) (B 48 (L qFt) (L qFu)))) (B 52 (B 50 (L qFv) (B 51 (L qFw) qGh)) (B 54 (B 53 (L jS1) (L jS2)) (B 55 (L qFy) (L qGk))))))) (B 84 (B 70 (B 63 (B 59 (B 57 (L qFz) (B 58 (L qFA) (L qGn))) (B 61 (B 60 (L qGo) (L qGp)) (B 62 (L qFB) (L qGr)))) (B 66 (B 64 (L qGs) (B 65 (L qFC) (L qFD))) (B 68 (B 67 jSm jS3) (B 69 jSZ jSf)))) (B 77 (B 73 (B 71 jSa (B 72 jSb jSc)) (B 75 (B 74 jS4 jS5) (B 76 jSh jS6))) (B 80 (B 78 jS7 (B 79 jS8 jSi)) (B 82 (B 81 jSk jSq) (B 83 (L qGE) jSd))))) (B 98 (B 91 (B 87 (B 85 qFE (B 86 jS9 (L qFF))) (B 89 (B 88 (L qtS) (L qtT)) (B 90 (L qtU) (L qtV)))) (B 94 (B 92 (L qGF) (B 93 (L qFG) (L qtW))) (B 96 (B 95 jSj (L qtX)) (B 97 qtY qFH)))) (B 105 (B 101 (B 99 qFJ (B 100 (L qHd) qFK)) (B 103 (B 102 (L qGA) (L (Q (S (A jSK (K 4)) jSC)))) (B 104 (L (Q jSK)) qHY))) (B 108 (B 106 (L (O (Q (S jSA jSK)) (Q (S jSK (K 8))))) (B 107 (L qHh) (L qGB))) (B 110 (B 109 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L qGC)) (B 111 (L (O qGq (Q (S jSC (K 4))))) (L qFL)))))))
abbrev jHD:=B 99 (B 49 qIe (B 74 (B 61 qIg (B 67 (B 64 qIh qIi) (B 70 qIj (B 72 (B 71 qHk (L qGi)) (B 73 (L jS1) (L jS2)))))) (B 86 (B 80 (B 77 qIk qIl) (B 83 qIm qIn)) (B 92 (B 89 qIp qIq) (B 95 (B 93 (L (Q qIr)) (B 94 (L (Q qIs)) (L (Q qHl)))) (B 97 qIv (B 98 (L (Q qHm)) jSm))))))) (B 149 (B 124 (B 111 (B 105 (B 102 (B 100 jS3 (B 101 jSZ jSf)) (B 103 jSo (B 104 jSa jSp))) (B 108 (B 106 jSb (B 107 jSc jS4)) (B 109 jS5 (B 110 qGt jSh)))) (B 117 (B 114 (B 112 jS6 (B 113 jS7 jS8)) (B 115 jSi (B 116 jSt jSk))) (B 120 (B 118 qGu (B 119 (L qHn) jSz)) (B 122 (B 121 jSq jSd) (B 123 (L qGv) (L qGw)))))) (B 136 (B 130 (B 127 (B 125 jS0 (B 126 jSw (L qGx))) (B 128 (L qHQ) (B 129 jSn qFE))) (B 133 (B 131 jS9 (B 132 (L qFF) (L qtS))) (B 134 (L qtT) (B 135 (L qtU) (L qGy))))) (B 142 (B 139 (B 137 (L qtV) (B 138 (L qGF) (L qFG))) (B 140 (L qtW) (B 141 jSj (L qtX)))) (B 145 (B 143 qtY (B 144 jSv qFH)) (B 147 (B 146 qHo qGz) (B 148 qFJ (L qHd))))))) (B 174 (B 161 (B 155 (B 152 (B 150 qFK (B 151 (L qGA) (L qHW))) (B 153 (L qHX) (B 154 (L (Q (S jSC jSK))) (L (Q (S (A jSK (K 8)) jSC)))))) (B 158 (B 156 (L (Q jSK)) (B 157 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 1089 0) (C 265 1)) (C 1086 2)) (C 269 3)) (C 618 4)) (C 155 5)) (C 269 6)) (C 3789 7)) (C 431 8)) (C 166 9)) (C 137 25)) (C 71 10)) (C 3 11)) (C 83 13)) (C 68 32)) jSA)) (L qHh))) (B 159 (L qGB) (B 160 (L (O (Q (S jSA jSK)) (Q (S jSK jSR)))) (L qIw))))) (B 167 (B 164 (B 162 (L (O qHg (Q (S jSC (K 24))))) (B 163 (L (O (Q (S (K 64) jST)) (Q (S jST (K 128))))) (L (O (Q (S jSR jSu)) (Q (S jSu (K 32))))))) (B 165 (L (O (Q (S (K 32) jSK)) (Q (S jSK (K 48))))) (B 166 (L (O (Q (S jSA jSu)) (Q (S jSu jSR)))) (L (O (Q (S (K 128) jST)) (Q (S jST (K 192)))))))) (B 170 (B 168 (L (O (Q (S (K 48) jSK)) (Q (S jSK (K 64))))) (B 169 (L (O (Q (S (K 192) jST)) (Q (S jST (K 256))))) (L (O (Q (S (K 80) jSC)) (Q (S jSC (K 88))))))) (B 172 (B 171 (L (O (Q (S (K 256) jST)) (Q (S jST (K 320))))) (L (O (Q (S (N jSR) jSu)) (Q (S jSu jSA))))) (B 173 (L (O (Q (S jSR jSK)) (Q (S jSK (K 32))))) (L (O (Q (S (K 48) jSC)) (Q (S jSC (K 56)))))))))) (B 186 (B 180 (B 177 (B 175 (L (O (Q (S (K 64) jSK)) (Q (S jSK (K 80))))) (B 176 (L (O (Q (S (N (K 32)) jSu)) (Q (S jSu (N jSR))))) (L qIx))) (B 178 (L qFL) (B 179 (L (O (Q (S (N (K 8)) (S jST (C 3 23)))) (Q (S (S jST (C 3 23)) jSA)))) (L qIy)))) (B 183 (B 181 qHe (B 182 qHp qHq)) (B 184 (L qIz) (B 185 qHf (L qIA))))) (B 192 (B 189 (B 187 (L qIB) (B 188 (L qIC) (L qID))) (B 190 (L qIE) (B 191 (L qIF) (L (O (Q (S jSA (A jSs jSG))) (Q (S (A jSs jSG) jSE))))))) (B 195 (B 193 (L qIG) (B 194 (L qIH) (L qII))) (B 197 (B 196 qHr (L (O qGq (Q (S jSC (K 8)))))) (B 198 qHs (L (O (Q (S jSA (V 8))) (Q (S (V 8) jSB)))))))))))
abbrev jHE:=B 98 (B 49 qIe (B 73 (B 61 qIg (B 67 (B 64 qIh qIi) (B 70 qIj (B 71 qHk (B 72 (L qGi) (L jS1)))))) (B 85 (B 79 (B 76 (B 74 (L jS2) (B 75 (L qFy) (L qGX))) (B 77 (L qGk) (B 78 (L qGY) (L qFz)))) (B 82 (B 80 (L qFA) (B 81 (L qGn) (L qGo))) (B 83 (L qHa) (B 84 (L qGp) (L qHb))))) (B 91 (B 88 (B 86 (L qHc) (B 87 (L qFB) qIo)) (B 89 (L qGr) (B 90 (L qGs) (L qFC)))) (B 94 (B 92 (L qFD) qIJ) (B 96 (B 95 (L (Q qHl)) (L (Q qIt))) (B 97 (L (Q qIu)) (L (Q qHm))))))))) (B 147 (B 122 (B 110 (B 104 (B 101 (B 99 jSm (B 100 jS3 jSZ)) (B 102 jSf (B 103 jSo jSa))) (B 107 (B 105 jSp (B 106 jSb jSc)) (B 108 jS4 (B 109 jS5 qGt)))) (B 116 (B 113 (B 111 jSh (B 112 jS6 jS7)) (B 114 jS8 (B 115 jSi (L (Q (V 2)))))) (B 119 (B 117 jSt (B 118 jSk qGu)) (B 120 (L qHn) (B 121 jSz jSq))))) (B 134 (B 128 (B 125 (B 123 (L qGE) (B 124 jSd (L qGv))) (B 126 (L qGw) (B 127 jSw (L qGx)))) (B 131 (B 129 jSn (B 130 qFE jS9)) (B 132 (L qFF) (B 133 (L qtS) (L qtT))))) (B 140 (B 137 (B 135 (L qtU) (B 136 (L qGy) (L qtV))) (B 138 (L qFG) (B 139 (L qtW) jSj))) (B 143 (B 141 (L qtX) (B 142 qtY jSv)) (B 145 (B 144 qFH qHo) (B 146 qGz (L (Q qFI)))))))) (B 171 (B 159 (B 153 (B 150 (B 148 qFJ (B 149 (L (Q (S jSR (V 31)))) (L (Q qHV)))) (B 151 qFK (B 152 (L (O (Q (S (V 30) jSA)) (Q (A (S (N jSR) jSH) jSM)))) (L (O (Q (S (V 30) (K 32))) (Q (A (S jSR jSH) jSM))))))) (B 156 (B 154 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 597 0) (C 107 1)) (C 607 2)) (C 159 3)) (C 307 4)) (C 85 5)) (C 159 6)) (C 2076 7)) (C 290 8)) (C 38 9)) (C 99 25)) (C 1 10)) (C 45 12)) (C 19 13)) (C 20 30)) jSA)) (B 155 (L qIw) (L (O (Q (S (K 4) jSC)) (Q (S jSC (K 6))))))) (B 157 qHp (B 158 (L qIC) (L qID))))) (B 165 (B 162 (B 160 (L qIE) (B 161 (L qIF) (L qIA))) (B 163 (L qIB) (B 164 (L (O (Q (S jSA qGJ)) (Q (S qGJ jSE)))) (L (O (Q (S jSA (V 13))) (Q (S (V 13) jSB))))))) (B 168 (B 166 (L (O (Q (S jSA qGK)) (Q (S qGK jSB)))) (B 167 qHf (L (O (Q (S jSJ jSl)) (Q (S jSl jSA)))))) (B 169 (L (O (Q (S jSA qGL)) (Q (S qGL jSE)))) (B 170 qHs (L (O (Q (S jSE jSC)) (Q (S jSC (K 4)))))))))) (B 183 (B 177 (B 174 (B 172 (L (O (Q (S jSA jSl)) (Q (S jSl jSE)))) (B 173 (L qGC) (L qIK))) (B 175 (L qIL) (B 176 (L (O (Q (S jSe qGM)) (Q (S qGM jSA)))) (L qIM)))) (B 180 (B 178 (L (O (Q (S jSJ jSH)) (Q (S jSH jSN)))) (B 179 (L (O (Q (S (K 4) jSP)) (Q (S jSP (K 8))))) qHq)) (B 181 (L (O (Q (S jSB (V 4))) (Q (S (V 4) jSE)))) (B 182 (L (O (Q (S jSA (S (C 4 2) (C 3 0)))) (Q (S (S (C 4 2) (C 3 0)) jSB)))) (L qIz))))) (B 189 (B 186 (B 184 (L qFL) (B 185 qHe (L qIG))) (B 187 (L qII) (B 188 (L (O (Q (S jSA (S jSL jSD))) (Q (S (S jSL jSD) jSB)))) qHr))) (B 192 (B 190 (L (O (Q (S jSe qu2)) (Q (S qu2 jSJ)))) (B 191 (L qIH) (L qIx))) (B 194 (B 193 (L qIy) (L (O (Q (S jSE jSl)) (Q (S jSl (K 4)))))) (B 195 (L (O (Q (S jSA qu2)) (Q (S qu2 jSE)))) (L (O (Q (S jSJ qu2)) (Q (S qu2 jSA)))))))))))
abbrev jHF:=B 92 (B 46 (B 23 (B 11 (B 5 (B 2 (B 1 jSm jSv) (B 3 qFX (B 4 jSZ jSn))) (B 8 (B 6 quk (B 7 qFZ qGa)) (B 9 jSf (B 10 jSo jSa)))) (B 17 (B 14 (B 12 jSp (B 13 jSb jSc)) (B 15 quG (B 16 jSh jSz))) (B 20 (B 18 jSq (B 19 jSw quH)) (B 21 jSi (B 22 jS0 jSj))))) (B 34 (B 28 (B 25 (B 24 (L (Q (A (D 4) (V 25)))) (L (Q (A (V 4) (V 25))))) (B 26 (L qHI) (B 27 jSt (L qIa)))) (B 31 (B 29 jSk (B 30 (L quM) quT)) (B 32 jSd (B 33 qIc qId)))) (B 40 (B 37 (B 35 (L qGR) (B 36 (L qv1) (L qBk))) (B 38 qFb (B 39 qFc qFd))) (B 43 (B 41 qGD (B 42 qFe qGf)) (B 44 qFf (B 45 qFg (L qFh))))))) (B 69 (B 57 (B 51 (B 48 (B 47 (L qFi) (L (Q qGG))) (B 49 (L (Q (A qGG jSQ))) (B 50 qGT qFj))) (B 54 (B 52 qFk (B 53 (L (Q (A qHi (V 26)))) qFl)) (B 55 qFm (B 56 (L qIf) (L qFn))))) (B 63 (B 60 (B 58 (L qFo) (B 59 (L qFp) (L qGg))) (B 61 (L qFq) (B 62 (L qGU) (L qFs)))) (B 66 (B 64 (L qFt) (B 65 (L qGV) (L qFu))) (B 67 (L qFv) (B 68 (L qFw) qGh))))) (B 80 (B 74 (B 71 (B 70 (L (Q (S jSB (V 8)))) qHk) (B 72 (L qGi) (B 73 (L jS1) (L jS2)))) (B 77 qIk qIl)) (B 86 (B 83 qIm qIn) (B 89 qIp qIq))))) (B 138 (B 115 (B 103 (B 97 (B 94 qIJ (B 95 (L (Q qHl)) qIv)) (B 100 (B 98 (L (Q qHm)) (B 99 jSm jS3)) (B 101 jSZ (B 102 jSf jSo)))) (B 109 (B 106 (B 104 jSa (B 105 jSp jSb)) (B 107 jSc (B 108 jS4 jS5))) (B 112 (B 110 qGt (B 111 jSh jS6)) (B 113 jS7 (B 114 jS8 jSi))))) (B 126 (B 120 (B 117 (B 116 (L (Q (V 2))) jSt) (B 118 jSk (B 119 qGu (L qHn)))) (B 123 (B 121 jSz (B 122 jSq (L qGE))) (B 124 jSd (B 125 (L qGv) (L qGw))))) (B 132 (B 129 (B 127 jS0 (B 128 jSw (L qGx))) (B 130 jSn (B 131 qFE jS9))) (B 135 (B 133 (L qFF) (B 134 (L qtS) (L qtT))) (B 136 (L qtU) (B 137 (L qGy) (L qtV))))))) (B 161 (B 149 (B 143 (B 140 (B 139 (L qGF) (L qFG)) (B 141 (L qtW) (B 142 jSj (L qtX)))) (B 146 (B 144 qtY (B 145 jSv qFH)) (B 147 qHo (B 148 qGz (L (Q qFI)))))) (B 155 (B 152 (B 150 (L (T (A (S (A (A (S (A (S (S (A (A (S (S (C 14293454964 0) (C 2250752174 1)) (C 17382068852 2)) (C 4456381378 3)) (C 8691034426 4)) (C 1992819472 5)) (C 4456381378 6)) (C 50321516179 7)) (C 7066027454 8)) (C 640372456 9)) (C 4065023026 25)) (C 148966949 10)) (C 320186228 13)) jSA)) (B 151 (L (O (Q (S jSA jSy)) (Q (S jSy (K 64))))) (L (O (Q (S jSA jSU)) (Q (S jSU jSB)))))) (B 153 (L qIL) (B 154 (L qIM) (L (O (Q (S jSA qIN)) (Q (S qIN (K 4)))))))) (B 158 (B 156 (L (O (Q (S jSA jSH)) (Q (S jSH jSB)))) (B 157 (L qIK) (L (O (Q (S jSe qu0)) (Q (S qu0 jSJ)))))) (B 159 (L (O (Q (S (N (K 6)) jSU)) (Q (S jSU (N (K 5)))))) (B 160 qHq (L (O (Q (S (K 12) jSC)) (Q (S jSC (K 14)))))))))) (B 173 (B 167 (B 164 (B 162 qHr (B 163 (L (O (Q (S jSN qtZ)) (Q (S qtZ jSA)))) (L (O (Q (S (N (K 5)) jSU)) (Q (S jSU jSe)))))) (B 165 (L (O (Q (S (K 14) jSC)) (Q (S jSC jSR)))) (B 166 (L (O (Q (S jSJ qtZ)) (Q (S qtZ jSN)))) (L (O (Q (S jSe jSU)) (Q (S jSU (N (K 3))))))))) (B 170 (B 168 (L (O (Q (S jSR jSP)) (Q (S jSP (K 20))))) (B 169 (L (O (Q (S (K 64) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 20) jSP)) (Q (S jSP (K 24))))))) (B 171 (L (O (Q (S (N (K 3)) jSU)) (Q (S jSU jSJ)))) (B 172 (L (O qHg (Q (S jSC (K 18))))) (L (O (Q (S jSJ jSU)) (Q (S jSU jSN)))))))) (B 179 (B 176 (B 174 (L (O (Q (S (K 8) jSP)) (Q (S jSP (K 12))))) (B 175 (L (O (Q (S (K 12) jSP)) (Q (S jSP jSR)))) (L (O (Q (S (K 4) (S qGM jSV))) (Q (S (S qGM jSV) (K 8))))))) (B 177 (L (O (Q (S jSN (A qun jSG))) (Q (S (A qun jSG) jSA)))) (B 178 qHs (L (O (Q (S (K 18) jSC)) (Q (S jSC (K 20)))))))) (B 182 (B 180 qHp (B 181 (L (O (Q (S jSA qIO)) (Q (S qIO jSE)))) (L (O (Q (S jSN jSQ)) (Q (S jSQ jSA)))))) (B 183 (L (O (Q (S (K 6) jSl)) (Q (S jSl (K 8))))) (B 184 (L (O (Q (S (K 4) jSl)) (Q (S jSl (K 6))))) (L (O (Q (S jSA jSQ)) (Q (S jSQ jSB)))))))))))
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
abbrev mT:=jI 4859162
abbrev mV:=jI 5269143
abbrev mX:=jI 4597396
abbrev mY:=jI 5133973
abbrev mZ:=jI 4859034
abbrev mAA:=jI 5269141
abbrev mAB:=jI 534159
abbrev mAC:=jI 5944981
abbrev mAD:=jI 657172
abbrev mAE:=Proof.sum 14 8
abbrev mAF:=jI 1746586
abbrev mAG:=jI 2422423
abbrev mAH:=jI 263816
abbrev mAI:=jI 264074
abbrev mAJ:=jI 398990
abbrev mAK:=jI 399241
abbrev mAL:=jI 4859544
abbrev mAM:=jI 4998805
abbrev mAN:=jI 5269142
abbrev mAO:=jI 2282908
abbrev mAP:=jI 2827927
abbrev mAQ:=jI 398988
abbrev mAR:=jI 4597395
abbrev mAS:=jI 4859031
abbrev mAT:=jI 525968
abbrev mAU:=jI 5809813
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
abbrev mAq:=jI 4462229
abbrev mAr:=jI 4593303
abbrev mAs:=jI 4723862
abbrev mAt:=jI 4724119
abbrev mAu:=jI 4724502
abbrev mAv:=jI 4859287
abbrev mAw:=jI 4859418
abbrev mAx:=jI 5137815
abbrev mAy:=jI 525964
abbrev mAz:=jI 5269138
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
abbrev mBj:=jI 4596625
abbrev mBk:=jI 4728217
abbrev mBl:=jI 4732565
abbrev mBm:=jI 4863385
abbrev mBn:=jI 4867733
abbrev mBo:=jI 4871828
abbrev mBp:=jI 4871829
abbrev mBq:=jI 4994712
abbrev mBr:=jI 4998295
abbrev mBs:=jI 4998426
abbrev mBt:=jI 4998808
abbrev mBu:=jI 5142165
abbrev mBv:=jI 525966
abbrev mBw:=jI 5273237
abbrev mBx:=jI 530063
abbrev mBy:=jI 533905
abbrev mBz:=jI 534160
abbrev mB0:=jI 5403799
abbrev mB1:=jI 5404307
abbrev mB2:=jI 5404310
abbrev mB3:=jI 5539224
abbrev mB4:=jI 5674645
abbrev mB5:=jI 5674648
abbrev mB6:=jI 5944984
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
abbrev mDN:=jI 3909146
abbrev mDO:=jI 4331156
abbrev mDP:=jI 4593048
abbrev mDQ:=jI 4597138
abbrev mDR:=jI 4597142
abbrev mDS:=jI 4723863
abbrev mDT:=jI 4723992
abbrev mDU:=jI 4724118
abbrev mDV:=jI 4728468
abbrev mDW:=jI 4736660
abbrev mDX:=jI 4859419
abbrev mDY:=jI 4859545
abbrev mDZ:=jI 4863641
abbrev mDa:=jI 4994458
abbrev mDb:=jI 4998552
abbrev mDc:=jI 4998554
abbrev mDd:=jI 4998806
abbrev mDe:=jI 4998807
abbrev mDf:=jI 5138069
abbrev mDg:=jI 5138071
abbrev mDh:=jI 5268887
abbrev mDi:=jI 5403930
abbrev mDj:=jI 5404311
abbrev mDk:=jI 5538970
abbrev mDl:=jI 5674390
abbrev mDm:=jI 5678490
abbrev mDo:=jI 5945112
abbrev mDp:=jI 5949075
abbrev mDq:=jI 6076056
abbrev mDr:=jI 6215319
end ProximityPrize.SubmissionBinaryLower.ubP
