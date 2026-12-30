import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubP
open Int.Internal.Linear
open Lean (RArray)
abbrev A4w:ℤ:=1208925819614629174706176
abbrev Vec:=ℕ ->ℤ
abbrev BmJ:=Vec ->ℤ
def D19 (x:Vec):Vec:=fun i=>x (i+1)
inductive ALE:ℤ ->ℤ ->BmJ ->Prop
 | done {r:ℤ} (h:0<=r):ALE 0 r (fun _=>0)
 | put {p r:ℤ} {f:BmJ} (a:ℤ) (ha: |a| <=r) (h:ALE p r f):
   ALE (a+A4w*p) r (fun x=>a*x 0+f (D19 x))
theorem ALE.nonnegative {p r f} (u:ALE p r f):0<=r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact (abs_nonneg _).trans ha
theorem ALE.weaken {p r s f} (u:ALE p r f) (h:r<=s):ALE p s f:=by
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
   have z:a=0/\ p=0:=by unfold A4w at*;omega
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
   have a:=ALE.put 1 (show |(1:ℤ)| <=1 by decide) (.done (by decide))
   simpa [Agv,coeff] using a
 | succ i ih=>
   have a:=ALE.put 0 (show |(0:ℤ)| <=(coeff i).rad by simp [coeff]) ih
   simpa [Agv,coeff,D19,pow_succ',A4w] using a
theorem Bo3 (n:ℤ):Agv (atom n) (fun x=>n*x 0):=by
 have h:=ALE.put n le_rfl (.done (abs_nonneg _))
 simpa [Agv,atom] using h
theorem BmQ {u v f g} (a:Agv u f) (b:Agv v g):
 Agv (diff u v) (fun x=>f x -g x):=by
 simpa [diff,Agv,sub_eq_add_neg] using a.total (b.scale (-1))
def encode:Expr ->Code
 | .num k=>atom k
 | .var i=>coeff (i+1)
 | .add a b=>inc (encode a) (encode b)
 | .sub a b=>diff (encode a) (encode b)
 | .neg a=>mul (-1) (encode a)
 | .mulL k a | .mulR a k=>mul k (encode a)
def eval:Expr ->BmJ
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
def seen (c:Context):Lh ->Prop
 | .le a b=>a.denote c<=b.denote c
 | .lt a b=>a.denote c<b.denote c
 | .alt p q=>seen c p \/seen c q
 | .both p q=>seen c p/\ seen c q
def pick (s:Bool):Lh ->Lh
 | .alt p q=>bif s then q else p
 | p=>p
def project (s:Bool):Lh ->Lh
 | .both p q=>bif s then q else p
 | p=>p
def row:Lh ->Code
 | .le a b=>diff (encode a) (encode b)
 | .lt a b=>diff (inc (encode a) (atom 1)) (encode b)
 | _=>atom 0
def Can (c:Context) (q:Code):=∃ f,Agv q f/\ f (inputs c)<=0
theorem BDq (c:Context):Can c (atom 0):=
 ⟨_,Bo3 0,by simp⟩
abbrev AZV:=Nat ->Lh
def known (c:Context) (g:AZV):Prop:=∀ i,seen c (g i)
def follow (g:AZV) (i:Nat) (s:Bool):AZV:=
 fun j=>bif Nat.beq j i then pick s (g i) else g j
theorem choose {c:Context} {g:AZV} (h:known c g) (i:Nat):
  known c (follow g i false) \/known c (follow g i true):=by
 have step (s:Bool) (hs:seen c (pick s (g i))):known c (follow g i s):=by
  intro j
  by_cases e:j=i
  .simpa [follow,e] using hs
  .simpa [follow,e] using h j
 have split:seen c (pick false (g i)) \/seen c (pick true (g i)):=by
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
def uzV (x:Code):Bool:=
 decide (0<x.val) && decide (x.rad+x.val<A4w)
theorem AKg {c:Context} {x:Code} (p:Can c x) (b:uzV x):False:=by
 obtain ⟨f,a,u⟩:=p
 simp only [uzV,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=BmQ a (Bo3 x.val)
 have small:(diff x (atom x.val)).rad<A4w:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq:=d.zero small (sub_self _) (inputs c)
 simp only [inputs,mul_one,sub_eq_zero] at eq
 exact b.1.not_ge (eq ▸ u)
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
def uqs (initial g:AZV):AZV:=
 fun i=>bif Nat.ble 512 i then initial (i-512) else g i
theorem u1y {c:Context} {initial g:AZV}
 (h₀:known c initial) (h:known c g):
 known c (uqs initial g):=by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 .exact h i
 .exact h₀ (i-512)
noncomputable def valid (initial g:AZV):Proof ->Bool
 | .sum b n k=>uzV (CRW (uqs initial g) b n k)
 | .step i p q=>valid initial (follow g i false) p && valid initial (follow g i true) q
theorem impossible {c:Context} {initial g:AZV} (h₀:known c initial)
 (t:Proof) (h:known c g) (check:valid initial g t):False:=by
 induction t generalizing g with
 | sum b n k=>
   exact AKg (nonpos (u1y h₀ h) b n k) check
 | step i p q ih jh=>
   rw [valid,Bool.and_eq_true] at check
   exact (choose h i).elim (fun l=>ih l check.1) (fun r=>jh r check.2)
def present (c:Context):RArray Lh ->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\ present c b
theorem load {c:Context} {t:RArray Lh} (h:present c t):
 known c t.get:=by
 intro i
 induction t with
 | leaf f=>exact h
 | branch n a b l r=>
   change present c a/\ present c b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   .rw [<-RArray.get_eq_getImpl];exact l h.1
   .rw [<-RArray.get_eq_getImpl];exact r h.2
theorem OkI (c:Context) (t:RArray Lh) (p:Proof)
 (h:present c t) (cert:valid t.get t.get p):False:=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.FastSumHigh73
open Int.Internal.Linear
open Lean (RArray)
open ubP (Code Lh AZV Proof pick project follow uqs present)
def HsE:Int ->Int
 | .ofNat n=> .ofNat n
 | .negSucc n=> .ofNat (n+1)
theorem Iif (a:Int):HsE a= |a| :=by
 cases a with
 | ofNat n=>simp [HsE]
 | negSucc n=>
   show Int.ofNat (n+1)= |Int.negSucc n|
   rw [abs_of_neg (Int.negSucc_lt_zero n),Int.negSucc_eq,Int.ofNat_eq_coe]
   push_cast;ring
theorem AyQ (a b:Int):Int.add a b=a+b:=rfl
theorem AQ2 (a b:Int):Int.sub a b=a -b:=rfl
theorem hmul (a b:Int):Int.mul a b=a*b:=rfl
theorem Aum (a:Int):Int.neg a= -a:=rfl
theorem ATm:ubP.A4w=1208925819614629174706176:=rfl
def encode:Expr ->Code
 | .num k=>⟨k,HsE k⟩
 | .var i=>⟨Int.ofNat (1<<<(80*(i+1))),1⟩
 | .add a b=>⟨Int.add (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .sub a b=>⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .neg a=>⟨Int.neg (encode a).val,(encode a).rad⟩
 | .mulL k a | .mulR a k=>⟨Int.mul k (encode a).val,Int.mul (HsE k) (encode a).rad⟩
theorem encode_eq (e:Expr):encode e=ubP.encode e:=by
 induction e with
 | num k=>simp only [encode,ubP.encode,ubP.atom,Iif]
 | var i=>
   have h:(Int.ofNat (1<<<(80*(i+1))):Int)=(1208925819614629174706176:Int)^(i+1):=by
     rw [Nat.shiftLeft_eq,one_mul,Int.ofNat_eq_coe,Nat.cast_pow,pow_mul];norm_num
   simp only [encode,ubP.encode,ubP.coeff,ATm,h]
 | add a b iha ihb=>simp only [encode,ubP.encode,ubP.inc,iha,ihb,AyQ]
 | sub a b iha ihb=>simp only [encode,ubP.encode,ubP.diff,iha,ihb,AQ2,AyQ]
 | neg a ih=>
   simp only [encode,ubP.encode,ubP.mul,ih,Aum]
   congr 1<;>simp
 | mulL k a ih=>simp only [encode,ubP.encode,ubP.mul,ih,Iif,hmul]
 | mulR a k ih=>simp only [encode,ubP.encode,ubP.mul,ih,Iif,hmul]
theorem OfL (e:Expr):0<=(ubP.encode e).rad:=by
 induction e with
 | num k=>simp [ubP.encode,ubP.atom]
 | var i=>simp [ubP.encode,ubP.coeff]
 | add a b iha ihb=>simp only [ubP.encode,ubP.inc];omega
 | sub a b iha ihb=>simp only [ubP.encode,ubP.diff];omega
 | neg a ih=>simp only [ubP.encode,ubP.mul];simpa using ih
 | mulL k a ih=>simp only [ubP.encode,ubP.mul];exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih=>simp only [ubP.encode,ubP.mul];exact mul_nonneg (abs_nonneg _) ih
structure Acc where
 p:Nat
 n:Nat
 r:Nat
def toCode (x:Acc):Code:=⟨(x.p:Int) -x.n,x.r⟩
def ofCode (c:Code):Acc:=⟨c.val.toNat,(Int.neg c.val).toNat,c.rad.toNat⟩
def D83:Lh ->Code
 | .le a b=>⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .lt a b=>⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
              Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _=>⟨0,0⟩
def Dgf (f:Lh):Acc:=ofCode (D83 f)
theorem Ii8 (f:Lh):D83 f=ubP.row f:=by
 cases f with
 | le a b=>simp only [D83,ubP.row,ubP.diff,encode_eq,AQ2,AyQ]
 | lt a b=>
   simp only [D83,ubP.row,ubP.diff,ubP.inc,ubP.atom,encode_eq,AQ2,AyQ]
   simp
 | alt l r=>simp [D83,ubP.row,ubP.atom]
 | both l r=>simp [D83,ubP.row,ubP.atom]
def MpI (s:Bool):Lh ->Acc
 | .le a b=>Dgf (.le a b)
 | .lt a b=>Dgf (.lt a b)
 | .alt _ _=>⟨0,0,0⟩
 | .both p q=>bif s then Dgf q else Dgf p
def atN {α:Type} (g:Nat ->α) (a:Nat):α:=
 Nat.rec (motive:=fun _=>α) (g 0) (fun m _=>g (Nat.succ m)) a
def GkF (x:Acc) (a:Nat) (c:Acc):Acc:=
 ⟨Nat.add x.p (Nat.mul a c.p),Nat.add x.n (Nat.mul a c.n),Nat.add x.r (Nat.mul a c.r)⟩
theorem Ore (x:Acc) (a:Nat) (c:Acc):
  toCode (GkF x a c)=ubP.inc (ubP.mul (Int.ofNat a) (toCode c)) (toCode x):=by
 simp only [GkF,toCode,ubP.inc,ubP.mul,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq,
   Nat.abs_cast]
 congr 1<;>push_cast<;>ring
def IyJ (x:Acc):Bool:=Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 1208925819614629174706176 x.n)
theorem OXa (x:Acc) (h:IyJ x=true):ubP.uzV (toCode x)=true:=by
 simp only [IyJ,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
 show (decide (0<((x.p:Int) -x.n)) && decide ((x.r:Int)+((x.p:Int) -x.n)<ubP.A4w))=true
 rw [ATm]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 omega
def LqO (initial g:AZV) (a:Nat) (s:Bool):Acc:=
 bif Nat.ble 512 a then atN (fun j=>MpI s (initial j)) (a -512) else atN (fun j=>MpI s (g j)) a
def Oti (initial g:AZV) (a:Nat) (s:Bool):Acc:=
 bif s then LqO initial g a true else LqO initial g a false
def H9B (initial g:AZV) (bits n k:Nat):Acc:=
 Nat.rec (motive:=fun _=>Acc) ⟨0,0,0⟩ (fun i acc=>
   let z:=k>>>(i*bits)
   GkF acc ((z % (1<<<bits))/2048) (Oti initial g (z/2 % 1024) (Nat.beq (z%2) 1))) n
open ubP (Can Agv BDq seen)
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure AKO where
 neg:Bool
 mag:Nat
 rad:Nat
inductive AA2 where
 | atom (v:AKO)
 | alt (l r:AA2)
 | both (l r:AA2)
def B80:Nat:=1208925819614629174706176
def Ow3:Nat:=604462909807314587353088
def M80:Nat:=1208925819614629174706175
noncomputable def APR (e:Expr):N3:=
 @Expr.rec (fun _=>N3)
  (fun k=>@Int.casesOn (fun _=>N3) k
   (fun m=>⟨m,0,m⟩)
   (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩))
  (fun i=>⟨Nat.shiftLeft 1 (Nat.mul 80 (Nat.succ i)),0,1⟩)
  (fun _ _ a b=>@N3.casesOn (fun _=>N3) a fun ap an ar=>
   @N3.casesOn (fun _=>N3) b fun bp bn br=>
    ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)
  (fun _ _ a b=>@N3.casesOn (fun _=>N3) a fun ap an ar=>
   @N3.casesOn (fun _=>N3) b fun bp bn br=>
    ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
  (fun _ a=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨an,ap,ar⟩)
  (fun k _ a=>@Int.casesOn (fun _=>N3) k
   (fun m=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
   (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
  (fun _ k a=>@Int.casesOn (fun _=>N3) k
   (fun m=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
   (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩))
  e
def BTp (p n r:Nat):AKO:=
 @Bool.casesOn (fun _=>AKO) (Nat.ble n p)
  ⟨true,Nat.sub n p,r⟩
  ⟨false,Nat.sub p n,r⟩
noncomputable def DD3 (f:Lh):AA2:=
 @Lh.rec (fun _=>AA2)
  (fun a b=>
   @N3.casesOn (fun _=>AA2) (APR a) fun ap an ar=>
   @N3.casesOn (fun _=>AA2) (APR b) fun bp bn br=>
    .atom (BTp (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
  (fun a b=>
   @N3.casesOn (fun _=>AA2) (APR a) fun ap an ar=>
   @N3.casesOn (fun _=>AA2) (APR b) fun bp bn br=>
    .atom (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
  (fun _ _ l r=> .alt l r)
  (fun _ _ l r=> .both l r)
  f
noncomputable def CCx (t:RArray Lh):RArray AA2:=
 @RArray.rec Lh (fun _=>RArray AA2)
  (fun f=> .leaf (DD3 f))
  (fun mid _ _ l r=> .branch mid l r) t
noncomputable def Biw (t:RArray AA2) (i:Nat):AA2:=
 @RArray.rec AA2 (fun _=>AA2)
  (fun x=>x)
  (fun mid _ _ l r=>@Bool.casesOn (fun _=>AA2) (Nat.blt i mid) r l) t
noncomputable def AcZ (t:RArray AA2) (i:Nat):AA2:=
 @Nat.casesOn (fun _=>AA2) i (Biw t 0) (fun j=>Biw t (Nat.succ j))
noncomputable def A1I (t:RArray AA2) (i:Nat) (v:AA2):RArray AA2:=
 @RArray.rec AA2 (fun _=>RArray AA2)
  (fun _=> .leaf v)
  (fun mid a b l r=>@Bool.casesOn (fun _=>RArray AA2) (Nat.blt i mid)
   (.branch mid a r) (.branch mid l b)) t
def A4v (s:Bool) (ef:AA2):AA2:=
 @AA2.casesOn (fun _=>AA2) ef
  (fun v=> .atom v)
  (fun l r=>@Bool.casesOn (fun _=>AA2) s l r)
  (fun l r=> .both l r)
def BSD (s:Bool) (ef:AA2):AKO:=
 @AA2.casesOn (fun _=>AKO) ef
  (fun v=>v)
  (fun _ _=>⟨false,0,0⟩)
  (fun l r=>
   @Bool.casesOn (fun _=>AKO) s
    (@AA2.casesOn (fun _=>AKO) l (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩))
    (@AA2.casesOn (fun _=>AKO) r (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩)))
noncomputable def Dmi (init cur:RArray AA2) (j:Nat):AKO:=
 let s:=Nat.beq (Nat.land j 1) 1
 let idx:=Nat.land (Nat.shiftRight j 1) 511
 let ef:=AcZ (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur) idx
 BSD s ef
def HTp (p neg r:Nat):Bool:=
 Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg M80)
noncomputable def Fla (init cur:RArray AA2) (b mask:Nat):
  Nat ->Nat ->Nat ->Nat ->Nat ->Bool:=
 @Nat.rec (fun _=>Nat ->Nat ->Nat ->Nat ->Bool)
  (fun _ p neg r=>HTp p neg r)
  (fun _ ih rem p neg r=>
   let a:=Nat.shiftRight (Nat.land rem mask) 11
   @AKO.casesOn (fun _=>Bool) (Dmi init cur (Nat.land rem 2047)) fun vn vm vr=>
    @Bool.casesOn (fun _=>Bool) vn
     (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
def LFg (neg:Bool) (u v:Nat):Nat:=
 let sh:=Nat.mul 80 (Nat.add v 1)
 let borrow:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
 let d:=Nat.add (Nat.land (Nat.shiftRight u sh) M80) borrow
 @Bool.casesOn (fun _=>Nat) (Nat.beq d B80)
  (@Bool.casesOn (fun _=>Nat) (Nat.blt d Ow3)
   (Nat.add (Nat.shiftLeft (Nat.sub B80 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
   (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1)))
  0
def IcI (p neg:Nat) (rn:Bool) (rm v:Nat):Nat:=
 let GXm:=Nat.blt p neg
 let I6C:=@Bool.casesOn (fun _=>Nat) GXm (Nat.sub p neg) (Nat.sub neg p)
 let ta:=LFg GXm I6C v
 let tr:=LFg rn rm v
 let rmg:=Nat.shiftRight tr 1
 @Bool.casesOn (fun _=>Nat) (Nat.beq rmg 0)
  (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
   (Nat.div (Nat.shiftRight ta 1) rmg)
   0)
  0
def HU1 (k:Nat) (f:Nat ->Nat ->Bool):Bool:=
 @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land k 1) 0)
  (@Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land k 3) 1)
   (@Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land k 7) 3)
    (let bl:=Nat.land (Nat.shiftRight k 3) 127
     let rem:=Nat.shiftRight k 10
     f (Nat.land rem (Nat.sub (Nat.shiftLeft 1 bl) 1)) (Nat.shiftRight rem bl))
    (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
   (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
  (f 1 (Nat.shiftRight k 1))
def Epb (mode x:Nat):Nat:=
 let ev:=Nat.beq (Nat.land mode 1) 1
 let hi:=Nat.shiftRight mode 1
 @Bool.casesOn (fun _=>Nat) (Nat.beq hi 0)
  (@Bool.casesOn (fun _=>Nat) (Nat.beq hi 1)
   (@Bool.casesOn (fun _=>Nat) ev x (Nat.add (Nat.shiftLeft (Nat.land x 1) 10) (Nat.shiftLeft (Nat.shiftRight x 1) 1)))
   (Nat.add 1024 (@Bool.casesOn (fun _=>Nat) ev x (Nat.shiftLeft x 1))))
  (@Bool.casesOn (fun _=>Nat) ev x (Nat.shiftLeft x 1))
noncomputable def GS8 (init cur:RArray AA2) (mode sb smask vb vmask:Nat):
  Nat ->Nat ->Nat ->Nat ->Nat ->Bool:=
 @Nat.rec (fun _=>Nat ->Nat ->Nat ->Nat ->Bool)
  (fun _ p neg r=>HTp p neg r)
  (fun _ ih k p neg r=>
   let x:=Nat.land k smask
   let k1:=Nat.shiftRight k sb
   let v:=Nat.land k1 vmask
   let k2:=Nat.shiftRight k1 vb
   let j:=Epb mode x
   @AKO.casesOn (fun _=>Bool) (Dmi init cur j) fun vn vm vr=>
    let a:=IcI p neg vn vm v
    @Bool.casesOn (fun _=>Bool) vn
     (ih k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (ih k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def GTD (init cur:RArray AA2) (mode ts mts sb smask vb vmask DJm:Nat):
  Nat ->Nat ->Nat ->Nat ->Nat ->Nat ->Bool:=
 @Nat.rec (fun _=>Nat ->Nat ->Nat ->Nat ->Nat ->Bool)
  (fun _ k p neg r=>GS8 init cur mode sb smask vb vmask DJm k p neg r)
  (fun _ ih pos k p neg r=>
   let g:=Nat.land k mts
   let CHO:=Nat.beq g mts
   let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) smask)
   let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts sb))
   let j:=Epb mode x
   HU1 k1 fun a k2=>
    @AKO.casesOn (fun _=>Bool) (Dmi init cur j) fun vn vm vr=>
     @Bool.casesOn (fun _=>Bool) vn
      (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def Ida (init cur:RArray AA2) (pack:Nat):Bool:=
 let mode:=Nat.land pack 7
 let sb:=Nat.land (Nat.shiftRight pack 3) 15
 let vb:=Nat.land (Nat.shiftRight pack 7) 7
 let K2:=Nat.beq (Nat.land (Nat.shiftRight pack 10) 1) 1
 let ts:=@Bool.casesOn (fun _=>Nat) K2 2 3
 let mts:=@Bool.casesOn (fun _=>Nat) K2 3 7
 let Ef0:=Nat.land (Nat.shiftRight pack 11) 31
 let DJm:=Nat.land (Nat.shiftRight pack 16) 31
 GTD init cur mode ts mts sb (Nat.sub (Nat.shiftLeft 1 sb) 1) vb (Nat.sub (Nat.shiftLeft 1 vb) 1) DJm Ef0 0 (Nat.shiftRight pack 21) 0 0 0
noncomputable def HTP (init:RArray AA2) (p:Proof) (cur:RArray AA2):Bool:=
 @Proof.rec (fun _=>RArray AA2 ->Bool)
  (fun i _ _ ihl ihr cur=>
   let ef:=AcZ cur i
   ihl (A1I cur i (A4v false ef)) && ihr (A1I cur i (A4v true ef)))
  (fun b n k cur=>
   @Bool.casesOn (fun _=>Bool) (Nat.beq n 0)
    (Fla init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (Ida init cur k))
  p cur
noncomputable def FE1 (t:RArray Lh) (p:Proof):Bool:=
 let et:=CCx t
 HTP et p et
def A4C (v:AKO):Code:=
 ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
theorem DPC (p n r:Nat):
  A4C (BTp p n r)=⟨(p:Int) -(n:Int),(r:Int)⟩:=by
 unfold BTp A4C
 cases hb:Nat.ble n p with
 | true=>
  have h:n<=p:=Nat.ble_eq.mp hb
  dsimp only
  simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_eq]
  congr 1;omega
 | false=>
  have h:¬ n<=p:=fun hle=>by rw [Nat.ble_eq.mpr hle] at hb;cases hb
  dsimp only
  simp only [↓reduceIte,Nat.sub_eq]
  congr 1;omega
def Ae3 (c:Context):AA2 ->Prop
 | .atom v=>Can c (A4C v)
 | .alt l r=>Ae3 c l \/Ae3 c r
 | .both l r=>Ae3 c l/\ Ae3 c r
def Ad5 (c:Context):RArray AA2 ->Prop
 | .leaf ef=>Ae3 c ef
 | .branch _ l r=>Ad5 c l/\ Ad5 c r
theorem A5Y:∀ (e:Expr),
  ((APR e).p:Int) -((APR e).n:Int)=(ubP.encode e).val/\ ((APR e).r:Int)=(ubP.encode e).rad
 | .num k=>by
  cases k with
  | ofNat m=>simp [APR,ubP.encode,ubP.atom]
  | negSucc m=>
   simp only [APR,ubP.encode,ubP.atom,Nat.cast_zero,zero_sub]
   rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact ⟨by push_cast;ring,by push_cast;ring⟩
 | .var i=>by
  simp only [APR,ubP.encode,ubP.coeff,Nat.cast_zero,sub_zero]
  refine ⟨?_,rfl⟩
  change ((1<<<(80*(i+1)):Nat):Int)=ubP.A4w ^ (i+1)
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,pow_mul]
  norm_num [ubP.A4w]
 | .add a b=>by
  have ha:=A5Y a;have hb:=A5Y b
  have hEq:APR (.add a b)=
   @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>
    @N3.casesOn (fun _=>N3) (APR b) fun bp bn br=>
     ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩):=rfl
  rw [hEq]
  cases h1:APR a;cases h2:APR b
  rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
  simp only [ubP.encode,ubP.inc,Nat.add_eq,Nat.cast_add]
  exact ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
 | .sub a b=>by
  have ha:=A5Y a;have hb:=A5Y b
  have hEq:APR (.sub a b)=
   @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>
    @N3.casesOn (fun _=>N3) (APR b) fun bp bn br=>
     ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩):=rfl
  rw [hEq]
  cases h1:APR a;cases h2:APR b
  rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
  simp only [ubP.encode,ubP.diff,Nat.add_eq,Nat.cast_add]
  exact ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
 | .neg a=>by
  have ha:=A5Y a
  have hEq:APR (.neg a)=
   @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>⟨an,ap,ar⟩):=rfl
  rw [hEq]
  cases h1:APR a;rw [h1] at ha;dsimp only at ha ⊢
  simp only [ubP.encode,ubP.mul,abs_neg,abs_one,one_mul,neg_one_mul]
  exact ⟨by linarith [ha.1],ha.2⟩
 | .mulL k a=>by
  have ha:=A5Y a
  have hEq:APR (.mulL k a)=
   @Int.casesOn (fun _=>N3) k
    (fun m=>@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
    (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl
  rw [hEq]
  cases h1:APR a;rw [h1] at ha;dsimp only at ha
  cases k with
  | ofNat m=>
   dsimp only
   simp only [ubP.encode,ubP.mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
   exact ⟨by rw [<-ha.1];ring,by rw [<-ha.2]⟩
  | negSucc m=>
   dsimp only
   simp only [ubP.encode,ubP.mul,Nat.mul_eq,Nat.cast_mul]
   rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact ⟨by rw [<-ha.1];push_cast;ring,by rw [<-ha.2];push_cast;ring⟩
 | .mulR a k=>by
  have ha:=A5Y a
  have hEq:APR (.mulR a k)=
   @Int.casesOn (fun _=>N3) k
    (fun m=>@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
    (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl
  rw [hEq]
  cases h1:APR a;rw [h1] at ha;dsimp only at ha
  cases k with
  | ofNat m=>
   dsimp only
   simp only [ubP.encode,ubP.mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
   exact ⟨by rw [<-ha.1];ring,by rw [<-ha.2]⟩
  | negSucc m=>
   dsimp only
   simp only [ubP.encode,ubP.mul,Nat.mul_eq,Nat.cast_mul]
   rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact ⟨by rw [<-ha.1];push_cast;ring,by rw [<-ha.2];push_cast;ring⟩
theorem BrW {c:Context}:∀ {f:Lh},seen c f ->Ae3 c (DD3 f)
 | .le a b,h=>by
  have ha:=A5Y a;have hb:=A5Y b
  have hex:Can c (ubP.row (.le a b)):=ubP.extract h false
  show Ae3 c (@N3.casesOn (fun _=>AA2) (APR a) fun ap an ar=>
   @N3.casesOn (fun _=>AA2) (APR b) fun bp bn br=>
    .atom (BTp (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
  cases h1:APR a with
  | mk ap an ar=>
   cases h2:APR b with
   | mk bp bn br=>
    rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
    change Can c (A4C (BTp (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    rw [DPC]
    convert hex using 1
    simp only [ubP.row,ubP.diff,Nat.add_eq,Nat.cast_add]
    congr 1<;>linarith [ha.1,hb.1,ha.2,hb.2]
 | .lt a b,h=>by
  have ha:=A5Y a;have hb:=A5Y b
  have hex:Can c (ubP.row (.lt a b)):=ubP.extract h false
  show Ae3 c (@N3.casesOn (fun _=>AA2) (APR a) fun ap an ar=>
   @N3.casesOn (fun _=>AA2) (APR b) fun bp bn br=>
    .atom (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
  cases h1:APR a with
  | mk ap an ar=>
   cases h2:APR b with
   | mk bp bn br=>
    rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
    change Can c (A4C (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    rw [DPC]
    convert hex using 1
    simp only [ubP.row,ubP.diff,ubP.inc,ubP.atom,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
    congr 1
    . linarith [ha.1,hb.1]
    . simp only [abs_one];linarith [ha.2,hb.2]
 | .alt l r,h=>h.imp BrW BrW
 | .both l r,h=>⟨BrW h.1,BrW h.2⟩
theorem CCe {c:Context}:∀ {t:RArray Lh},present c t ->Ad5 c (CCx t)
 | .leaf _,h=>BrW h
 | .branch _ _ _,h=>⟨CCe h.1,CCe h.2⟩
theorem CWN {c:Context}:∀ {t:RArray AA2},Ad5 c t ->∀ i,Ae3 c (Biw t i)
 | .leaf _,h,_=>h
 | .branch mid _ _,h,i=>by
  change Ae3 c (@Bool.casesOn (fun _=>AA2) (Nat.blt i mid) (Biw _ i) (Biw _ i))
  cases Nat.blt i mid
  . exact CWN h.2 i
  . exact CWN h.1 i
theorem BmE {c:Context} {t:RArray AA2} (h:Ad5 c t) (i:Nat):
  Ae3 c (AcZ t i):=by
 cases i<;>exact CWN h _
theorem BTf {c:Context}:∀ {t:RArray AA2},Ad5 c t ->∀ i {v},
  Ae3 c v ->Ad5 c (A1I t i v)
 | .leaf _,_,_,_,hv=>hv
 | .branch mid _ _,h,i,v,hv=>by
  change Ad5 c (@Bool.casesOn (fun _=>RArray AA2) (Nat.blt i mid)
   (.branch mid _ (A1I _ i v)) (.branch mid (A1I _ i v) _))
  cases Nat.blt i mid
  . exact ⟨h.1,BTf h.2 i hv⟩
  . exact ⟨BTf h.1 i hv,h.2⟩
theorem DO7 {c:Context}:∀ {ef:AA2},Ae3 c ef ->
  Ae3 c (A4v false ef) \/Ae3 c (A4v true ef)
 | .atom _,h=>Or.inl h
 | .alt _ _,h=>h
 | .both _ _,h=>Or.inl h
theorem DO8 {c:Context}:∀ {ef:AA2},Ae3 c ef ->∀ s,
  Can c (A4C (BSD s ef))
 | .atom _,h,_=>h
 | .alt _ _,_,_=>BDq c
 | .both l r,h,s=>by
  cases s with
  | false=>cases l with | atom _=>exact h.1 | alt _ _=>exact BDq c | both _ _=>exact BDq c
  | true=>cases r with | atom _=>exact h.2 | alt _ _=>exact BDq c | both _ _=>exact BDq c
theorem IZt {c:Context} {init cur:RArray AA2}
  (h0:Ad5 c init) (h1:Ad5 c cur) (j:Nat):
  Can c (A4C (Dmi init cur j)):=by
 unfold Dmi
 have ht:Ad5 c (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur):=by
  cases Nat.beq (Nat.land j 1024) 0
  . exact h0
  . exact h1
 exact DO8 (BmE ht _) _
theorem LEW {c:Context} {p neg r:Nat} (hc:Can c ⟨(p:Int) -neg,r⟩)
  (ho:HTp p neg r=true):False:=by
 unfold HTp M80 at ho
 simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at ho
 apply ubP.AKg hc
 show (decide (0<(p:Int) -neg) && decide ((r:Int)+((p:Int) -neg)<ubP.A4w))=true
 rw [ATm]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 omega
theorem IZn {c:Context} {p neg r a:Nat} {v:AKO}
  (hc:Can c ⟨(p:Int) -neg,r⟩) (hv:Can c (A4C v)):
  (v.neg=false ->Can c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) -neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩)/\
  (v.neg=true ->Can c ⟨(p:Int) -(Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
 have AZ0:=ubP.combine a hv hc
 constructor
 . intro hf
   convert AZ0 using 1
   simp only [ubP.inc,ubP.mul,A4C,hf,Bool.false_eq_true,↓reduceIte,Nat.add_eq,Nat.mul_eq,
    Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
   congr 1<;>ring
 . intro ht
   convert AZ0 using 1
   simp only [ubP.inc,ubP.mul,A4C,ht,↓reduceIte,Nat.add_eq,Nat.mul_eq,
    Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
   congr 1<;>ring
theorem IZx {c:Context} {init cur:RArray AA2}
  (h0:Ad5 c init) (h1:Ad5 c cur) (b mask:Nat):
  ∀ (n rem p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩ ->
   Fla init cur b mask n rem p neg r=true ->False
 | 0,_,p,neg,r,hc,h=>LEW hc h
 | n+1,rem,p,neg,r,hc,h=>by
  have hEq:Fla init cur b mask (n+1) rem p neg r=
   let a:=Nat.shiftRight (Nat.land rem mask) 11
   @AKO.casesOn (fun _=>Bool) (Dmi init cur (Nat.land rem 2047)) (fun vn vm vr=>
    @Bool.casesOn (fun _=>Bool) vn
     (Fla init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (Fla init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))):=rfl
  rw [hEq] at h
  dsimp only at h
  have hf:=IZt h0 h1 (Nat.land rem 2047)
  have AZ0:=@IZn c p neg r (Nat.shiftRight (Nat.land rem mask) 11) (Dmi init cur (Nat.land rem 2047)) hc hf
  cases hv:Dmi init cur (Nat.land rem 2047) with
  | mk vn vm vr=>
   rw [hv] at h AZ0
   cases vn with
   | false=>exact IZx h0 h1 b mask n _ _ _ _ (AZ0.1 rfl) h
   | true=>exact IZx h0 h1 b mask n _ _ _ _ (AZ0.2 rfl) h
theorem OOS (k:Nat) (f:Nat ->Nat ->Bool)
  (hf:∀ a k',f a k'=true ->False) (h:HU1 k f=true):False:=by
 unfold HU1 at h
 cases h1:Nat.beq (Nat.land k 1) 0 with
 | false=>
  rw [h1] at h;dsimp only at h
  cases h2:Nat.beq (Nat.land k 3) 1 with
  | false=>
   rw [h2] at h;dsimp only at h
   cases h3:Nat.beq (Nat.land k 7) 3 with
   | false=>rw [h3] at h;exact hf _ _ h
   | true=>rw [h3] at h;exact hf _ _ h
  | true=>rw [h2] at h;exact hf _ _ h
 | true=>rw [h1] at h;exact hf _ _ h
theorem IZf {c:Context} {init cur:RArray AA2}
  (h0:Ad5 c init) (h1:Ad5 c cur) (mode sb smask vb vmask:Nat):
  ∀ (n k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩ ->
   GS8 init cur mode sb smask vb vmask n k p neg r=true ->False
 | 0,_,p,neg,r,hc,h=>LEW hc h
 | n+1,k,p,neg,r,hc,h=>by
  have hEq:GS8 init cur mode sb smask vb vmask (n+1) k p neg r=
   let x:=Nat.land k smask
   let k1:=Nat.shiftRight k sb
   let v:=Nat.land k1 vmask
   let k2:=Nat.shiftRight k1 vb
   let j:=Epb mode x
   @AKO.casesOn (fun _=>Bool) (Dmi init cur j) (fun vn vm vr=>
    let a:=IcI p neg vn vm v
    @Bool.casesOn (fun _=>Bool) vn
     (GS8 init cur mode sb smask vb vmask n k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
     (GS8 init cur mode sb smask vb vmask n k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))):=rfl
  rw [hEq] at h
  dsimp only at h
  have hf:=IZt h0 h1 (Epb mode (Nat.land k smask))
  cases hv:Dmi init cur (Epb mode (Nat.land k smask)) with
  | mk vn vm vr=>
   rw [hv] at h hf
   have AZ0:=@IZn c p neg r (IcI p neg vn vm (Nat.land (Nat.shiftRight k sb) vmask)) ⟨vn,vm,vr⟩ hc hf
   cases vn with
   | false=>exact IZf h0 h1 mode sb smask vb vmask n _ _ _ _ (AZ0.1 rfl) h
   | true=>exact IZf h0 h1 mode sb smask vb vmask n _ _ _ _ (AZ0.2 rfl) h
theorem IZh {c:Context} {init cur:RArray AA2}
  (h0:Ad5 c init) (h1:Ad5 c cur) (mode ts mts sb smask vb vmask DJm:Nat):
  ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩ ->
   GTD init cur mode ts mts sb smask vb vmask DJm n pos k p neg r=true ->False
 | 0,_,k,p,neg,r,hc,h=>IZf h0 h1 mode sb smask vb vmask DJm k p neg r hc h
 | n+1,pos,k,p,neg,r,hc,h=>by
  have hEq:GTD init cur mode ts mts sb smask vb vmask DJm (n+1) pos k p neg r=
   let g:=Nat.land k mts
   let CHO:=Nat.beq g mts
   let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) smask)
   let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts sb))
   let j:=Epb mode x
   HU1 k1 (fun a k2=>
    @AKO.casesOn (fun _=>Bool) (Dmi init cur j) (fun vn vm vr=>
     @Bool.casesOn (fun _=>Bool) vn
      (GTD init cur mode ts mts sb smask vb vmask DJm n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (GTD init cur mode ts mts sb smask vb vmask DJm n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))):=rfl
  rw [hEq] at h
  dsimp only at h
  refine OOS _ _ (fun a k2 hk=>?_) h
  have hf:=IZt h0 h1 (Epb mode (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k mts) mts) (Nat.add pos (Nat.land k mts)) (Nat.land (Nat.shiftRight k ts) smask)))
  cases hv:Dmi init cur (Epb mode (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k mts) mts) (Nat.add pos (Nat.land k mts)) (Nat.land (Nat.shiftRight k ts) smask))) with
  | mk vn vm vr=>
   rw [hv] at hk hf
   have AZ0:=@IZn c p neg r a ⟨vn,vm,vr⟩ hc hf
   cases vn with
   | false=>exact IZh h0 h1 mode ts mts sb smask vb vmask DJm n _ _ _ _ _ (AZ0.1 rfl) hk
   | true=>exact IZh h0 h1 mode ts mts sb smask vb vmask DJm n _ _ _ _ _ (AZ0.2 rfl) hk
theorem OKw {c:Context} {init cur:RArray AA2}
  (h0:Ad5 c init) (h1:Ad5 c cur) (k:Nat)
  (h:Ida init cur k=true):False:=
 IZh h0 h1 _ _ _ _ _ _ _ _ _ 0 _ 0 0 0 (BDq c) h
theorem IZi {c:Context} {init:RArray AA2} (h0:Ad5 c init):
  ∀ (p:Proof) (cur:RArray AA2),Ad5 c cur ->HTP init p cur=true ->False
 | .step i l r,cur,h1,h=>by
  change (HTP init l (A1I cur i (A4v false (AcZ cur i))) &&
   HTP init r (A1I cur i (A4v true (AcZ cur i))))=true at h
  rw [Bool.and_eq_true] at h
  have hold:Ae3 c (AcZ cur i):=BmE h1 i
  rcases DO7 hold with hl | hr
  . exact IZi h0 l _ (BTf h1 i hl) h.1
  . exact IZi h0 r _ (BTf h1 i hr) h.2
 | .sum b n k,cur,h1,h=>by
  change (@Bool.casesOn (fun _=>Bool) (Nat.beq n 0)
   (Fla init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
   (Ida init cur k))=true at h
  cases hb:Nat.beq n 0 with
  | false=>rw [hb] at h;exact IZx h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (BDq c) h
  | true=>rw [hb] at h;exact OKw h0 h1 k h
theorem WO (c:Context) (t:RArray Lh) (p:Proof)
  (h:present c t) (cert:FE1 t p=true):False:=
 IZi (CCe h) p (CCx t) (CCe h) cert
end ProximityPrize.SubmissionBinaryLower.FastSumHigh73
namespace ProximityPrize.SubmissionBinaryLower.ubP
theorem WO (c:Int.Internal.Linear.Context) (t:Lean.RArray Lh) (p:Proof)
 (h:present c t) (cert:FastSumHigh73.FE1 t p=true):False:=
 FastSumHigh73.WO c t p h cert
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
abbrev jI (h k:Nat):Proof:=
 Proof.sum (11+(h>>>17)+1) (h%128) (GBf 11 h k)
abbrev XG (k:Nat):Proof:=
 Proof.sum 0 0 k
end ProximityPrize.SubmissionBinaryLower.ubP
namespace ProximityPrize.SubmissionBinaryLower.ubP
noncomputable section
open Lean (RArray)
open Int.Internal.Linear
private abbrev B {α:Type}:=@RArray.branch α
private abbrev L {α:Type}:=@RArray.leaf α
private abbrev V:=Expr.var
private abbrev K:=Expr.num
private abbrev M:=Expr.mulL
private abbrev A:=Expr.add
private abbrev S:=Expr.sub
private abbrev N:=Expr.neg
private abbrev F:=Lh.le
private abbrev T:=Lh.lt
private abbrev O:=Lh.alt
private abbrev P:=Lh.both
private abbrev Q:=Lh.le (.num 0)
private abbrev H (e:Expr):RArray Lh:=.leaf (.le (.num 0) e)
private abbrev C (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev D (i:ℕ):=Expr.neg (.var i)
abbrev jSm:=(L (Q (V 7)))
abbrev jSv:=(L (Q (V 8)))
abbrev jSO:=(V 15)
abbrev A5p:=(L (Q (A (D 7) jSO)))
abbrev jSB:=(K 1)
abbrev jSZ:=(L (Q (S jSB jSO)))
abbrev jSn:=(L (Q (V 11)))
abbrev Amw:=(L (Q (S (S jSB (V 7)) (V 11))))
abbrev A2u:=(L (Q (A (D 11) jSO)))
abbrev jSD:=(V 3)
abbrev BAN:=(L (Q jSD))
abbrev AmV:=(S jSD (V 6))
abbrev jSf:=(L (Q AmV))
abbrev BVk:=(B 7 A2u (B 8 BAN jSf))
abbrev jSo:=(L (Q (V 6)))
abbrev jSa:=(L (Q (S jSB (V 6))))
abbrev jSI:=(V 16)
abbrev jSp:=(L (Q jSI))
abbrev jSL:=(C 2 5)
abbrev jSb:=(L (Q (S (A jSL (C 4 14)) jSI)))
abbrev jSF:=(V 0)
abbrev jSW:=(C 2 7)
abbrev jSc:=(L (Q (S (A jSF jSW) jSI)))
abbrev Amx:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jSg:=(C 2 4)
abbrev jSh:=(L (Q (S (A jSB jSg) (V 5))))
abbrev jSz:=(L (Q (V 22)))
abbrev jSq:=(L (Q (S jSB (V 22))))
abbrev BZY:=(B 16 jSh (B 17 jSz jSq))
abbrev jSC:=(V 23)
abbrev jSw:=(L (Q jSC))
abbrev Amy:=(L (Q (A (A (A (D 3) jSL) (V 7)) (V 22))))
abbrev jSX:=(V 14)
abbrev jSi:=(L (Q jSX))
abbrev jS0:=(L (Q (V 24)))
abbrev jSj:=(L (Q (V 9)))
abbrev BVl:=(B 23 jSj (L (Q (A (D 4) (V 25)))))
abbrev jSH:=(V 10)
abbrev jSE:=(K 2)
abbrev jSY:=(C 2 3)
abbrev jSV:=(C 4 10)
abbrev BVm:=(O (Q (A (S (A (V 7) jSH) jSX) (V 25))) (Q (A (S (S (A (A (S (A jSE jSY) jSL) jSW) jSV) jSI) (C 2 22)) (C 4 25))))
abbrev jSM:=(V 12)
abbrev jSt:=(L (Q (A (A jSF (C 3 7)) jSM)))
abbrev BgN:=(B 25 (L (Q (A (V 4) (V 25)))) (B 26 (L BVm) jSt))
abbrev jSk:=(L (Q (A (A jSB (C 4 12)) (V 17))))
abbrev BSi:=(Q (S (A (S (C 4 7) jSO) (C 4 16)) (V 17)))
abbrev AmW:=(O (Q (S (A (A jSD (C 3 7)) (C 2 16)) (V 17))) BSi)
abbrev ApC:=(L (Q (A (A (C (-2) 1) (C 4 7)) (C 3 16))))
abbrev jSd:=(L (Q (A (A (A jSY jSW) jSV) jSI)))
abbrev BI7:=(O (Q (D 2)) (O (Q (S (S (D 2) jSH) (V 24))) (Q (S (S (D 2) jSM) jSC))))
abbrev jSr:=(C 2 23)
abbrev AlX:=(O (Q (A (S (A (S (A jSD (V 4)) (V 5)) jSH) jSX) jSr)) (Q (A (S (S (A (A (S (A (A jSE jSY) (C 4 4)) jSL) jSW) jSV) (C 2 15)) jSI) (C 8 23))))
abbrev Ap6:=(O (Q (D 14)) (Q (A (S (A (S (A jSD jSg) (V 7)) jSO) jSI) (C 4 23))))
abbrev jSx:=(C 2 18)
abbrev Aq1:=(L (Q (A (S (A (A (D 0) jSY) jSV) (C 4 11)) jSx)))
abbrev Axt:=(L (Q (S (A (S (S jSF jSY) jSV) (C 4 11)) jSx)))
abbrev jSS:=(C 2 14)
abbrev Aq2:=(L (Q (A (S (A (S (A (V 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev jSG:=(C 2 10)
abbrev Aqi:=(L (Q (A (S (S (A (S jSD (V 5)) jSG) jSM) jSS) (V 20))))
abbrev A4S:=(L (Q (S (A (A (S (A (D 3) (V 5)) jSG) jSM) jSS) (V 20))))
abbrev jSQ:=(V 21)
abbrev AuM:=(L (Q (A (S (A (S (S jSD (V 5)) (V 9)) jSH) jSX) jSQ)))
abbrev Aq3:=(L (Q (S (A (S (A (A (D 3) (V 5)) (V 9)) jSH) jSX) jSQ)))
abbrev Ap7:=(O (Q (S (V 18) (V 19))) (Q (V 18)))
abbrev Aq4:=(O (Q (S (V 19) (V 20))) (Q (S (V 19) jSQ)))
abbrev BKL:=(L (Q (A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) jSD) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))))
abbrev AtW:=(L (Q (V 26)))
abbrev AwV:=(L (Q (S jSB (V 26))))
abbrev AwW:=(L (Q (V 27)))
abbrev AtX:=(L (Q (S jSB (V 27))))
abbrev jSJ:=(N jSE)
abbrev Asw:=(O (Q (A (S jSJ (V 20)) (V 27))) (Q (S (V 20) (V 27))))
abbrev jSN:=(N jSB)
abbrev AsT:=(O (Q (D 14)) (Q (A jSN jSX)))
abbrev AvM:=(O (Q (D 11)) (Q (A jSN (V 11))))
abbrev A5D:=(O (Q (D 26)) (Q (A jSN (V 26))))
abbrev AxF:=(O (Q (S (D 0) jSW)) (Q (A (A jSJ jSF) jSW)))
abbrev BMi:=(O (Q (S (S (S (S (S (D 4) jSG) (C 2 12)) jSx) (C 2 20)) (V 25))) (Q (A (A (A (A (A (A jSJ (V 4)) jSG) (C 2 12)) jSx) (C 2 20)) (V 25))))
abbrev jSe:=(N (K 4))
abbrev Avp:=(O (Q (S (S (S (D 0) jSL) (C 4 7)) jSG)) (Q (A (A (A (A jSe jSF) jSL) (C 4 7)) jSG)))
abbrev Avq:=(O (Q (S (A (S (S (S (D 0) jSL) (C 2 9)) jSG) jSS) (C 2 26))) (Q (A (S (A (A (A (A jSe jSF) jSL) (C 2 9)) jSG) jSS) (C 2 26))))
abbrev Bdt:=(O (Q (A (A (D 0) (V 18)) (C 5 20))) (Q (S (S (A jSJ jSF) (V 18)) (C 5 20))))
abbrev Avr:=(O (Q (S (S (S jSF jSY) (C 4 23)) (C 2 27))) (Q (A (A (A (S jSe jSF) jSY) (C 4 23)) (C 2 27))))
abbrev AxG:=(O (Q (A (A (A (D 0) jSg) (V 18)) (V 27))) (Q (S (S (S (A jSJ jSF) jSg) (V 18)) (V 27))))
abbrev BVn:=(Q (S (S (A jSD jSO) (V 7)) jSI))
abbrev BVo:=(S (A (A (S (A jSF jSW) jSI) (V 6)) jSO) (V 7))
abbrev jSA:=(K 0)
abbrev AyR:=(O BVn (O (Q (D 16)) (O (Q (S BVo jSE)) (Q (S jSA BVo)))))
abbrev A6o:=(L (Q (S jSB (V 7))))
abbrev Axu:=(Q (D 15))
abbrev A5E:=(O Axu (O (Q (D 14)) (Q (S (V 22) jSB))))
abbrev A6p:=(S (V 5) jSg)
abbrev BSj:=(Q (S A6p jSB))
abbrev jS1:=(O Axu (O (Q (D 23)) BSj))
abbrev jS2:=(O Axu (O (Q (S jSC jSB)) (Q (A (D 5) jSg))))
abbrev AxH:=(O (Q (A (D 19) jSA)) (Q (S (V 19) jSB)))
abbrev BN0:=(O (Q (A (D 2) jSA)) (Q (S (V 2) jSB)))
abbrev A5q:=(O (Q (A (N AmV) jSE)) (Q (S AmV (K 4))))
abbrev jSs:=(S (V 25) (V 4))
abbrev BKM:=(O (Q (S jSs jSS)) (Q (S jSs jSr)))
abbrev jSy:=(S jSH jSM)
abbrev jSR:=(K 16)
abbrev AzD:=(O (Q (S jSA jSy)) (Q (S jSy jSR)))
abbrev AxI:=(O (Q (S jSA (A jSG jSr))) (Q (S (A jSG jSr) jSE)))
abbrev A3j:=(A (A (S (V 9) (C 1 14)) jSC) (V 26))
abbrev A6q:=(O (Q (S jSJ A3j)) (Q (S A3j jSA)))
abbrev BZZ:=(A (S jSF (C 1 18)) (V 27))
abbrev A5F:=(O (Q (S (K 4) BZZ)) (Q (S BZZ (K 6))))
abbrev BVq:=(S (A (C (-2) 4) (C 2 21)) (C 2 25))
abbrev BN1:=(O (Q (S jSA BVq)) (Q (S BVq jSE)))
abbrev A3k:=(O (Q (S jSe A3j)) (Q (S A3j jSJ)))
abbrev BVr:=(A (A (C (-1) 18) (C 2 25)) (V 27))
abbrev BMj:=(O (Q (S (K 6) BVr)) (Q (S BVr (K 8))))
abbrev BN2:=(O (Q (S jSA jSs)) (Q (S jSs jSE)))
abbrev A5G:=(Q (S jSA jSC))
abbrev AzE:=(O A5G (Q (S jSC jSE)))
abbrev A5r:=(O (Q (D 3)) (O (Q (S jSD jSE)) (Q (S (V 6) jSB))))
abbrev BCE:=(O (Q (S jSB jSD)) (O (Q (S jSD (K 3))) (Q (D 6))))
abbrev A3i:=(O (Q (S (A jSL (C 4 14)) (C 3 16))) (P (Q (S (S (S (S (A (V 5) jSS) jSI) (V 7)) jSD) jSG)) (Q (A (A (A (A (S (D 5) jSS) jSI) (V 7)) jSD) jSG))))
abbrev A1A:=(O (Q (D 14)) (Q (D 9)))
abbrev jS3:=(L (Q (S jSO (V 7))))
abbrev jS4:=(L (Q (S (A jSF jSW) (C 2 29))))
abbrev jS5:=(L (Q (S (C 2 29) jSI)))
abbrev A5s:=(L (Q A6p))
abbrev jS6:=(L (Q (A (S (A jSL jSB) jSD) (V 7))))
abbrev jS7:=(L (Q (A (S (A jSL (V 22)) jSD) (V 7))))
abbrev jS8:=(L (Q (A (S (S (V 17) (C 4 16)) (C 4 7)) jSO)))
abbrev A8c:=(L (Q (A (A (S jSB jSO) jSV) (V 17))))
abbrev BBC:=(O (Q (D 2)) (Q (S (A (V 17) jSB) (C 4 2))))
abbrev A8d:=(O (Q (D 2)) (O (Q (S (S (V 17) (C 4 24)) (C 4 2))) (Q (S (S (A (D 5) jSg) (C 4 12)) (C 4 2)))))
abbrev A8e:=(O (Q (S (S (A (A (S jSB jSO) (V 7)) (V 5)) jSg) jSB)) (O (Q (S jSD jSI)) (Q (S (S (A jSL (V 22)) jSD) (C 2 16)))))
abbrev BUI:=(O BVn (Q (S (A (S (S jSI jSD) jSO) (V 7)) jSE)))
abbrev AyS:=(L (Q (S (S jSB (V 11)) (V 7))))
abbrev jS9:=(L (Q (S jSO (V 11))))
abbrev Bbi:=(S (S (A jSF (C 4 11)) jSY) jSV)
abbrev AyT:=(P (F jSx Bbi) (F Bbi jSx))
abbrev BZa:=(S (S (A (A (V 5) jSS) jSM) jSD) jSG)
abbrev Ahk:=(P (F (V 20) BZa) (F BZa (V 20)))
abbrev Bdu:=(S (S (S (A (V 5) jSS) (V 1)) jSY) jSV)
abbrev Ai7:=(P (F (C 2 19) Bdu) (F Bdu (C 2 19)))
abbrev BVs:=(S (S (A (A (V 5) jSX) (V 9)) jSD) jSH)
abbrev Ai8:=(P (F jSQ BVs) (F BVs jSQ))
abbrev A8f:=(O (Q (D 18)) (Q (D 19)))
abbrev Ag8:=(O (Q (S (V 19) (V 18))) (Q (V 19)))
abbrev Azo:=(O (Q (S (V 20) jSQ)) (Q (S (V 20) (V 19))))
abbrev Aib:=(O Axu (O (Q (S jSX jSB)) (Q (D 22))))
abbrev Aic:=(O (Q (S jSW (V 1))) (Q (S (A (S (S (C 2 16) (V 5)) jSS) jSW) (V 1))))
abbrev AkS:=(L (Q (S (A (C 3 16) (C 4 7)) (C 2 1))))
abbrev A1B:=(L (Q (S (V 7) (V 8))))
abbrev BAO:=(L (Q jSs))
abbrev A0Y:=(A (V 25) (V 4))
abbrev A1C:=(L (Q (V 31)))
abbrev BKN:=(Q (S (K 32) (V 31)))
abbrev Bbj:=(A (A (S (V 30) jSH) jSM) (V 31))
abbrev jST:=(S jSy (V 31))
abbrev A3h:=(L (Q (S jST (V 30))))
abbrev BAP:=(O (Q (S (V 30) jSA)) (Q (A (S (N (K 32)) jSH) jSM)))
abbrev BZb:=(O (Q (S (V 30) (K 64))) (Q (A (S (K 32) jSH) jSM)))
abbrev BZc:=(O (Q (S (V 30) (K 128))) (Q (A (S (K 96) jSH) jSM)))
abbrev BBD:=(O (Q (S jSA (V 31))) (Q (S (V 31) (K 32))))
abbrev A4R:=(O (Q (S jSN (V 4))) (Q (S (V 4) jSA)))
abbrev BKO:=(L (O (Q (S jSJ (A A0Y jSG))) (Q (S (A A0Y jSG) jSA))))
abbrev BN3:=(L (O (Q (S jSA jSO)) (Q (S jSO jSB))))
abbrev BMk:=(Q (S jSR jSC))
abbrev BAQ:=(O (Q (S jSN jSH)) (Q (S jSH jSA)))
abbrev BBE:=(L (Q (S (A (S (A (S (D 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev BAR:=(O (Q (S (A (A jSD jSG) (V 7)) (V 29))) (Q (A (S (S (A (A jSD jSG) (V 7)) (V 5)) jSS) jSI)))
abbrev BCF:=(O (Q (S jSQ (V 20))) (Q (S jSQ (V 19))))
abbrev jSK:=(V 32)
abbrev B6o:=(L (T (A (A (S (S (A (A (S (C 1 0) (C 1 1)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 4 7)) (C 3 32)) jSA))
abbrev BMl:=(O (Q (S jSA jST)) (Q (S jST (K 64))))
abbrev Bdv:=(B 1 jSm (B 2 jSv A5p))
abbrev jSP:=(S (A (A jSF (M 2 A6p)) jSG) jSr)
abbrev Bkp:=(Q (A (S (A jSB jSV) jSO) (V 17)))
abbrev Bbk:=(S (A (A jSN jSF) jSW) jSI)
abbrev Bbl:=(L (O (Q (D 8)) (O (Q (D 16)) (Q Bbk))))
abbrev Bdw:=(L (O (Q (D 8)) (O (Q (D 3)) (O (Q (A jSJ jSD)) (O (Q (A jSB jSF)) (Q jSH))))))
abbrev BBF:=(S (A (A jSB (V 9)) (V 13)) jSX)
abbrev Bbm:=(B 24 (B 12 (B 6 (B 3 Bdv (B 4 jSZ (B 5 jSn Amw))) (B 9 BVk (B 10 jSo (B 11 jSa jSp)))) (B 18 (B 15 (B 13 jSb (B 14 jSc Amx)) BZY) (B 21 (B 19 jSw (B 20 Amy jSi)) (B 22 jS0 BVl)))) (B 36 (B 30 (B 27 BgN (B 28 (L Bkp) (B 29 jSk (L AmW)))) (B 33 (B 31 ApC (B 32 jSd Bbl)) (B 34 Bdw (B 35 (L BI7) (L AlX))))) (B 42 (B 39 (B 37 (L Ap6) (B 38 Aq1 Axt)) (B 40 Aq2 (B 41 BBE Aqi))) (B 45 (B 43 A4S (B 44 AuM Aq3)) (B 47 (B 46 (L Ap7) (L Aq4)) (B 48 (L (Q BBF)) (L (Q (A BBF jSQ)))))))))
abbrev BN4:=(S (A (V 9) (V 13)) jSX)
abbrev Bbn:=(Q (A (A BN4 jSQ) (V 27)))
abbrev BiZ:=(B 55 (B 52 (B 50 BKL (B 51 AtW AwV)) (B 53 (L (Q (A BN4 (V 26)))) (B 54 AwW AtX))) (B 58 (B 56 (L Bbn) (B 57 (L Asw) (L AsT))) (B 59 (L AvM) (B 60 (L A5D) (L AxF)))))
abbrev Bdx:=(B 62 (L BMi) (B 63 (L Avp) (L Avq)))
abbrev BgO:=(B 65 (L Bdt) (B 66 (L Avr) (L AxG)))
abbrev BgP:=(B 68 (L AyR) (B 69 A6o (L (Q (S jSB (V 8))))))
abbrev BSk:=(Q (S (V 7) jSB))
abbrev BN5:=(L (O (Q (D 8)) BSk))
abbrev Bdy:=(B 75 (L AxH) (B 76 (L BN0) (L A5q)))
abbrev Bdz:=(B 78 (L BKM) (B 79 (L AzD) (L AxI)))
abbrev Bnb:=(B 81 (L A6q) (B 82 (L A5F) (L BN1)))
abbrev Bd0:=(B 84 (L A3k) (B 85 (L BMj) (L BN2)))
abbrev Bkq:=(L (O Axu (O BSk (O (Q (D 3)) (O (Q (S jSD jSE)) (O (Q (S jSB jSI)) (O (Q (D 22)) (O BSj (Q (S (V 5) jSI))))))))))
abbrev Bnc:=(B 87 (L AzE) (B 88 Bkq (L A5r)))
abbrev Bd1:=(B 90 (L BCE) (B 91 (L A3i) (L A1A)))
abbrev Bia:=(A (S (A (S (A (S (A (A (A (S (S (C 74 0) (C 8 1)) (C 92 2)) (C 24 3)) (C 38 4)) (C 6 5)) (C 24 6)) (C 265 7)) (C 56 8)) (C 50 9)) (C 3 10)) (C 25 13))
abbrev Bsv:=(A (S (A (A (S (A (S (A (A (S (S (C 21 0) (C 4 1)) (C 24 2)) (C 4 3)) (C 11 4)) (C 4 6)) (C 74 7)) (C 8 8)) (C 8 9)) (C 3 25)) jSG) (C 4 13))
abbrev BRG:=(A (S (A (A (S (A (S (S (A (A (S (S (C 38 0) (C 6 1)) (C 44 2)) (C 10 3)) (C 22 4)) (C 4 5)) (C 10 6)) (C 131 7)) (C 15 8)) (C 8 9)) (C 6 25)) (C 1 10)) (C 4 13))
abbrev Bd2:=(A (A (S (A (A (S (A (S (A (A (A (S (S (C 3 0) (C 1 1)) (C 4 2)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 18 7)) (C 7 8)) (C 2 9)) (C 2 25)) (C 1 10)) (C 5 11)) (C 1 13))
abbrev Bd3:=(A (A (S (A (A (S (A (S (S (A (A (S (S (C 67 0) (C 11 1)) (C 77 2)) (C 18 3)) (C 38 4)) (C 8 5)) (C 18 6)) (C 234 7)) (C 54 8)) (C 10 9)) (C 12 25)) (C 1 10)) (C 58 11)) (C 5 13))
abbrev Bib:=(B 96 (L (Q Bd2)) (L (Q Bd3)))
abbrev BVp:=(A (A (A (S (A (S (S (A (A (S (S (C 70 0) (C 13 1)) (C 76 2)) (C 19 3)) (C 38 4)) (C 11 5)) (C 19 6)) (C 242 7)) (C 31 8)) (C 4 9)) (C 12 25)) (C 2 13))
abbrev BXp:=(O (Q (S (A jSD (C 3 7)) (V 17))) (O BSi (Q (S (S (S (A (A (C 2 16) jSY) jSW) jSL) (V 22)) (V 17)))))
abbrev BSl:=(L (O (Q (D 8)) (O (Q (A jSN jSD)) (Q Bbk))))
abbrev BC8:=(A (V 2) (C 3 10))
abbrev BgQ:=(O (Q (S jSN BC8)) (Q (S BC8 jSA)))
abbrev jSu:=(S jST (C 3 32))
abbrev BC9:=(S (A (A jSF jSL) jSG) jSr)
abbrev Bic:=(O (Q (S jSe BC9)) (Q (S BC9 jSA)))
abbrev Bid:=(O (Q (S jSe jSP)) (Q (S jSP jSA)))
abbrev BRH:=(L (O (Q (S jSA (V 4))) (Q (S (V 4) jSB))))
abbrev BPk:=(L (O (Q (S jSA (V 7))) BSk))
abbrev jSU:=(S (A (V 2) jSM) jSH)
abbrev Bie:=(O (Q (S jSB jSU)) (Q (S jSU jSE)))
abbrev BGW:=(S jSF (C 2 25))
abbrev BwB:=(O (Q (S jSJ BGW)) (Q (S BGW jSA)))
abbrev Bif:=(O (Q (S jSA (S jSF (C 4 23)))) (Q (S (S jSF (C 4 23)) jSE)))
abbrev BzS:=(O (Q (S jSA BC8)) (Q (S BC8 jSB)))
abbrev Bp5:=(O (Q (S jSA A6p)) BSj)
abbrev Bsw:=(O (Q (S jSA jSP)) (Q (S jSP (K 4))))
abbrev BFF:=(A jSH jSX)
abbrev BwC:=(O (Q (S jSN BFF)) (Q (S BFF jSA)))
abbrev BFG:=(S jSS jSr)
abbrev Bp6:=(O (Q (S jSJ BFG)) (Q (S BFG jSA)))
abbrev Bsx:=(O (Q (S jSN (S (C 2 1) (C 3 0)))) (Q (S (S (C 2 1) (C 3 0)) jSA)))
abbrev Bp7:=(O (Q (S jSA BC9)) (Q (S BC9 (K 4))))
abbrev BRE:=(L (O (Q (S jSA (A jSF jSM))) (Q (S (A jSF jSM) jSB))))
abbrev BRF:=(L (O (Q (S jSA (S jSs jSr))) (Q (S (S jSs jSr) jSE))))
abbrev Bp8:=(B 93 (L (Q Bia)) (L (Q Bsv)))
abbrev jSl:=(S (S jSX (V 9)) (V 26))
abbrev AkT:=(S (V 2) (C 3 14))
abbrev Bp9:=(O (Q (S jSA AkT)) (Q (S AkT jSB)))
abbrev Ak3:=(S (S (V 18) (C 4 23)) (V 27))
abbrev Bnd:=(O (Q (S jSJ Ak3)) (Q (S Ak3 jSA)))
abbrev BFH:=(S (S jSF (C 2 6)) jSx)
abbrev BzT:=(O (Q (S jSA Ak3)) (Q (S Ak3 jSE)))
abbrev AkU:=(A (S jSL (C 2 1)) (C 6 25))
abbrev Bp4:=(A (A jSF jSL) (C 2 12))
abbrev BzN:=(S (S (A (V 5) jSM) (V 27)) (V 6))
abbrev jHA:=(B 72 (B 36 (B 18 (B 9 (B 4 (B 2 (B 1 jSm jSv) (B 3 A5p jSZ)) (B 6 (B 5 jSn Amw) BVk)) (B 13 (B 11 (B 10 jSo jSa) (B 12 jSp jSb)) (B 15 (B 14 jSc Amx) BZY))) (B 27 (B 22 (B 20 (B 19 jSw Amy) (B 21 jSi jS0)) (B 24 BVl BgN)) (B 31 (B 29 (B 28 jSk (L AmW)) (B 30 ApC jSd)) (B 33 (B 32 (L BI7) (L AlX)) (B 34 (L Ap6) (B 35 Aq1 Axt)))))) (B 54 (B 45 (B 40 (B 38 (B 37 Aq2 Aqi) (B 39 A4S AuM)) (B 42 (B 41 Aq3 (L Ap7)) (B 43 (L Aq4) (B 44 BKL AtW)))) (B 49 (B 47 (B 46 AwV AwW) (B 48 AtX (L Asw))) (B 51 (B 50 (L AsT) (L AvM)) (B 52 (L A5D) (B 53 (L AxF) (L BMi)))))) (B 63 (B 58 (B 56 (B 55 (L Avp) (L Avq)) (B 57 (L Bdt) (L Avr))) (B 60 (B 59 (L AxG) (L AyR)) (B 61 A6o (B 62 (L A5E) (L jS1))))) (B 67 (B 65 (B 64 (L jS2) (L AxH)) (B 66 (L BN0) (L A5q))) (B 69 (B 68 (L BKM) (L AzD)) (B 70 (L AxI) (B 71 (L A6q) (L A5F)))))))) (B 108 (B 90 (B 81 (B 76 (B 74 (B 73 (L BN1) (L A3k)) (B 75 (L BMj) (L BN2))) (B 78 (B 77 (L AzE) (L A5r)) (B 79 (L BCE) (B 80 (L A3i) (L A1A))))) (B 85 (B 83 (B 82 jSm jS3) (B 84 jSZ jSf)) (B 87 (B 86 jSo jSa) (B 88 jSp (B 89 jSb jSc))))) (B 99 (B 94 (B 92 (B 91 jS4 jS5) (B 93 A5s jSh)) (B 96 (B 95 jS6 jS7) (B 97 jS8 (B 98 (L (Q (V 2))) jSt)))) (B 103 (B 101 (B 100 jSk A8c) (B 102 jSz jSq)) (B 105 (B 104 jSd (L BBC)) (B 106 (L A8d) (B 107 jS0 jSw)))))) (B 126 (B 117 (B 112 (B 110 (B 109 (L A8e) (L BUI)) (B 111 jSn AyS)) (B 114 (B 113 jS9 (L AyT)) (B 115 (L Ahk) (B 116 (L Ai7) (L Ai8))))) (B 121 (B 119 (B 118 (L A8f) (L Ag8)) (B 120 (L Azo) (L Aib))) (B 123 (B 122 jSj (L Aic)) (B 124 AkS (B 125 jSv A1B))))) (B 135 (B 130 (B 128 (B 127 BAO (L (Q A0Y))) (B 129 A1C (L BKN))) (B 132 (B 131 (L (Q Bbj)) A3h) (B 133 (L BAP) (B 134 (L BZb) (L BZc))))) (B 139 (B 137 (B 136 (L (T (A (A (A (A (S (A (A (S (C 3 0) (C 4 2)) (C 3 3)) (C 3 4)) (C 3 6)) (C 14 7)) (C 3 25)) (C 2 12)) (C 1 30)) jSA)) (L BBD)) (B 138 (L (O A5G (Q (S jSC jSR)))) (L A4R))) (B 141 (B 140 (L (O (Q (S jSN (A jSI jSM))) (Q (S (A jSI jSM) jSA)))) BKO) (B 142 BN3 (B 143 (L (O BMk (Q (S jSC (K 32))))) (L BAQ)))))))))
abbrev jHB:=(B 45 (B 22 (B 11 (B 5 (B 2 (B 1 jSm A5p) (B 3 jSZ (B 4 jSn Amw))) (B 8 (B 6 A2u (B 7 BAN jSf)) (B 9 jSo (B 10 jSa jSp)))) (B 16 (B 13 (B 12 jSb jSc) (B 14 Amx (B 15 jSh jSq))) (B 19 (B 17 Amy (B 18 jSi jSj)) (B 20 jSt (B 21 jSk (L AmW)))))) (B 33 (B 27 (B 24 (B 23 ApC jSd) (B 25 (L AlX) (B 26 (L Ap6) Aq1))) (B 30 (B 28 Axt (B 29 Aq2 BBE)) (B 31 Aqi (B 32 AuM Aq3)))) (B 39 (B 36 (B 34 (L Ap7) (B 35 (L Aq4) AtW)) (B 37 AwV (B 38 AwW AtX))) (B 42 (B 40 (L Asw) (B 41 (L AsT) (L AvM))) (B 43 (L AxF) (B 44 (L Avp) (L Avq))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L Avr) (L AxG)) (B 48 (L AyR) (B 49 (L jS1) (L jS2)))) (B 53 (B 51 (L AxH) (B 52 (L AzD) (L AxI))) (B 54 (L AzE) (B 55 (L A3i) (L A1A))))) (B 62 (B 59 (B 57 jS3 (B 58 jSZ jSf)) (B 60 jSa (B 61 jSb jSc))) (B 65 (B 63 jS4 (B 64 jS5 jSh)) (B 66 jS6 (B 67 jS7 jS8))))) (B 79 (B 73 (B 70 (B 69 jSi (L BAR)) (B 71 jSd (B 72 jS9 (L Ahk)))) (B 76 (B 74 (L Ai7) (B 75 (L Ai8) (L Ag8))) (B 77 (L BCF) (B 78 (L Aib) jSj)))) (B 85 (B 82 (B 80 (L Aic) (B 81 AkS A1C)) (B 83 A3h (B 84 (L BAP) (L (Q (S (A jSK jSE) jSC)))))) (B 88 (B 86 (L (Q jSK)) (B 87 B6o (L BMl))) (B 89 (L BBD) (B 90 (L BAQ) (L A4R))))))))
abbrev jHC:=(B 56 (B 28 (B 14 (B 7 (B 3 Bdv (B 5 (B 4 jSZ jSn) (B 6 Amw A2u))) (B 10 (B 8 BAN (B 9 jSf jSo)) (B 12 (B 11 jSa jSp) (B 13 jSb jSc)))) (B 21 (B 17 (B 15 Amx (B 16 jSh jSq)) (B 19 (B 18 Amy jSi) (B 20 jSj jSt))) (B 24 (B 22 jSk (B 23 (L AmW) ApC)) (B 26 (B 25 jSd (L AlX)) (B 27 (L Ap6) Aq1))))) (B 42 (B 35 (B 31 (B 29 Axt (B 30 Aq2 BBE)) (B 33 (B 32 Aqi A4S) (B 34 AuM Aq3))) (B 38 (B 36 (L Ap7) (B 37 (L Aq4) AtW)) (B 40 (B 39 AwV AwW) (B 41 AtX (L Asw))))) (B 49 (B 45 (B 43 (L AsT) (B 44 (L AvM) (L A5D))) (B 47 (B 46 (L AxF) (L Avp)) (B 48 (L Avq) (L Avr)))) (B 52 (B 50 (L AxG) (B 51 (L AyR) A6o)) (B 54 (B 53 (L jS1) (L jS2)) (B 55 (L AxH) (L A5q))))))) (B 84 (B 70 (B 63 (B 59 (B 57 (L AzD) (B 58 (L AxI) (L A6q))) (B 61 (B 60 (L A5F) (L A3k)) (B 62 (L AzE) (L A5r)))) (B 66 (B 64 (L BCE) (B 65 (L A3i) (L A1A))) (B 68 (B 67 jSm jS3) (B 69 jSZ jSf)))) (B 77 (B 73 (B 71 jSa (B 72 jSb jSc)) (B 75 (B 74 jS4 jS5) (B 76 jSh jS6))) (B 80 (B 78 jS7 (B 79 jS8 jSi)) (B 82 (B 81 jSk jSq) (B 83 (L BAR) jSd))))) (B 98 (B 91 (B 87 (B 85 AyS (B 86 jS9 (L AyT))) (B 89 (B 88 (L Ahk) (L Ai7)) (B 90 (L Ai8) (L Ag8)))) (B 94 (B 92 (L BCF) (B 93 (L Azo) (L Aib))) (B 96 (B 95 jSj (L Aic)) (B 97 AkS A1B)))) (B 105 (B 101 (B 99 A1C (B 100 (L BKN) A3h)) (B 103 (B 102 (L BAP) (L (Q (S (A jSK (K 4)) jSC)))) (B 104 (L (Q jSK)) B6o))) (B 108 (B 106 (L (O (Q (S jSA jSK)) (Q (S jSK (K 8))))) (B 107 (L BMl) (L BBD))) (B 110 (B 109 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L BAQ)) (B 111 (L (O A5G (Q (S jSC (K 4))))) (L A4R))))))))
abbrev jHD:=(B 99 (B 49 Bbm (B 74 (B 61 BiZ (B 67 (B 64 Bdx BgO) (B 70 BgP (B 72 (B 71 BN5 (L A5E)) (B 73 (L jS1) (L jS2)))))) (B 86 (B 80 (B 77 Bdy Bdz) (B 83 Bnb Bd0)) (B 92 (B 89 Bnc Bd1) (B 95 (B 93 (L (Q Bia)) (B 94 (L (Q Bsv)) (L (Q BRG)))) (B 97 Bib (B 98 (L (Q BVp)) jSm))))))) (B 149 (B 124 (B 111 (B 105 (B 102 (B 100 jS3 (B 101 jSZ jSf)) (B 103 jSo (B 104 jSa jSp))) (B 108 (B 106 jSb (B 107 jSc jS4)) (B 109 jS5 (B 110 A5s jSh)))) (B 117 (B 114 (B 112 jS6 (B 113 jS7 jS8)) (B 115 jSi (B 116 jSt jSk))) (B 120 (B 118 A8c (B 119 (L BXp) jSz)) (B 122 (B 121 jSq jSd) (B 123 (L BBC) (L A8d)))))) (B 136 (B 130 (B 127 (B 125 jS0 (B 126 jSw (L A8e))) (B 128 (L BUI) (B 129 jSn AyS))) (B 133 (B 131 jS9 (B 132 (L AyT) (L Ahk))) (B 134 (L Ai7) (B 135 (L Ai8) (L A8f))))) (B 142 (B 139 (B 137 (L Ag8) (B 138 (L BCF) (L Azo))) (B 140 (L Aib) (B 141 jSj (L Aic)))) (B 145 (B 143 AkS (B 144 jSv A1B)) (B 147 (B 146 BSl BAO) (B 148 A1C (L BKN))))))) (B 174 (B 161 (B 155 (B 152 (B 150 A3h (B 151 (L BAP) (L BZb))) (B 153 (L BZc) (B 154 (L (Q (S jSC jSK))) (L (Q (S (A jSK (K 8)) jSC)))))) (B 158 (B 156 (L (Q jSK)) (B 157 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 1089 0) (C 265 1)) (C 1086 2)) (C 269 3)) (C 618 4)) (C 155 5)) (C 269 6)) (C 3789 7)) (C 431 8)) (C 166 9)) (C 137 25)) (C 71 10)) (C 3 11)) (C 83 13)) (C 68 32)) jSA)) (L BMl))) (B 159 (L BBD) (B 160 (L (O (Q (S jSA jSK)) (Q (S jSK jSR)))) (L BgQ))))) (B 167 (B 164 (B 162 (L (O BMk (Q (S jSC (K 24))))) (B 163 (L (O (Q (S (K 64) jST)) (Q (S jST (K 128))))) (L (O (Q (S jSR jSu)) (Q (S jSu (K 32))))))) (B 165 (L (O (Q (S (K 32) jSK)) (Q (S jSK (K 48))))) (B 166 (L (O (Q (S jSA jSu)) (Q (S jSu jSR)))) (L (O (Q (S (K 128) jST)) (Q (S jST (K 192)))))))) (B 170 (B 168 (L (O (Q (S (K 48) jSK)) (Q (S jSK (K 64))))) (B 169 (L (O (Q (S (K 192) jST)) (Q (S jST (K 256))))) (L (O (Q (S (K 80) jSC)) (Q (S jSC (K 88))))))) (B 172 (B 171 (L (O (Q (S (K 256) jST)) (Q (S jST (K 320))))) (L (O (Q (S (N jSR) jSu)) (Q (S jSu jSA))))) (B 173 (L (O (Q (S jSR jSK)) (Q (S jSK (K 32))))) (L (O (Q (S (K 48) jSC)) (Q (S jSC (K 56)))))))))) (B 186 (B 180 (B 177 (B 175 (L (O (Q (S (K 64) jSK)) (Q (S jSK (K 80))))) (B 176 (L (O (Q (S (N (K 32)) jSu)) (Q (S jSu (N jSR))))) (L Bic))) (B 178 (L A4R) (B 179 (L (O (Q (S (N (K 8)) (S jST (C 3 23)))) (Q (S (S jST (C 3 23)) jSA)))) (L Bid)))) (B 183 (B 181 BKO (B 182 BRH BPk)) (B 184 (L Bie) (B 185 BN3 (L BwB))))) (B 192 (B 189 (B 187 (L Bif) (B 188 (L BzS) (L Bp5))) (B 190 (L Bsw) (B 191 (L BwC) (L (O (Q (S jSA (A jSs jSG))) (Q (S (A jSs jSG) jSE))))))) (B 195 (B 193 (L Bp6) (B 194 (L Bsx) (L Bp7))) (B 197 (B 196 BRE (L (O A5G (Q (S jSC (K 8)))))) (B 198 BRF (L (O (Q (S jSA (V 8))) (Q (S (V 8) jSB))))))))))))
abbrev jHE:=(B 98 (B 49 Bbm (B 73 (B 61 BiZ (B 67 (B 64 Bdx BgO) (B 70 BgP (B 71 BN5 (B 72 (L A5E) (L jS1)))))) (B 85 (B 79 (B 76 (B 74 (L jS2) (B 75 (L AxH) (L BN0))) (B 77 (L A5q) (B 78 (L BKM) (L AzD)))) (B 82 (B 80 (L AxI) (B 81 (L A6q) (L A5F))) (B 83 (L BN1) (B 84 (L A3k) (L BMj))))) (B 91 (B 88 (B 86 (L BN2) (B 87 (L AzE) Bkq)) (B 89 (L A5r) (B 90 (L BCE) (L A3i)))) (B 94 (B 92 (L A1A) Bp8) (B 96 (B 95 (L (Q BRG)) (L (Q Bd2))) (B 97 (L (Q Bd3)) (L (Q BVp))))))))) (B 147 (B 122 (B 110 (B 104 (B 101 (B 99 jSm (B 100 jS3 jSZ)) (B 102 jSf (B 103 jSo jSa))) (B 107 (B 105 jSp (B 106 jSb jSc)) (B 108 jS4 (B 109 jS5 A5s)))) (B 116 (B 113 (B 111 jSh (B 112 jS6 jS7)) (B 114 jS8 (B 115 jSi (L (Q (V 2)))))) (B 119 (B 117 jSt (B 118 jSk A8c)) (B 120 (L BXp) (B 121 jSz jSq))))) (B 134 (B 128 (B 125 (B 123 (L BAR) (B 124 jSd (L BBC))) (B 126 (L A8d) (B 127 jSw (L A8e)))) (B 131 (B 129 jSn (B 130 AyS jS9)) (B 132 (L AyT) (B 133 (L Ahk) (L Ai7))))) (B 140 (B 137 (B 135 (L Ai8) (B 136 (L A8f) (L Ag8))) (B 138 (L Azo) (B 139 (L Aib) jSj))) (B 143 (B 141 (L Aic) (B 142 AkS jSv)) (B 145 (B 144 A1B BSl) (B 146 BAO (L (Q A0Y)))))))) (B 171 (B 159 (B 153 (B 150 (B 148 A1C (B 149 (L (Q (S jSR (V 31)))) (L (Q Bbj)))) (B 151 A3h (B 152 (L (O (Q (S (V 30) jSA)) (Q (A (S (N jSR) jSH) jSM)))) (L (O (Q (S (V 30) (K 32))) (Q (A (S jSR jSH) jSM))))))) (B 156 (B 154 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 597 0) (C 107 1)) (C 607 2)) (C 159 3)) (C 307 4)) (C 85 5)) (C 159 6)) (C 2076 7)) (C 290 8)) (C 38 9)) (C 99 25)) (C 1 10)) (C 45 12)) (C 19 13)) (C 20 30)) jSA)) (B 155 (L BgQ) (L (O (Q (S (K 4) jSC)) (Q (S jSC (K 6))))))) (B 157 BRH (B 158 (L BzS) (L Bp5))))) (B 165 (B 162 (B 160 (L Bsw) (B 161 (L BwC) (L BwB))) (B 163 (L Bif) (B 164 (L (O (Q (S jSA BGW)) (Q (S BGW jSE)))) (L (O (Q (S jSA (V 13))) (Q (S (V 13) jSB))))))) (B 168 (B 166 (L (O (Q (S jSA BFF)) (Q (S BFF jSB)))) (B 167 BN3 (L (O (Q (S jSJ jSl)) (Q (S jSl jSA)))))) (B 169 (L (O (Q (S jSA BFG)) (Q (S BFG jSE)))) (B 170 BRF (L (O (Q (S jSE jSC)) (Q (S jSC (K 4)))))))))) (B 183 (B 177 (B 174 (B 172 (L (O (Q (S jSA jSl)) (Q (S jSl jSE)))) (B 173 (L BAQ) (L Bp9))) (B 175 (L Bnd) (B 176 (L (O (Q (S jSe BFH)) (Q (S BFH jSA)))) (L BzT)))) (B 180 (B 178 (L (O (Q (S jSJ jSH)) (Q (S jSH jSN)))) (B 179 (L (O (Q (S (K 4) jSP)) (Q (S jSP (K 8))))) BPk)) (B 181 (L (O (Q (S jSB (V 4))) (Q (S (V 4) jSE)))) (B 182 (L (O (Q (S jSA (S (C 4 2) (C 3 0)))) (Q (S (S (C 4 2) (C 3 0)) jSB)))) (L Bie))))) (B 189 (B 186 (B 184 (L A4R) (B 185 BKO (L Bp6))) (B 187 (L Bp7) (B 188 (L (O (Q (S jSA (S jSL jSD))) (Q (S (S jSL jSD) jSB)))) BRE))) (B 192 (B 190 (L (O (Q (S jSe AkU)) (Q (S AkU jSJ)))) (B 191 (L Bsx) (L Bic))) (B 194 (B 193 (L Bid) (L (O (Q (S jSE jSl)) (Q (S jSl (K 4)))))) (B 195 (L (O (Q (S jSA AkU)) (Q (S AkU jSE)))) (L (O (Q (S jSJ AkU)) (Q (S AkU jSA))))))))))))
abbrev jHF:=(B 92 (B 46 (B 23 (B 11 (B 5 (B 2 (B 1 jSm jSv) (B 3 A5p (B 4 jSZ jSn))) (B 8 (B 6 Amw (B 7 A2u BAN)) (B 9 jSf (B 10 jSo jSa)))) (B 17 (B 14 (B 12 jSp (B 13 jSb jSc)) (B 15 Amx (B 16 jSh jSz))) (B 20 (B 18 jSq (B 19 jSw Amy)) (B 21 jSi (B 22 jS0 jSj))))) (B 34 (B 28 (B 25 (B 24 (L (Q (A (D 4) (V 25)))) (L (Q (A (V 4) (V 25))))) (B 26 (L BVm) (B 27 jSt (L Bkp)))) (B 31 (B 29 jSk (B 30 (L AmW) ApC)) (B 32 jSd (B 33 Bbl Bdw)))) (B 40 (B 37 (B 35 (L BI7) (B 36 (L AlX) (L Ap6))) (B 38 Aq1 (B 39 Axt Aq2))) (B 43 (B 41 BBE (B 42 Aqi A4S)) (B 44 AuM (B 45 Aq3 (L Ap7))))))) (B 69 (B 57 (B 51 (B 48 (B 47 (L Aq4) (L (Q BBF))) (B 49 (L (Q (A BBF jSQ))) (B 50 BKL AtW))) (B 54 (B 52 AwV (B 53 (L (Q (A BN4 (V 26)))) AwW)) (B 55 AtX (B 56 (L Bbn) (L Asw))))) (B 63 (B 60 (B 58 (L AsT) (B 59 (L AvM) (L A5D))) (B 61 (L AxF) (B 62 (L BMi) (L Avp)))) (B 66 (B 64 (L Avq) (B 65 (L Bdt) (L Avr))) (B 67 (L AxG) (B 68 (L AyR) A6o))))) (B 80 (B 74 (B 71 (B 70 (L (Q (S jSB (V 8)))) BN5) (B 72 (L A5E) (B 73 (L jS1) (L jS2)))) (B 77 Bdy Bdz)) (B 86 (B 83 Bnb Bd0) (B 89 Bnc Bd1))))) (B 138 (B 115 (B 103 (B 97 (B 94 Bp8 (B 95 (L (Q BRG)) Bib)) (B 100 (B 98 (L (Q BVp)) (B 99 jSm jS3)) (B 101 jSZ (B 102 jSf jSo)))) (B 109 (B 106 (B 104 jSa (B 105 jSp jSb)) (B 107 jSc (B 108 jS4 jS5))) (B 112 (B 110 A5s (B 111 jSh jS6)) (B 113 jS7 (B 114 jS8 jSi))))) (B 126 (B 120 (B 117 (B 116 (L (Q (V 2))) jSt) (B 118 jSk (B 119 A8c (L BXp)))) (B 123 (B 121 jSz (B 122 jSq (L BAR))) (B 124 jSd (B 125 (L BBC) (L A8d))))) (B 132 (B 129 (B 127 jS0 (B 128 jSw (L A8e))) (B 130 jSn (B 131 AyS jS9))) (B 135 (B 133 (L AyT) (B 134 (L Ahk) (L Ai7))) (B 136 (L Ai8) (B 137 (L A8f) (L Ag8))))))) (B 161 (B 149 (B 143 (B 140 (B 139 (L BCF) (L Azo)) (B 141 (L Aib) (B 142 jSj (L Aic)))) (B 146 (B 144 AkS (B 145 jSv A1B)) (B 147 BSl (B 148 BAO (L (Q A0Y)))))) (B 155 (B 152 (B 150 (L (T (A (S (A (A (S (A (S (S (A (A (S (S (C 14293454964 0) (C 2250752174 1)) (C 17382068852 2)) (C 4456381378 3)) (C 8691034426 4)) (C 1992819472 5)) (C 4456381378 6)) (C 50321516179 7)) (C 7066027454 8)) (C 640372456 9)) (C 4065023026 25)) (C 148966949 10)) (C 320186228 13)) jSA)) (B 151 (L (O (Q (S jSA jSy)) (Q (S jSy (K 64))))) (L (O (Q (S jSA jSU)) (Q (S jSU jSB)))))) (B 153 (L Bnd) (B 154 (L BzT) (L (O (Q (S jSA Bp4)) (Q (S Bp4 (K 4)))))))) (B 158 (B 156 (L (O (Q (S jSA jSH)) (Q (S jSH jSB)))) (B 157 (L Bp9) (L (O (Q (S jSe Ak3)) (Q (S Ak3 jSJ)))))) (B 159 (L (O (Q (S (N (K 6)) jSU)) (Q (S jSU (N (K 5)))))) (B 160 BPk (L (O (Q (S (K 12) jSC)) (Q (S jSC (K 14)))))))))) (B 173 (B 167 (B 164 (B 162 BRE (B 163 (L (O (Q (S jSN AkT)) (Q (S AkT jSA)))) (L (O (Q (S (N (K 5)) jSU)) (Q (S jSU jSe)))))) (B 165 (L (O (Q (S (K 14) jSC)) (Q (S jSC jSR)))) (B 166 (L (O (Q (S jSJ AkT)) (Q (S AkT jSN)))) (L (O (Q (S jSe jSU)) (Q (S jSU (N (K 3))))))))) (B 170 (B 168 (L (O (Q (S jSR jSP)) (Q (S jSP (K 20))))) (B 169 (L (O (Q (S (K 64) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 20) jSP)) (Q (S jSP (K 24))))))) (B 171 (L (O (Q (S (N (K 3)) jSU)) (Q (S jSU jSJ)))) (B 172 (L (O BMk (Q (S jSC (K 18))))) (L (O (Q (S jSJ jSU)) (Q (S jSU jSN)))))))) (B 179 (B 176 (B 174 (L (O (Q (S (K 8) jSP)) (Q (S jSP (K 12))))) (B 175 (L (O (Q (S (K 12) jSP)) (Q (S jSP jSR)))) (L (O (Q (S (K 4) (S BFH jSV))) (Q (S (S BFH jSV) (K 8))))))) (B 177 (L (O (Q (S jSN (A AmV jSG))) (Q (S (A AmV jSG) jSA)))) (B 178 BRF (L (O (Q (S (K 18) jSC)) (Q (S jSC (K 20)))))))) (B 182 (B 180 BRH (B 181 (L (O (Q (S jSA BzN)) (Q (S BzN jSE)))) (L (O (Q (S jSN jSQ)) (Q (S jSQ jSA)))))) (B 183 (L (O (Q (S (K 6) jSl)) (Q (S jSl (K 8))))) (B 184 (L (O (Q (S (K 4) jSl)) (Q (S jSl (K 6))))) (L (O (Q (S jSA jSQ)) (Q (S jSQ jSB))))))))))))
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
