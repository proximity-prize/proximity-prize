import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.CV
open Int.Internal.Linear
open Lean (RArray)
abbrev apH:ℤ:=1208925819614629174706176
abbrev Vec:=ℕ->ℤ
abbrev axx:=Vec->ℤ
def bH0 (x:Vec):Vec:=fun i=>x (i+1)
inductive SL:ℤ->ℤ->axx->Prop
 | done {r:ℤ} (h:0<=r):SL 0 r (fun _=>0)
 | put {p r:ℤ} {f:axx} (a:ℤ) (ha: |a| <= r) (h:SL p r f):
  SL (a + apH*p) r (fun x=>a*x 0 + f (bH0 x))
lemma SL.nonnegative {p r f} (u:SL p r f):0<=r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact(abs_nonneg _).trans ha
lemma SL.weaken {p r s f} (u:SL p r f) (h:r<=s):SL p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
lemma SL.total {p q r t f g} (u:SL p r f) (v:SL q t g):
 SL (p+q) (r+t) (fun x=>f x + g x):=by
 induction u generalizing q g t with
 | done h =>
  simp only[zero_add]
  exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih =>
  cases v with
  | done ht =>
   simp only[add_zero]
   exact(SL.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v =>
   have h:=SL.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
   rw[show a+apH*p+(b+apH*q)=a+b+apH*(p+q) by ring]
   convert h using 1
   funext x
   ring
lemma SL.scale {p r f} (k:ℤ) (u:SL p r f):
 SL (k*p) (|k| *r) (fun x=>k*f x):=by
 induction u with
 | done h =>
  simp only[mul_zero]
  exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih =>
  have h:=SL.put (k*a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw[show k*(a+apH*p)=k*a+apH*(k*p) by ring]
  convert h using 1
  funext x
  ring
lemma SL.zero {p r f} (u:SL p r f) (bound:r < apH) (b:p=0)
 (x:Vec):f x=0:=by
 induction u generalizing x with
 | done=>rfl
 | @put p r f a ha _ ih =>
  have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
  have z:a=0/\p=0:=by unfold apH at *;omega
  simp only[z.1,zero_mul,zero_add]
  exact ih bound z.2 _
structure Code where
 val:ℤ
 rad:ℤ
def coeff (i:ℕ):Code:=⟨apH^i,1⟩
def inc (u v:Code):Code:=⟨u.val + v.val,u.rad + v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a * u.val, |a| * u.rad⟩
def atom (n:ℤ):Code:=⟨n,|n|⟩
def diff (u v:Code):Code:=⟨u.val-v.val,u.rad + v.rad⟩
abbrev aew (q:Code) (f:axx):=SL q.val q.rad f
lemma bzh (i:ℕ):aew (coeff i) (fun x=>x i):=by
 induction i with
 | zero =>
  have a:=SL.put 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
  simpa [aew,coeff] using a
 | succ i ih =>
  have a:=SL.put 0 (show |(0:ℤ)| <= (coeff i).rad by simp[coeff]) ih
  simpa [aew,coeff,bH0,pow_succ',apH] using a
lemma aDN (n:ℤ):aew (atom n) (fun x=>n*x 0):=by
 have h:=SL.put n le_rfl (.done (abs_nonneg _))
 simpa [aew,atom] using h
lemma azg {u v f g} (a:aew u f) (b:aew v g):
 aew (diff u v) (fun x=>f x-g x):=by
 simpa [diff,aew,sub_eq_add_neg] using a.total (b.scale (-1))
def encode:Expr->Code
 | .num k=>atom k
 | .var i=>coeff (i+1)
 | .add a b=>inc (encode a) (encode b)
 | .sub a b=>diff (encode a) (encode b)
 | .neg a=>mul (-1) (encode a)
 | .mulL k a | .mulR a k=>mul k (encode a)
def eval:Expr->axx
 | .num k=>fun x=>k * x 0
 | .var i=>fun x=>x (i+1)
 | .add a b=>fun x=>eval a x + eval b x
 | .sub a b=>fun x=>eval a x-eval b x
 | .neg a=>fun x=>-eval a x
 | .mulL k a | .mulR a k=>fun x=>k * eval a x
lemma enc_ok (e:Expr):aew (encode e) (eval e):=by
 induction e with
 | num k=>exact aDN k
 | var i=>exact bzh _
 | add _ _ a b=>exact a.total b
 | sub _ _ a b=>exact azg a b
 | neg _ a=>simpa [aew,eval,encode,mul] using a.scale (-1)
 | mulL k _ a | mulR _ k a=>exact a.scale k
def inputs (c:Context):Vec
 | 0=>1
 | i+1=>c.get i
lemma bG7 (c:Context) (e:Expr):eval e (inputs c)=e.denote c:=by
 induction e<;>simp[eval,inputs,Expr.denote,Var.denote, *,mul_comm]
inductive jE where
 | le (a b:Expr)
 | lt (a b:Expr)
 | alt (l r:jE)
 | both (l r:jE)
def seen (c:Context):jE->Prop
 | .le a b=>a.denote c<=b.denote c
 | .lt a b=>a.denote c < b.denote c
 | .alt p q=>seen c p\/seen c q
 | .both p q=>seen c p/\seen c q
def pick (s:Bool):jE->jE
 | .alt p q=>bif s then q else p
 | p=>p
def project (s:Bool):jE->jE
 | .both p q=>bif s then q else p
 | p=>p
def row:jE->Code
 | .le a b=>diff (encode a) (encode b)
 | .lt a b=>diff (inc (encode a) (atom 1)) (encode b)
 | _=>atom 0
def Can (c:Context) (q:Code):= ∃ f,aew q f/\f (inputs c)<=0
lemma aqO (c:Context):Can c (atom 0):=
 ⟨_,aDN 0,by simp⟩
abbrev axD:=Nat->jE
def known (c:Context) (g:axD):Prop:= ∀ i,seen c (g i)
def follow (g:axD) (i:Nat) (s:Bool):axD:=
 fun j=>bif Nat.beq j i then pick s (g i) else g j
lemma choose {c:Context} {g:axD} (h:known c g) (i:Nat):
  known c (follow g i false)\/known c (follow g i true):=by
 have a (s:Bool) (hs:seen c (pick s (g i))):known c (follow g i s):=by
  intro j
  by_cases e:j=i
  ·simpa [follow,e] using hs
  ·simpa [follow,e] using h j
 have split:seen c (pick false (g i))\/seen c (pick true (g i)):=by
  have u:=h i
  cases eq:g i<;>rw[eq] at u<;>simp_all only[pick,seen,Bool.cond_false,Bool.cond_true,or_self]
  tauto
 exact split.imp (a false) (a true)
lemma extract {c:Context} {u:jE} (h:seen c u) (s:Bool):
 Can c (row (project s u)):=by
 have a:seen c (project s u):=by
  cases u<;>cases s<;>simp[project,seen] at *<;>tauto
 generalize project s u=v at a ⊢
 cases v with
 | le x y =>
   refine⟨_,azg (enc_ok x) (enc_ok y),?_⟩
   simp only[bG7]
   exact sub_nonpos.mpr a
 | lt x y =>
   have b:aew (inc (encode x) (atom 1)) (fun v=>eval x v + 1 * v 0):=
    (enc_ok x).total (aDN 1)
   refine⟨_,azg b (enc_ok y),?_⟩
   simp only[bG7,inputs,one_mul]
   exact sub_nonpos.mpr (Int.add_one_le_of_lt a)
 | alt | both=>exact aqO _
lemma combine {c:Context} {x y:Code} (m:ℕ) (p:Can c x) (q:Can c y):
 Can c (inc (mul m x) y):=by
 obtain⟨f,a,u⟩ := p
 obtain⟨g,b,v⟩ := q
 exact⟨_,(a.scale (m:ℤ)).total b,
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) u) v⟩
def uzV (x:Code):Bool:=
 decide (0 < x.val) && decide (x.rad + x.val < apH)
lemma SK {c:Context} {x:Code} (p:Can c x) (b:uzV x):False:=by
 obtain⟨f,a,u⟩ := p
 simp only[uzV,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=azg a (aDN x.val)
 have e:(diff x (atom x.val)).rad < apH:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have g:=d.zero e (sub_self _) (inputs c)
 simp only[inputs,mul_one,sub_eq_zero] at g
 exact b.1.not_ge (g ▸ u)
def uq0 (g:axD) (c b i:Nat):Code:=
 let z:=b >>> (i * c)
 let a:=(z % (1 <<< c))/2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z/2 % 1024))))
noncomputable def cqm (g:axD) (b n a:Nat):Code:=
 Nat.rec (motive:=fun _=>Code) (atom 0)
  (fun i c=>inc (uq0 g b a i) c) n
lemma nonpos {c:Context} {g:axD} (h:known c g) (b n k:Nat):
 Can c (cqm g b n k):=by
 induction n with
 | zero=>exact aqO _
 | succ n ih =>
  change Can c (inc (uq0 g b k n) (cqm g b n k))
  unfold uq0
  exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i:Nat) (l r:Proof)
 | sum (bits n k:Nat)
def uqs (a g:axD):axD:=
 fun i=>bif Nat.ble 512 i then a (i-512) else g i
lemma u1y {c:Context} {a g:axD}
 (b:known c a) (h:known c g):
 known c (uqs a g):=by
 intro i
 unfold uqs
 cases Nat.ble 512 i
 ·exact h i
 ·exact b (i-512)
noncomputable def valid (a g:axD):Proof->Bool
 | .sum b n k=>uzV (cqm (uqs a g) b n k)
 | .step i p q=>valid a (follow g i false) p && valid a (follow g i true) q
lemma impossible {c:Context} {d g:axD} (e:known c d)
 (t:Proof) (h:known c g) (a:valid d g t):False:=by
 induction t generalizing g with
 | sum b n k =>
  exact SK (nonpos (u1y e h) b n k) a
 | step i p q ih jh =>
  rw[valid,Bool.and_eq_true] at a
  exact(choose h i).elim (fun l=>ih l a.1) (fun r=>jh r a.2)
def present (c:Context):RArray jE->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\present c b
lemma load {c:Context} {t:RArray jE} (h:present c t):
 known c t.get:=by
 intro i
 induction t with
 | leaf f=>exact h
 | branch n a b l r =>
  change present c a/\present c b at h
  rw[RArray.get_eq_getImpl]
  simp only[RArray.getImpl]
  split
  ·rw[<- RArray.get_eq_getImpl];exact l h.1
  ·rw[<- RArray.get_eq_getImpl];exact r h.2
lemma iIl (c:Context) (t:RArray jE) (p:Proof)
 (h:present c t) (a:valid t.get t.get p):False:=
 impossible (load h) p (load h) a
end ProximityPrize.SubmissionBinaryLower.CV
namespace ProximityPrize.SubmissionBinaryLower.aef
open Int.Internal.Linear
open Lean (RArray)
open CV (Code jE axD Proof pick project follow uqs present)
def bwb:Int->Int
 | .ofNat n => .ofNat n
 | .negSucc n => .ofNat (n+1)
lemma eyr (a:Int):bwb a = |a| := by
 cases a with
 | ofNat n=>simp[bwb]
 | negSucc n =>
  show Int.ofNat (n+1) = |Int.negSucc n|
  rw[abs_of_neg (Int.negSucc_lt_zero n),Int.negSucc_eq,Int.ofNat_eq_coe]
  push_cast;ring
lemma aVT (a b:Int):Int.add a b=a + b:=rfl
lemma a3M (a b:Int):Int.sub a b=a-b:=rfl
lemma hmul (a b:Int):Int.mul a b=a * b:=rfl
lemma bUu (a:Int):Int.neg a=-a:=rfl
lemma dLU:CV.apH=1208925819614629174706176:=rfl
def encode:Expr->Code
 | .num k=>⟨k,bwb k⟩
 | .var i=>⟨Int.ofNat (1 <<< (80*(i+1))),1⟩
 | .add a b=>⟨Int.add (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .sub a b=>⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .neg a=>⟨Int.neg (encode a).val,(encode a).rad⟩
 | .mulL k a | .mulR a k=>⟨Int.mul k (encode a).val,Int.mul (bwb k) (encode a).rad⟩
lemma encode_eq (e:Expr):encode e=CV.encode e:=by
 induction e with
 | num k=>simp only[encode,CV.encode,CV.atom,eyr]
 | var i =>
  have h:(Int.ofNat (1 <<< (80*(i+1))):Int)=(1208925819614629174706176:Int)^(i+1):=by
   rw[Nat.shiftLeft_eq,one_mul,Int.ofNat_eq_coe,Nat.cast_pow,pow_mul];norm_num
  simp only[encode,CV.encode,CV.coeff,dLU,h]
 | add a b iha ihb=>simp only[encode,CV.encode,CV.inc,iha,ihb,aVT]
 | sub a b iha ihb=>simp only[encode,CV.encode,CV.diff,iha,ihb,a3M,aVT]
 | neg a ih =>
  simp only[encode,CV.encode,CV.mul,ih,bUu]
  congr 1<;>simp
 | mulL k a ih=>simp only[encode,CV.encode,CV.mul,ih,eyr,hmul]
 | mulR a k ih=>simp only[encode,CV.encode,CV.mul,ih,eyr,hmul]
lemma cQf (e:Expr):0<=(CV.encode e).rad:=by
 induction e with
 | num k=>simp[CV.encode,CV.atom]
 | var i=>simp[CV.encode,CV.coeff]
 | add a b iha ihb=>simp only[CV.encode,CV.inc];omega
 | sub a b iha ihb=>simp only[CV.encode,CV.diff];omega
 | neg a ih=>simp only[CV.encode,CV.mul];simpa using ih
 | mulL k a ih=>simp only[CV.encode,CV.mul];exact mul_nonneg (abs_nonneg _) ih
 | mulR a k ih=>simp only[CV.encode,CV.mul];exact mul_nonneg (abs_nonneg _) ih
structure Acc where
 p:Nat
 n:Nat
 r:Nat
def toCode (x:Acc):Code:=⟨(x.p:Int)-x.n,x.r⟩
def ofCode (c:Code):Acc:=⟨c.val.toNat,(Int.neg c.val).toNat,c.rad.toNat⟩
def blu:jE->Code
 | .le a b=>⟨Int.sub (encode a).val (encode b).val,Int.add (encode a).rad (encode b).rad⟩
 | .lt a b=>⟨Int.sub (Int.add (encode a).val 1) (encode b).val,
  Int.add (Int.add (encode a).rad 1) (encode b).rad⟩
 | _=>⟨0,0⟩
def bgE (f:jE):Acc:=ofCode (blu f)
lemma dDB (f:jE):blu f=CV.row f:=by
 cases f with
 | le a b=>simp only[blu,CV.row,CV.diff,encode_eq,a3M,aVT]
 | lt a b =>
  simp only[blu,CV.row,CV.diff,CV.inc,CV.atom,encode_eq,a3M,aVT]
  simp
 | alt l r=>simp[blu,CV.row,CV.atom]
 | both l r=>simp[blu,CV.row,CV.atom]
lemma iYD (f:jE):0<=(CV.row f).rad:=by
 cases f with
 | le a b=>simp only[CV.row,CV.diff];have:=cQf a;have:=cQf b;omega
 | lt a b =>
  simp only[CV.row,CV.diff,CV.inc,CV.atom]
  have:=cQf a;have:=cQf b;simp;omega
 | alt l r=>simp[CV.row,CV.atom]
 | both l r=>simp[CV.row,CV.atom]
lemma iYy (f:jE):toCode (bgE f)=CV.row f:=by
 have h:=iYD f
 rw[<- dDB] at h ⊢
 simp only[bgE,ofCode,toCode]
 congr 1
 ·exact Int.toNat_sub_toNat_neg _
 ·exact Int.toNat_of_nonneg h
def fkZ (s:Bool):jE->Acc
 | .le a b=>bgE (.le a b)
 | .lt a b=>bgE (.lt a b)
 | .alt _ _=>⟨0,0,0⟩
 | .both p q=>bif s then bgE q else bgE p
lemma iYz (s:Bool) (f:jE):fkZ s f=bgE (project s f):=by
 cases f<;>cases s<;>rfl
def atN {α:Type} (g:Nat->α) (a:Nat):α:=
 Nat.rec (motive:=fun _=>α) (g 0) (fun m _=>g (Nat.succ m)) a
lemma i4j {α:Type} (g:Nat->α) (a:Nat):atN g a=g a:=by
 cases a<;>rfl
def bCL (x:Acc) (a:Nat) (c:Acc):Acc:=
 ⟨Nat.add x.p (Nat.mul a c.p),Nat.add x.n (Nat.mul a c.n),Nat.add x.r (Nat.mul a c.r)⟩
lemma cTs (x:Acc) (a:Nat) (c:Acc):
  toCode (bCL x a c)=CV.inc (CV.mul (Int.ofNat a) (toCode c)) (toCode x):=by
 simp only[bCL,toCode,CV.inc,CV.mul,Int.ofNat_eq_coe,Nat.add_eq,Nat.mul_eq,
   Nat.abs_cast]
 congr 1<;>push_cast<;>ring
def b4T (x:Acc):Bool:=Nat.blt x.n x.p && Nat.blt (Nat.add x.r x.p) (Nat.add 1208925819614629174706176 x.n)
lemma ctl (x:Acc) (h:b4T x=true):CV.uzV (toCode x)=true:=by
 simp only[b4T,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
 show (decide (0 < ((x.p:Int)-x.n)) && decide ((x.r:Int) + ((x.p:Int)-x.n) < CV.apH))=true
 rw[dLU]
 simp only[Bool.and_eq_true,decide_eq_true_eq]
 omega
def dNT (b g:axD) (a:Nat) (s:Bool):Acc:=
 bif Nat.ble 512 a then atN (fun j=>fkZ s (b j)) (a-512) else atN (fun j=>fkZ s (g j)) a
def f2A (b g:axD) (a:Nat) (s:Bool):Acc:=
 bif s then dNT b g a true else dNT b g a false
lemma iAB (b g:axD) (a:Nat) (s:Bool):
  f2A b g a s=bgE (project s (uqs b g a)):=by
 have h:dNT b g a s=bgE (project s (uqs b g a)):=by
  unfold dNT uqs
  cases Nat.ble 512 a<;>simp only[cond,i4j,iYz]
 cases s<;>exact h
def bWj (a g:axD) (b n k:Nat):Acc:=
 Nat.rec (motive:=fun _=>Acc) ⟨0,0,0⟩ (fun i c =>
   let z:=k >>> (i*b)
   bCL c ((z % (1 <<< b))/2048) (f2A a g (z/2 % 1024) (Nat.beq (z%2) 1))) n
lemma iXL (a g:axD) (b n k:Nat):
  toCode (bWj a g b n k)=CV.cqm (uqs a g) b n k:=by
 induction n with
 | zero=>simp[bWj,CV.cqm,toCode,CV.atom]
 | succ n ih =>
   change toCode (bCL (bWj a g b n k) _ _)=CV.inc (CV.uq0 (uqs a g) b k n) (CV.cqm (uqs a g) b n k)
   rw[cTs,ih,iAB,iYy]
   rfl
def dC8 (g:axD) (i:Nat) (s:Bool):axD:=
 fun j => @Bool.rec (fun _=>jE) (g j) (pick s (g i)) (Nat.beq j i)
lemma fN2 (g:axD) (i:Nat) (s:Bool):dC8 g i s=follow g i s:=by
 funext j;unfold dC8 follow;cases Nat.beq j i<;>rfl
def cff (a g:axD):Proof->Bool
 | .sum b n k=>b4T (bWj a g b n k)
 | .step i p q=>cff a (dC8 g i false) p && cff a (dC8 g i true) q
lemma iqX (a:axD) (p:Proof):
  ∀ g,cff a g p=true->CV.valid a g p=true:=by
 induction p with
 | sum b n k =>
   intro g h
   simp only[cff] at h
   simp only[CV.valid, <- iXL]
   exact ctl _ h
 | step i p q ihp ihq =>
   intro g h
   simp only[cff,Bool.and_eq_true] at h
   simp only[CV.valid,Bool.and_eq_true]
   rw[<- fN2 g i false, <- fN2 g i true]
   exact⟨ihp _ h.1,ihq _ h.2⟩
lemma Ci (c:Context) (t:RArray jE) (p:Proof)
 (h:present c t) (a:cff t.get t.get p=true):False:=
 CV.iIl c t p h (iqX _ p _ a)
end ProximityPrize.SubmissionBinaryLower.aef
namespace ProximityPrize.SubmissionBinaryLower.CV
lemma Ci (c:Int.Internal.Linear.Context) (t:Lean.RArray jE) (p:Proof)
 (h:present c t) (a:aef.cff t.get t.get p=true):False:=
 aef.Ci c t p h a
end ProximityPrize.SubmissionBinaryLower.CV
namespace ProximityPrize.SubmissionBinaryLower.CV
abbrev jI (h k:Nat):Proof:=
 Proof.sum (11 + (h >>> 17) + 1) (h%128) (hCI 11 h k)
end ProximityPrize.SubmissionBinaryLower.CV
namespace ProximityPrize.SubmissionBinaryLower.CV
noncomputable section
open Lean (RArray)
open Int.Internal.Linear
private abbrev B {α:Type}:= @RArray.branch α
private abbrev L {α:Type}:= @RArray.leaf α
private abbrev V:=Expr.var
private abbrev K:=Expr.num
private abbrev M:=Expr.mulL
private abbrev A:=Expr.add
private abbrev S:=Expr.sub
private abbrev N:=Expr.neg
private abbrev F:=jE.le
private abbrev T:=jE.lt
private abbrev O:=jE.alt
private abbrev P:=jE.both
private abbrev Q:=jE.le (.num 0)
private abbrev H (e:Expr):RArray jE:=.leaf (.le (.num 0) e)
private abbrev C (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev D (i:ℕ):=Expr.neg (.var i)
abbrev jSm:=(L (Q (V 7)))
abbrev jSv:=(L (Q (V 8)))
abbrev jSO:=(V 15)
abbrev aoj:=(L (Q (A (D 7) jSO)))
abbrev MP:=(K 1)
abbrev jSZ:=(L (Q (S MP jSO)))
abbrev jSn:=(L (Q (V 11)))
abbrev ahS:=(L (Q (S (S MP (V 7)) (V 11))))
abbrev ani:=(L (Q (A (D 11) jSO)))
abbrev OJ:=(V 3)
abbrev apw:=(L (Q OJ))
abbrev ahD:=(S OJ (V 6))
abbrev jSf:=(L (Q ahD))
abbrev awF:=(B 7 ani (B 8 apw jSf))
abbrev jSo:=(L (Q (V 6)))
abbrev jSa:=(L (Q (S MP (V 6))))
abbrev Sr:=(V 16)
abbrev jSp:=(L (Q Sr))
abbrev XG:=(C 2 5)
abbrev jSb:=(L (Q (S (A XG (C 4 14)) Sr)))
abbrev PT:=(V 0)
abbrev jSW:=(C 2 7)
abbrev jSc:=(L (Q (S (A PT jSW) Sr)))
abbrev ahT:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jSg:=(C 2 4)
abbrev jSh:=(L (Q (S (A MP jSg) (V 5))))
abbrev jSz:=(L (Q (V 22)))
abbrev jSq:=(L (Q (S MP (V 22))))
abbrev ayJ:=(B 16 jSh (B 17 jSz jSq))
abbrev Ol:=(V 23)
abbrev jSw:=(L (Q Ol))
abbrev ahJ:=(L (Q (A (A (A (D 3) XG) (V 7)) (V 22))))
abbrev jSX:=(V 14)
abbrev jSi:=(L (Q jSX))
abbrev jS0:=(L (Q (V 24)))
abbrev jSj:=(L (Q (V 9)))
abbrev awG:=(B 23 jSj (L (Q (A (D 4) (V 25)))))
abbrev RK:=(V 10)
abbrev ON:=(K 2)
abbrev jSY:=(C 2 3)
abbrev jSV:=(C 4 10)
abbrev axP:=(O (Q (A (S (A (V 7) RK) jSX) (V 25))) (Q (A (S (S (A (A (S (A ON jSY) XG) jSW) jSV) Sr) (C 2 22)) (C 4 25))))
abbrev jSM:=(V 12)
abbrev jSt:=(L (Q (A (A PT (C 3 7)) jSM)))
abbrev aAz:=(B 25 (L (Q (A (V 4) (V 25)))) (B 26 (L axP) jSt))
abbrev jSk:=(L (Q (A (A MP (C 4 12)) (V 17))))
abbrev avu:=(Q (S (A (S (C 4 7) jSO) (C 4 16)) (V 17)))
abbrev aif:=(O (Q (S (A (A OJ (C 3 7)) (C 2 16)) (V 17))) avu)
abbrev ahU:=(L (Q (A (A (C (-2) 1) (C 4 7)) (C 3 16))))
abbrev jSd:=(L (Q (A (A (A jSY jSW) jSV) Sr)))
abbrev asH:=(O (Q (D 2)) (O (Q (S (S (D 2) RK) (V 24))) (Q (S (S (D 2) jSM) Ol))))
abbrev jSr:=(C 2 23)
abbrev ahr:=(O (Q (A (S (A (S (A OJ (V 4)) (V 5)) RK) jSX) jSr)) (Q (A (S (S (A (A (S (A (A ON jSY) (C 4 4)) XG) jSW) jSV) (C 2 15)) Sr) (C 8 23))))
abbrev aiU:=(O (Q (D 14)) (Q (A (S (A (S (A OJ jSg) (V 7)) jSO) Sr) (C 4 23))))
abbrev jSx:=(C 2 18)
abbrev ai4:=(L (Q (A (S (A (A (D 0) jSY) jSV) (C 4 11)) jSx)))
abbrev alQ:=(L (Q (S (A (S (S PT jSY) jSV) (C 4 11)) jSx)))
abbrev jSS:=(C 2 14)
abbrev aix:=(L (Q (A (S (A (S (A (V 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev Qx:=(C 2 10)
abbrev aiq:=(L (Q (A (S (S (A (S OJ (V 5)) Qx) jSM) jSS) (V 20))))
abbrev am5:=(L (Q (S (A (A (S (A (D 3) (V 5)) Qx) jSM) jSS) (V 20))))
abbrev jSQ:=(V 21)
abbrev ajs:=(L (Q (A (S (A (S (S OJ (V 5)) (V 9)) RK) jSX) jSQ)))
abbrev aiV:=(L (Q (S (A (S (A (A (D 3) (V 5)) (V 9)) RK) jSX) jSQ)))
abbrev aiy:=(O (Q (S (V 18) (V 19))) (Q (V 18)))
abbrev aiK:=(O (Q (S (V 19) (V 20))) (Q (S (V 19) jSQ)))
abbrev au2:=(L (Q (A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) OJ) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))))
abbrev ajS:=(L (Q (V 26)))
abbrev aj8:=(L (Q (S MP (V 26))))
abbrev akz:=(L (Q (V 27)))
abbrev ajj:=(L (Q (S MP (V 27))))
abbrev Sl:=(N ON)
abbrev ai5:=(O (Q (A (S Sl (V 20)) (V 27))) (Q (S (V 20) (V 27))))
abbrev VW:=(N MP)
abbrev aiW:=(O (Q (D 14)) (Q (A VW jSX)))
abbrev akA:=(O (Q (D 11)) (Q (A VW (V 11))))
abbrev anj:=(O (Q (D 26)) (Q (A VW (V 26))))
abbrev akL:=(O (Q (S (D 0) jSW)) (Q (A (A Sl PT) jSW)))
abbrev auz:=(O (Q (S (S (S (S (S (D 4) Qx) (C 2 12)) jSx) (C 2 20)) (V 25))) (Q (A (A (A (A (A (A Sl (V 4)) Qx) (C 2 12)) jSx) (C 2 20)) (V 25))))
abbrev jSe:=(N (K 4))
abbrev akn:=(O (Q (S (S (S (D 0) XG) (C 4 7)) Qx)) (Q (A (A (A (A jSe PT) XG) (C 4 7)) Qx)))
abbrev ako:=(O (Q (S (A (S (S (S (D 0) XG) (C 2 9)) Qx) jSS) (C 2 26))) (Q (A (S (A (A (A (A jSe PT) XG) (C 2 9)) Qx) jSS) (C 2 26))))
abbrev aBo:=(O (Q (A (A (D 0) (V 18)) (C 5 20))) (Q (S (S (A Sl PT) (V 18)) (C 5 20))))
abbrev akp:=(O (Q (S (S (S PT jSY) (C 4 23)) (C 2 27))) (Q (A (A (A (S jSe PT) jSY) (C 4 23)) (C 2 27))))
abbrev akM:=(O (Q (A (A (A (D 0) jSg) (V 18)) (V 27))) (Q (S (S (S (A Sl PT) jSg) (V 18)) (V 27))))
abbrev axQ:=(Q (S (S (A OJ jSO) (V 7)) Sr))
abbrev axR:=(S (A (A (S (A PT jSW) Sr) (V 6)) jSO) (V 7))
abbrev IW:=(K 0)
abbrev alp:=(O axQ (O (Q (D 16)) (O (Q (S axR ON)) (Q (S IW axR)))))
abbrev anZ:=(L (Q (S MP (V 7))))
abbrev ak8:=(Q (D 15))
abbrev ank:=(O ak8 (O (Q (D 14)) (Q (S (V 22) MP))))
abbrev an2:=(S (V 5) jSg)
abbrev awa:=(Q (S an2 MP))
abbrev jS1:=(O ak8 (O (Q (D 23)) awa))
abbrev jS2:=(O ak8 (O (Q (S Ol MP)) (Q (A (D 5) jSg))))
abbrev akN:=(O (Q (A (D 19) IW)) (Q (S (V 19) MP)))
abbrev avv:=(O (Q (A (D 2) IW)) (Q (S (V 2) MP)))
abbrev anA:=(O (Q (A (N ahD) ON)) (Q (S ahD (K 4))))
abbrev jSs:=(S (V 25) (V 4))
abbrev asj:=(O (Q (S jSs jSS)) (Q (S jSs jSr)))
abbrev jSy:=(S RK jSM)
abbrev jSR:=(K 16)
abbrev ak9:=(O (Q (S IW jSy)) (Q (S jSy jSR)))
abbrev ala:=(O (Q (S IW (A Qx jSr))) (Q (S (A Qx jSr) ON)))
abbrev amT:=(A (A (S (V 9) (C 1 14)) Ol) (V 26))
abbrev aok:=(O (Q (S Sl amT)) (Q (S amT IW)))
abbrev axT:=(A (S PT (C 1 18)) (V 27))
abbrev an3:=(O (Q (S (K 4) axT)) (Q (S axT (K 6))))
abbrev axU:=(S (A (C (-2) 4) (C 2 21)) (C 2 25))
abbrev auA:=(O (Q (S IW axU)) (Q (S axU ON)))
abbrev anB:=(O (Q (S jSe amT)) (Q (S amT Sl)))
abbrev axV:=(A (A (C (-1) 18) (C 2 25)) (V 27))
abbrev atb:=(O (Q (S (K 6) axV)) (Q (S axV (K 8))))
abbrev atQ:=(O (Q (S IW jSs)) (Q (S jSs ON)))
abbrev aoz:=(Q (S IW Ol))
abbrev alE:=(O aoz (Q (S Ol ON)))
abbrev aoA:=(O (Q (D 3)) (O (Q (S OJ ON)) (Q (S (V 6) MP))))
abbrev ap0:=(O (Q (S MP OJ)) (O (Q (S OJ (K 3))) (Q (D 6))))
abbrev anl:=(O (Q (S (A XG (C 4 14)) (C 3 16))) (P (Q (S (S (S (S (A (V 5) jSS) Sr) (V 7)) OJ) Qx)) (Q (A (A (A (A (S (D 5) jSS) Sr) (V 7)) OJ) Qx))))
abbrev amq:=(O (Q (D 14)) (Q (D 9)))
abbrev jS3:=(L (Q (S jSO (V 7))))
abbrev jS4:=(L (Q (S (A PT jSW) (C 2 29))))
abbrev jS5:=(L (Q (S (C 2 29) Sr)))
abbrev aoB:=(L (Q an2))
abbrev jS6:=(L (Q (A (S (A XG MP) OJ) (V 7))))
abbrev jS7:=(L (Q (A (S (A XG (V 22)) OJ) (V 7))))
abbrev jS8:=(L (Q (A (S (S (V 17) (C 4 16)) (C 4 7)) jSO)))
abbrev apP:=(L (Q (A (A (S MP jSO) jSV) (V 17))))
abbrev ap2:=(O (Q (D 2)) (Q (S (A (V 17) MP) (C 4 2))))
abbrev aoC:=(O (Q (D 2)) (O (Q (S (S (V 17) (C 4 24)) (C 4 2))) (Q (S (S (A (D 5) jSg) (C 4 12)) (C 4 2)))))
abbrev aoD:=(O (Q (S (S (A (A (S MP jSO) (V 7)) (V 5)) jSg) MP)) (O (Q (S OJ Sr)) (Q (S (S (A XG (V 22)) OJ) (C 2 16)))))
abbrev aBp:=(O axQ (Q (S (A (S (S Sr OJ) jSO) (V 7)) ON)))
abbrev alb:=(L (Q (S (S MP (V 11)) (V 7))))
abbrev jS9:=(L (Q (S jSO (V 11))))
abbrev aBq:=(S (S (A PT (C 4 11)) jSY) jSV)
abbrev akO:=(P (F jSx aBq) (F aBq jSx))
abbrev azB:=(S (S (A (A (V 5) jSS) jSM) OJ) Qx)
abbrev agS:=(P (F (V 20) azB) (F azB (V 20)))
abbrev azC:=(S (S (S (A (V 5) jSS) (V 1)) jSY) jSV)
abbrev ahg:=(P (F (C 2 19) azC) (F azC (C 2 19)))
abbrev awI:=(S (S (A (A (V 5) jSX) (V 9)) OJ) RK)
abbrev agL:=(P (F jSQ awI) (F awI jSQ))
abbrev aoE:=(O (Q (D 18)) (Q (D 19)))
abbrev ahh:=(O (Q (S (V 19) (V 18))) (Q (V 19)))
abbrev alq:=(O (Q (S (V 20) jSQ)) (Q (S (V 20) (V 19))))
abbrev aji:=(O ak8 (O (Q (S jSX MP)) (Q (D 22))))
abbrev ag1:=(O (Q (S jSW (V 1))) (Q (S (A (S (S (C 2 16) (V 5)) jSS) jSW) (V 1))))
abbrev ahB:=(L (Q (S (A (C 3 16) (C 4 7)) (C 2 1))))
abbrev alR:=(L (Q (S (V 7) (V 8))))
abbrev apa:=(L (Q jSs))
abbrev alF:=(A (V 25) (V 4))
abbrev amr:=(L (Q (V 31)))
abbrev asl:=(Q (S (K 32) (V 31)))
abbrev ayK:=(A (A (S (V 30) RK) jSM) (V 31))
abbrev jST:=(S jSy (V 31))
abbrev anY:=(L (Q (S jST (V 30))))
abbrev apb:=(O (Q (S (V 30) IW)) (Q (A (S (N (K 32)) RK) jSM)))
abbrev axW:=(O (Q (S (V 30) (K 64))) (Q (A (S (K 32) RK) jSM)))
abbrev axX:=(O (Q (S (V 30) (K 128))) (Q (A (S (K 96) RK) jSM)))
abbrev apx:=(O (Q (S IW (V 31))) (Q (S (V 31) (K 32))))
abbrev anz:=(O (Q (S VW (V 4))) (Q (S (V 4) IW)))
abbrev asm:=(L (O (Q (S Sl (A alF Qx))) (Q (S (A alF Qx) IW))))
abbrev auB:=(L (O (Q (S IW jSO)) (Q (S jSO MP))))
abbrev atc:=(Q (S jSR Ol))
abbrev apc:=(O (Q (S VW RK)) (Q (S RK IW)))
abbrev apy:=(L (Q (S (A (S (A (S (D 1) jSY) (V 5)) jSV) jSS) (C 2 19))))
abbrev apd:=(O (Q (S (A (A OJ Qx) (V 7)) (V 29))) (Q (A (S (S (A (A OJ Qx) (V 7)) (V 5)) jSS) Sr)))
abbrev ap3:=(O (Q (S jSQ (V 20))) (Q (S jSQ (V 19))))
abbrev UQ:=(V 32)
abbrev aKD:=(L (T (A (A (S (S (A (A (S (C 1 0) (C 1 1)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 4 7)) (C 3 32)) IW))
abbrev auC:=(O (Q (S IW jST)) (Q (S jST (K 64))))
abbrev azD:=(B 1 jSm (B 2 jSv aoj))
abbrev jSP:=(S (A (A PT (M 2 an2)) Qx) jSr)
abbrev aCd:=(Q (A (S (A MP jSV) jSO) (V 17)))
abbrev ayL:=(S (A (A VW PT) jSW) Sr)
abbrev ayM:=(L (O (Q (D 8)) (O (Q (D 16)) (Q ayL))))
abbrev azE:=(L (O (Q (D 8)) (O (Q (D 3)) (O (Q (A Sl OJ)) (O (Q (A MP PT)) (Q RK))))))
abbrev apz:=(S (A (A MP (V 9)) (V 13)) jSX)
abbrev ayN:=(B 24 (B 12 (B 6 (B 3 azD (B 4 jSZ (B 5 jSn ahS))) (B 9 awF (B 10 jSo (B 11 jSa jSp)))) (B 18 (B 15 (B 13 jSb (B 14 jSc ahT)) ayJ) (B 21 (B 19 jSw (B 20 ahJ jSi)) (B 22 jS0 awG)))) (B 36 (B 30 (B 27 aAz (B 28 (L aCd) (B 29 jSk (L aif)))) (B 33 (B 31 ahU (B 32 jSd ayM)) (B 34 azE (B 35 (L asH) (L ahr))))) (B 42 (B 39 (B 37 (L aiU) (B 38 ai4 alQ)) (B 40 aix (B 41 apy aiq))) (B 45 (B 43 am5 (B 44 ajs aiV)) (B 47 (B 46 (L aiy) (L aiK)) (B 48 (L (Q apz)) (L (Q (A apz jSQ)))))))))
abbrev au3:=(S (A (V 9) (V 13)) jSX)
abbrev ayO:=(Q (A (A au3 jSQ) (V 27)))
abbrev aBr:=(B 55 (B 52 (B 50 au2 (B 51 ajS aj8)) (B 53 (L (Q (A au3 (V 26)))) (B 54 akz ajj))) (B 58 (B 56 (L ayO) (B 57 (L ai5) (L aiW))) (B 59 (L akA) (B 60 (L anj) (L akL)))))
abbrev azF:=(B 62 (L auz) (B 63 (L akn) (L ako)))
abbrev aBs:=(B 65 (L aBo) (B 66 (L akp) (L akM)))
abbrev aAA:=(B 68 (L alp) (B 69 anZ (L (Q (S MP (V 8))))))
abbrev jSBs:=(Q (S (V 7) MP))
abbrev avx:=(L (O (Q (D 8)) jSBs))
abbrev azG:=(B 75 (L akN) (B 76 (L avv) (L anA)))
abbrev azH:=(B 78 (L asj) (B 79 (L ak9) (L ala)))
abbrev aDi:=(B 81 (L aok) (B 82 (L an3) (L auA)))
abbrev azI:=(B 84 (L anB) (B 85 (L atb) (L atQ)))
abbrev aCe:=(L (O ak8 (O jSBs (O (Q (D 3)) (O (Q (S OJ ON)) (O (Q (S MP Sr)) (O (Q (D 22)) (O awa (Q (S (V 5) Sr))))))))))
abbrev aDj:=(B 87 (L alE) (B 88 aCe (L aoA)))
abbrev azJ:=(B 90 (L ap0) (B 91 (L anl) (L amq)))
abbrev aBt:=(A (S (A (S (A (S (A (A (A (S (S (C 74 0) (C 8 1)) (C 92 2)) (C 24 3)) (C 38 4)) (C 6 5)) (C 24 6)) (C 265 7)) (C 56 8)) (C 50 9)) (C 3 10)) (C 25 13))
abbrev aHZ:=(A (S (A (A (S (A (S (A (A (S (S (C 21 0) (C 4 1)) (C 24 2)) (C 4 3)) (C 11 4)) (C 4 6)) (C 74 7)) (C 8 8)) (C 8 9)) (C 3 25)) Qx) (C 4 13))
abbrev awb:=(A (S (A (A (S (A (S (S (A (A (S (S (C 38 0) (C 6 1)) (C 44 2)) (C 10 3)) (C 22 4)) (C 4 5)) (C 10 6)) (C 131 7)) (C 15 8)) (C 8 9)) (C 6 25)) (C 1 10)) (C 4 13))
abbrev aBu:=(A (A (S (A (A (S (A (S (A (A (A (S (S (C 3 0) (C 1 1)) (C 4 2)) (C 1 3)) jSg) (C 1 5)) (C 1 6)) (C 18 7)) (C 7 8)) (C 2 9)) (C 2 25)) (C 1 10)) (C 5 11)) (C 1 13))
abbrev aBv:=(A (A (S (A (A (S (A (S (S (A (A (S (S (C 67 0) (C 11 1)) (C 77 2)) (C 18 3)) (C 38 4)) (C 8 5)) (C 18 6)) (C 234 7)) (C 54 8)) (C 10 9)) (C 12 25)) (C 1 10)) (C 58 11)) (C 5 13))
abbrev aFK:=(B 96 (L (Q aBu)) (L (Q aBv)))
abbrev axS:=(A (A (A (S (A (S (S (A (A (S (S (C 70 0) (C 13 1)) (C 76 2)) (C 19 3)) (C 38 4)) (C 11 5)) (C 19 6)) (C 242 7)) (C 31 8)) (C 4 9)) (C 12 25)) (C 2 13))
abbrev axf:=(O (Q (S (A OJ (C 3 7)) (V 17))) (O avu (Q (S (S (S (A (A (C 2 16) jSY) jSW) XG) (V 22)) (V 17)))))
abbrev avy:=(L (O (Q (D 8)) (O (Q (A VW OJ)) (Q ayL))))
abbrev aqZ:=(A (V 2) (C 3 10))
abbrev aBw:=(O (Q (S VW aqZ)) (Q (S aqZ IW)))
abbrev jSu:=(S jST (C 3 32))
abbrev ap4:=(S (A (A PT XG) Qx) jSr)
abbrev aDk:=(O (Q (S jSe ap4)) (Q (S ap4 IW)))
abbrev aDl:=(O (Q (S jSe jSP)) (Q (S jSP IW)))
abbrev au4:=(L (O (Q (S IW (V 4))) (Q (S (V 4) MP))))
abbrev auD:=(L (O (Q (S IW (V 7))) jSBs))
abbrev jSU:=(S (A (V 2) jSM) RK)
abbrev aDm:=(O (Q (S MP jSU)) (Q (S jSU ON)))
abbrev aq0:=(S PT (C 2 25))
abbrev aH0:=(O (Q (S Sl aq0)) (Q (S aq0 IW)))
abbrev aCf:=(O (Q (S IW (S PT (C 4 23)))) (Q (S (S PT (C 4 23)) ON)))
abbrev aKE:=(O (Q (S IW aqZ)) (Q (S aqZ MP)))
abbrev aEt:=(O (Q (S IW an2)) awa)
abbrev aFL:=(O (Q (S IW jSP)) (Q (S jSP (K 4))))
abbrev aq1:=(A RK jSX)
abbrev aGV:=(O (Q (S VW aq1)) (Q (S aq1 IW)))
abbrev arq:=(S jSS jSr)
abbrev aEu:=(O (Q (S Sl arq)) (Q (S arq IW)))
abbrev aGW:=(O (Q (S VW (S (C 2 1) (C 3 0)))) (Q (S (S (C 2 1) (C 3 0)) IW)))
abbrev aEv:=(O (Q (S IW ap4)) (Q (S ap4 (K 4))))
abbrev au0:=(L (O (Q (S IW (A PT jSM))) (Q (S (A PT jSM) MP))))
abbrev au1:=(L (O (Q (S IW (S jSs jSr))) (Q (S (S jSs jSr) ON))))
abbrev aEw:=(B 93 (L (Q aBt)) (L (Q aHZ)))
abbrev jSl:=(S (S jSX (V 9)) (V 26))
abbrev ahC:=(S (V 2) (C 3 14))
abbrev aEx:=(O (Q (S IW ahC)) (Q (S ahC MP)))
abbrev aie:=(S (S (V 18) (C 4 23)) (V 27))
abbrev aDn:=(O (Q (S Sl aie)) (Q (S aie IW)))
abbrev arR:=(S (S PT (C 2 6)) jSx)
abbrev aH1:=(O (Q (S IW aie)) (Q (S aie ON)))
abbrev ahi:=(A (S XG (C 2 1)) (C 6 25))
abbrev aEs:=(A (A PT XG) (C 2 12))
abbrev aHU:=(S (S (A (V 5) jSM) (V 27)) (V 6))
abbrev jHA:=(B 72 (B 36 (B 18 (B 9 (B 4 (B 2 (B 1 jSm jSv) (B 3 aoj jSZ)) (B 6 (B 5 jSn ahS) awF)) (B 13 (B 11 (B 10 jSo jSa) (B 12 jSp jSb)) (B 15 (B 14 jSc ahT) ayJ))) (B 27 (B 22 (B 20 (B 19 jSw ahJ) (B 21 jSi jS0)) (B 24 awG aAz)) (B 31 (B 29 (B 28 jSk (L aif)) (B 30 ahU jSd)) (B 33 (B 32 (L asH) (L ahr)) (B 34 (L aiU) (B 35 ai4 alQ)))))) (B 54 (B 45 (B 40 (B 38 (B 37 aix aiq) (B 39 am5 ajs)) (B 42 (B 41 aiV (L aiy)) (B 43 (L aiK) (B 44 au2 ajS)))) (B 49 (B 47 (B 46 aj8 akz) (B 48 ajj (L ai5))) (B 51 (B 50 (L aiW) (L akA)) (B 52 (L anj) (B 53 (L akL) (L auz)))))) (B 63 (B 58 (B 56 (B 55 (L akn) (L ako)) (B 57 (L aBo) (L akp))) (B 60 (B 59 (L akM) (L alp)) (B 61 anZ (B 62 (L ank) (L jS1))))) (B 67 (B 65 (B 64 (L jS2) (L akN)) (B 66 (L avv) (L anA))) (B 69 (B 68 (L asj) (L ak9)) (B 70 (L ala) (B 71 (L aok) (L an3)))))))) (B 108 (B 90 (B 81 (B 76 (B 74 (B 73 (L auA) (L anB)) (B 75 (L atb) (L atQ))) (B 78 (B 77 (L alE) (L aoA)) (B 79 (L ap0) (B 80 (L anl) (L amq))))) (B 85 (B 83 (B 82 jSm jS3) (B 84 jSZ jSf)) (B 87 (B 86 jSo jSa) (B 88 jSp (B 89 jSb jSc))))) (B 99 (B 94 (B 92 (B 91 jS4 jS5) (B 93 aoB jSh)) (B 96 (B 95 jS6 jS7) (B 97 jS8 (B 98 (L (Q (V 2))) jSt)))) (B 103 (B 101 (B 100 jSk apP) (B 102 jSz jSq)) (B 105 (B 104 jSd (L ap2)) (B 106 (L aoC) (B 107 jS0 jSw)))))) (B 126 (B 117 (B 112 (B 110 (B 109 (L aoD) (L aBp)) (B 111 jSn alb)) (B 114 (B 113 jS9 (L akO)) (B 115 (L agS) (B 116 (L ahg) (L agL))))) (B 121 (B 119 (B 118 (L aoE) (L ahh)) (B 120 (L alq) (L aji))) (B 123 (B 122 jSj (L ag1)) (B 124 ahB (B 125 jSv alR))))) (B 135 (B 130 (B 128 (B 127 apa (L (Q alF))) (B 129 amr (L asl))) (B 132 (B 131 (L (Q ayK)) anY) (B 133 (L apb) (B 134 (L axW) (L axX))))) (B 139 (B 137 (B 136 (L (T (A (A (A (A (S (A (A (S (C 3 0) (C 4 2)) (C 3 3)) (C 3 4)) (C 3 6)) (C 14 7)) (C 3 25)) (C 2 12)) (C 1 30)) IW)) (L apx)) (B 138 (L (O aoz (Q (S Ol jSR)))) (L anz))) (B 141 (B 140 (L (O (Q (S VW (A Sr jSM))) (Q (S (A Sr jSM) IW)))) asm) (B 142 auB (B 143 (L (O atc (Q (S Ol (K 32))))) (L apc)))))))))
abbrev jHB:=(B 45 (B 22 (B 11 (B 5 (B 2 (B 1 jSm aoj) (B 3 jSZ (B 4 jSn ahS))) (B 8 (B 6 ani (B 7 apw jSf)) (B 9 jSo (B 10 jSa jSp)))) (B 16 (B 13 (B 12 jSb jSc) (B 14 ahT (B 15 jSh jSq))) (B 19 (B 17 ahJ (B 18 jSi jSj)) (B 20 jSt (B 21 jSk (L aif)))))) (B 33 (B 27 (B 24 (B 23 ahU jSd) (B 25 (L ahr) (B 26 (L aiU) ai4))) (B 30 (B 28 alQ (B 29 aix apy)) (B 31 aiq (B 32 ajs aiV)))) (B 39 (B 36 (B 34 (L aiy) (B 35 (L aiK) ajS)) (B 37 aj8 (B 38 akz ajj))) (B 42 (B 40 (L ai5) (B 41 (L aiW) (L akA))) (B 43 (L akL) (B 44 (L akn) (L ako))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L akp) (L akM)) (B 48 (L alp) (B 49 (L jS1) (L jS2)))) (B 53 (B 51 (L akN) (B 52 (L ak9) (L ala))) (B 54 (L alE) (B 55 (L anl) (L amq))))) (B 62 (B 59 (B 57 jS3 (B 58 jSZ jSf)) (B 60 jSa (B 61 jSb jSc))) (B 65 (B 63 jS4 (B 64 jS5 jSh)) (B 66 jS6 (B 67 jS7 jS8))))) (B 79 (B 73 (B 70 (B 69 jSi (L apd)) (B 71 jSd (B 72 jS9 (L agS)))) (B 76 (B 74 (L ahg) (B 75 (L agL) (L ahh))) (B 77 (L ap3) (B 78 (L aji) jSj)))) (B 85 (B 82 (B 80 (L ag1) (B 81 ahB amr)) (B 83 anY (B 84 (L apb) (L (Q (S (A UQ ON) Ol)))))) (B 88 (B 86 (L (Q UQ)) (B 87 aKD (L auC))) (B 89 (L apx) (B 90 (L apc) (L anz))))))))
abbrev jHC:=(B 56 (B 28 (B 14 (B 7 (B 3 azD (B 5 (B 4 jSZ jSn) (B 6 ahS ani))) (B 10 (B 8 apw (B 9 jSf jSo)) (B 12 (B 11 jSa jSp) (B 13 jSb jSc)))) (B 21 (B 17 (B 15 ahT (B 16 jSh jSq)) (B 19 (B 18 ahJ jSi) (B 20 jSj jSt))) (B 24 (B 22 jSk (B 23 (L aif) ahU)) (B 26 (B 25 jSd (L ahr)) (B 27 (L aiU) ai4))))) (B 42 (B 35 (B 31 (B 29 alQ (B 30 aix apy)) (B 33 (B 32 aiq am5) (B 34 ajs aiV))) (B 38 (B 36 (L aiy) (B 37 (L aiK) ajS)) (B 40 (B 39 aj8 akz) (B 41 ajj (L ai5))))) (B 49 (B 45 (B 43 (L aiW) (B 44 (L akA) (L anj))) (B 47 (B 46 (L akL) (L akn)) (B 48 (L ako) (L akp)))) (B 52 (B 50 (L akM) (B 51 (L alp) anZ)) (B 54 (B 53 (L jS1) (L jS2)) (B 55 (L akN) (L anA))))))) (B 84 (B 70 (B 63 (B 59 (B 57 (L ak9) (B 58 (L ala) (L aok))) (B 61 (B 60 (L an3) (L anB)) (B 62 (L alE) (L aoA)))) (B 66 (B 64 (L ap0) (B 65 (L anl) (L amq))) (B 68 (B 67 jSm jS3) (B 69 jSZ jSf)))) (B 77 (B 73 (B 71 jSa (B 72 jSb jSc)) (B 75 (B 74 jS4 jS5) (B 76 jSh jS6))) (B 80 (B 78 jS7 (B 79 jS8 jSi)) (B 82 (B 81 jSk jSq) (B 83 (L apd) jSd))))) (B 98 (B 91 (B 87 (B 85 alb (B 86 jS9 (L akO))) (B 89 (B 88 (L agS) (L ahg)) (B 90 (L agL) (L ahh)))) (B 94 (B 92 (L ap3) (B 93 (L alq) (L aji))) (B 96 (B 95 jSj (L ag1)) (B 97 ahB alR)))) (B 105 (B 101 (B 99 amr (B 100 (L asl) anY)) (B 103 (B 102 (L apb) (L (Q (S (A UQ (K 4)) Ol)))) (B 104 (L (Q UQ)) aKD))) (B 108 (B 106 (L (O (Q (S IW UQ)) (Q (S UQ (K 8))))) (B 107 (L auC) (L apx))) (B 110 (B 109 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L apc)) (B 111 (L (O aoz (Q (S Ol (K 4))))) (L anz))))))))
abbrev jHD:=(B 99 (B 49 ayN (B 74 (B 61 aBr (B 67 (B 64 azF aBs) (B 70 aAA (B 72 (B 71 avx (L ank)) (B 73 (L jS1) (L jS2)))))) (B 86 (B 80 (B 77 azG azH) (B 83 aDi azI)) (B 92 (B 89 aDj azJ) (B 95 (B 93 (L (Q aBt)) (B 94 (L (Q aHZ)) (L (Q awb)))) (B 97 aFK (B 98 (L (Q axS)) jSm))))))) (B 149 (B 124 (B 111 (B 105 (B 102 (B 100 jS3 (B 101 jSZ jSf)) (B 103 jSo (B 104 jSa jSp))) (B 108 (B 106 jSb (B 107 jSc jS4)) (B 109 jS5 (B 110 aoB jSh)))) (B 117 (B 114 (B 112 jS6 (B 113 jS7 jS8)) (B 115 jSi (B 116 jSt jSk))) (B 120 (B 118 apP (B 119 (L axf) jSz)) (B 122 (B 121 jSq jSd) (B 123 (L ap2) (L aoC)))))) (B 136 (B 130 (B 127 (B 125 jS0 (B 126 jSw (L aoD))) (B 128 (L aBp) (B 129 jSn alb))) (B 133 (B 131 jS9 (B 132 (L akO) (L agS))) (B 134 (L ahg) (B 135 (L agL) (L aoE))))) (B 142 (B 139 (B 137 (L ahh) (B 138 (L ap3) (L alq))) (B 140 (L aji) (B 141 jSj (L ag1)))) (B 145 (B 143 ahB (B 144 jSv alR)) (B 147 (B 146 avy apa) (B 148 amr (L asl))))))) (B 174 (B 161 (B 155 (B 152 (B 150 anY (B 151 (L apb) (L axW))) (B 153 (L axX) (B 154 (L (Q (S Ol UQ))) (L (Q (S (A UQ (K 8)) Ol)))))) (B 158 (B 156 (L (Q UQ)) (B 157 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 1089 0) (C 265 1)) (C 1086 2)) (C 269 3)) (C 618 4)) (C 155 5)) (C 269 6)) (C 3789 7)) (C 431 8)) (C 166 9)) (C 137 25)) (C 71 10)) (C 3 11)) (C 83 13)) (C 68 32)) IW)) (L auC))) (B 159 (L apx) (B 160 (L (O (Q (S IW UQ)) (Q (S UQ jSR)))) (L aBw))))) (B 167 (B 164 (B 162 (L (O atc (Q (S Ol (K 24))))) (B 163 (L (O (Q (S (K 64) jST)) (Q (S jST (K 128))))) (L (O (Q (S jSR jSu)) (Q (S jSu (K 32))))))) (B 165 (L (O (Q (S (K 32) UQ)) (Q (S UQ (K 48))))) (B 166 (L (O (Q (S IW jSu)) (Q (S jSu jSR)))) (L (O (Q (S (K 128) jST)) (Q (S jST (K 192)))))))) (B 170 (B 168 (L (O (Q (S (K 48) UQ)) (Q (S UQ (K 64))))) (B 169 (L (O (Q (S (K 192) jST)) (Q (S jST (K 256))))) (L (O (Q (S (K 80) Ol)) (Q (S Ol (K 88))))))) (B 172 (B 171 (L (O (Q (S (K 256) jST)) (Q (S jST (K 320))))) (L (O (Q (S (N jSR) jSu)) (Q (S jSu IW))))) (B 173 (L (O (Q (S jSR UQ)) (Q (S UQ (K 32))))) (L (O (Q (S (K 48) Ol)) (Q (S Ol (K 56)))))))))) (B 186 (B 180 (B 177 (B 175 (L (O (Q (S (K 64) UQ)) (Q (S UQ (K 80))))) (B 176 (L (O (Q (S (N (K 32)) jSu)) (Q (S jSu (N jSR))))) (L aDk))) (B 178 (L anz) (B 179 (L (O (Q (S (N (K 8)) (S jST (C 3 23)))) (Q (S (S jST (C 3 23)) IW)))) (L aDl)))) (B 183 (B 181 asm (B 182 au4 auD)) (B 184 (L aDm) (B 185 auB (L aH0))))) (B 192 (B 189 (B 187 (L aCf) (B 188 (L aKE) (L aEt))) (B 190 (L aFL) (B 191 (L aGV) (L (O (Q (S IW (A jSs Qx))) (Q (S (A jSs Qx) ON))))))) (B 195 (B 193 (L aEu) (B 194 (L aGW) (L aEv))) (B 197 (B 196 au0 (L (O aoz (Q (S Ol (K 8)))))) (B 198 au1 (L (O (Q (S IW (V 8))) (Q (S (V 8) MP))))))))))))
abbrev jHE:=(B 98 (B 49 ayN (B 73 (B 61 aBr (B 67 (B 64 azF aBs) (B 70 aAA (B 71 avx (B 72 (L ank) (L jS1)))))) (B 85 (B 79 (B 76 (B 74 (L jS2) (B 75 (L akN) (L avv))) (B 77 (L anA) (B 78 (L asj) (L ak9)))) (B 82 (B 80 (L ala) (B 81 (L aok) (L an3))) (B 83 (L auA) (B 84 (L anB) (L atb))))) (B 91 (B 88 (B 86 (L atQ) (B 87 (L alE) aCe)) (B 89 (L aoA) (B 90 (L ap0) (L anl)))) (B 94 (B 92 (L amq) aEw) (B 96 (B 95 (L (Q awb)) (L (Q aBu))) (B 97 (L (Q aBv)) (L (Q axS))))))))) (B 147 (B 122 (B 110 (B 104 (B 101 (B 99 jSm (B 100 jS3 jSZ)) (B 102 jSf (B 103 jSo jSa))) (B 107 (B 105 jSp (B 106 jSb jSc)) (B 108 jS4 (B 109 jS5 aoB)))) (B 116 (B 113 (B 111 jSh (B 112 jS6 jS7)) (B 114 jS8 (B 115 jSi (L (Q (V 2)))))) (B 119 (B 117 jSt (B 118 jSk apP)) (B 120 (L axf) (B 121 jSz jSq))))) (B 134 (B 128 (B 125 (B 123 (L apd) (B 124 jSd (L ap2))) (B 126 (L aoC) (B 127 jSw (L aoD)))) (B 131 (B 129 jSn (B 130 alb jS9)) (B 132 (L akO) (B 133 (L agS) (L ahg))))) (B 140 (B 137 (B 135 (L agL) (B 136 (L aoE) (L ahh))) (B 138 (L alq) (B 139 (L aji) jSj))) (B 143 (B 141 (L ag1) (B 142 ahB jSv)) (B 145 (B 144 alR avy) (B 146 apa (L (Q alF)))))))) (B 171 (B 159 (B 153 (B 150 (B 148 amr (B 149 (L (Q (S jSR (V 31)))) (L (Q ayK)))) (B 151 anY (B 152 (L (O (Q (S (V 30) IW)) (Q (A (S (N jSR) RK) jSM)))) (L (O (Q (S (V 30) (K 32))) (Q (A (S jSR RK) jSM))))))) (B 156 (B 154 (L (T (A (A (A (S (A (A (S (A (S (S (A (A (S (S (C 597 0) (C 107 1)) (C 607 2)) (C 159 3)) (C 307 4)) (C 85 5)) (C 159 6)) (C 2076 7)) (C 290 8)) (C 38 9)) (C 99 25)) (C 1 10)) (C 45 12)) (C 19 13)) (C 20 30)) IW)) (B 155 (L aBw) (L (O (Q (S (K 4) Ol)) (Q (S Ol (K 6))))))) (B 157 au4 (B 158 (L aKE) (L aEt))))) (B 165 (B 162 (B 160 (L aFL) (B 161 (L aGV) (L aH0))) (B 163 (L aCf) (B 164 (L (O (Q (S IW aq0)) (Q (S aq0 ON)))) (L (O (Q (S IW (V 13))) (Q (S (V 13) MP))))))) (B 168 (B 166 (L (O (Q (S IW aq1)) (Q (S aq1 MP)))) (B 167 auB (L (O (Q (S Sl jSl)) (Q (S jSl IW)))))) (B 169 (L (O (Q (S IW arq)) (Q (S arq ON)))) (B 170 au1 (L (O (Q (S ON Ol)) (Q (S Ol (K 4)))))))))) (B 183 (B 177 (B 174 (B 172 (L (O (Q (S IW jSl)) (Q (S jSl ON)))) (B 173 (L apc) (L aEx))) (B 175 (L aDn) (B 176 (L (O (Q (S jSe arR)) (Q (S arR IW)))) (L aH1)))) (B 180 (B 178 (L (O (Q (S Sl RK)) (Q (S RK VW)))) (B 179 (L (O (Q (S (K 4) jSP)) (Q (S jSP (K 8))))) auD)) (B 181 (L (O (Q (S MP (V 4))) (Q (S (V 4) ON)))) (B 182 (L (O (Q (S IW (S (C 4 2) (C 3 0)))) (Q (S (S (C 4 2) (C 3 0)) MP)))) (L aDm))))) (B 189 (B 186 (B 184 (L anz) (B 185 asm (L aEu))) (B 187 (L aEv) (B 188 (L (O (Q (S IW (S XG OJ))) (Q (S (S XG OJ) MP)))) au0))) (B 192 (B 190 (L (O (Q (S jSe ahi)) (Q (S ahi Sl)))) (B 191 (L aGW) (L aDk))) (B 194 (B 193 (L aDl) (L (O (Q (S ON jSl)) (Q (S jSl (K 4)))))) (B 195 (L (O (Q (S IW ahi)) (Q (S ahi ON)))) (L (O (Q (S Sl ahi)) (Q (S ahi IW))))))))))))
abbrev jHF:=(B 92 (B 46 (B 23 (B 11 (B 5 (B 2 (B 1 jSm jSv) (B 3 aoj (B 4 jSZ jSn))) (B 8 (B 6 ahS (B 7 ani apw)) (B 9 jSf (B 10 jSo jSa)))) (B 17 (B 14 (B 12 jSp (B 13 jSb jSc)) (B 15 ahT (B 16 jSh jSz))) (B 20 (B 18 jSq (B 19 jSw ahJ)) (B 21 jSi (B 22 jS0 jSj))))) (B 34 (B 28 (B 25 (B 24 (L (Q (A (D 4) (V 25)))) (L (Q (A (V 4) (V 25))))) (B 26 (L axP) (B 27 jSt (L aCd)))) (B 31 (B 29 jSk (B 30 (L aif) ahU)) (B 32 jSd (B 33 ayM azE)))) (B 40 (B 37 (B 35 (L asH) (B 36 (L ahr) (L aiU))) (B 38 ai4 (B 39 alQ aix))) (B 43 (B 41 apy (B 42 aiq am5)) (B 44 ajs (B 45 aiV (L aiy))))))) (B 69 (B 57 (B 51 (B 48 (B 47 (L aiK) (L (Q apz))) (B 49 (L (Q (A apz jSQ))) (B 50 au2 ajS))) (B 54 (B 52 aj8 (B 53 (L (Q (A au3 (V 26)))) akz)) (B 55 ajj (B 56 (L ayO) (L ai5))))) (B 63 (B 60 (B 58 (L aiW) (B 59 (L akA) (L anj))) (B 61 (L akL) (B 62 (L auz) (L akn)))) (B 66 (B 64 (L ako) (B 65 (L aBo) (L akp))) (B 67 (L akM) (B 68 (L alp) anZ))))) (B 80 (B 74 (B 71 (B 70 (L (Q (S MP (V 8)))) avx) (B 72 (L ank) (B 73 (L jS1) (L jS2)))) (B 77 azG azH)) (B 86 (B 83 aDi azI) (B 89 aDj azJ))))) (B 138 (B 115 (B 103 (B 97 (B 94 aEw (B 95 (L (Q awb)) aFK)) (B 100 (B 98 (L (Q axS)) (B 99 jSm jS3)) (B 101 jSZ (B 102 jSf jSo)))) (B 109 (B 106 (B 104 jSa (B 105 jSp jSb)) (B 107 jSc (B 108 jS4 jS5))) (B 112 (B 110 aoB (B 111 jSh jS6)) (B 113 jS7 (B 114 jS8 jSi))))) (B 126 (B 120 (B 117 (B 116 (L (Q (V 2))) jSt) (B 118 jSk (B 119 apP (L axf)))) (B 123 (B 121 jSz (B 122 jSq (L apd))) (B 124 jSd (B 125 (L ap2) (L aoC))))) (B 132 (B 129 (B 127 jS0 (B 128 jSw (L aoD))) (B 130 jSn (B 131 alb jS9))) (B 135 (B 133 (L akO) (B 134 (L agS) (L ahg))) (B 136 (L agL) (B 137 (L aoE) (L ahh))))))) (B 161 (B 149 (B 143 (B 140 (B 139 (L ap3) (L alq)) (B 141 (L aji) (B 142 jSj (L ag1)))) (B 146 (B 144 ahB (B 145 jSv alR)) (B 147 avy (B 148 apa (L (Q alF)))))) (B 155 (B 152 (B 150 (L (T (A (S (A (A (S (A (S (S (A (A (S (S (C 14293454964 0) (C 2250752174 1)) (C 17382068852 2)) (C 4456381378 3)) (C 8691034426 4)) (C 1992819472 5)) (C 4456381378 6)) (C 50321516179 7)) (C 7066027454 8)) (C 640372456 9)) (C 4065023026 25)) (C 148966949 10)) (C 320186228 13)) IW)) (B 151 (L (O (Q (S IW jSy)) (Q (S jSy (K 64))))) (L (O (Q (S IW jSU)) (Q (S jSU MP)))))) (B 153 (L aDn) (B 154 (L aH1) (L (O (Q (S IW aEs)) (Q (S aEs (K 4)))))))) (B 158 (B 156 (L (O (Q (S IW RK)) (Q (S RK MP)))) (B 157 (L aEx) (L (O (Q (S jSe aie)) (Q (S aie Sl)))))) (B 159 (L (O (Q (S (N (K 6)) jSU)) (Q (S jSU (N (K 5)))))) (B 160 auD (L (O (Q (S (K 12) Ol)) (Q (S Ol (K 14)))))))))) (B 173 (B 167 (B 164 (B 162 au0 (B 163 (L (O (Q (S VW ahC)) (Q (S ahC IW)))) (L (O (Q (S (N (K 5)) jSU)) (Q (S jSU jSe)))))) (B 165 (L (O (Q (S (K 14) Ol)) (Q (S Ol jSR)))) (B 166 (L (O (Q (S Sl ahC)) (Q (S ahC VW)))) (L (O (Q (S jSe jSU)) (Q (S jSU (N (K 3))))))))) (B 170 (B 168 (L (O (Q (S jSR jSP)) (Q (S jSP (K 20))))) (B 169 (L (O (Q (S (K 64) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 20) jSP)) (Q (S jSP (K 24))))))) (B 171 (L (O (Q (S (N (K 3)) jSU)) (Q (S jSU Sl)))) (B 172 (L (O atc (Q (S Ol (K 18))))) (L (O (Q (S Sl jSU)) (Q (S jSU VW)))))))) (B 179 (B 176 (B 174 (L (O (Q (S (K 8) jSP)) (Q (S jSP (K 12))))) (B 175 (L (O (Q (S (K 12) jSP)) (Q (S jSP jSR)))) (L (O (Q (S (K 4) (S arR jSV))) (Q (S (S arR jSV) (K 8))))))) (B 177 (L (O (Q (S VW (A ahD Qx))) (Q (S (A ahD Qx) IW)))) (B 178 au1 (L (O (Q (S (K 18) Ol)) (Q (S Ol (K 20)))))))) (B 182 (B 180 au4 (B 181 (L (O (Q (S IW aHU)) (Q (S aHU ON)))) (L (O (Q (S VW jSQ)) (Q (S jSQ IW)))))) (B 183 (L (O (Q (S (K 6) jSl)) (Q (S jSl (K 8))))) (B 184 (L (O (Q (S (K 4) jSl)) (Q (S jSl (K 6))))) (L (O (Q (S IW jSQ)) (Q (S jSQ MP))))))))))))
end
end ProximityPrize.SubmissionBinaryLower.CV
namespace ProximityPrize.SubmissionBinaryLower.CV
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
