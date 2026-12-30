import ProximityPrize.SubmissionBinaryLower.ArrayShapes78
import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open ProximityPrize.SubmissionBinaryLower.CutArray78
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ
open Int.Internal.Linear
open Lean (RArray)
abbrev base67:ℤ:=4503599627370496
abbrev Vec:=ℕ -> ℤ
abbrev LinearForm:=Vec -> ℤ
def tail67(x:Vec):Vec:=fun i=>x (i+1)
inductive Fits:ℤ -> ℤ -> LinearForm->Prop
 | done {r:ℤ}(h:0<=r):Fits 0 r (fun _=>0)
 | put {p r:ℤ}{f:LinearForm}(a:ℤ)(ha : |a| <= r)(h:Fits p r f) :
  Fits (a + base67*p) r (fun x=>a*x 0 + f (tail67 x))
lemma Fits.nonnegative{p r f}(u:Fits p r f):0<=r:=by
 cases u with
 | done h=>exact h
 | put a ha=>exact (abs_nonneg _).trans ha
lemma Fits.weaken{p r s f}(u:Fits p r f)(h:r<=s):Fits p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
lemma Fits.total{p q r t f g}(u:Fits p r f)(v:Fits q t g) :
 Fits (p+q) (r+t) (fun x=>f x + g x):=by
 induction u generalizing q g t with
 | done h =>
  simp only[zero_add];exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih =>
  cases v with
  | done ht =>
   simp only[add_zero];exact (Fits.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v =>
   have h:=Fits.put (a+b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v);rw[show a+base67*p+(b+base67*q)=a+b+base67*(p+q) by ring]
   convert h using 1
   funext x;ring
lemma Fits.scale{p r f}(k:ℤ)(u:Fits p r f) :
 Fits (k*p) (|k| *r) (fun x=>k*f x):=by
 induction u with
 | done h =>
  simp only[mul_zero];exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih =>
  have h:=Fits.put (k*a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw[show k*(a+base67*p)=k*a+base67*(k*p) by ring]
  convert h using 1
  funext x;ring
lemma Fits.zero{p r f}(u:Fits p r f)(bound:r < base67)(b:p=0)(x:Vec):f x=0:=by
 induction u generalizing x with
 | done=>rfl
 | @put p r f a ha _ ih =>
  have t:=abs_lt.mp (lt_of_le_of_lt ha bound);have z:a=0/\p=0:=by unfold base67 at *;omega
  simp only[z.1,zero_mul,zero_add];exact ih bound z.2 _
structure Code where
 val:ℤ
 rad:ℤ
def coeff(i:ℕ):Code:=⟨base67 ^ i,1⟩
def inc(u v:Code):Code:=⟨u.val + v.val,u.rad + v.rad⟩
def mul(a:ℤ)(u:Code):Code:=⟨a * u.val,|a| * u.rad⟩
def atom(n:ℤ):Code:=⟨n,|n|⟩
def diff(u v:Code):Code:=⟨u.val - v.val,u.rad + v.rad⟩
abbrev HasCode(q:Code)(f:LinearForm):=Fits q.val q.rad f
lemma coeff_ok(i:ℕ):HasCode (coeff i) (fun x=>x i):=by
 induction i with
 | zero =>
  have a:=Fits.put 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
  simpa [HasCode,coeff] using a
 | succ i ih =>
  have a:=Fits.put 0 (show |(0:ℤ)| <= (coeff i).rad by simp[coeff]) ih
  simpa [HasCode,coeff,tail67,pow_succ',base67] using a
lemma atom_ok(n:ℤ):HasCode (atom n) (fun x=>n*x 0):=by have h:=Fits.put n le_rfl (.done (abs_nonneg _));simpa [HasCode,atom] using h
lemma diff_ok{u v f g}(a:HasCode u f)(b:HasCode v g) :
 HasCode (diff u v) (fun x=>f x - g x):=by
 simpa [diff,HasCode,sub_eq_add_neg] using a.total (b.scale (-1))
def encode:Expr->Code
 | .num k=>atom k
 | .var i=>coeff (i+1)
 | .add a b=>inc (encode a) (encode b)
 | .sub a b=>diff (encode a) (encode b)
 | .neg a=>mul (-1) (encode a)
 | .mulL k a | .mulR a k=>mul k (encode a)
def eval:Expr->LinearForm
 | .num k=>fun x=>k * x 0
 | .var i=>fun x=>x (i+1)
 | .add a b=>fun x=>eval a x + eval b x
 | .sub a b=>fun x=>eval a x - eval b x
 | .neg a=>fun x=>-eval a x
 | .mulL k a | .mulR a k=>fun x=>k * eval a x
lemma enc_ok(e:Expr):HasCode (encode e) (eval e):=by
 induction e with
 | num k=>exact atom_ok k
 | var i=>exact coeff_ok _
 | add _ _ a b=>exact a.total b
 | sub _ _ a b=>exact diff_ok a b
 | neg _ a=>simpa [HasCode,eval,encode,mul] using a.scale (-1)
 | mulL k _ a | mulR _ k a=>exact a.scale k
def inputs(c:Context):Vec
 | 0=>1
 | i+1=>c.get i
lemma eval_ok(c:Context)(e:Expr):eval e (inputs c)=e.denote c:=by
 induction e <;> simp[eval,inputs,Expr.denote,Var.denote, *,mul_comm]
inductive Formula where
 | le (a b:Expr)
 | lt (a b:Expr)
 | alt (l r:Formula)
 | both (l r:Formula)
def seen(c:Context):Formula->Prop
 | .le a b=>a.denote c<=b.denote c
 | .lt a b=>a.denote c < b.denote c
 | .alt p q=>seen c p\/seen c q
 | .both p q=>seen c p/\seen c q
def pick(s:Bool):Formula->Formula
 | .alt p q=>bif s then q else p
 | p=>p
def project(s:Bool):Formula->Formula
 | .both p q=>bif s then q else p
 | p=>p
def row:Formula->Code
 | .le a b=>diff (encode a) (encode b)
 | .lt a b=>diff (inc (encode a) (atom 1)) (encode b)
 | _=>atom 0
def Can(c:Context)(q:Code):=∃ f,HasCode q f/\f (inputs c)<=0
lemma zero_ok(c:Context):Can c (atom 0) :=
 ⟨_,atom_ok 0,by simp⟩
abbrev Store:=Nat->Formula
def known(c:Context)(g:Store):Prop:=∀ i,seen c (g i)
def follow(g:Store)(i:Nat)(s:Bool):Store :=
 fun j=>bif Nat.beq j i then pick s (g i) else g j
lemma choose{c:Context}{g:Store}(h:known c g)(i:Nat) :
  known c (follow g i false)\/known c (follow g i true):=by
 have a (s:Bool)(hs:seen c (pick s (g i))):known c (follow g i s):=by
  intro j
  by_cases e:j=i
  .simpa [follow,e] using hs
  .simpa [follow,e] using h j
 have b:seen c (pick false (g i))\/seen c (pick true (g i)):=by
  have u:=h i
  cases eq:g i <;> rw[eq] at u <;> simp_all only[pick,seen,Bool.cond_false,Bool.cond_true,or_self]
  tauto
 exact b.imp (a false) (a true)
lemma extract{c:Context}{u:Formula}(h:seen c u)(s:Bool) :
 Can c (row (project s u)):=by
 have a:seen c (project s u):=by
  cases u <;> cases s <;> simp[project,seen] at * <;> tauto
 generalize project s u=v at a ⊢
 cases v with
 | le x y =>
   refine ⟨_,diff_ok (enc_ok x) (enc_ok y),?_⟩;simp only[eval_ok];exact sub_nonpos.mpr a
 | lt x y =>
   have b:HasCode (inc (encode x) (atom 1)) (fun v=>eval x v + 1 * v 0) :=
    (enc_ok x).total (atom_ok 1)
   refine ⟨_,diff_ok b (enc_ok y),?_⟩;simp only[eval_ok,inputs,one_mul];exact sub_nonpos.mpr (Int.add_one_le_of_lt a)
 | alt | both=>exact zero_ok _
lemma combine{c:Context}{x y:Code}(m:ℕ)(p:Can c x)(q:Can c y) :
 Can c (inc (mul m x) y):=by
 obtain ⟨f,a,u⟩:=p;obtain ⟨g,b,v⟩:=q
 exact ⟨_,(a.scale (m:ℤ)).total b,
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) u) v⟩
def over(x:Code):Bool :=
 decide (0 < x.val) && decide (x.rad + x.val < base67)
lemma excess{c:Context}{x:Code}(p:Can c x)(b:over x):False:=by
 obtain ⟨f,a,u⟩:=p;simp only[over,Bool.and_eq_true,decide_eq_true_eq] at b;have d:=diff_ok a (atom_ok x.val)
 have e:(diff x (atom x.val)).rad < base67:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have eq:=d.zero e (sub_self _) (inputs c);simp only[inputs,mul_one,sub_eq_zero] at eq;exact b.1.not_ge (eq ▸ u)
def uq0(g:Store)(b c i:Nat):Code :=
 let z:=c >>> (i * b);let a:=(z % (1 <<< b)) / 2048
 mul (Int.ofNat a) (row (project (Nat.beq (z % 2) 1) (g (z / 2 % 1024))))
noncomputable def payment (g:Store)(b n a:Nat):Code :=
 Nat.rec (motive:=fun _=>Code) (atom 0)
  (fun i acc=>inc (uq0 g b a i) acc) n
lemma nonpos{c:Context}{g:Store}(h:known c g)(b n k:Nat) :
 Can c (payment g b n k):=by
 induction n with
 | zero=>exact zero_ok _
 | succ n ih =>
  change Can c (inc (uq0 g b k n) (payment g b n k));unfold uq0;exact combine _ (extract (h _) _) ih
inductive Proof where
 | step (i:Nat)(l r:Proof)
 | sum (bits n k:Nat)
 | c (h k:Nat)
def uqs(a g:Store):Store :=
 fun i=>bif Nat.ble 512 i then a (i-512) else g i
lemma u1y{c:Context}{a g:Store}(b:known c a)(h:known c g) :
 known c (uqs a g):=by intro i;unfold uqs;cases Nat.ble 512 i;{exact h i};{exact b (i-512)}
noncomputable def valid (a g:Store):Proof->Bool
 | .sum b n k=>over (payment (uqs a g) b n k)
 | .c h k=>over (payment (uqs a g) (11 + (h >>> 17) + 1) (h % 128) (uAWu 11 h k))
 | .step i p q=>valid a (follow g i false) p && valid a (follow g i true) q
lemma impossible{c:Context}{d g:Store}(e:known c d)(t:Proof)(h:known c g)(a:valid d g t):False:=by
 induction t generalizing g with
 | sum b n k =>
  exact excess (nonpos (u1y e h) b n k) a
 | c h k =>
  exact excess (nonpos (u1y e h) _ _ _) a
 | step i p q ih jh =>
  rw[valid,Bool.and_eq_true] at a;exact (choose h i).elim (fun l=>ih l a.1) (fun r=>jh r a.2)
def present(c:Context):RArray Formula->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\present c b
lemma load{c:Context}{t:RArray Formula}(h:present c t) :
 known c t.get:=by
 intro i
 induction t with
 | leaf f=>exact h
 | branch n a b l r =>
  change present c a/\present c b at h;rw[RArray.get_eq_getImpl];simp only[RArray.getImpl]
  split
  .rw[<- RArray.get_eq_getImpl];exact l h.1
  .rw[<- RArray.get_eq_getImpl];exact r h.2
lemma sumFalse0(c:Context)(t:RArray Formula)(p:Proof)(h:present c t)(a:valid t.get t.get p):False :=
 impossible (load h) p (load h) a
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.FastSum73
open Int.Internal.Linear
open Lean (RArray)
open ugQ (Code Formula Proof Can seen present encode atom coeff inc diff mul row extract combine excess over zero_ok base67)
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure NCode where
 neg:Bool
 mag:Nat
 rad:Nat
inductive EncF where
 | atom (v:NCode)
 | alt (l r:EncF)
 | both (l r:EncF)
noncomputable def encExpr (e:Expr):N3 :=
  @Expr.rec (fun _=>N3)
    (fun k=>@Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let c:=Nat.succ m;⟨0,c,c⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩)
    (fun _ _ a b=>@N3.casesOn (fun _=>N3) a fun ap an ar =>
      @N3.casesOn (fun _=>N3) b fun bp bn br =>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)
    (fun _ _ a b=>@N3.casesOn (fun _=>N3) a fun ap an ar =>
      @N3.casesOn (fun _=>N3) b fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)
    (fun _ a=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨an,ap,ar⟩)
    (fun k _ a=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let c:=Nat.succ m;@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul c an,Nat.mul c ap,Nat.mul c ar⟩))
    (fun _ k a=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let c:=Nat.succ m;@N3.casesOn (fun _=>N3) a fun ap an ar=>⟨Nat.mul c an,Nat.mul c ap,Nat.mul c ar⟩))
    e
def normN3(p n r:Nat):NCode :=
 @Bool.casesOn (fun _=>NCode) (Nat.ble n p)
  ⟨true,Nat.sub n p,r⟩
  ⟨false,Nat.sub p n,r⟩
noncomputable def encFormula (f:Formula):EncF :=
  @Formula.rec (fun _=>EncF)
    (fun a b =>
      @N3.casesOn (fun _=>EncF) (encExpr a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr b) fun bp bn br =>
        .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    (fun a b =>
      @N3.casesOn (fun _=>EncF) (encExpr a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ l r=>.alt l r)
    (fun _ _ l r=>.both l r)
    f
noncomputable def encTree (t:RArray Formula):RArray EncF :=
 @RArray.rec Formula (fun _=>RArray EncF)
  (fun f=>.leaf (encFormula f))
  (fun mid _ _ l r=>.branch mid l r) t
noncomputable def rget (t:RArray EncF)(i:Nat):EncF :=
 @RArray.rec EncF (fun _=>EncF)
  (fun x=>x)
  (fun mid _ _ l r=>@Bool.casesOn (fun _=>EncF) (Nat.blt i mid) r l) t
noncomputable def rgetC (t:RArray EncF)(i:Nat):EncF :=
 @Nat.casesOn (fun _=>EncF) i (rget t 0) (fun j=>rget t (Nat.succ j))
noncomputable def rset (t:RArray EncF)(i:Nat)(v:EncF):RArray EncF :=
  @RArray.rec EncF (fun _=>RArray EncF)
    (fun _=>.leaf v)
    (fun mid a b l r=>@Bool.casesOn (fun _=>RArray EncF) (Nat.blt i mid)
      (.branch mid a r) (.branch mid l b)) t
def pickEnc(s:Bool)(a:EncF):EncF :=
 @EncF.casesOn (fun _=>EncF) a
  (fun v=>.atom v)
  (fun l r=>@Bool.casesOn (fun _=>EncF) s l r)
  (fun l r=>.both l r)
def projEnc(s:Bool)(a:EncF):NCode :=
  @EncF.casesOn (fun _=>NCode) a
    (fun v=>v)
    (fun _ _=>⟨false,0,0⟩)
    (fun l r =>
      @Bool.casesOn (fun _=>NCode) s
        (@EncF.casesOn (fun _=>NCode) l (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩))
        (@EncF.casesOn (fun _=>NCode) r (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩)))
def overNat(p a r:Nat):Bool :=
 Nat.ble (Nat.add a 1) p && Nat.ble (Nat.add r p) (Nat.add a 0xfffffffffffff)
noncomputable def payLoop (c e:RArray EncF)(b d:Nat) :
    Nat->Nat->Nat->Nat->Nat->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Bool)
    (fun _ p neg r=>overNat p neg r)
    (fun _ ih rem p neg r =>
      let a:=Nat.shiftRight (Nat.land rem d) 11;let s:=Nat.beq (Nat.land rem 1) 1;let f:=Nat.land (Nat.shiftRight rem 1) 511;let ef:=rgetC (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land rem 1024) 0) c e) f
      @NCode.casesOn (fun _=>Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
def ncodeToCode(v:NCode):Code :=
 ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
lemma normN3_spec(p n r:Nat) :
    ncodeToCode (normN3 p n r)=⟨(p:Int) - (n:Int),(r:Int)⟩:=by
  unfold normN3 ncodeToCode
  by_cases h:n<=p
  ·rw [Nat.ble_eq.mpr h];simp;omega
  · have a:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw [a];simp;omega
def seenEnc(c:Context):EncF->Prop
 | .atom v=>Can c (ncodeToCode v)
 | .alt l r=>seenEnc c l\/seenEnc c r
 | .both l r=>seenEnc c l/\seenEnc c r
def presentEnc(c:Context):RArray EncF->Prop
 | .leaf ef=>seenEnc c ef
 | .branch _ l r=>presentEnc c l/\presentEnc c r
lemma encExpr_num(k:Int):encExpr (.num k) =
 @Int.casesOn (fun _=>N3) k (fun m=>⟨m,0,m⟩) (fun m=>let a:=Nat.succ m;⟨0,a,a⟩):=rfl
lemma encExpr_var(i:Nat):encExpr (.var i)=⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩:=rfl
lemma encExpr_add(a b:Expr):encExpr (.add a b) =
    @N3.casesOn (fun _=>N3) (encExpr a) (fun ap an ar =>
      @N3.casesOn (fun _=>N3) (encExpr b) fun bp bn br =>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩):=rfl
lemma encExpr_sub(a b:Expr):encExpr (.sub a b) =
    @N3.casesOn (fun _=>N3) (encExpr a) (fun ap an ar =>
      @N3.casesOn (fun _=>N3) (encExpr b) fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩):=rfl
lemma encExpr_neg(a:Expr):encExpr (.neg a) =
 @N3.casesOn (fun _=>N3) (encExpr a) (fun ap an ar=>⟨an,ap,ar⟩):=rfl
lemma encExpr_mulL(k:Int)(a:Expr):encExpr (.mulL k a) =
 @Int.casesOn (fun _=>N3) k
  (fun m=>@N3.casesOn (fun _=>N3) (encExpr a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
  (fun m=>let b:=Nat.succ m;@N3.casesOn (fun _=>N3) (encExpr a) fun ap an ar=>⟨Nat.mul b an,Nat.mul b ap,Nat.mul b ar⟩):=rfl
lemma encExpr_mulR(a:Expr)(k:Int):encExpr (.mulR a k) =
 @Int.casesOn (fun _=>N3) k
  (fun m=>@N3.casesOn (fun _=>N3) (encExpr a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
  (fun m=>let b:=Nat.succ m;@N3.casesOn (fun _=>N3) (encExpr a) fun ap an ar=>⟨Nat.mul b an,Nat.mul b ap,Nat.mul b ar⟩):=rfl
lemma encExpr_spec : ∀ (e:Expr),
  ((encExpr e).p:Int) - ((encExpr e).n:Int)=(encode e).val/\((encExpr e).r:Int)=(encode e).rad
 | .num k=>by
  rw[encExpr_num]
  cases k with
  | ofNat m=>simp[encode,atom]
  | negSucc m =>
   simp only[encode,atom,Nat.cast_zero,zero_sub];rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];exact ⟨by push_cast;ring,by push_cast;ring⟩
 | .var i=>by
  rw[encExpr_var];simp only[encode,coeff,Nat.cast_zero,sub_zero];refine ⟨?_,rfl⟩;change ((1 <<< (52 * (i + 1)):Nat):Int)=base67 ^ (i + 1);rw[Nat.shiftLeft_eq,one_mul,Nat.cast_pow,pow_mul];norm_num[base67]
 | .add a b=>by
  have ha:=encExpr_spec a;have c:=encExpr_spec b
  rw[encExpr_add]
  cases h1:encExpr a;cases h2:encExpr b
  rw[h1] at ha;rw[h2] at c;dsimp only at ha c ⊢
  simp only[encode,inc,Nat.add_eq,Nat.cast_add];exact ⟨by linarith [ha.1,c.1],by linarith [ha.2,c.2]⟩
 | .sub a b=>by
  have ha:=encExpr_spec a;have c:=encExpr_spec b
  rw[encExpr_sub]
  cases h1:encExpr a;cases h2:encExpr b
  rw[h1] at ha;rw[h2] at c;dsimp only at ha c ⊢
  simp only[encode,diff,Nat.add_eq,Nat.cast_add];exact ⟨by linarith [ha.1,c.1],by linarith [ha.2,c.2]⟩
 | .neg a=>by
  have ha:=encExpr_spec a;rw[encExpr_neg]
  cases h1:encExpr a;rw[h1] at ha;dsimp only at ha ⊢
  simp only[encode,mul,abs_neg,abs_one,one_mul,neg_one_mul];exact ⟨by linarith [ha.1],ha.2⟩
 | .mulL k a=>by
  have ha:=encExpr_spec a;rw[encExpr_mulL]
  cases h1:encExpr a;rw[h1] at ha;dsimp only at ha
  cases k with
  | ofNat m =>
   dsimp only;simp only[encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)];exact ⟨by rw[<- ha.1];ring,by rw[<- ha.2]⟩
  | negSucc m =>
   dsimp only;simp only[encode,mul,Nat.mul_eq,Nat.cast_mul];rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];exact ⟨by rw[<- ha.1];push_cast;ring,by rw[<- ha.2];push_cast;ring⟩
 | .mulR a k=>by
  have ha:=encExpr_spec a;rw[encExpr_mulR]
  cases h1:encExpr a;rw[h1] at ha;dsimp only at ha
  cases k with
  | ofNat m =>
   dsimp only;simp only[encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)];exact ⟨by rw[<- ha.1];ring,by rw[<- ha.2]⟩
  | negSucc m =>
   dsimp only;simp only[encode,mul,Nat.mul_eq,Nat.cast_mul];rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];exact ⟨by rw[<- ha.1];push_cast;ring,by rw[<- ha.2];push_cast;ring⟩
lemma encFormula_sound{c:Context} : ∀ {f:Formula},seen c f->seenEnc c (encFormula f)
  | .le a b,h=>by
    have d:=encExpr_spec a;have e:=encExpr_spec b
    have g:Can c (row (.le a b)):=extract h false
    show seenEnc c (@N3.casesOn (fun _=>EncF) (encExpr a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr b) fun bp bn br =>
        .atom (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
    cases h1:encExpr a with
    | mk ap an ar =>
      cases h2:encExpr b with
      | mk bp bn br =>
        rw [h1] at d;rw [h2] at e;dsimp only at d e ⊢
        change Can c (ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)))
        rw [normN3_spec]
        convert g using 1
        simp only[row,diff,Nat.add_eq,Nat.cast_add]
        congr 1 <;> linarith [d.1,e.1,d.2,e.2]
  | .lt a b,h=>by
    have d:=encExpr_spec a;have e:=encExpr_spec b
    have g:Can c (row (.lt a b)):=extract h false
    show seenEnc c (@N3.casesOn (fun _=>EncF) (encExpr a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1:encExpr a with
    | mk ap an ar =>
      cases h2:encExpr b with
      | mk bp bn br =>
        rw [h1] at d;rw [h2] at e;dsimp only at d e ⊢
        change Can c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [normN3_spec]
        convert g using 1
        simp only[row,diff,inc,atom,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
        congr 1
        ·linarith [d.1,e.1]
        · have : |(1:Int)| = 1:=by decide
          linarith [d.2,e.2,this]
  | .alt l r,h=>h.imp encFormula_sound encFormula_sound
  | .both l r,h=>⟨encFormula_sound h.1,encFormula_sound h.2⟩
lemma encTree_present{c:Context} : ∀ {t:RArray Formula},present c t->presentEnc c (encTree t)
 | .leaf _,h=>encFormula_sound h
 | .branch _ _ _,h=>⟨encTree_present h.1,encTree_present h.2⟩
lemma rget_present{c:Context} : ∀ {t:RArray EncF},presentEnc c t -> ∀ i,seenEnc c (rget t i)
 | .leaf _,h,_=>h
 | .branch mid _ _,h,i=>by
  change seenEnc c (@Bool.casesOn (fun _=>EncF) (Nat.blt i mid) (rget _ i) (rget _ i))
  cases Nat.blt i mid
  .exact rget_present h.2 i
  .exact rget_present h.1 i
lemma rgetC_present{c:Context}{t:RArray EncF}(h:presentEnc c t)(i:Nat) :
  seenEnc c (rgetC t i):=by
 have a:rgetC t i=rget t i:=by cases i <;> rfl
 rw[a];exact rget_present h i
lemma rset_present{c:Context} : ∀ {t:RArray EncF},presentEnc c t -> ∀ i {v},
    seenEnc c v->presentEnc c (rset t i v)
  | .leaf _,_,_,_,hv=>hv
  | .branch mid _ _,h,i,v,hv=>by
    change presentEnc c (@Bool.casesOn (fun _=>RArray EncF) (Nat.blt i mid)
      (.branch mid _ (rset _ i v)) (.branch mid (rset _ i v) _))
    cases Nat.blt i mid
    .exact ⟨h.1,rset_present h.2 i hv⟩
    .exact ⟨rset_present h.1 i hv,h.2⟩
lemma pickEnc_sound{c:Context} : ∀ {ef:EncF},seenEnc c ef ->
  seenEnc c (pickEnc false ef)\/seenEnc c (pickEnc true ef)
 | .atom _,h=>Or.inl h
 | .alt _ _,h=>h
 | .both _ _,h=>Or.inl h
lemma projEnc_sound{c:Context} : ∀ {ef:EncF},seenEnc c ef -> ∀ s,
  Can c (ncodeToCode (projEnc s ef))
 | .atom _,h,_=>h
 | .alt _ _,_,_=>zero_ok c
 | .both l r,h,s=>by
  cases s with
  | false =>
   cases l with
   | atom v=>exact h.1
   | alt _ _=>exact zero_ok c
   | both _ _=>exact zero_ok c
  | true =>
   cases r with
   | atom v=>exact h.2
   | alt _ _=>exact zero_ok c
   | both _ _=>exact zero_ok c
lemma overNat_sound{c:Context}{p a r:Nat}(d:Can c ⟨(p:Int) - a,r⟩)(b:overNat p a r=true):False:=by unfold overNat at b;simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at b;apply excess d;simp only[over,Bool.and_eq_true,decide_eq_true_eq,base67];omega
lemma combine_ncode{c:Context}{p neg r a:Nat}{v:NCode}(d:Can c ⟨(p:Int) - neg,r⟩)(g:Can c (ncodeToCode v)) :
    (v.neg=false->Can c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) - neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩) /\
    (v.neg=true->Can c ⟨(p:Int) - (Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
  have b:=combine a g d
  constructor
  · intro e
    convert b using 1
    simp only[inc,mul,ncodeToCode,e,Bool.false_eq_true,↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro f
    convert b using 1
    simp only[inc,mul,ncodeToCode,f,↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
lemma payLoop_sound{c:Context}{d f:RArray EncF}(h0:presentEnc c d)(h1:presentEnc c f)(b e:Nat) :
    ∀ (n rem p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      payLoop d f b e n rem p neg r=true->False
  | 0,_,p,neg,r,hc,h=>overNat_sound hc h
  | n + 1,rem,p,neg,r,hc,h=>by
    change (let a:=Nat.shiftRight (Nat.land rem e) 11
      let s:=Nat.beq (Nat.land rem 1) 1;let j:=Nat.land (Nat.shiftRight rem 1) 511;let k:=rgetC (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land rem 1024) 0) d f) j
      @NCode.casesOn (fun _=>Bool) (projEnc s k) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (payLoop d f b e n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoop d f b e n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true at h
    dsimp only at h
    set trSel:=@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land rem 1024) 0) d f
    have i:presentEnc c trSel:=by
      show presentEnc c (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land rem 1024) 0) d f)
      cases Nat.beq (Nat.land rem 1024) 0
      .exact h0
      .exact h1
    have l:=projEnc_sound (rgetC_present i (Nat.land (Nat.shiftRight rem 1) 511)) (Nat.beq (Nat.land rem 1) 1)
    have g:=@combine_ncode c p neg r (Nat.shiftRight (Nat.land rem e) 11)
      (projEnc (Nat.beq (Nat.land rem 1) 1) (rgetC trSel (Nat.land (Nat.shiftRight rem 1) 511))) hc l
    cases hv:projEnc (Nat.beq (Nat.land rem 1) 1) (rgetC trSel (Nat.land (Nat.shiftRight rem 1) 511)) with
    | mk vn vm vr =>
      rw[hv] at h g
      cases vn with
      | false=>exact payLoop_sound h0 h1 b e n _ _ _ _ (g.1 rfl) h
      | true=>exact payLoop_sound h0 h1 b e n _ _ _ _ (g.2 rfl) h
noncomputable def payLoopCOO (m o:RArray EncF)(w h q mq t mt y tr i n:Nat)(c:Bool) :
    Nat->Nat->Nat->Nat->Nat->Nat->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Bool)
    (fun _ _ p neg r=>overNat p neg r)
    (fun _ ih pos k p neg r =>
      let g:=Nat.land k mt;let d:=Nat.beq (Nat.add g 1) y;let v:=@Bool.casesOn (fun _=>Nat) d g (Nat.land (Nat.shiftRight k t) 2047)
      let b:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) d t tr)
      let z:=@Bool.casesOn (fun _=>Nat) c
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land b 1) 0) w q) w
      let l:=@Bool.casesOn (fun _=>Nat) c
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land b 1) 0) h mq) h
      let u:=@Bool.casesOn (fun _=>Nat) c (Nat.shiftRight b 1) b
      let j:=Nat.add pos (Nat.shiftLeft v i);let a:=Nat.add (Nat.land u l) 1;let s:=Nat.beq (Nat.land j 1) 1;let x:=Nat.land (Nat.shiftRight j 1) 511;let ef:=rgetC (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land j 1024) 0) m o) x
      let e:=Nat.add j n;let f:=Nat.shiftRight u z
      @NCode.casesOn (fun _=>Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (ih e f (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih e f p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
lemma payLoopCOO_sound{c:Context}{f i:RArray EncF}(h0:presentEnc c f)(h1:presentEnc c i)(w d q m t o l v e x:Nat)(b:Bool) :
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      payLoopCOO f i w d q m t o l v e x b n pos k p neg r=true->False
  | 0,_,_,p,neg,r,hc,h=>overNat_sound hc h
  | n + 1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k o
      let y:=Nat.beq (Nat.add g 1) l;let ac:=@Bool.casesOn (fun _=>Nat) y g (Nat.land (Nat.shiftRight k t) 2047)
      let ag:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) y t v)
      let ae:=@Bool.casesOn (fun _=>Nat) b
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ag 1) 0) w q) w
      let ab:=@Bool.casesOn (fun _=>Nat) b
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ag 1) 0) d m) d
      let u:=@Bool.casesOn (fun _=>Nat) b (Nat.shiftRight ag 1) ag
      let j:=Nat.add pos (Nat.shiftLeft ac e);let a:=Nat.add (Nat.land u ab) 1;let s:=Nat.beq (Nat.land j 1) 1;let z:=Nat.land (Nat.shiftRight j 1) 511;let ef:=rgetC (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land j 1024) 0) f i) z
      let ad:=Nat.add j x;let k':=Nat.shiftRight u ae
      @NCode.casesOn (fun _=>Bool) (projEnc s ef) fun vn vm vr =>
        @Bool.casesOn (fun _=>Bool) vn
          (payLoopCOO f i w d q m t o l v e x b n ad k' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoopCOO f i w d q m t o l v e x b n ad k' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true at h
    dsimp only at h
    set g:=Nat.land k o
    set y:=Nat.beq (Nat.add g 1) l
    set ac:=@Bool.casesOn (fun _=>Nat) y g (Nat.land (Nat.shiftRight k t) 2047)
    set ag:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) y t v)
    set ae:=@Bool.casesOn (fun _=>Nat) b (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ag 1) 0) w q) w
    set ab:=@Bool.casesOn (fun _=>Nat) b (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ag 1) 0) d m) d
    set u:=@Bool.casesOn (fun _=>Nat) b (Nat.shiftRight ag 1) ag
    set j:=Nat.add pos (Nat.shiftLeft ac e)
    set a:=Nat.add (Nat.land u ab) 1
    set s:=Nat.beq (Nat.land j 1) 1
    set z:=Nat.land (Nat.shiftRight j 1) 511
    set trSel:=@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land j 1024) 0) f i
    have af:presentEnc c trSel:=by
      show presentEnc c (@Bool.casesOn (fun _=>RArray EncF) (Nat.beq (Nat.land j 1024) 0) f i)
      cases Nat.beq (Nat.land j 1024) 0
      .exact h0
      .exact h1
    have hp:=projEnc_sound (rgetC_present af z) s;have aa:=@combine_ncode c p neg r a (projEnc s (rgetC trSel z)) hc hp
    cases hv:projEnc s (rgetC trSel z) with
    | mk vn vm vr =>
      rw[hv] at h aa
      cases vn with
      | false=>exact payLoopCOO_sound h0 h1 w d q m t o l v e x b n _ _ _ _ _ (aa.1 rfl) h
      | true=>exact payLoopCOO_sound h0 h1 w d q m t o l v e x b n _ _ _ _ _ (aa.2 rfl) h
noncomputable def validEnc (d:RArray EncF)(p:Proof)(a:RArray EncF):Bool :=
  @Proof.rec (fun _=>RArray EncF->Bool)
    (fun i _ _ ihl ihr a =>
      let ef:=rgetC a i
      ihl (rset a i (pickEnc false ef)) && ihr (rset a i (pickEnc true ef)))
    (fun b n k a=>payLoop d a b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (fun h k a =>
      let w:=Nat.shiftRight h 17;let q:=Nat.land (Nat.shiftRight h 12) 31;let t:=Nat.land (Nat.shiftRight h 8) 15;let c:=Nat.land (Nat.shiftRight h 7) 1;let n:=Nat.land h 127;let e:=Nat.shiftLeft 1 t
      payLoopCOO d a w (Nat.sub (Nat.shiftLeft 1 w) 1) q (Nat.sub (Nat.shiftLeft 1 q) 1)
        t (Nat.sub e 1) e (Nat.add t 11) c (Nat.shiftLeft 1 c) (Nat.beq q 0) n 0 k 0 0 0)
    p a
noncomputable def validFastAux (a:RArray EncF)(p:Proof):Bool :=
 validEnc a p a
noncomputable def validFast (t:RArray Formula)(p:Proof):Bool :=
 validFastAux (encTree t) p
lemma validEnc_sound{c:Context}{a:RArray EncF}(h0:presentEnc c a) :
    ∀ (p:Proof)(cur:RArray EncF),presentEnc c cur->validEnc a p cur=true->False
  | .step i l r,cur,h1,h=>by
    change (validEnc a l (rset cur i (pickEnc false (rgetC cur i))) &&
      validEnc a r (rset cur i (pickEnc true (rgetC cur i))))=true at h
    rw[Bool.and_eq_true] at h;have d:seenEnc c (rgetC cur i):=rgetC_present h1 i;rcases pickEnc_sound d with hl | hr
    .exact validEnc_sound h0 l _ (rset_present h1 i hl) h.1
    .exact validEnc_sound h0 r _ (rset_present h1 i hr) h.2
  | .sum b n k,cur,h1,h =>
    payLoop_sound h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (zero_ok c) h
  | .c h k,cur,h1,hok =>
    payLoopCOO_sound h0 h1 _ _ _ _ _ _ _ _ _ _ _ _ 0 k 0 0 0 (zero_ok c) hok
lemma sumFalse(c:Context)(t:RArray Formula)(p:Proof)(h:present c t)(a:validFast t p=true):False :=
 validEnc_sound (encTree_present h) p (encTree t) (encTree_present h) a
inductive PeelTree where
 | step (i:Nat)(l r:PeelTree)
 | chunk (cfg depth k:Nat)
def extractTag(a:Bool)(u v:Nat):Nat :=
  let sh:=Nat.mul 52 (Nat.add v 1);let b:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1;let d:=Nat.add (Nat.land (Nat.shiftRight u sh) 0xfffffffffffff) b
  @Bool.casesOn (fun _=>Nat) (Nat.beq d 4503599627370496)
    (@Bool.casesOn (fun _=>Nat) (Nat.blt d 0x8000000000000)
      (Nat.add (Nat.shiftLeft (Nat.sub 4503599627370496 d) 1) (@Bool.casesOn (fun _=>Nat) a 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) a 0 1)))
    0
def peelMultNat(p a:Nat)(g:Bool)(f v:Nat):Nat :=
  let b:=Nat.blt p a;let e:=@Bool.casesOn (fun _=>Nat) b (Nat.sub p a) (Nat.sub a p)
  let d:=extractTag b e v;let tr:=extractTag g f v;let c:=Nat.shiftRight tr 1
  @Bool.casesOn (fun _=>Nat) (Nat.beq c 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land d 1) (Nat.land tr 1))
      (Nat.div (Nat.shiftRight d 1) c)
      0)
    0
def withWt(k:Nat)(f:Nat->Nat->Nat):Nat :=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
        (let b:=Nat.land (Nat.shiftRight k 3) 63
         let a:=Nat.shiftRight k 9
         f (Nat.land a (Nat.sub (Nat.shiftLeft 1 b) 1)) (Nat.shiftRight a b))
        (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
      (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
    (f 1 (Nat.shiftRight k 1))
noncomputable def peelLoop (g:RArray EncF)(b:Bool)(j f i e:Nat) :
    Nat->Nat->Nat->Nat->Nat->Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun k p neg r=>@Bool.casesOn (fun _=>Nat) (overNat p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r =>
      let x:=Nat.land k f;let c:=Nat.shiftRight k j;let v:=Nat.land c e;let d:=Nat.shiftRight c i;let h:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC g h)) fun vn vm vr =>
        let a:=peelMultNat p neg vn vm v
        @Bool.casesOn (fun _=>Nat) vn
          (ih d (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih d p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def seedLoop (f:RArray EncF)(b:Bool)(c h i e o j:Nat) :
    Nat->Nat->Nat->Nat->Nat->Nat->Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Nat)
    (fun _ k p neg r =>
      let l:=Nat.land k 31
      peelLoop f b i e o j l (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r =>
      let g:=Nat.land k h;let d:=Nat.beq g h;let x:=@Bool.casesOn (fun _=>Nat) d (Nat.add pos g) (Nat.land (Nat.shiftRight k c) e)
      let n:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) d c (Nat.add c i))
      let m:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      withWt n fun a k2 =>
        @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC f m)) fun vn vm vr =>
          @Bool.casesOn (fun _=>Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def validPStream (o g m e n f p h:Nat) :
    Nat->RArray EncF->Nat->Nat :=
  @Nat.rec (fun _=>RArray EncF->Nat->Nat)
    (fun _ _=>0)
    (fun _ ih cur k =>
      let a:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let b:=Nat.beq (Nat.land a 1) 1
         let j:=Nat.land (Nat.shiftRight a 1) 15;let d:=Nat.beq (Nat.land (Nat.shiftRight a 5) 1) 1;let r:=@Bool.casesOn (fun _=>Nat) d 2 3
         let l:=@Bool.casesOn (fun _=>Nat) d 3 7
         let s:=@Bool.casesOn (fun _=>Nat) b m n
         let q:=@Bool.casesOn (fun _=>Nat) b e f
         seedLoop cur b r l s q p h j 0 (Nat.shiftRight a 6) 0 0 0)
        (let c:=Nat.land a g
         let ef:=rgetC cur c;let i:=ih (rset cur c (pickEnc false ef)) (Nat.shiftRight a o)
         @Nat.casesOn (fun _=>Nat) i 0 fun k2 =>
           ih (rset cur c (pickEnc true ef)) k2))
noncomputable def validPeelTree (p:PeelTree)(a:RArray EncF):Bool :=
  @PeelTree.rec (fun _=>RArray EncF->Bool)
    (fun i _ _ ihl ihr a =>
      let ef:=rgetC a i
      ihl (rset a i (pickEnc false ef)) && ihr (rset a i (pickEnc true ef)))
    (fun cfg depth k a =>
      let d:=Nat.land cfg 15;let b:=Nat.land (Nat.shiftRight cfg 4) 15;let c:=Nat.land (Nat.shiftRight cfg 8) 15;let e:=Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (validPStream d (Nat.sub (Nat.shiftLeft 1 d) 1)
        b (Nat.sub (Nat.shiftLeft 1 b) 1)
        c (Nat.sub (Nat.shiftLeft 1 c) 1)
        e (Nat.sub (Nat.shiftLeft 1 e) 1) depth a k))
    p a
noncomputable def validPeel (t:RArray Formula)(p:PeelTree):Bool :=
 validPeelTree p (encTree t)
lemma withWt_sound{k:Nat}{f:Nat->Nat->Nat}(a : ∀ w k',f w k' ≠ 0->False)(h:withWt k f ≠ 0):False:=by unfold withWt at h;cases h1:Nat.beq (Nat.land k 1) 0;{rw[h1] at h;dsimp only at h;cases h2:Nat.beq (Nat.land k 3) 1;{rw[h2] at h;dsimp only at h;cases h3:Nat.beq (Nat.land k 7) 3;{rw[h3] at h;dsimp only at h;exact a _ _ h};{rw[h3] at h;dsimp only at h;exact a _ _ h}};{rw[h2] at h;dsimp only at h;exact a _ _ h}};{rw[h1] at h;dsimp only at h;exact a _ _ h}
lemma peelLoop_sound{c:Context}{g:RArray EncF}(l:presentEnc c g)(b:Bool)(f e i d:Nat) :
    ∀ (n k p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      peelLoop g b f e i d n k p neg r ≠ 0->False
  | 0,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (overNat p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho:overNat p neg r with
    | false=>rw[ho] at h;exact h rfl
    | true=>exact overNat_sound hc ho
  | n + 1,k,p,neg,r,hc,h=>by
    change (let x:=Nat.land k e
      let q:=Nat.shiftRight k f;let v:=Nat.land q d;let t:=Nat.shiftRight q i;let j:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC g j)) fun vn vm vr =>
        let a:=peelMultNat p neg vn vm v
        @Bool.casesOn (fun _=>Nat) vn
          (peelLoop g b f e i d n t (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (peelLoop g b f e i d n t p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set x:=Nat.land k e
    set j:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have o:=projEnc_sound (rgetC_present l j) s
    cases hv:projEnc s (rgetC g j) with
    | mk vn vm vr =>
      rw[hv] at h o;have m:=@combine_ncode c p neg r (peelMultNat p neg vn vm (Nat.land (Nat.shiftRight k f) d)) ⟨vn,vm,vr⟩ hc o
      cases vn with
      | false=>exact peelLoop_sound l b f e i d n _ _ _ _ (m.1 rfl) h
      | true=>exact peelLoop_sound l b f e i d n _ _ _ _ (m.2 rfl) h
lemma seedLoop_sound{c:Context}{l:RArray EncF}(q:presentEnc c l)(b:Bool)(e d i f m j:Nat) :
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      seedLoop l b e d i f m j n pos k p neg r ≠ 0->False
  | 0,_,k,p,neg,r,hc,h =>
    peelLoop_sound q b i f m j (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n + 1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k d
      let o:=Nat.beq g d;let x:=@Bool.casesOn (fun _=>Nat) o (Nat.add pos g) (Nat.land (Nat.shiftRight k e) f)
      let y:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) o e (Nat.add e i))
      let t:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      withWt y fun a k2 =>
        @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC l t)) fun vn vm vr =>
          @Bool.casesOn (fun _=>Nat) vn
            (seedLoop l b e d i f m j n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (seedLoop l b e d i f m j n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g:=Nat.land k d
    set o:=Nat.beq g d
    set x:=@Bool.casesOn (fun _=>Nat) o (Nat.add pos g) (Nat.land (Nat.shiftRight k e) f)
    set t:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have w:=projEnc_sound (rgetC_present q t) s;refine withWt_sound (fun a k2 ha=>?_) h
    cases hv:projEnc s (rgetC l t) with
    | mk vn vm vr =>
      rw[hv] at ha w;have v:=@combine_ncode c p neg r a ⟨vn,vm,vr⟩ hc w
      cases vn with
      | false=>exact seedLoop_sound q b e d i f m j n _ _ _ _ _ (v.1 rfl) ha
      | true=>exact seedLoop_sound q b e d i f m j n _ _ _ _ _ (v.2 rfl) ha
lemma validPStream_sound{c:Context}(d b i e j f l g:Nat) :
    ∀ (depth:Nat)(cur:RArray EncF)(k:Nat),
      presentEnc c cur ->
      validPStream d b i e j f l g depth cur k ≠ 0->False
  | 0,_,_,_,h=>h rfl
  | depth + 1,cur,k,hcur,h=>by
    change (let m:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let n:=Nat.beq (Nat.land m 1) 1
         let s:=Nat.land (Nat.shiftRight m 1) 15;let o:=Nat.beq (Nat.land (Nat.shiftRight m 5) 1) 1;let w:=@Bool.casesOn (fun _=>Nat) o 2 3
         let t:=@Bool.casesOn (fun _=>Nat) o 3 7
         let x:=@Bool.casesOn (fun _=>Nat) n i j
         let v:=@Bool.casesOn (fun _=>Nat) n e f
         seedLoop cur n w t x v l g s 0 (Nat.shiftRight m 6) 0 0 0)
        (let a:=Nat.land m b
         let p:=rgetC cur a;let r:=validPStream d b i e j f l g depth (rset cur a (pickEnc false p)) (Nat.shiftRight m d)
         @Nat.casesOn (fun _=>Nat) r 0 fun k2 =>
           validPStream d b i e j f l g depth (rset cur a (pickEnc true p)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false =>
      rw[htag] at h;dsimp only at h
      exact seedLoop_sound hcur _ _ _ _ _ _ _ _ 0 _ 0 0 0 (zero_ok c) h
    | true =>
      rw[htag] at h;dsimp only at h
      set a:=Nat.land (Nat.shiftRight k 1) b
      have q:seenEnc c (rgetC cur a):=rgetC_present hcur a
      cases hres:validPStream d b i e j f l g depth
          (rset cur a (pickEnc false (rgetC cur a))) (Nat.shiftRight (Nat.shiftRight k 1) d) with
      | zero=>rw[hres] at h;exact h rfl
      | succ k2 =>
        rw[hres] at h;dsimp only at h
        rcases pickEnc_sound q with hl | hr
        .exact validPStream_sound d b i e j f l g depth _ _
            (rset_present hcur a hl) (by rw[hres];exact Nat.succ_ne_zero k2)
        .exact validPStream_sound d b i e j f l g depth _ _
            (rset_present hcur a hr) h
lemma validPeelTree_sound{c:Context} : ∀ (p:PeelTree)(cur:RArray EncF),
    presentEnc c cur->validPeelTree p cur=true->False
  | .step i l r,cur,hcur,h=>by
    change (validPeelTree l (rset cur i (pickEnc false (rgetC cur i))) &&
      validPeelTree r (rset cur i (pickEnc true (rgetC cur i))))=true at h
    rw[Bool.and_eq_true] at h;rcases pickEnc_sound (rgetC_present hcur i) with hl | hr
    .exact validPeelTree_sound l _ (rset_present hcur i hl) h.1
    .exact validPeelTree_sound r _ (rset_present hcur i hr) h.2
  | .chunk cfg depth k,cur,hcur,h=>by
    change Nat.blt 0 (validPStream (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k)=true at h
    have a:=Nat.blt_eq.mp h;exact validPStream_sound _ _ _ _ _ _ _ _ depth cur k hcur (Nat.ne_of_gt a)
lemma peelFalse(c:Context)(t:RArray Formula)(p:PeelTree)(h:present c t)(a:validPeel t p=true):False :=
 validPeelTree_sound p (encTree t) (encTree_present h) a
noncomputable def applyStepBPE (d:RArray EncF)(c p b r:Nat)(f:Nat->Nat->Nat->Nat):Nat :=
 let e:=Nat.land (Nat.shiftRight c 1) 511;let s:=Nat.beq (Nat.land c 1) 1;let v:=Nat.shiftRight c 10
 @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC d e)) fun vn vm vr =>
  let a:=peelMultNat p b vn vm v
  @Bool.casesOn (fun _=>Nat) vn
   (f (Nat.add p (Nat.mul a vm)) b (Nat.add r (Nat.mul a vr)))
   (f p (Nat.add b (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))
noncomputable def applySeq (d:RArray EncF)(c:Nat->Nat->Nat->Nat) :
    Nat->Nat->Nat->Nat->Nat->Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun _ p neg r=>c p neg r)
    (fun _ ih seq p neg r =>
      @Bool.casesOn (fun _=>Nat) (Nat.beq seq 0)
        (let b:=Nat.sub (Nat.land seq 32767) 1
         let e:=Nat.land (Nat.shiftRight b 1) 511;let s:=Nat.beq (Nat.land b 1) 1;let v:=Nat.shiftRight b 10
         @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC d e)) fun vn vm vr =>
           let a:=peelMultNat p neg vn vm v
           @Bool.casesOn (fun _=>Nat) vn
             (ih (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (c p neg r))
noncomputable def evalTok (b:RArray EncF)(d:Nat)(a p c r:Nat)(f:Nat->Nat->Nat->Nat):Nat :=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land a 32768) 0)
    (let e:=Nat.land (Nat.shiftRight d (Nat.shiftLeft (Nat.land a 32767) 6)) 0xfffffffffffffff
     applySeq b f 4 e p c r)
    (applyStepBPE b a p c r f)
noncomputable def peelLoopBPE (c:RArray EncF)(h:Bool)(e d n j m i:Nat) :
    Nat->Nat->Nat->Nat->Nat->Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun k p neg r=>@Bool.casesOn (fun _=>Nat) (overNat p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r =>
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
          (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
            (let f:=Nat.shiftRight k 3
             let x:=Nat.land f j;let g:=Nat.shiftRight f n;let v:=Nat.land g i;let l:=Nat.shiftRight g m;let o:=Nat.add (@Bool.casesOn (fun _=>Nat) h (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
             applyStepBPE c o p neg r (ih l))
            (let a:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
             let b:=Nat.land (Nat.shiftRight e (Nat.shiftLeft a 4)) 65535
             evalTok c d b p neg r (ih (Nat.shiftRight k 10))))
          (let a:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
           let b:=Nat.land (Nat.shiftRight e (Nat.shiftLeft a 4)) 65535
           evalTok c d b p neg r (ih (Nat.shiftRight k 8))))
        (let a:=Nat.land (Nat.shiftRight k 1) 15
         let b:=Nat.land (Nat.shiftRight e (Nat.shiftLeft a 4)) 65535
         evalTok c d b p neg r (ih (Nat.shiftRight k 5))))
noncomputable def seedLoopBPE (f:RArray EncF)(b:Bool)(n m c h i e t j:Nat) :
    Nat->Nat->Nat->Nat->Nat->Nat->Nat :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Nat)
    (fun _ k p neg r =>
      let l:=Nat.land k 31
      peelLoopBPE f b n m i e t j l (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r =>
      let g:=Nat.land k h;let d:=Nat.beq g h;let x:=@Bool.casesOn (fun _=>Nat) d (Nat.add pos g) (Nat.land (Nat.shiftRight k c) e)
      let q:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) d c (Nat.add c i))
      let o:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      withWt q fun a k2 =>
        @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC f o)) fun vn vm vr =>
          @Bool.casesOn (fun _=>Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
noncomputable def validPStreamBPE (m l q g o e p f r h:Nat) :
    Nat->RArray EncF->Nat->Nat :=
  @Nat.rec (fun _=>RArray EncF->Nat->Nat)
    (fun _ _=>0)
    (fun _ ih cur k =>
      let a:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let b:=Nat.beq (Nat.land a 1) 1
         let j:=Nat.land (Nat.shiftRight a 1) 15;let d:=Nat.beq (Nat.land (Nat.shiftRight a 5) 1) 1;let t:=@Bool.casesOn (fun _=>Nat) d 2 3
         let n:=@Bool.casesOn (fun _=>Nat) d 3 7
         let v:=@Bool.casesOn (fun _=>Nat) b o p
         let s:=@Bool.casesOn (fun _=>Nat) b e f
         seedLoopBPE cur b m l t n v s r h j 0 (Nat.shiftRight a 6) 0 0 0)
        (let c:=Nat.land a g
         let ef:=rgetC cur c;let i:=ih (rset cur c (pickEnc false ef)) (Nat.shiftRight a q)
         @Nat.casesOn (fun _=>Nat) i 0 fun k2 =>
           ih (rset cur c (pickEnc true ef)) k2))
noncomputable def validPeelTreeBPE (g f:Nat)(p:PeelTree)(a:RArray EncF):Bool :=
  @PeelTree.rec (fun _=>RArray EncF->Bool)
    (fun i _ _ ihl ihr a =>
      let ef:=rgetC a i
      ihl (rset a i (pickEnc false ef)) && ihr (rset a i (pickEnc true ef)))
    (fun cfg depth k a =>
      let d:=Nat.land cfg 15;let b:=Nat.land (Nat.shiftRight cfg 4) 15;let c:=Nat.land (Nat.shiftRight cfg 8) 15;let e:=Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (validPStreamBPE g f d (Nat.sub (Nat.shiftLeft 1 d) 1)
        b (Nat.sub (Nat.shiftLeft 1 b) 1)
        c (Nat.sub (Nat.shiftLeft 1 c) 1)
        e (Nat.sub (Nat.shiftLeft 1 e) 1) depth a k))
    p a
noncomputable def validPeelBPE (t:RArray Formula)(b a:Nat)(p:PeelTree):Bool :=
 validPeelTreeBPE b a p (encTree t)
lemma applyStepBPE_sound{c:Context}{d:RArray EncF}(j:presentEnc c d)
  {b p a r:Nat}{f:Nat->Nat->Nat->Nat}(k:Can c ⟨(p:Int) - a,r⟩)(g : ∀ (p' n' r':Nat),Can c ⟨(p':Int) - n',r'⟩ -> f p' n' r' ≠ 0->False)(h:applyStepBPE d b p a r f ≠ 0):False:=by
 unfold applyStepBPE at h;dsimp only at h
 set idx:=Nat.land (Nat.shiftRight b 1) 511
 set s:=Nat.beq (Nat.land b 1) 1
 have i:=projEnc_sound (rgetC_present j idx) s
 cases hv:projEnc s (rgetC d idx) with
 | mk vn vm vr =>
  rw[hv] at h i;have e:=@combine_ncode c p a r (peelMultNat p a vn vm (Nat.shiftRight b 10)) ⟨vn,vm,vr⟩ k i
  cases vn with
  | false=>exact g _ _ _ (e.1 rfl) h
  | true=>exact g _ _ _ (e.2 rfl) h
lemma applySeq_sound{c:Context}{f:RArray EncF}(j:presentEnc c f)(b:Nat->Nat->Nat->Nat)(i : ∀ (p' n' r':Nat),Can c ⟨(p':Int) - n',r'⟩ -> b p' n' r' ≠ 0->False) :
    ∀ (d seq p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      applySeq f b d seq p neg r ≠ 0->False
  | 0,_,p,neg,r,hc,h=>i p neg r hc h
  | d + 1,seq,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq seq 0)
      (let e:=Nat.sub (Nat.land seq 32767) 1
       let g:=Nat.land (Nat.shiftRight e 1) 511;let s:=Nat.beq (Nat.land e 1) 1;let v:=Nat.shiftRight e 10
       @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC f g)) fun vn vm vr =>
         let a:=peelMultNat p neg vn vm v
         @Bool.casesOn (fun _=>Nat) vn
           (applySeq f b d (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
           (applySeq f b d (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
      (b p neg r)) ≠ 0 at h
    cases hb:Nat.beq seq 0 with
    | true=>rw[hb] at h;exact i p neg r hc h
    | false =>
      rw[hb] at h;dsimp only at h
      set e:=Nat.sub (Nat.land seq 32767) 1
      set g:=Nat.land (Nat.shiftRight e 1) 511
      set s:=Nat.beq (Nat.land e 1) 1
      have l:=projEnc_sound (rgetC_present j g) s
      cases hv:projEnc s (rgetC f g) with
      | mk vn vm vr =>
        rw[hv] at h l;have k:=@combine_ncode c p neg r (peelMultNat p neg vn vm (Nat.shiftRight e 10)) ⟨vn,vm,vr⟩ hc l
        cases vn with
        | false=>exact applySeq_sound j b i d _ _ _ _ (k.1 rfl) h
        | true=>exact applySeq_sound j b i d _ _ _ _ (k.2 rfl) h
lemma evalTok_sound{c:Context}{d:RArray EncF}(b:presentEnc c d)(j:Nat)
  {e p a r:Nat}{f:Nat->Nat->Nat->Nat}(g:Can c ⟨(p:Int) - a,r⟩)(i : ∀ (p' n' r':Nat),Can c ⟨(p':Int) - n',r'⟩ -> f p' n' r' ≠ 0->False)(h:evalTok d j e p a r f ≠ 0):False:=by
 unfold evalTok at h
 cases hb:Nat.beq (Nat.land e 32768) 0 with
 | false =>
  rw[hb] at h;dsimp only at h
  exact applySeq_sound b f i 4 _ p a r g h
 | true =>
  rw[hb] at h;dsimp only at h
  exact applyStepBPE_sound b g i h
lemma peelLoopBPE_sound{c:Context}{g:RArray EncF}(l:presentEnc c g)(d:Bool)(b a j f i e:Nat) :
    ∀ (n k p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      peelLoopBPE g d b a j f i e n k p neg r ≠ 0->False
  | 0,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (overNat p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho:overNat p neg r with
    | false=>rw[ho] at h;exact h rfl
    | true=>exact overNat_sound hc ho
  | n + 1,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
          (let q:=Nat.shiftRight k 3
           let x:=Nat.land q f;let s:=Nat.shiftRight q j;let v:=Nat.land s e;let t:=Nat.shiftRight s i;let w:=Nat.add (@Bool.casesOn (fun _=>Nat) d (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
           applyStepBPE g w p neg r (peelLoopBPE g d b a j f i e n t))
          (let m:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
           let o:=Nat.land (Nat.shiftRight b (Nat.shiftLeft m 4)) 65535
           evalTok g a o p neg r (peelLoopBPE g d b a j f i e n (Nat.shiftRight k 10))))
        (let m:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
         let o:=Nat.land (Nat.shiftRight b (Nat.shiftLeft m 4)) 65535
         evalTok g a o p neg r (peelLoopBPE g d b a j f i e n (Nat.shiftRight k 8))))
      (let m:=Nat.land (Nat.shiftRight k 1) 15
       let o:=Nat.land (Nat.shiftRight b (Nat.shiftLeft m 4)) 65535
       evalTok g a o p neg r (peelLoopBPE g d b a j f i e n (Nat.shiftRight k 5)))) ≠ 0 at h
    cases h1:Nat.beq (Nat.land k 1) 0 with
    | true =>
      rw[h1] at h;dsimp only at h
      exact evalTok_sound l a hc
        (fun p' n' r' hc' h'=>peelLoopBPE_sound l d b a j f i e n _ p' n' r' hc' h') h
    | false =>
      rw[h1] at h;dsimp only at h
      cases h2:Nat.beq (Nat.land k 3) 1 with
      | true =>
        rw[h2] at h;dsimp only at h
        exact evalTok_sound l a hc
          (fun p' n' r' hc' h'=>peelLoopBPE_sound l d b a j f i e n _ p' n' r' hc' h') h
      | false =>
        rw[h2] at h;dsimp only at h
        cases h3:Nat.beq (Nat.land k 7) 3 with
        | true =>
          rw[h3] at h;dsimp only at h
          exact evalTok_sound l a hc
            (fun p' n' r' hc' h'=>peelLoopBPE_sound l d b a j f i e n _ p' n' r' hc' h') h
        | false =>
          rw[h3] at h;dsimp only at h
          exact applyStepBPE_sound l hc
            (fun p' n' r' hc' h'=>peelLoopBPE_sound l d b a j f i e n _ p' n' r' hc' h') h
lemma seedLoopBPE_sound{c:Context}{o:RArray EncF}(v:presentEnc c o)(b:Bool)(m l e d i f q j:Nat) :
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) - neg,r⟩ ->
      seedLoopBPE o b m l e d i f q j n pos k p neg r ≠ 0->False
  | 0,_,k,p,neg,r,hc,h =>
    peelLoopBPE_sound v b m l i f q j (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n + 1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k d
      let t:=Nat.beq g d;let x:=@Bool.casesOn (fun _=>Nat) t (Nat.add pos g) (Nat.land (Nat.shiftRight k e) f)
      let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) t e (Nat.add e i))
      let w:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      withWt k1 fun a k2 =>
        @NCode.casesOn (fun _=>Nat) (projEnc s (rgetC o w)) fun vn vm vr =>
          @Bool.casesOn (fun _=>Nat) vn
            (seedLoopBPE o b m l e d i f q j n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (seedLoopBPE o b m l e d i f q j n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g:=Nat.land k d
    set t:=Nat.beq g d
    set x:=@Bool.casesOn (fun _=>Nat) t (Nat.add pos g) (Nat.land (Nat.shiftRight k e) f)
    set w:=@Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have z:=projEnc_sound (rgetC_present v w) s;refine withWt_sound (fun a k2 ha=>?_) h
    cases hv:projEnc s (rgetC o w) with
    | mk vn vm vr =>
      rw[hv] at ha z;have y:=@combine_ncode c p neg r a ⟨vn,vm,vr⟩ hc z
      cases vn with
      | false=>exact seedLoopBPE_sound v b m l e d i f q j n _ _ _ _ _ (y.1 rfl) ha
      | true=>exact seedLoopBPE_sound v b m l e d i f q j n _ _ _ _ _ (y.2 rfl) ha
lemma validPStreamBPE_sound{c:Context}(e d f b l g m i n j:Nat) :
    ∀ (depth:Nat)(cur:RArray EncF)(k:Nat),
      presentEnc c cur ->
      validPStreamBPE e d f b l g m i n j depth cur k ≠ 0->False
  | 0,_,_,_,h=>h rfl
  | depth + 1,cur,k,hcur,h=>by
    change (let o:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let p:=Nat.beq (Nat.land o 1) 1
         let v:=Nat.land (Nat.shiftRight o 1) 15;let q:=Nat.beq (Nat.land (Nat.shiftRight o 5) 1) 1;let y:=@Bool.casesOn (fun _=>Nat) q 2 3
         let w:=@Bool.casesOn (fun _=>Nat) q 3 7
         let z:=@Bool.casesOn (fun _=>Nat) p l m
         let x:=@Bool.casesOn (fun _=>Nat) p g i
         seedLoopBPE cur p e d y w z x n j v 0 (Nat.shiftRight o 6) 0 0 0)
        (let a:=Nat.land o b
         let r:=rgetC cur a;let t:=validPStreamBPE e d f b l g m i n j depth (rset cur a (pickEnc false r)) (Nat.shiftRight o f)
         @Nat.casesOn (fun _=>Nat) t 0 fun k2 =>
           validPStreamBPE e d f b l g m i n j depth (rset cur a (pickEnc true r)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false =>
      rw[htag] at h;dsimp only at h
      exact seedLoopBPE_sound hcur _ e d _ _ _ _ _ _ _ 0 _ 0 0 0 (zero_ok c) h
    | true =>
      rw[htag] at h;dsimp only at h
      set a:=Nat.land (Nat.shiftRight k 1) b
      have s:seenEnc c (rgetC cur a):=rgetC_present hcur a
      cases hres:validPStreamBPE e d f b l g m i n j depth
          (rset cur a (pickEnc false (rgetC cur a))) (Nat.shiftRight (Nat.shiftRight k 1) f) with
      | zero=>rw[hres] at h;exact h rfl
      | succ k2 =>
        rw[hres] at h;dsimp only at h
        rcases pickEnc_sound s with hl | hr
        .exact validPStreamBPE_sound e d f b l g m i n j depth _ _
            (rset_present hcur a hl) (by rw[hres];exact Nat.succ_ne_zero k2)
        .exact validPStreamBPE_sound e d f b l g m i n j depth _ _
            (rset_present hcur a hr) h
lemma validPeelTreeBPE_sound{c:Context}(b a:Nat) : ∀ (p:PeelTree)(cur:RArray EncF),
    presentEnc c cur->validPeelTreeBPE b a p cur=true->False
  | .step i l r,cur,hcur,h=>by
    change (validPeelTreeBPE b a l (rset cur i (pickEnc false (rgetC cur i))) &&
      validPeelTreeBPE b a r (rset cur i (pickEnc true (rgetC cur i))))=true at h
    rw[Bool.and_eq_true] at h;rcases pickEnc_sound (rgetC_present hcur i) with hl | hr
    .exact validPeelTreeBPE_sound b a l _ (rset_present hcur i hl) h.1
    .exact validPeelTreeBPE_sound b a r _ (rset_present hcur i hr) h.2
  | .chunk cfg depth k,cur,hcur,h=>by
    change Nat.blt 0 (validPStreamBPE b a (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k)=true at h
    have d:=Nat.blt_eq.mp h;exact validPStreamBPE_sound b a _ _ _ _ _ _ _ _ depth cur k hcur (Nat.ne_of_gt d)
lemma peelBPEFalse(c:Context)(t:RArray Formula)(b a:Nat)(p:PeelTree)(h:present c t)(d:validPeelBPE t b a p=true):False :=
 validPeelTreeBPE_sound b a p (encTree t) (encTree_present h) d
end ProximityPrize.SubmissionBinaryLower.FastSum73
namespace ProximityPrize.SubmissionBinaryLower.ugQ
lemma sumFalse(c:Int.Internal.Linear.Context)(t:Lean.RArray Formula)(p:Proof)(h:present c t)(a:FastSum73.validFast t p=true):False :=
 FastSum73.sumFalse c t p h a
abbrev PeelTree:=FastSum73.PeelTree
abbrev pS:=FastSum73.PeelTree.step
abbrev pC:=FastSum73.PeelTree.chunk
lemma peelFalse(c:Int.Internal.Linear.Context)(t:Lean.RArray Formula)(p:PeelTree)(h:present c t)(a:FastSum73.validPeel t p=true):False :=
 FastSum73.peelFalse c t p h a
lemma peelBPEFalse(c:Int.Internal.Linear.Context)(t:Lean.RArray Formula)(b a:Nat)(p:PeelTree)(h:present c t)(d:FastSum73.validPeelBPE t b a p=true):False :=
 FastSum73.peelBPEFalse c t b a p h d
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev jI(h k:Nat):Proof :=
 Proof.c h k
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
noncomputable section
open Lean (RArray)
open Int.Internal.Linear
private abbrev B{α:Type}:=@RArray.branch α
private abbrev L{α:Type}:=@RArray.leaf α
namespace v09b1d2481
abbrev V:=Expr.var
abbrev K:=Expr.num
abbrev M:=Expr.mulL
abbrev A:=Expr.add
abbrev S:=Expr.sub
abbrev N:=Expr.neg
abbrev F:=Formula.le
abbrev T:=Formula.lt
abbrev O:=Formula.alt
abbrev P:=Formula.both
abbrev Q:=Formula.le (.num 0)
end v09b1d2481
open v09b1d2481
private abbrev H(e:Expr):RArray Formula:=.leaf (.le (.num 0) e)
private abbrev C(t:ℤ)(i:ℕ):=Expr.mulL t (.var i)
private abbrev D(i:ℕ):=Expr.neg (.var i)
abbrev jSBx:=(L (Q (V 7)))
abbrev jSC:=(V 15)
abbrev jSCy:=(S (K 1) jSC)
abbrev jSAC:=(L (Q jSCy))
abbrev jSBL:=(L (Q (V 11)))
abbrev jSCz:=(S (K 1) (V 7))
abbrev jSC0:=(L (Q (S jSCz (V 11))))
abbrev jSg:=(S (V 3) (V 6))
abbrev jSBi:=(L (Q jSg))
abbrev jSH:=(V 16)
abbrev jSAc:=(L (Q jSH))
abbrev jSk:=(C 2 5)
abbrev jSC1:=(A jSk (C 4 14))
abbrev jSEu:=(L (Q (S jSC1 jSH)))
abbrev jST:=(C 2 7)
abbrev jSC2:=(A (V 0) jST)
abbrev jSBj:=(S jSC2 jSH)
abbrev jSCK:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jS0:=(C 2 4)
abbrev jSBk:=(L (Q (S (A (K 1) jS0) (V 5))))
abbrev jSCL:=(L (Q (A (A (S (D 3) jS0) (C 3 5)) (V 7))))
abbrev jSL:=(V 14)
abbrev jSBM:=(L (Q jSL))
abbrev jSAd:=(L (Q (V 2)))
abbrev jSh:=(L (Q (V 9)))
abbrev jSCM:=(L (Q (S (A (D 1) (C 2 2)) (V 5))))
abbrev jSK:=(V 12)
abbrev jSBN:=(L (Q (A (A (V 0) (C 3 7)) jSK)))
abbrev jSr:=(C 4 10)
abbrev jSN:=(V 17)
abbrev jSCN:=(A (K 1) (C 4 12))
abbrev jSC3:=(L (Q (A jSCN jSN)))
abbrev jSAJ:=(C 4 7)
abbrev jSCO:=(A (C (-2) 1) jSAJ)
abbrev jSA7:=(C 3 16)
abbrev jSc:=(C 2 3)
abbrev jSCP:=(A (A jSc jST) jSr)
abbrev jSC4:=(L (Q (A jSCP jSH)))
abbrev jSl:=(C 2 10)
abbrev jSEv:=(A (A (S (V 3) (V 5)) (V 7)) jSl)
abbrev jSAK:=(C 2 14)
abbrev jSEw:=(S (S (A (D 3) (V 5)) (V 7)) jSl)
abbrev jSs:=(Q (D 2))
abbrev jSJ:=(V 10)
abbrev jSEx:=(S (S (D 2) (V 9)) jSJ)
abbrev jSEy:=(A (S (A (V 3) (V 4)) (V 5)) jSJ)
abbrev jSAU:=(C 4 4)
abbrev jSEz:=(A (A (S (A (A (K 2) jSc) jSAU) jSk) jST) jSr)
abbrev jS6:=(C 2 15)
abbrev jSCQ:=(S (A (A (D 0) jSc) jSr) (C 4 11))
abbrev jSA8:=(C 2 18)
abbrev jSCR:=(A (S (S (V 0) jSc) jSr) (C 4 11))
abbrev jSE0:=(A (S (A (V 1) jSc) (V 5)) jSr)
abbrev jSAu:=(C 2 19)
abbrev jSE1:=(A (S (A (D 3) (V 5)) jSl) jSK)
abbrev jSM:=(V 20)
abbrev jSE2:=(A (S (S (V 3) (V 5)) (V 9)) jSJ)
abbrev jSS:=(V 21)
abbrev jSC5:=(O (Q (D 18)) (Q (D 19)))
abbrev jSE3:=(Q (S jSM jSS))
abbrev jSE4:=(Q (A (D 19) jSM))
abbrev jSt:=(C 2 13)
abbrev jSCS:=(L (Q (S (A (S (A (A (A (S (C 15 0) (C 20 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 50 7)) (C 2 8))))
abbrev jSU:=(V 22)
abbrev jSA:=(N (K 1))
abbrev jSC6:=(O (Q (S jSA (V 4))) (Q (V 4)))
abbrev jSY:=(N (K 8))
abbrev jSO:=(V 18)
abbrev jSF:=(N (K 4))
abbrev jSCT:=(Q (S (S (A (V 3) jSC) (V 7)) jSH))
abbrev jSBO:=(Q (D 16))
abbrev jSHH:=(S (A (A jSBj (V 6)) jSC) (V 7))
abbrev jSBl:=(A (S (S jSH (V 3)) jSC) (V 7))
abbrev jSAV:=(Q (D 15))
abbrev jSC7:=(S (V 5) jS0)
abbrev jSCU:=(Q (S jSC7 (K 1)))
abbrev jSP:=(S jSJ jSK)
abbrev jSA9:=(Q (D 8))
abbrev jSC8:=(Q (S (V 7) (K 1)))
abbrev jSAL:=(C 2 16)
abbrev jSC9:=(O (Q (A (D 10) jSA)) (Q (S jSJ (K 0))))
abbrev jSCV:=(Q (S jSJ (K 1)))
abbrev jSCW:=(O (Q (A (D 10) (K 0))) jSCV)
abbrev jSDA:=(Q (S (V 4) (K 2)))
abbrev jSE5:=(L (O (Q (A (D 4) (K 1))) jSDA))
abbrev jSG:=(V 19)
abbrev jSDB:=(S jSG (K 2))
abbrev jSDC:=(S (V 8) (K 2))
abbrev jSE6:=(Q (S jSF jSG))
abbrev jSDD:=(Q (S jSG (K 0)))
abbrev jSHI:=(A (S jSJ (C 1 12)) jSU)
abbrev jSE7:=(Q (S (V 3) (K 2)))
abbrev jSCX:=(O (Q (D 3)) (O jSE7 (Q (S (V 6) (K 1)))))
abbrev jSDE:=(O (Q (D 14)) (Q (D 9)))
abbrev jSBy:=(L (Q (V 6)))
abbrev jSd:=(C 2 6)
abbrev jSBP:=(L (Q (S (V 7) (V 8))))
abbrev jSV:=(L (Q (V 8)))
abbrev jSAv:=(L (Q (S (K 1) (V 6))))
abbrev jSE8:=(S (A (S (V 3) (V 5)) jSl) jSK)
abbrev jSE9:=(S (A (A (D 3) (V 5)) (V 9)) jSJ)
abbrev jSDF:=(O (Q (S jSO jSG)) (Q jSO))
abbrev jSDG:=(Q (S jSG jSM))
abbrev jSDH:=(O jSDG (Q (S jSG jSS)))
abbrev jSFA:=(L (O jSs (Q (A (A (C (-2) 2) (V 1)) (V 5)))))
abbrev jSCY:=(A (D 1) jST)
abbrev jSDI:=(L (Q (S jSC (V 11))))
abbrev jSCZ:=(L (Q jSU))
abbrev jSDJ:=(O (Q (S (K 0) (V 4))) (Q (S (V 4) (K 1))))
abbrev jSHJ:=(O (Q (S jSA (S (V 0) (V 3)))) (Q (S (S (V 0) (V 3)) (K 0))))
abbrev jSQ:=(V 13)
abbrev jSDK:=(A (V 0) jSK)
abbrev jSDL:=(O (Q (S jSA jSDK)) (Q (S jSDK (K 0))))
abbrev jSDM:=(O (Q (S (K 0) jSDK)) (Q (S jSDK (K 1))))
abbrev jSAe:=(S (V 0) jSd)
abbrev jSDN:=(S jSP jSAK)
abbrev jSHK:=(O (Q (S (K 2) jSg)) (Q (S jSg (K 4))))
abbrev jSAW:=(L (Q (S (K 1) jSL)))
abbrev jSW:=(L (Q jSC))
abbrev jSFB:=(A jSk (C 4 13))
abbrev jSDO:=(S jSC2 jSC)
abbrev jSCa:=(L (Q jSQ))
abbrev jSAw:=(C 2 17)
abbrev jSHL:=(Q (A (S jSE0 jSt) jSA8))
abbrev jSHM:=(S (A (S (D 1) jSc) (V 5)) jSr)
abbrev jSHN:=(Q (S (A jSHM jSt) jSA8))
abbrev jSDP:=(L (Q (A (S jSE8 jSt) jSG)))
abbrev jSDQ:=(L (Q (S (A jSE9 jSQ) jSM)))
abbrev jSHO:=(A (S (S (A (A (S (S (C 9 0) (V 1)) (C 10 2)) jSc) jSAU) (V 5)) (C 3 6)) (C 31 7))
abbrev jSCb:=(A (D 5) jS0)
abbrev jSBA:=(S jSQ (V 9))
abbrev jSa:=(V 23)
abbrev jSHP:=(A (S jSBA jSa) (M (-2) jSBA))
abbrev jSHQ:=(A (S jSN (V 24)) (M 2 jSP))
abbrev jSDR:=(A (S jSU jSQ) (V 9))
abbrev jSHR:=(Q (A (A jSDR jSM) (V 24)))
abbrev jSHS:=(A (A (S (A jSDR jSM) jSO) jSN) (V 25))
abbrev jSBQ:=(M 4 jSP)
abbrev jSHT:=(A (S (A jSN jSG) jSBQ) (C 8 13))
abbrev jSHU:=(Q (A (S (A (K 1) jSr) jSL) jSH))
abbrev jSHV:=(O (Q (S jSFB (C 3 15))) (P (Q (A (S jSEv jSt) jSC)) (Q (S (A jSEw jSt) jSC))))
abbrev jSHW:=(O (Q (A jSEy jSQ)) (Q (S (S (A jSEz (C 8 13)) jSAK) jSC)))
abbrev jSHX:=(Q (S (A jSE1 jSt) jSG))
abbrev jSHY:=(Q (A (S jSE2 jSQ) jSM))
abbrev jSBm:=(Q (D 17))
abbrev jSHZ:=(O jSDG (Q (A (D 18) jSG)))
abbrev jSHa:=(S (S (A (V 3) jSL) (V 7)) jSC)
abbrev jSHb:=(S (A (A jSDO (V 6)) jSL) (V 7))
abbrev jSHc:=(O (Q jSHa) (O jSAV (O (Q (S jSHb (K 2))) (Q (S (K 0) jSHb)))))
abbrev jSHd:=(S (A (S (S jSC (V 3)) jSL) (V 7)) (K 0))
abbrev jSHe:=(O (Q jSHa) (O jSAV (O (Q (S jSHd (K 2))) (Q (S (K 0) jSHd)))))
abbrev jSDS:=(Q (S (K 1) (V 8)))
abbrev jSFC:=(A (A (D 16) (C 3 7)) (V 3))
abbrev jS3:=(C 4 15)
abbrev jSHf:=(S (A (A (D 16) jS3) jSAJ) jSL)
abbrev jSHg:=(O (Q jSFC) (O (Q jSHf) (Q (A (A (A (A (D 16) jS6) (V 3)) jST) (V 7)))))
abbrev jSHh:=(O (Q (S jSN jSO)) (Q jSN))
abbrev jSHi:=(O (Q (A (D 17) jSO)) (Q jSO))
abbrev jSHj:=(O (Q (S jSO jSG)) (Q (S jSO jSM)))
abbrev jSHk:=(S (S (S jS0 (V 5)) (C 4 12)) (C 4 2))
abbrev jSHl:=(O jSs (O (Q (S (S jSH (C 4 9)) (C 4 2))) (Q jSHk)))
abbrev jSHm:=(O (Q jSHf) (Q (A (S (A (A (A (D 16) jS6) jSc) jST) (C 3 5)) jS0)))
abbrev jSHn:=(A (A (A (S (A (S (S (A (A (S (S (C 15 0) (C 3 1)) (C 13 2)) (C 5 3)) (C 13 4)) (C 7 5)) (C 3 6)) (C 50 7)) (C 24 8)) (C 13 9)) (C 3 10)) (C 23 11))
abbrev jSHo:=(A (S (A (S (S (A (A (S (S (C 8 0) (C 1 1)) (C 8 2)) (C 3 3)) (C 9 4)) (C 4 5)) (C 5 6)) (C 31 7)) (C 17 8)) jSl)
abbrev jSHp:=(A (A (S (A (S (S (A (A (S (S (C 17 0) (C 3 1)) (C 16 2)) (C 5 3)) (C 10 4)) (C 5 5)) (C 6 6)) (C 59 7)) (C 16 8)) jSl) (C 7 11))
abbrev jSAx:=(L (Q jSa))
abbrev jSBR:=(L (Q (V 24)))
abbrev jSHq:=(O (Q (S jSA (S jSC (V 2)))) (Q (S (S jSC (V 2)) (K 0))))
abbrev jSHr:=(O (Q (S jSA (S (V 0) jSC))) (Q (S (S (V 0) jSC) (K 0))))
abbrev jSDT:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 2))))
abbrev jSHs:=(O (Q (S jSF (S jSP (C 2 20)))) (Q (S (S jSP (C 2 20)) (K 0))))
abbrev jSHt:=(O (Q (S jSF jSBA)) (Q (S jSBA (K 0))))
abbrev jSDU:=(Q (S (V 8) (K 1)))
abbrev jSAX:=(L (O (Q (S (K 0) (V 8))) jSDU))
abbrev jSBS:=(A (S jSAU (C 3 0)) jSd)
abbrev jSI:=(N (K 2))
abbrev jSDV:=(M 2 (A (S (V 0) (V 3)) (V 6)))
abbrev jSHu:=(O (Q (S jSF jSDV)) (Q (S jSDV (K 0))))
abbrev jSHv:=(A (S jSN (C 4 20)) jSG)
abbrev jSHw:=(O (Q (S jSI (S jSg jSAU))) (Q (S (S jSg jSAU) (K 0))))
abbrev jSHx:=(S (S (C 4 13) jSN) jSO)
abbrev jSHy:=(O (Q (S jSF jSHx)) (Q (S jSHx (K 0))))
abbrev jSHz:=(O (Q (S jSI (S jSAU (C 6 1)))) (Q (S (S jSAU (C 6 1)) (K 0))))
abbrev jSH0:=(O (Q (S jSF (S jSt jSO))) (Q (S (S jSt jSO) (K 0))))
abbrev jSH1:=(Q (A (S (V 1) (C 2 2)) (V 5)))
abbrev jSBT:=(S (V 0) jSk)
abbrev jSBz:=(A (S (V 4) jSJ) jSK)
abbrev jSB0:=(S (V 0) jSAU)
abbrev jSH2:=(O (Q (S jSA jSB0)) (Q (S jSB0 (K 0))))
abbrev jSDW:=(A (C 3 0) jSr)
abbrev jSH3:=(S (A (S (V 0) (V 2)) jSK) jSJ)
abbrev jSDX:=(A (V 0) jSl)
abbrev jSDY:=(S (C 2 0) (C 4 1))
abbrev jSDZ:=(S (V 5) (V 1))
abbrev jSFD:=(L (O (Q (S jSI jSDZ)) (Q (S jSDZ (K 0)))))
abbrev jSDa:=(S (K 0) jSP)
abbrev jSFE:=(Q (S jSP (K 8)))
abbrev jSH4:=(S (S (V 0) (C 4 20)) jSd)
abbrev jSH5:=(S (S (C 2 20) jSO) jSN)
abbrev jSAf:=(S (V 0) (C 2 2))
abbrev jSH6:=(O (Q (S jSA (V 1))) (Q (S (V 1) (K 0))))
abbrev jS7:=(L (Q (S (K 1) jSH)))
abbrev jS8:=(L (Q jSN))
abbrev jSDb:=(A jSk jS3)
abbrev jSDc:=(S jSC2 jSN)
abbrev jSH7:=(O (Q (A jSEy jSC)) (Q (S (S (A jSEz (C 8 15)) jSAL) jSN)))
abbrev jSH8:=(Q (A (S jSE0 jS6) (C 2 20)))
abbrev jSH9:=(Q (S (A jSHM jS6) (C 2 20)))
abbrev jSFF:=(A (S jSE8 jS6) jSS)
abbrev jSIA:=(Q (S (A jSE1 jS6) jSS))
abbrev jSIB:=(Q (A (S jSE2 jSC) jSU))
abbrev jSDd:=(L (Q (S (A jSE9 jSC) jSU)))
abbrev jSIC:=(O jSE3 (Q (S jSM jSU)))
abbrev jSID:=(S (A (A (K 2) (V 9)) jSQ) jSC)
abbrev jSIE:=(Q (A (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 2 1)) (C 10 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 34 7)) (C 2 8)) (C 4 9)) (V 11)) jSt))
abbrev jSIF:=(A (A (S (A (S (A (A (S (S (C 3 0) (V 1)) (C 3 2)) jSc) jS0) (C 3 6)) (C 13 7)) (V 8)) (C 6 9)) (C 3 13))
abbrev jSIG:=(A (A (S (A (S (A (A (S (C 13 0) (C 20 2)) (C 6 3)) (C 12 4)) (C 4 6)) (C 52 7)) (C 8 8)) (C 16 9)) (C 8 13))
abbrev jSDe:=(L (Q (S (K 2) jSa)))
abbrev jSIH:=(A (S (A (V 9) jSQ) jSC) jSa)
abbrev jSFG:=(Q (S (K 2) (V 24)))
abbrev jSX:=(V 26)
abbrev jSDf:=(L (Q (S (K 2) jSX)))
abbrev jSII:=(O (Q (S (D 0) jSc)) (Q (A (A jSF (V 0)) jSc)))
abbrev jSIJ:=(A (S (A jSF (V 9)) jSC) jSa)
abbrev jSIK:=(Q (S (A (D 9) jSC) jSa))
abbrev jSIL:=(O (Q (D 7)) (Q (A jSA (V 7))))
abbrev jSIM:=(Q (A (S (V 9) jSC) jSa))
abbrev jSIN:=(S (A (S jSF (V 9)) jSC) jSa)
abbrev jSAY:=(N (K 3))
abbrev jSIO:=(O (Q (S (K 1) (V 4))) (Q (A jSI (V 4))))
abbrev jSIP:=(A (A (S jSY jSJ) jSK) (C 2 22))
abbrev jSIQ:=(S (S (A (K 4) jSJ) jSK) (C 2 22))
abbrev jSFH:=(Q (S (K 5) (V 4)))
abbrev jSAM:=(N (K 6))
abbrev jSBU:=(N (K 12))
abbrev jSDg:=(S (S (A (V 3) jSH) (V 7)) jSN)
abbrev jSIR:=(S (A (A jSDc (V 6)) jSH) (V 7))
abbrev jSIS:=(O (Q jSDg) (O jSBm (O (Q (S jSIR (K 2))) (Q (S (K 0) jSIR)))))
abbrev jSDh:=(S jSG (V 30))
abbrev jSIT:=(A (S jSU (V 31)) (M (-2) (S jSC (V 9))))
abbrev jSIU:=(A (S jSS (V 29)) (C (-2) 21))
abbrev jSDi:=(S (V 30) jSX)
abbrev jSIV:=(A (S jSG (C 1 24)) (V 29))
abbrev jSIW:=(Q (A (S (A (K 1) jSr) jSH) jSO))
abbrev jSIX:=(L (O (Q (D 19)) (Q (D 20))))
abbrev jSIY:=(O (Q (S jSS jSU)) (Q (A (D 20) jSS)))
abbrev jSFI:=(A (S (S jSN (V 3)) jSH) (V 7))
abbrev jSIZ:=(O (Q jSDg) (O jSBm (O (Q (S (S jSFI (K 0)) (K 2))) (Q (S (K 0) (S jSFI (K 0)))))))
abbrev jSIa:=(L (O jSBO (O jSAV jSCU)))
abbrev jSFJ:=(A (A (D 18) (C 3 7)) (V 3))
abbrev jSIb:=(S (A (A (D 18) (C 4 17)) jSAJ) jSH)
abbrev jSIc:=(O (Q jSFJ) (O (Q jSIb) (Q (A (A (A (A (D 18) jSAw) (V 3)) jST) (V 7)))))
abbrev jSId:=(O jSs (O (Q (S (S jSO (C 4 9)) (C 4 2))) (Q jSHk)))
abbrev jSIe:=(O (Q jSIb) (Q (A (S (A (A (A (D 18) jSAw) jSc) jST) (C 3 5)) jS0)))
abbrev jSDj:=(A (S jSQ jSC) (V 9))
abbrev jSDk:=(S jSG jS3)
abbrev jSDl:=(S jSG jSX)
abbrev jSAy:=(A (A (S (A jSP jSr) jSC) (V 9)) jSa)
abbrev jSDm:=(S (M 2 jSP) (C 3 22))
abbrev jSCc:=(S (S jSC (V 9)) jSa)
abbrev jSDn:=(S jSP (M 3 jSCc))
abbrev jSBV:=(S jSAe (M 4 (S jSC (V 9))))
abbrev jSFK:=(Q (S (K 0) jSa))
abbrev jSDo:=(O jSFK (Q (S jSa (K 2))))
abbrev jSDp:=(O (Q (S (K 0) jSC7)) jSCU)
abbrev jSDq:=(S (S jSBQ (C 3 0)) jSd)
abbrev jSDr:=(S (K 0) jSX)
abbrev jSFL:=(L (O (Q (S (K 3) (V 4))) (Q (S (V 4) (K 4)))))
abbrev jSIf:=(O (Q (S (K 4) jSCc)) (Q (S jSCc (K 8))))
abbrev jSFM:=(Q (S (V 11) (K 1)))
abbrev jSCd:=(O (Q (S (K 0) (V 11))) jSFM)
abbrev jSBW:=(L (O (Q (S (K 0) jSH)) (Q (S jSH (K 1)))))
abbrev jSAF:=(L (O (Q (S (K 0) jSQ)) (Q (S jSQ (K 1)))))
abbrev jSB1:=(S (A jSG jSS) (V 24))
abbrev jSIg:=(O (Q (S (K 4) jSB1)) (Q (S jSB1 (K 8))))
abbrev jSZ:=(K 16)
abbrev jSIh:=(S (A (A jSP jSG) jSS) (V 25))
abbrev jSIi:=(O (Q (S (K 1) jSBT)) (Q (S jSBT (K 2))))
abbrev jSFN:=(Q (S jSC (V 7)))
abbrev jSIj:=(axC 0 jSBx (L jSFN) jSAC jSBi)
abbrev jSFO:=(B 5 jSBy jSAv)
abbrev jSDs:=(S jSC2 (C 2 28))
abbrev jSFP:=(Q (A (S (A jSk (K 1)) (V 3)) (V 7)))
abbrev jSFQ:=(Q (A (S (A jSk jSU) (V 3)) (V 7)))
abbrev jSFR:=(Q (A (S (S jSN (C 4 16)) jSAJ) jSC))
abbrev jSFS:=(A (A jSCy jSr) jSN)
abbrev jSIk:=(S (A (S jSAJ jSC) (C 4 16)) jSN)
abbrev jSFT:=(O (Q (S (A (A (V 3) (C 3 7)) jSAL) jSN)) (Q jSIk))
abbrev jSIl:=(O (Q (S (A (V 3) (C 3 7)) jSN)) (O (Q jSIk) (Q (S (S (S (A (A jSAL jSc) jST) jSk) jSU) jSN))))
abbrev jSFU:=(Q (S (K 1) jSU))
abbrev jSFV:=(L (O (Q (S (A (A (V 3) jSl) (V 7)) (V 28))) (Q (A (S (S (A (A (V 3) jSl) (V 7)) (V 5)) jSAK) jSH))))
abbrev jSDt:=(A (V 5) jSAK)
abbrev jSFW:=(L (O (Q (S (S jSDt jSH) (V 28))) (Q (S (S (S (S jSDt jSH) (V 7)) (V 3)) jSl))))
abbrev jSFX:=(O jSs (Q (S (A jSN (K 1)) (C 4 2))))
abbrev jSFY:=(L (O jSs (O (Q (S (S jSN (C 4 24)) (C 4 2))) (Q (S (S jSCb (C 4 12)) (C 4 2))))))
abbrev jSFZ:=(L (O jSs (O (Q (S (S (D 24) jSJ) (V 2))) (Q (S (S (D 23) jSK) (V 2))))))
abbrev jSFa:=(O (Q (A (A (S (S (A (V 4) (C 2 23)) (V 5)) jSL) (V 3)) jSJ)) (Q (A (A (S (S (A (A (S (A jS0 (C 4 23)) (V 5)) (V 3)) jSl) (V 28)) jSC) (V 7)) (K 1))))
abbrev jSFb:=(O (Q (D 14)) (Q (A (S (S (A (A (V 3) jS0) (C 4 23)) jSH) (V 7)) jSC)))
abbrev jSFc:=(O (Q (S (S (A (A jSCy (V 7)) (V 5)) jS0) (K 1))) (O (Q (S (V 3) jSH)) (Q (S (S (A jSk jSU) (V 3)) jSAL))))
abbrev jSFd:=(L (O jSCT (Q (S jSBl (K 2)))))
abbrev jSFe:=(S (S (K 1) (V 11)) (V 7))
abbrev jSIm:=(S (S (A (V 0) (C 4 11)) jSc) jSr)
abbrev jSFf:=(P (F jSA8 jSIm) (F jSIm jSA8))
abbrev jSIn:=(S (S (A jSDt jSK) (V 3)) jSl)
abbrev jSFg:=(P (F jSM jSIn) (F jSIn jSM))
abbrev jSIo:=(S (S (S jSDt (V 1)) jSc) jSr)
abbrev jSFh:=(P (F jSAu jSIo) (F jSIo jSAu))
abbrev jSIp:=(S (S (A (A (V 5) jSL) (V 9)) (V 3)) jSJ)
abbrev jSFi:=(P (F jSS jSIp) (F jSIp jSS))
abbrev jSFj:=(O (Q (S jSG jSO)) (Q jSG))
abbrev jSFk:=(L (O (Q (S jSS jSM)) (Q (S jSS jSG))))
abbrev jSFl:=(O jSE3 (Q (S jSM jSG)))
abbrev jSFm:=(Q (S jSa (K 1)))
abbrev jSFn:=(L (O jSAV (O jSFm (Q jSCb))))
abbrev jSFo:=(L (O jSAV (O (Q (S jSL (K 1))) (Q (D 22)))))
abbrev jSFp:=(O (Q (S jST (V 1))) (Q (S (A (S (S jSAL (V 5)) jSAK) jST) (V 1))))
abbrev jSFq:=(S (A jSA7 jSAJ) (C 2 1))
abbrev jSCe:=(S (V 25) (V 4))
abbrev jSBB:=(A (V 25) (V 4))
abbrev jSFr:=(O (Q (S jSCe jSAK)) (Q (S jSCe (C 2 23))))
abbrev jSFs:=(O (Q (A (A (S (V 25) jSL) (V 7)) jSJ)) (Q (A (S (A (A (S (A (S (C 2 25) (V 5)) (V 3)) jSU) (V 7)) jSl) (V 28)) (K 1))))
abbrev jSIq:=(P (F jSX (S jSP (V 27))) (F (S jSP (V 27)) jSX))
abbrev jSFt:=(A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) (V 3)) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))
abbrev jSFu:=(A (A (S (A (S (A (S (A (A (S (S (C 12 0) (C 4 1)) (C 10 2)) (V 3)) jSAU) (V 6)) (C 49 7)) (C 8 8)) (C 4 25)) jSl) jSK) (C 2 29))
abbrev jSFv:=(A (A (S (A (A (A (S (S (S (C 7 0) (C 3 1)) (C 6 2)) (V 4)) jSk) (C 24 7)) (C 3 25)) jSl) (C 2 11)) (C 2 29))
abbrev jSFw:=(Q (A (V 29) (V 30)))
abbrev jSFx:=(Q (S (K 1) (V 30)))
abbrev jSIr:=(A (A (S (V 29) jSS) jSG) (K 1))
abbrev jSFy:=(O (Q (A (A (V 29) jSG) (K 1))) (Q jSIr))
abbrev jSFz:=(Q (S (D 10) (K 1)))
abbrev jSF0:=(O jSFz (Q jSJ))
abbrev jSDu:=(O (Q (S (K 0) jSO)) (Q (S jSO (K 1))))
abbrev jSF1:=(L (O (Q (S jSA (V 4))) (Q (S (V 4) (K 0)))))
abbrev jSF2:=(L (O (Q (S jSA (V 29))) (Q (S (V 29) (K 0)))))
abbrev jSAN:=(S (A jSO jSM) (V 30))
abbrev jSAq:=(L (O (Q (S (K 0) (V 6))) (Q (S (V 6) (K 1)))))
abbrev jSF3:=(Q (S jSP (K 0)))
abbrev jSIs:=(O (Q (S jSI jSP)) jSF3)
abbrev jSIt:=(O (Q (S (K 0) jSAN)) (Q (S jSAN (K 2))))
abbrev jSAO:=(L (O (Q (S (K 0) jSL)) (Q (S jSL (K 1)))))
abbrev jSf:=(L (O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 1)))))
abbrev jSB2:=(S jSk (V 3))
abbrev jSIu:=(O (Q (S (K 0) jSB2)) (Q (S jSB2 (K 1))))
abbrev jSB3:=(O (Q (S (K 0) (V 3))) (Q (S (V 3) (K 1))))
abbrev jSAG:=(L (O (Q (S (K 0) jSC)) (Q (S jSC (K 1)))))
abbrev jSIv:=(O (Q (S (K 0) (V 25))) (Q (S (V 25) (K 1))))
abbrev jSIw:=(O (Q (S (K 0) jSDX)) (Q (S jSDX (K 1))))
abbrev jSF4:=(O (Q (S (K 0) jSBj)) (Q (S jSBj (K 1))))
abbrev jSIx:=(O (Q (S jSA (S (V 0) jSH))) (Q (S (S (V 0) jSH) (K 0))))
abbrev jSDv:=(A jSr (V 3))
abbrev jSF5:=(L (O (Q (S (K 0) jSU)) (Q (S jSU (K 1)))))
abbrev jSi:=(L (O (Q (S (K 0) (V 2))) (Q (S (V 2) (K 1)))))
abbrev jSBC:=(N jSZ)
abbrev jSF6:=(O (Q (S jSI (V 0))) (Q (S (V 0) (K 0))))
abbrev jSBX:=(S jSH (V 2))
abbrev jSF7:=(L (O (Q (S jSA jSBX)) (Q (S jSBX (K 0)))))
abbrev jSAP:=(A jSr jSH)
abbrev jSIy:=(O (Q (S jSA jSAP)) (Q (S jSAP (K 0))))
abbrev jSIz:=(O (Q (S (K 2) jSa)) (Q (S jSa (K 4))))
abbrev jSI0:=(O (Q (S (K 0) jSAP)) (Q (S jSAP (K 1))))
abbrev jSF8:=(L (O (Q (S (K 0) (V 7))) jSC8))
abbrev jSDw:=(Q (S (V 5) (K 1)))
abbrev jSm:=(L (O (Q (S (K 0) (V 5))) jSDw))
abbrev jSB4:=(A (V 2) jSK)
abbrev jSI1:=(O (Q (S (K 1) jSBX)) (Q (S jSBX (K 2))))
abbrev jSF9:=(L (O (Q (S (K 1) jSAP)) (Q (S jSAP (K 2)))))
abbrev jSI2:=(O (Q (S jSA jSB4)) (Q (S jSB4 (K 0))))
abbrev jSDx:=(O (Q (S (K 3) jSL)) (Q (S jSL (K 4))))
abbrev jSGA:=(L (O (Q (S jSAY jSJ)) (Q (S jSJ jSI))))
abbrev jSI3:=(O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 2))))
abbrev jSI4:=(axB 6 jSAc jSEu (L (Q jSBj)))
abbrev jSI5:=(axC 9 (L (Q jSDs)) (L (Q (S (C 2 28) jSH))) (L (Q jSC7)) jSBk)
abbrev jSI6:=(S (A (A jSA (V 0)) jST) jSH)
abbrev jSI7:=(A (S (A (S (A (S (A (A (S (S (C 34 0) (C 10 1)) (C 36 2)) (C 12 3)) (C 12 4)) (C 12 6)) (C 115 7)) (C 12 8)) (C 12 25)) (C 9 10)) (C 10 29))
abbrev jSDy:=(S (C 4 14) jSA7)
abbrev jSI8:=(O (Q (S jSA jSDy)) (Q (S jSDy (K 0))))
abbrev jSI9:=(O (Q (S (K 2) jSAP)) (Q (S jSAP (K 3))))
abbrev jSBD:=(N (K 10))
abbrev jSDz:=(S (V 2) jS0)
abbrev jSJA:=(O (Q (S jSF jSJ)) (Q (S jSJ jSAY)))
abbrev jSJB:=(O (Q (S (K 4) jSL)) (Q (S jSL (K 5))))
abbrev jSGB:=(L (O (Q (S (K 2) jSL)) (Q (S jSL (K 3)))))
abbrev jSB5:=(O (Q (S (K 1) jSL)) (Q (S jSL (K 2))))
abbrev jSJC:=(O (Q (S (K 5) jSL)) (Q (S jSL (K 6))))
abbrev jSJD:=(O (Q (S (N (K 5)) jSJ)) (Q (S jSJ jSF)))
abbrev jSGC:=(Q (S (K 0) jSG))
abbrev jSD0:=(O jSGC (Q (S jSG (K 1))))
abbrev jSB6:=(N (K 20))
abbrev jSD1:=(S jSFI jSk)
abbrev jSBn:=(L (Q (V 0)))
abbrev jSBY:=(L (Q (V 1)))
abbrev jSAQ:=(L (Q (S (S (K 1) (V 0)) (V 2))))
abbrev jSCf:=(axB 0 jSBn jSBY jSAQ)
abbrev jSn:=(L (Q (S (K 1) (V 5))))
abbrev jSAZ:=(L (Q (V 4)))
abbrev jSBZ:=(L (Q (A (V 3) (V 0))))
abbrev jSJE:=(axB 3 jSn jSAZ jSBZ)
abbrev jS1:=(S jSc (V 6))
abbrev jSj:=(L (Q (S (A (S jS1 (C 4 2)) (C 3 0)) (V 1))))
abbrev jSJF:=(A (S (A (V 9) (V 3)) (V 4)) (V 6))
abbrev jSb:=(L (P (F jSJ jSJF) (F jSJF jSJ)))
abbrev jS4:=(L (Q (A jSK jSO)))
abbrev jS2:=(L (Q (S (K 1) jSO)))
abbrev jSAg:=(L (Q (S (K 8) jSN)))
abbrev jSAr:=(L (P (F (V 7) (K 0)) (Q (V 7))))
abbrev jSGD:=(Q (S (A (V 4) (V 0)) (V 6)))
abbrev jSAs:=(L jSGD)
abbrev jSGE:=(O (Q (V 6)) (Q (A (V 3) (V 6))))
abbrev jSo:=(L (O jSs jSDA))
abbrev jSJG:=(O (Q (V 6)) (Q (S (A (V 3) (V 6)) (K 1))))
abbrev jSAh:=(L (O (Q (A (S (A jSK (V 3)) (V 4)) (V 6))) (Q (S (A (S jSK (V 3)) (V 4)) (V 6)))))
abbrev jSJH:=(A (A (S (S (S (A jSK jSJ) (V 9)) (V 8)) jST) (V 6)) (V 4))
abbrev jSB7:=(L (Q (A (A jSJH (V 5)) (K 1))))
abbrev jSAH:=(S (V 7) jSN)
abbrev jSD2:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 92000 0) (C 108053 2)) (C 30000 3)) (C 59300 4)) (C 29300 5)) (C 3400 6)) (C 55225 7)) (C 30000 12)) (M 2000 jSAH)))))
abbrev jSD:=(S (V 4) (V 5))
abbrev jSp:=(L (O (Q (S jSI jSD)) (Q (S jSD (K 0)))))
abbrev jSB8:=(O (Q (S (K 0) jSN)) (Q (S jSN (K 8))))
abbrev jSGF:=(L (O (Q (S jSBC jSAH)) (Q (S jSAH (K 0)))))
abbrev jS9:=(L (O (Q (S (K 0) jSD)) (Q (S jSD (K 2)))))
abbrev jSGG:=(B 4 jSn jSj)
abbrev jSGH:=(B 8 jS4 jS2)
abbrev jSBE:=(L (Q (S (V 7) (K 8))))
abbrev jSBF:=(S (V 4) (V 7))
abbrev jSAi:=(L (Q jSBF))
abbrev jSJI:=(Q (S (A (V 4) (V 0)) jST))
abbrev jSD3:=(O (Q (S (A (V 6) (V 4)) jST)) jSJI)
abbrev jSGI:=(L (Q (S (V 0) (V 1))))
abbrev jSGJ:=(B 1 jSBn jSGI)
abbrev jSBa:=(B 2 jSGJ (axB 2 jSBY jSAd jSAQ))
abbrev jSJJ:=(axB 7 jSj jSV jSh)
abbrev jSAI:=(L (Q (A jSQ (V 0))))
abbrev jSBG:=(L (Q (A jSL (V 0))))
abbrev jSGK:=(B 14 jSAc jS7)
abbrev jSAR:=(L (P (F (V 4) (A jSL jS6)) (F (A jSL jS6) (V 4))))
abbrev jSAD:=(L (P (F (A (V 8) jSQ) (A jSAK jSH)) (F (A jSAK jSH) (A (V 8) jSQ))))
abbrev jSe:=(L (P (F (V 9) (K 0)) (Q (V 9))))
abbrev jSD4:=(S (V 4) (V 6))
abbrev jSAj:=(L (P (F (V 3) jSD4) (F jSD4 (V 3))))
abbrev jSBH:=(L (P (F jSJ (K 0)) (Q jSJ)))
abbrev jSu:=(S jSQ (V 6))
abbrev jSB9:=(O (Q (S jSI jSu)) (Q (S jSu (K 0))))
abbrev jSCg:=(O (Q (S jSF jSu)) (Q (S jSu jSI)))
abbrev jSBI:=(L (O (Q (S (K 0) jSu)) (Q (S jSu (K 2)))))
abbrev jSAA:=(L (O (Q (S (K 0) jS1)) (Q (S jS1 (K 1)))))
abbrev jSBb:=(L (O (Q (S jSA jSg)) (Q (S jSg (K 0)))))
abbrev jSBo:=(L (O (Q (S (K 2) jSD)) (Q (S jSD (K 4)))))
abbrev jSCA:=(axB 0 jSBn jSGI jSBY)
abbrev jSBp:=(L (Q (V 5)))
abbrev jSD5:=(B 6 jSBp jSn)
abbrev jSGL:=(B 8 jSj jSV)
abbrev jSGM:=(O (Q (S (K 7) (V 7))) (O (Q (S (V 7) (K 9))) (O jSFH (O (Q (S (V 4) (K 7))) (O (Q (S (K 9) (V 6))) (O (Q (S (V 6) (K 11))) (O (Q (S (K 4) (V 3))) (O (Q (S (V 3) (K 6))) (O (Q (S (V 0) (K 1))) (O (Q (S (D 0) (K 1))) (O jSDU (O (Q (S (D 8) (K 1))) (O jSDw (O (Q (S (D 5) (K 1))) (Q (S jSQ (K 3)))))))))))))))))
abbrev jSv:=(L (O jSs jSDw))
abbrev jSAk:=(L (P (F (V 6) (S (A jST (V 8)) (V 4))) (F (S (A jST (V 8)) (V 4)) (V 6))))
abbrev jSAl:=(L (Q (S (S (A jS0 (V 0)) (C 4 2)) (V 6))))
abbrev jSAm:=(L (Q (S (A (A (S (A jSAJ jSAU) jSk) (C 5 0)) (K 2)) (C 5 6))))
abbrev jSAn:=(L (O jSs jSDU))
abbrev jSGN:=(L (O (Q (S (K 0) jSAH)) (Q (S jSAH jSZ))))
abbrev jSAB:=(S (V 4) (V 3))
abbrev jSAo:=(L (O (Q (S (K 0) jSAB)) (Q (S jSAB (K 1)))))
abbrev jSAa:=(L (O (Q (S jSA jSK)) (Q (S jSK (K 0)))))
abbrev jSAp:=(S jSJ jSO)
abbrev jSD6:=(O (Q (S (K 8) jSAp)) (Q (S jSAp (K 10))))
abbrev jSGO:=(L (O (Q (S jSAM jSu)) (Q (S jSu jSF))))
abbrev jSCh:=(O (Q jSCy) (Q (S jSC (K 2))))
abbrev jSGP:=(L (O (Q (S (K 4) jSD)) (Q (S jSD (K 6)))))
abbrev jSAt:=(L (O (Q (S jSA jSAB)) (Q (S jSAB (K 0)))))
abbrev jSAS:=(L (O (Q (S jSA jS1)) (Q (S jS1 (K 0)))))
abbrev jSR:=(S (A jSK jSJ) (V 7))
abbrev jSGQ:=(L (O (Q (S jSI jSR)) (Q (S jSR jSA))))
abbrev jSAz:=(L (O (Q (S jSA jSR)) (Q (S jSR (K 0)))))
abbrev jSCB:=(O (Q (S (K 0) jSR)) (Q (S jSR (K 1))))
abbrev jSBq:=(L (O (Q (S (K 1) jSAB)) (Q (S jSAB (K 2)))))
abbrev jSBr:=(L (O (Q (S (K 1) jSR)) (Q (S jSR (K 2)))))
abbrev jSD7:=(O (Q (S jSI jSBF)) (Q (S jSBF jSA)))
abbrev jSD8:=(O (Q (S (K 10) jSD)) (Q (S jSD (K 12))))
abbrev jSGR:=(L (O (Q (S (K 30) jSAp)) (Q (S jSAp (K 32)))))
abbrev jSGS:=(L (O (Q (S jSZ jSAH)) (Q (S jSAH (K 32)))))
abbrev jSBs:=(L (O (Q (S (K 8) jSD)) (Q (S jSD (K 10)))))
abbrev jSGT:=(L (O (Q (S (K 14) jSD)) (Q (S jSD jSZ))))
abbrev jSGU:=(L (O (Q (S (K 9) jSR)) (Q (S jSR (K 10)))))
abbrev jSGV:=(L (O (Q (S (K 32) jSAH)) (Q (S jSAH (K 48)))))
abbrev jSJK:=(O (Q (S (K 24) jSD)) (Q (S jSD (K 26))))
abbrev jSGW:=(L (O (Q (S (K 5) jSR)) (Q (S jSR (K 6)))))
abbrev jSBc:=(L (O jSs (Q (D 6))))
abbrev jSA0:=(L (Q (S (K 1) jSM)))
abbrev jSBd:=(L (Q (A (S jSG jSQ) jSM)))
abbrev jSD9:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 159500 0) (C 154033 2)) (C 45750 3)) (C 77950 4)) (C 32200 5)) (C 31350 6)) (C 45750 7)) (C 45750 12)) (M 4250 jSAH)) (C 3600 19)))))
abbrev jSAT:=(S jSu jSM)
abbrev jSCi:=(O (Q (S jSI jSAT)) (Q (S jSAT (K 0))))
abbrev jSEA:=(B 1 jSBn jSBY)
abbrev jSGX:=(axB 1 jSEA jSAQ jSGG)
abbrev jSJL:=(axB 7 jSb jS4 jS2)
abbrev jSJM:=(O jSGD (Q (S (S (A (V 6) (V 4)) jST) (V 8))))
abbrev jSBe:=(L (Q (S (A jS0 (V 0)) (V 6))))
abbrev jSEB:=(O (Q (D 10)) (O jSJI (O (Q (A (S (S jSG jSQ) jSJ) (K 1))) (O (Q (A (A (A (S (S jSAu jSt) jST) (V 4)) (V 0)) (K 2))) (Q (A (A (S jSG jS0) (V 5)) (V 8)))))))
abbrev jSCC:=(O (Q (S jSI jSAB)) (Q (S jSAB jSA)))
abbrev jSGY:=(L (O (Q (S (K 6) jSD)) (Q (S jSD (K 8)))))
abbrev jSA1:=(L (Q (S (A (A (V 4) (V 0)) jSK) (V 7))))
abbrev jSJN:=(axB 5 jSBp jSn jSj)
abbrev jSEC:=(B 10 jSh jSAI)
abbrev jSJO:=(axB 7 jSJN jSV jSEC)
abbrev jSJP:=(axB 14 jSAR jSAD jSb)
abbrev jSA2:=(L (O jSs jSDS))
abbrev jSGZ:=(O (Q (S (K 2) jSC)) (Q (S jSC (K 3))))
abbrev jSB:=(S (V 3) (V 7))
abbrev jSJQ:=(O (Q (S jSI jSB)) (Q (S jSB jSA)))
abbrev jSED:=(O (Q (S jSA jSQ)) (Q (S jSQ (K 0))))
abbrev jSJR:=(O (Q (S jSA jSB)) (Q (S jSB (K 0))))
abbrev jSGa:=(O (Q (S (K 3) jSC)) (Q (S jSC (K 4))))
abbrev jSCD:=(S (V 6) (V 7))
abbrev jSCj:=(O (Q (S (K 1) jS1)) (Q (S jS1 (K 2))))
abbrev jSGb:=(O jSDS (Q jSDC))
abbrev jSJS:=(O (Q (S jSAM jSAT)) (Q (S jSAT jSF)))
abbrev jSGc:=(L (O (Q (S (K 30) jSD)) (Q (S jSD (K 32)))))
abbrev jSJT:=(O (Q (S (K 48) jSAH)) (Q (S jSAH (K 64))))
abbrev jSEE:=(O (Q (S (K 2) jS1)) (Q (S jS1 (K 3))))
abbrev jSGd:=(O (Q (S (K 5) jSC)) (Q (S jSC (K 6))))
abbrev jSGe:=(L (O (Q (S (K 4) jS1)) (Q (S jS1 (K 5)))))
abbrev jSJU:=(O (Q (S (N (K 7)) jSB)) (Q (S jSB jSAM)))
abbrev jSCk:=(O (Q (S (K 2) jSR)) (Q (S jSR (K 3))))
abbrev jSJV:=(O (Q (S (K 8) jSC)) (Q (S jSC (K 9))))
abbrev jSGf:=(B 10 jSj jSV)
abbrev jSA3:=(L (Q (A (A jSG jSC) (K 1))))
abbrev jSBJ:=(L (O (Q (A (A (S jSJH jS3) (V 5)) jSH)) (Q (S jSR jSG))))
abbrev jSBt:=(L (O (Q (S (S (S (S (A (S (S (A (A (V 9) (V 8)) jST) (V 6)) (V 4)) jS3) (V 5)) jSH) jSK) jSJ)) (Q (S (S (S (A (S (S (A (A (V 9) (V 8)) (V 7)) (V 6)) (V 4)) jS3) (V 5)) jSH) jSG))))
abbrev jSBu:=(L (O (Q (S (S (A jSG (V 7)) jSK) jSJ)) (Q (A (A (S (A (A (S (S (S jSG (V 7)) (V 9)) (V 8)) (V 6)) (V 4)) jS3) (V 5)) jSH))))
abbrev jSEF:=(L (Q (S jSA (A (S (A (A (S (S (S (A (A (S (C 1485036 0) (C 1406020 2)) (C 374585 3)) (C 846610 4)) (C 353635 5)) (C 334454 6)) (C 374585 7)) (C 374585 12)) (M 55774 jSAH)) (C 59195 13)) (C 4766 19)))))
abbrev jSJW:=(O (Q (S jSI jSAp)) (Q (S jSAp (K 0))))
abbrev jSBf:=(L (O (Q (S jSA jSG)) jSDD))
abbrev jSBv:=(L (O (Q (S jSI jSG)) jSDD))
abbrev jSGg:=(L (O (Q (S (K 2) jSu)) (Q (S jSu (K 4)))))
abbrev jSGh:=(B 4 jSAQ jSn)
abbrev jSJX:=(axC 11 jSAR jSAD jSb jS4)
abbrev jSJY:=(axB 1 jSEA jSAd jSAQ)
abbrev jSEG:=(B 5 jSAQ jSBp)
abbrev jSCl:=(axB 2 jSCA jSAd jSEG)
abbrev jSEH:=(B 7 jSn jSGL)
abbrev jSGi:=(B 15 jS7 jSAR)
abbrev jSJZ:=(O (Q (S jSY jSu)) (Q (S jSu jSAM)))
abbrev jSEI:=(O jSFN (Q (S (S (D 19) jSC) (K 1))))
abbrev jSJa:=(O (Q (S (K 2) jSG)) (Q (S jSG (K 4))))
abbrev jSGj:=(O jSE6 (Q (S jSG jSI)))
abbrev jSJb:=(O (Q (S jSAM jSG)) (Q (S jSG jSF)))
abbrev jSGk:=(O (Q (S (K 6) jSC)) (Q (S jSC (K 7))))
abbrev jSJc:=(O (Q (S jSC (K 8))) (O (Q (S (K 6) jSC)) jSEI))
abbrev jSJd:=(O (Q (S (K 11) jSC)) (Q (S jSC (K 12))))
abbrev jSJe:=(O (Q (S (K 7) jSL)) (Q (S jSL (K 8))))
abbrev jSGl:=(L (O (Q (S jSY jSG)) (Q (S jSG jSAM))))
abbrev jSJf:=(O (Q (S (K 6) jSL)) (Q (S jSL (K 7))))
abbrev jSJg:=(O (Q (S (K 4) jSG)) (Q (S jSG (K 6))))
abbrev jSA4:=(L (O (Q (A (S (S (V 3) (V 8)) jST) jSd)) (Q (A (S jSc (V 4)) jSd))))
abbrev jSEJ:=(L (Q (S jSA (A (S (S (A (A (S (C 800 0) (C 1452 2)) (C 400 3)) (C 800 4)) (C 400 5)) (C 775 7)) (C 400 12)))))
abbrev jSw:=(L (Q (S (V 7) jSZ)))
abbrev jSEK:=(axB 1 jSGJ jSBY jSAd)
abbrev jSGm:=(B 7 jSAZ jSGL)
abbrev jSCm:=(O (Q (S jSA (V 3))) (Q (S (V 3) (K 0))))
abbrev jSEL:=(Q (S (V 7) (K 32)))
abbrev jSBK:=(L (O (Q (S jSZ (V 7))) jSEL))
abbrev jSJh:=(axB 6 jSn jSAZ jSBZ)
abbrev jSJi:=(axB 13 jSAR jSAD jSb)
abbrev jSCn:=(O jSC8 (O (Q (S (D 7) (K 1))) (O (Q (D 4)) (O jSDA (O (Q (D 6)) (Q (S (V 6) (K 2))))))))
abbrev jSGn:=(Q (S (K 15) jSS))
abbrev jSGo:=(Q (S (K 1) jSa))
abbrev jSEM:=(L (Q (A jSM (K 8))))
abbrev jSJj:=(O (Q (S jSS (K 8))) (Q (A jSM (K 4))))
abbrev jSJk:=(A (S (S jSc (K 2)) (V 4)) jSd)
abbrev jSGp:=(L (O jSs (O (Q (A (S (V 3) (K 1)) jSd)) (Q jSJk))))
abbrev jSJl:=(O jSs (O (Q (S (S (K 1) jSd) (V 3))) (Q jSJk)))
abbrev jSEN:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 1294 0) (C 1452 2)) (C 363 3)) (C 888 4)) (C 443 5)) (C 4 6)) (C 726 7)) (C 363 12)) (C 41 13)) (C 363 20)))))
abbrev jSCo:=(A (V 5) jSJ)
abbrev jSEO:=(S jSCo (V 9))
abbrev jSAE:=(S jSEO jSS)
abbrev jSJm:=(O (Q (S jSBC jSAE)) (Q (S jSAE (K 0))))
abbrev jSx:=(S (S jSJ (V 9)) jSO)
abbrev jSJn:=(O (Q (S jSI jSx)) (Q (S jSx (K 0))))
abbrev jSCE:=(S jSS jSa)
abbrev jSJo:=(O (Q (S (K 12) jSCE)) (Q (S jSCE jSZ)))
abbrev jSJp:=(O (Q (S jSA (V 6))) (Q (S (V 6) (K 0))))
abbrev jSGq:=(Q (S (K 0) jSAE))
abbrev jSGr:=(Q (S jSAE jSZ))
abbrev jSGs:=(B 3 jSCA (axB 3 jSAQ jSBp jSn))
abbrev jSEP:=(O (Q (A (A (S (S (V 11) (V 8)) jST) (V 6)) (V 4))) (Q (A (A (S (C 2 11) jST) (V 4)) (V 0))))
abbrev jSCp:=(L (Q jSS))
abbrev jSJq:=(A (S (S jSM (V 11)) (V 5)) jSU)
abbrev jSEQ:=(S (S (V 11) (V 7)) (V 24))
abbrev jSJr:=(S (S (A (V 11) (V 5)) (V 7)) jSU)
abbrev jSJs:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 1))))
abbrev jSq:=(S (M 3 jSD) jST)
abbrev jSCq:=(O (Q (S jSI jSq)) (Q (S jSq (K 0))))
abbrev jSBg:=(S (M 3 (S jSCo jSa)) jSAJ)
abbrev jSER:=(S (S jSEO (V 7)) jSS)
abbrev jSCr:=(O (Q (S jSF jSq)) (Q (S jSq jSI)))
abbrev jSCs:=(O (Q (S (K 0) jSq)) (Q (S jSq (K 2))))
abbrev jSCt:=(O (Q (S (K 2) jSq)) (Q (S jSq (K 4))))
abbrev jSGt:=(B 9 jSBZ jSj)
abbrev jSES:=(S (K 1) jSS)
abbrev jSET:=(L (Q (S jSA (A (A (S (S (S (A (A (S (S (C 2022304 0) (C 605536 1)) (C 1788864 2)) (C 692976 3)) (C 626336 4)) (C 251536 5)) (C 246528 6)) (C 643743 7)) (C 692976 12)) (C 159088 19)))))
abbrev jSBh:=(S jSAB jSS)
abbrev jSGu:=(L (O (Q (S (K 0) jSBh)) (Q (S jSBh (K 2)))))
abbrev jSEU:=(O (Q (S (K 0) jSD4)) (Q (S jSD4 (K 1))))
abbrev jSEV:=(O (Q (S (K 0) jSK)) (Q (S jSK (K 1))))
abbrev jSJt:=(O (Q (S (K 6) jSR)) (Q (S jSR (K 7))))
abbrev jSCF:=(O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 48))))
abbrev jSGv:=(O (Q (S (K 48) (V 7))) (Q (S (V 7) (K 64))))
abbrev jSJu:=(O (Q (S (K 40) jSD)) (Q (S jSD (K 42))))
abbrev jSGw:=(O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 80))))
abbrev jSJv:=(O (Q (S (K 80) (V 7))) (Q (S (V 7) (K 96))))
abbrev jSJw:=(O (Q (S (K 20) jSD)) (Q (S jSD (K 22))))
abbrev jSJx:=(O (Q (S (K 4) jSR)) (Q (S jSR (K 5))))
abbrev jSJy:=(O (Q (S (K 3) jSR)) (Q (S jSR (K 4))))
abbrev jSJz:=(O (Q (S (N (K 15)) jSB)) (Q (S jSB (N (K 14)))))
abbrev jSJ0:=(O (Q (S (K 13) jSR)) (Q (S jSR (K 14))))
abbrev jSJ1:=(O (Q (S jSA jSL)) (Q (S jSL (K 0))))
abbrev jSCu:=(O (Q (S jSAY jS1)) (Q (S jS1 jSI)))
abbrev jSJ2:=(O (Q (S (K 0) (V 1))) (Q (S (V 1) (K 1))))
abbrev jSEW:=(B 4 jSEK (axB 5 jSEG jSn jSAZ))
abbrev jSA5:=(L (Q (A jSK jSQ)))
abbrev jSAb:=(L (Q (S (K 1) jSQ)))
abbrev jSJ3:=(axC 17 jSAC jSAr jSAs jSo)
abbrev jSJ4:=(S (S (S (V 9) (V 5)) jSJ) (K 1))
abbrev jSJ5:=(S (A (A jSO (V 5)) jSJ) (V 9))
abbrev jSJ6:=(O (Q jSEO) (Q (A (A (S (S jSO (V 5)) jSJ) (V 9)) (K 2))))
abbrev jSEX:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 55100 0) (C 54813 2)) (C 24900 3)) (C 20400 4)) (C 9100 5)) (C 4400 6)) (C 23200 7)) (C 11300 12)) (C 13600 18)))))
abbrev jSE:=(S jSEO jSC)
abbrev jSGx:=(L (O (Q (S jSF jSE)) (Q (S jSE (K 0)))))
abbrev jSy:=(S (S jSJ (V 9)) jSQ)
abbrev jSA6:=(L (O (Q (S (K 0) jSE)) (Q (S jSE (K 4)))))
abbrev jSGy:=(axB 1 jSEA jSAQ jSn)
abbrev jSJ7:=(axC 4 jSj jSV jSA5 jSAb)
abbrev jSBw:=(L (O (Q (D 7)) (Q (S (V 7) jSH))))
abbrev jSGz:=(S jSH (C 8 19))
abbrev jSCv:=(L (Q (A (A jSO jSG) jSC)))
abbrev jSJ8:=(B 4 jSJY (B 6 (B 5 jSBp jSn) jSGm))
abbrev jSEY:=(B 10 jSh jSb)
abbrev jSJ9:=(O jSFz (O (Q (D 11)) (Q (A (A (S jSO (V 11)) jSG) jSM))))
abbrev jSEZ:=(S (S (A (V 5) (V 11)) (V 7)) jSM)
abbrev jSKA:=(O (Q (S jSI jSEZ)) (Q (S jSEZ (K 0))))
abbrev jSKB:=(axB 16 jSW jSAC jSw)
abbrev jSG0:=(Q (S jSH jSZ))
abbrev jSEa:=(O (Q (S jSH (V 7))) (Q (S (V 7) jSAL)))
abbrev jSCG:=(S (V 7) jSA7)
abbrev jSKC:=(O (Q (S (S (S (V 7) (V 5)) jSJ) jSO)) (Q (S (S (A jSCo jSO) (V 7)) jSAu)))
abbrev jSKD:=(O (Q (S (S (S (A (V 7) jSAu) (V 5)) jSJ) jSO)) (Q (S (S (A jSCo jSO) (V 7)) (C 4 19))))
abbrev jSG1:=(L (O (Q (S (K 6) jSq)) (Q (S jSq (K 8)))))
abbrev jSG2:=(L (O (Q (S (K 4) jSq)) (Q (S jSq (K 6)))))
abbrev jSz:=(S (M 3 (S jSCo jSC)) jSAJ)
abbrev jSEb:=(O (Q (S jSF jSz)) (Q (S jSz (K 0))))
abbrev jSEc:=(O (Q (S (K 0) jSz)) (Q (S jSz (K 4))))
abbrev jSG3:=(L (O (Q (S jSBU jSz)) (Q (S jSz jSY))))
abbrev jS5:=(S (S (C 3 10) (C 3 13)) jSAJ)
abbrev jSEd:=(O (Q (S jSF jS5)) (Q (S jS5 jSI)))
abbrev jSEe:=(O (Q (S (K 0) jS5)) (Q (S jS5 (K 2))))
abbrev jSEf:=(O (Q (S jSI jS5)) (Q (S jS5 (K 0))))
abbrev jSEg:=(O (Q (S (K 4) jSz)) (Q (S jSz (K 8))))
abbrev jSCH:=(S (V 8) jSL)
abbrev jSCw:=(O (Q (S (K 0) jSCH)) (Q (S jSCH (K 2))))
abbrev jSKE:=(O (Q (S (K 12) jSE)) (Q (S jSE jSZ)))
abbrev jSEh:=(O (Q (S jSY jSz)) (Q (S jSz jSF)))
abbrev jSEi:=(S (C 3 3) jST)
abbrev jSG4:=(L (O (Q (S jSA jSEi)) (Q (S jSEi (K 0)))))
abbrev jSEj:=(O (Q (S jSAM jS5)) (Q (S jS5 jSF)))
abbrev jSKF:=(O (Q (S (K 14) jSy)) (Q (S jSy jSZ)))
abbrev jSEk:=(S (C 3 6) jSAJ)
abbrev jSG5:=(L (O (Q (S jSA jSEk)) (Q (S jSEk (K 0)))))
abbrev jSEl:=(O (Q (S (K 0) jSEk)) (Q (S jSEk (K 1))))
abbrev jSG6:=(L (O (Q (S (K 10) jSq)) (Q (S jSq (K 12)))))
abbrev jSG7:=(L (O (Q (S (K 8) jSq)) (Q (S jSq (K 10)))))
abbrev jSKG:=(O (Q (S (N (K 36)) jSz)) (Q (S jSz (N (K 32)))))
abbrev jSG8:=(L (O (Q (S (K 12) jSq)) (Q (S jSq (K 14)))))
abbrev jSKH:=(axB 6 jSAZ jSBZ jSj)
abbrev jSKI:=(B 6 jSGs (B 9 jSKH (axC 9 jSV jSb jSA5 jSAb)))
abbrev jSEm:=(L (Q (S jSA (A (A (S (A (S (S (S (A (A (S (S (C 18302038941 0) (C 9437893904 1)) (C 15299719616 2)) (C 4718946952 3)) (C 8136035797 4)) (C 3417088845 5)) (C 3172846107 6)) (C 4718946952 7)) (C 241933251 8)) (C 241933251 14)) (C 4718946952 12)) (C 569129893 17)))))
abbrev jSCI:=(O (Q (S jSI jSCH)) (Q (S jSCH (K 0))))
abbrev jSG9:=(B 9 jSj jSV)
abbrev jSKJ:=(B 5 jSBa (B 7 jSD5 jSJJ))
abbrev jSCx:=(B 11 jSb jSA5)
abbrev jSKK:=(axB 12 jSCa jSAb jSBM)
abbrev jSHA:=(L (O (Q (S jSH (V 7))) (O (Q jSCG) (Q (S jSN (V 7))))))
abbrev jSHB:=(Q (A (S jSN (V 7)) jSH))
abbrev jSKL:=(O (Q (S (K 0) (S (C 3 4) jST))) (Q (S (S (C 3 4) jST) (K 1))))
abbrev jSCJ:=(S (V 3) jSAL)
abbrev jSKM:=(O (Q (S jSA jSCJ)) (Q (S jSCJ (K 0))))
abbrev jSKN:=(O (Q (S (K 0) jSCG)) (Q (S jSCG jSZ)))
abbrev jSKO:=(O (Q (S (K 20) jSE)) (Q (S jSE (K 24))))
abbrev jSHC:=(L (O (Q (S (K 0) jSEi)) (Q (S jSEi (K 1)))))
abbrev jSKP:=(O (Q (S jSAY jSB)) (Q (S jSB jSI)))
abbrev jSEn:=(L (Q (A jSO jSC)))
abbrev jSEo:=(L (Q (S jSA (A (A (A (S (A (S (S (S (A (A (S (C 5831375680 0) (C 5620137451 2)) (C 2617931920 3)) (C 1993901250 4)) (C 700403130 5)) (C 1517298430 6)) (C 1272229840 7)) (C 357210430 8)) (C 357210430 14)) (C 1293498120 12)) (C 331108450 17)) (C 1324433800 18)))))
abbrev jSKQ:=(O (Q (S jSA jSO)) (Q (S jSO (K 0))))
abbrev jSEp:=(L (Q (S (K 3) jSS)))
abbrev jSHD:=(Q (A jSM jSS))
abbrev jSEq:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 29200 0) (C 36542 2)) (C 16200 3)) (C 16200 4)) (C 7400 5)) (C 2800 6)) (C 15425 7)) (C 4400 12)) (C 2200 13)) (C 11800 20)))))
abbrev jSHE:=(L (O (Q (S (K 0) jSx)) (Q (S jSx (K 2)))))
abbrev jSKR:=(O (Q (S (K 4) jSAE)) (Q (S jSAE (K 8))))
abbrev jSKS:=(O (Q (S jSA jSCD)) (Q (S jSCD (K 0))))
abbrev jSHF:=(O jSGq (Q (S jSAE (K 4))))
abbrev jSKT:=(O (Q (S (K 8) jSAE)) (Q (S jSAE (K 12))))
abbrev jSEr:=(S (A (V 5) (V 11)) jSU)
abbrev jSEs:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 88552400 0) (C 99711623 2)) (C 32565225 3)) (C 49841075 4)) (C 20724950 5)) (C 17857075 6)) (C 31702950 7)) (C 29116125 12)) (C 1074725 17)) (C 3449100 18)))))
abbrev jSHG:=(L (P (F jSH (C 4 19)) (F (C 4 19) jSH)))
abbrev jSEt:=(L (Q (S jSA (A (S (S (S (A (A (S (C 46176 0) (C 48400 2)) (C 7900 3)) (C 32100 4)) (C 14381 5)) (C 6676 6)) (C 17719 7)) (C 17719 12)))))
abbrev jNB:=(B 52 (B 26 (B 13 (axL 0 jSV (L (Q (A (D 7) jSL))) jSAW jSBL jSC0 (L (Q (A (D 11) jSL))) jSBi jSBy jSAv jSW (L (Q (S jSFB jSC))) (L (Q jSDO)) jSCK) (axL 13 jSBk jSCL jSCa jSh jSCM jSBN (L (O (Q jSCY) (Q (A (S (A (S (D 1) (V 5)) jST) jSt) jS6)))) (L (Q (A jSCP jSC))) (L (Q (A jSCQ jSAw))) (L (Q (S jSCR jSAw))) (L jSHL) (L jSHN) jSDP)) (B 39 (B 32 (axE 26 jSDQ (L (Q (A jSHO (C 3 11)))) (L (O (Q (S (V 9) jSQ)) (Q (A (S jSF (V 9)) jSQ)))) (L (Q (A (A (S (A (S (S (A (A (S (C 10 0) (C 6 1)) (C 3 3)) jSAU) (C 6 5)) (C 11 6)) (C 49 7)) (C 21 8)) jSl) (C 9 11)))) (L (O (Q (D 14)) (O (Q jSCb) (Q (S jSQ (K 1)))))) (L (Q (A (A (A (S (S (D 3) jSl) jSG) (V 5)) jSt) jSK)))) (azF 32 (Q (S (S (S (A (A (V 3) jSJ) jSM) (V 5)) jSQ) (V 9))) (Q jSCz) (O (Q (A (S (V 25) jSO) jSY)) (Q (S (S jSO (V 25)) (K 0)))) (O (Q (S jSY jSHP)) (Q (S jSHP (K 0)))) (O (Q (S jSY jSHQ)) (Q (S jSHQ (K 0)))) (Q (S (K 4) jSa)) (Q (S (K 4) (V 24))))) (azL 39 (Q (S (K 4) (V 25))) (O (Q (D 24)) (Q (S (V 24) (K 4)))) (Q (A jSDR jSa)) jSHR (Q jSHS) (O (Q (S (K 0) (A jSAe jSAJ))) (Q (S (A jSAe jSAJ) (K 4)))) (O (Q (S (K 0) jSHT)) (Q (S jSHT (K 8)))) jSHU (Q (A jSCN jSH)) (Q (A jSCO (C 3 15))) jSHV (O jSs (O (Q jSEx) (Q (S (S (D 2) jSK) jSQ)))) jSHW))) (B 78 (B 65 (axL 52 (L jSHX) (L jSHY) (L (O jSBm (Q (D 18)))) (L jSHZ) jSCS (L jSHc) (L jSHe) (L jSDS) (L (O jSA9 jSC8)) (L jSHg) (L jSCW) jSE5 (L (O (Q jSDC) (O jSA9 (O jSAV (Q (S jSDO (K 1)))))))) (axL 65 (L jSCX) jSBP jSAv jSDP jSDQ (L jSHh) (L jSHi) (L jSHj) jSFA (L jSHl) (L (O (Q jSFC) jSHm)) (L (Q (A (S (A (A (S (A (S (A (S (C 2 0) (C 2 1)) (C 1 2)) (C 1 3)) (C 1 4)) (C 1 6)) (C 8 7)) (C 2 9)) (C 1 10)) (C 1 22)))) (L (Q jSHn)))) (B 91 (B 84 (axE 78 (L (Q (A jSHo (C 24 11)))) (L (Q jSHp)) jSAx jSBR (L (Q (V 25))) (L (Q (S (K 4) (V 25))))) (azF 84 (Q (A jSDR jSa)) jSHR (Q jSHS) (T (A (A (A (S (A (S (A (S (C 118 0) (C 74 1)) (C 20 3)) (C 54 5)) (C 1392 7)) (C 1180 8)) (C 1888 9)) (C 1888 11)) (C 19 22)) (K 0)) jSHq jSHr jSDT)) (B 98 (B 94 (axB 91 (L jSHs) (L jSHt) jSAX) (azC 94 (O (Q (S (K 4) jSBS)) (Q (S jSBS (K 8)))) (O (Q (S jSI (S (S (V 1) (V 5)) (V 0)))) (Q (S (S (S (V 1) (V 5)) (V 0)) (K 0)))) (O (Q (S jSI (S jSg jSBQ))) (Q (S (S jSg jSBQ) (K 0)))) jSHu)) (azF 98 (O (Q (S jSY jSHv)) (Q (S jSHv (K 0)))) jSHw (O (Q (S jSI (S (V 0) jSN))) (Q (S (S (V 0) jSN) (K 0)))) jSHy (O (Q (S jSF (S jSP jSM))) (Q (S (S jSP jSM) (K 0)))) jSHz jSH0)))))
abbrev jNC:=(B 57 (B 28 (B 14 (axM 0 jSBL jSBi jSBy jSAv jSW (L (Q (S jSFB jSC))) (L (Q jSDO)) jSBk jSCL (L (O (Q (D 13)) (Q (D 9)))) (L (O jSs jSH1)) jSBN (L (Q (A jSCP jSC))) (L (Q (A jSCQ jSAw)))) (axM 14 (L (Q (S jSCR jSAw))) (L jSHL) jSDP jSDQ jSCS (L (Q (A jSHO (C 3 11)))) (L (O (Q (S (A (A jSF (V 0)) jSd) jSN)) (Q (A (S (D 0) jSd) jSN)))) (L (O (Q (A (S (K 0) jSQ) (V 9))) (Q (S jSBA (K 8))))) jSBx (L (Q (A (D 7) jSL))) jSAW jSCK jSCa jSh)) (B 42 (B 35 (B 31 (axB 28 jSCM (L jSHU) (L (Q (A jSCN jSH)))) (azC 31 (Q (A jSCO (C 3 15))) jSHV jSHW jSHX)) (azF 35 jSHY (O jSBm (Q (D 18))) jSHZ jSC6 jSHc jSHe (O (Q (D 14)) (O (Q (D 13)) jSCU)))) (axN 42 (L jSHg) (L jSC9) (L jSCW) jSE5 (L jSCX) jSBP jSV jSAv (L jSHN) jSDP jSDQ (L jSHh) (L jSHi) (L jSHj) (L (O (Q jSCY) (Q (S (S (S (A jS6 jST) (V 5)) jSt) (V 1)))))))) (B 85 (B 71 (azM 57 jSHl (Q (S jSL (V 11))) (O (Q jSFC) jSHm) (Q (A (A (S (A (S (A (A (S (C 7 0) (C 9 2)) jSc) (C 3 4)) jSd) (C 24 7)) (C 8 8)) (C 1 10)) (C 2 11))) (Q jSHn) (Q (A jSHo (C 24 11))) (Q jSHp) (T (A (A (S (A (S (A (S (C 9 0) (C 12 2)) jSc) (C 12 4)) (C 8 5)) (C 12 6)) (C 40 7)) (C 144 11)) (K 0)) (O (Q (S jSA jSBT)) (Q (S jSBT (K 0)))) jSHJ jSHq (O (Q (S jSA (S (V 2) (V 0)))) (Q (S (S (V 2) (V 0)) (K 0)))) (O (Q (S jSA jSBz)) (Q (S jSBz (K 0)))) jSHz) (azM 71 jSHr jSHs (O (Q (S jSF (S jSBA jSM))) (Q (S (S jSBA jSM) (K 0)))) jSDL jSH2 (O (Q (S jSA jSDW)) (Q (S jSDW (K 0)))) (O (Q (S jSA jSH3)) (Q (S jSH3 (K 0)))) jSHw (O (Q (S jSA jSDX)) (Q (S jSDX (K 0)))) jSHu (O (Q (S jSA (S (V 4) jSM))) (Q (S (S (V 4) jSM) (K 0)))) (O (Q (S (K 0) jSDV)) (Q (S jSDV (K 4)))) jSHt (O jSE6 jSDD))) (B 99 (B 92 (axF 85 (L (O (Q (S (K 0) jSBS)) (Q (S jSBS (K 4))))) (L (O (Q (S jSY jSBA)) (Q (S jSBA (K 0))))) (L (O (Q (S (K 0) jSDY)) (Q (S jSDY (K 4))))) (L (O (Q (S jSF jSBS)) (Q (S jSBS (K 0))))) jSFD (L (O (Q jSDa) jSFE)) (L (O (Q (S jSF (S jSN jSBQ))) (Q (S (S jSN jSBQ) (K 0)))))) (azF 92 (O (Q (S jSY (S jSAe jSAU))) (Q (S (S jSAe jSAU) jSF))) (O (Q (S (K 0) jSBz)) (Q (S jSBz (K 1)))) jSHy (O (Q (S (K 0) (S (C 2 0) (C 3 17)))) (Q (S (S (C 2 0) (C 3 17)) (K 4)))) (O (Q (S jSI (S jSk (C 3 0)))) (Q (S (S jSk (C 3 0)) (K 0)))) (O (Q (S jSF jSH4)) (Q (S jSH4 (K 0)))) (O (Q (S (K 0) (S jS0 (C 2 20)))) (Q (S (S jS0 (C 2 20)) (K 2)))))) (azN 99 (O (Q (S jSA (A (V 0) jSr))) (Q (S (A (V 0) jSr) (K 0)))) (O (Q (S jSF jSH5)) (Q (S jSH5 (K 0)))) (O (Q (S jSA jSAf)) (Q (S jSAf (K 0)))) (O (Q (S jSF jSDY)) (Q (S jSDY (K 0)))) (O (Q (S jSF jSAe)) (Q (S jSAe (K 0)))) (O (Q (S jSF (A (M 2 jSDZ) jSAw))) (Q (S (A (M 2 jSDZ) jSAw) (K 0)))) (O (Q (S jSA (S (V 0) jSc))) (Q (S (S (V 0) jSc) (K 0)))) (O (Q (S jSY (A jSP jSA8))) (Q (S (A jSP jSA8) (K 0)))) (O (Q (S jSA (S (C 2 0) (C 3 3)))) (Q (S (S (C 2 0) (C 3 3)) (K 0)))) (O (Q (S jSI jSB0)) (Q (S jSB0 (K 0)))) jSH0 jSH6 (O (Q (S jSI jSBz)) (Q (S jSBz jSA))) (O (Q (S (K 8) jSBS)) (Q (S jSBS (K 12)))) (O (Q (S jSF (A jSDW jSd))) (Q (S (A jSDW jSd) (K 0))))))))
abbrev jND:=(B 80 (B 40 (B 20 (B 10 (axI 0 jSBx (L (Q (A (D 7) jSH))) jS7 jSBL jSC0 (L (Q (V 3))) jSBi jSBy jSAv jS8) (axI 10 (L (Q (S jSDb jSN))) (L (Q jSDc)) jSCK jSBk jSCL jSW jSAd jSh jSCM (L (O jSs jSH1)))) (B 30 (B 25 (axD 20 jSBN (L (O (Q jSCY) (Q (A (S (A (S (D 1) (V 5)) jST) jS6) jSAw)))) (L (Q (A jSCO (C 3 17)))) (L (Q (A jSCP jSN))) (L jSH7)) (azD 25 (Q (A jSCQ jSAu)) (Q (S jSCR jSAu)) jSH8 jSH9 (Q jSFF))) (axI 30 (L jSIA) (L jSIB) jSDd (L (O jSDG (Q jSG))) (L jSIC) (L (Q jSID)) jSCS (L jSIE) (L (Q (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 7 1)) (V 2)) (C 4 3)) (C 9 4)) (C 7 5)) jSd) (C 39 7)) (C 6 8)) (C 10 9)) (C 5 13)))) (L (Q jSIF))))) (B 60 (B 50 (axI 40 (L (Q (A (A (S (A (S (A (A (S (C 11 0) (C 16 2)) (C 4 3)) (C 8 4)) jSd) (C 40 7)) (C 4 8)) (C 8 9)) (C 4 13)))) (L (Q jSIG)) jSAx jSDe (L (Q jSIH)) jSBR (L jSFG) (L (Q jSX)) jSDf (L (O (Q (S (V 9) jSC)) (Q (A (S jSI (V 9)) jSC))))) (azI 50 jSC6 (O jSs (Q (A jSA (V 2)))) jSII (O (Q (D 4)) (Q (A jSA (V 4)))) (O (Q (S (S jSF (V 0)) jSd)) (Q (A (V 0) jSd))) (O (Q jSIJ) jSIK) jSIL (O jSIM (Q jSIN)) (O (Q (S (K 2) (V 4))) (Q (A jSAY (V 4)))) jSIO)) (B 70 (azI 60 (O (Q (S (A (S (A (S jSF jSJ) jSK) jSS) (V 24)) jSX)) (Q (A (S (A jSP jSS) (V 24)) jSX))) (O (Q jSIP) (Q jSIQ)) (O jSFH (Q (A jSAM (V 4)))) (O (Q (A (S (K 8) (V 0)) jSd)) (Q (S (A jSBU (V 0)) jSd))) (O (Q (A (S (K 4) (V 0)) jSc)) (Q (S (A jSY (V 0)) jSc))) (O (Q (S (A (S (S (A (A (S (C (-4) 9) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)) (Q (A (S (A (A (S (S (A (A jSF (C 4 9)) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX))) jSIS (O (Q (A (D 2) (K 1))) (Q (S (V 2) (K 2)))) (O (Q (A (N jSP) (K 4))) jSFE) (O (Q (A (N (A jSDh (C (-2) 19))) jSF)) (Q (S (A jSDh (C (-2) 19)) (K 0))))) (azI 70 (O (Q (A (N (A jSDh (C (-2) 22))) jSF)) (Q (S (A jSDh (C (-2) 22)) (K 0)))) (O jSBO (O (Q jSCb) (Q (S jSC (K 1))))) (O (Q (A (N jSIT) jSF)) (Q (S jSIT (K 0)))) (O (Q (A (N jSIU) jSF)) (Q (S jSIU (K 0)))) (O (Q (A (N jSDi) jSF)) (Q (S jSDi (K 0)))) (O (Q (A (N jSDi) (K 0))) (Q (S jSDi (K 4)))) (Q jSCz) jSDS (O (Q jSDC) (O jSA9 (O jSBm (Q (S jSDc (K 1)))))) (O (Q (A (S (V 31) jSU) (K 4))) (Q (S (S jSU (V 31)) (K 8)))))))) (B 120 (B 100 (B 90 (azI 80 (O (Q (S (K 0) jSIV)) (Q (S jSIV (K 4)))) (Q (S (K 2) (V 29))) (Q (S (K 2) (V 30))) (Q (S (K 2) (V 31))) (O (Q (D 31)) (Q (S (V 31) (K 2)))) (Q (V 29)) (Q (V 30)) (Q (V 31)) jSCX (O (Q (S (K 1) (V 3))) (O (Q (S (V 3) (K 3))) (Q (D 6))))) (axI 90 (L (O (Q (S jSDb (C 3 17))) (P (Q (S (S (S (S (A (V 5) jS6) jSN) (V 7)) (V 3)) jSl)) (Q (A (A (A (A (S (D 5) jS6) jSN) (V 7)) (V 3)) jSl))))) (L jSIW) (L (Q (A jSCN jSO))) jSIX (L jSIY) (L jSIZ) jSIa (L jSIc) (L jSC9) (L jSCW))) (B 110 (axI 100 (L (O jSAV (Q (D 9)))) jSBP jSV jSAv (L (Q jSFF)) jSDd (L (O jSE4 (Q jSM))) (L jSId) (L (Q (S jSH (V 11)))) (L (O jSAV (Q (S (A (S (A (A (V 3) jS0) jS3) (V 7)) jSH) jSN))))) (axI 110 (L (O (Q jSFJ) jSIe)) (L (Q (A jSDj jSa))) jSAx jSDe jSBR (L jSFG) (L (Q (V 25))) (L (Q (S (K 2) (V 25)))) (L (Q jSX)) jSDf))) (B 140 (B 130 (azI 120 (T (A (A (S (A (S (S (A (A (S (C 23 0) (C 17 1)) (C 21 3)) (C 90 4)) (C 51 5)) (C 7 6)) (C 138 7)) (C 72 8)) (C 161 9)) (C 10 13)) (K 0)) (O (Q (S jSI (S (V 0) (C 2 22)))) (Q (S (S (V 0) (C 2 22)) (K 0)))) (O (Q (S jSI jSDk)) (Q (S jSDk (K 0)))) (O (Q (S jSF (S jSDl jS3))) (Q (S (S jSDl jS3) (K 0)))) (O (Q (S (K 0) jSAy)) (Q (S jSAy (K 4)))) (O (Q (S jSI jSDm)) (Q (S jSDm (K 0)))) (O (Q (S (K 0) jSDn)) (Q (S jSDn (K 4)))) (O (Q (S (K 0) jSBV)) (Q (S jSBV (K 4)))) jSDo (O (Q (S jSI (S (V 0) jS3))) (Q (S (S (V 0) jS3) (K 0))))) (B 135 (azD 130 (O (Q (S jSF jSAy)) (Q (S jSAy (K 0)))) jSDp (O (Q (S jSF jSDm)) (Q (S jSDm jSI))) (O (Q (S jSF jSDq)) (Q (S jSDq (K 0)))) (O (Q (S jSF (A (S jS3 jSG) jSX))) (Q (S (A (S jS3 jSG) jSX) (K 0))))) (axD 135 (L (O (Q (S (K 4) jSDn)) (Q (S jSDn (K 8))))) (L (O (Q jSDr) (Q (S jSX (K 2))))) (L (O (Q (S jSF jSDk)) (Q (S jSDk jSI)))) jSFL (L (O (Q (S (K 4) jSBV)) (Q (S jSBV (K 8)))))))) (B 150 (azI 140 (O (Q (S (K 0) jSDq)) (Q (S jSDq (K 4)))) (O (Q (S (K 2) (S (V 0) (C 4 13)))) (Q (S (S (V 0) (C 4 13)) (K 4)))) (O (Q (S (K 8) jSBV)) (Q (S jSBV (K 12)))) jSIf (O (Q (S jSI (S (C 2 22) (V 0)))) (Q (S (S (C 2 22) (V 0)) (K 0)))) (O (Q (S jSF jSBV)) (Q (S jSBV (K 0)))) (O (Q (S (K 0) (S jSBQ (M 3 jSAe)))) (Q (S (S jSBQ (M 3 jSAe)) (K 4)))) jSDM (O (Q (S jSY jSAy)) (Q (S jSAy jSF))) jSCd) (B 155 (axD 150 jSBW (L (O (Q (S (K 0) (M 2 (S (V 0) jSG)))) (Q (S (M 2 (S (V 0) jSG)) (K 4))))) jSAF (L jSIg) (L (O (Q (S jSZ jSIh)) (Q (S jSIh (K 20)))))) (azD 155 (O (Q (S (K 4) jSAy)) (Q (S jSAy (K 8)))) (O (Q (S (K 8) jSCc)) (Q (S jSCc (K 12)))) jSIi (O (Q (S (K 8) jSAy)) (Q (S jSAy (K 12)))) jSDL))))))
abbrev jNE:=(B 70 (B 35 (B 17 (B 8 (B 4 jSIj (axB 5 jSFO jSAc jSEu)) (B 12 (azC 8 (Q jSBj) (Q jSDs) (Q (S (C 2 28) jSH)) (Q (S (A jSH (K 1)) (C 2 28)))) (axD 12 (L (Q jSC7)) jSBk (L jSFP) (L jSFQ) (L jSFR)))) (B 26 (axH 17 jSBM jSAd jSBN jSC3 (L (Q jSFS)) (L jSFT) (L jSIl) jSCZ (L jSFU)) (axH 26 jSFV jSC4 jSFW (L jSFX) jSFY jSFZ jSBR jSAx (L jSFa)))) (B 52 (axP 35 (L jSFb) (L jSFc) jSFd jSBL (L (Q jSFe)) jSDI (L jSFf) (L jSFg) (L jSFh) (L jSFi) (L jSC5) (L jSFj) (L jSDF) (L jSDH) jSFk (L jSFl) jSFn) (B 61 (axH 52 jSFo jSh (L jSDE) (L jSFp) (L (Q jSFq)) jSV jSBP (L (Q jSCe)) (L (Q jSBB))) (azH 61 jSFr jSFs (Q (S (K 8) (V 27))) (Q (V 27)) jSIq (Q jSFt) (Q jSFu) (Q (A (A (A (A (S (A (S (A (S (S (A (A (S (S (C 15 0) (C 8 1)) (C 11 2)) (V 3)) (C 13 4)) (V 5)) (V 6)) (C 66 7)) (C 21 8)) (C 11 25)) (C 6 10)) (C 38 11)) (C 2 12)) (C 7 29)) jSX)) (Q jSFv))))) (B 105 (B 87 (B 78 (azG 70 jSFw (Q (V 30)) jSFx jSFy (O (Q (A (A (V 29) jSO) (K 1))) (Q jSIr)) (Q (S jSA (A (A (A (A (S (A (A (S (A (A (A (S (S (C 98 0) (C 35 1)) (C 113 2)) (C 45 3)) (C 56 4)) (C 25 5)) (C 45 6)) (C 392 7)) (C 106 25)) (C 59 10)) (C 42 11)) (C 28 12)) (C 60 29)) (C 9 26)))) (O (Q (S (K 0) (V 27))) (Q (S (V 27) (K 8)))) (O (Q jSDa) jSFE)) (B 82 (azC 78 jSF0 jSDo jSDu (O (Q jSDr) (Q (S jSX jSZ)))) (axD 82 jSF1 jSF2 (L (O (Q (S jSI jSAN)) (Q (S jSAN (K 0))))) (L (O (Q (S jSA jSM)) (Q (S jSM (K 0))))) jSAq))) (B 96 (B 91 (azC 87 jSH6 jSIs jSCd jSIt) (axD 91 (L jSDM) jSAO jSf (L jSIu) (L jSB3))) (axH 96 (L (O (Q (S (K 0) jSN)) (Q (S jSN (K 1))))) jSAG (L jSIv) (L jSIw) (L jSF4) (L (O (Q (S jSA (V 0))) (Q (S (V 0) (K 0))))) (L jSIx) (L (O (Q (S (K 0) jSDv)) (Q (S jSDv (K 1))))) jSF5))) (B 122 (axP 105 (L (O (Q (S (K 0) (A (C 2 12) jSAL))) (Q (S (A (C 2 12) jSAL) (K 1))))) (L (O (Q (S (K 0) (A jSH jSK))) (Q (S (A jSH jSK) (K 1))))) (L (O (Q (S jSY jSP)) jSF3)) jSi (L (O (Q (S jSBC jSX)) (Q (S jSX (K 0))))) (L jSF6) jSF7 (L jSIy) (L jSIz) (L jSI0) jSF8 (L (O (Q (S (K 2) jSBB)) (Q (S jSBB (K 4))))) (L jSDT) jSm (L (O (Q (S jSF jSAf)) (Q (S jSAf jSI)))) (L (O (Q (S jSAY jSB4)) (Q (S jSB4 jSI)))) (L (O (Q (S jSAM jSAf)) (Q (S jSAf jSF))))) (B 131 (B 126 (axC 122 (L jSI1) (L (O (Q (S jSI jSJ)) (Q (S jSJ jSA)))) (L jSDp) jSF9) (azD 126 jSDJ jSI2 (O (Q (S (K 1) jSB2)) (Q (S jSB2 (K 2)))) (O (Q (S (K 1) jSDv)) (Q (S jSDv (K 2)))) (O jSCT (O jSBO (O (Q (S (K 2) jSBl)) (Q (S jSBl (K 4)))))))) (B 135 (axC 131 (L jSDx) (L (O (Q (S (K 0) jSDs)) (Q (S jSDs (K 2))))) (L (O (Q (S jSI (A jSg jSl))) (Q (S (A jSg jSl) jSA)))) jSGA) (azD 135 (O (Q (S jSA jSB2)) (Q (S jSB2 (K 0)))) (O (Q (S (K 2) jSAN)) (Q (S jSAN (K 4)))) (O (Q (S (K 4) jSAN)) (Q (S jSAN (K 6)))) (O (Q (S (K 4) jSg)) (Q (S jSg (K 6)))) jSI3))))))
abbrev jNF:=(B 73 (B 36 (B 18 (B 9 (B 4 jSIj (B 6 jSFO jSI4)) (B 13 jSI5 (axD 13 (L jSFP) (L jSFQ) (L jSFR) jSBM jSAd))) (B 27 (axH 18 jSBN jSC3 (L (Q jSFS)) (L jSFT) jSCZ (L jSFU) jSFV jSC4 jSFW) (axH 27 (L jSFX) jSFY jSFZ jSBR jSAx (L jSFa) (L jSFb) (L jSFc) jSFd))) (B 54 (B 45 (B 40 (axC 36 jSBL (L (Q jSFe)) jSDI (L jSFf)) (azD 40 jSFg jSFh jSFi jSC5 jSFj)) (axH 45 (L jSDF) (L jSDH) jSFk (L jSFl) jSFn jSFo jSh (L jSDE) (L jSFp))) (B 63 (B 58 (axC 54 (L (Q jSFq)) jSV jSBP (L (O jSA9 (O (Q (A jSA (V 3))) (Q jSI6))))) (azD 58 (O jSA9 (O jSBO (Q jSI6))) (Q jSCe) (Q jSBB) jSFr jSFs)) (azI 63 (Q (S jSZ (V 27))) jSIq (Q jSFt) (Q jSFu) (O jSA9 (O (Q (D 3)) (O jSE7 (O (Q (A (V 0) (K 1))) (O (Q (S (D 0) (K 3))) (Q jSJ)))))) (Q jSI7) (Q jSFv) jSFw (Q (V 30)) jSFx)))) (B 109 (B 91 (B 82 (B 77 (azC 73 jSFy (Q (S jSA (A (A (A (S (A (S (A (S (S (A (A (S (S (C 104 0) (C 25 1)) (C 89 2)) (C 25 3)) (C 49 4)) (C 19 5)) (C 25 6)) (C 351 7)) (C 32 8)) (C 11 25)) jSr) (C 8 12)) (C 6 29)) (C 4 26)))) (O (Q (S (K 0) (V 27))) (Q (S (V 27) jSZ))) (O (Q (N jSg)) (Q (S jSg (K 2))))) (axD 77 (L jSF0) jSAO (L (O jSFK jSFm)) (L jSDo) (L (O (Q jSDa) (Q (S jSP jSZ)))))) (axH 82 (L jSB3) jSm jSF1 (L jSDp) (L jSDJ) jSF5 (L (O (Q (S (K 0) (V 29))) (Q (S (V 29) (K 1))))) (L jSIw) jSF8)) (B 100 (B 95 (axC 91 jSAG jSF7 (L (O (Q (S (K 0) jSBB)) (Q (S jSBB (K 2))))) (L jSI2)) (azD 95 jSIx jSI8 jSF6 jSIt jSCd)) (B 104 (axC 100 jSF2 (L jSIs) (L (O (Q (S (N (K 32)) jSX)) (Q (S jSX (K 0))))) (L jSI9)) (azD 104 (O (Q (S (K 4) jSa)) (Q (S jSa (K 6)))) (O (Q jSDr) (Q (S jSX (K 1)))) (O (Q (S jSI jSAP)) (Q (S jSAP jSA))) (O (Q (S jSBD jSAf)) (Q (S jSAf jSY))) (O jSCT (O jSBO (O (Q (S (K 20) jSBl)) (Q (S jSBl (K 22)))))))))) (B 127 (B 118 (azH 109 (O (Q (S (K 20) jSAN)) (Q (S jSAN (K 22)))) (O (Q (S (K 22) jSAN)) (Q (S jSAN (K 24)))) jSI0 (O (Q jSDr) (Q (S jSX (K 32)))) (O (Q (S (K 14) jSa)) (Q (S jSa jSZ))) (O (Q (S (K 32) jSX)) (Q (S jSX (K 64)))) jSIy jSIz (O (Q (S (K 2) jSDz)) (Q (S jSDz (K 3))))) (axH 118 (L (O (Q (S jSBU jSAf)) (Q (S jSAf jSBD)))) (L (O (Q (S (K 6) (V 4))) (Q (S (V 4) (K 7))))) jSF9 (L (O (Q (S (K 1) (V 4))) jSDA)) jSGA (L (O (Q (S (N (K 5)) jSB4)) (Q (S jSB4 jSF)))) (L jSJA) (L jSJB) (L (O (Q (S (K 2) (V 4))) (Q (S (V 4) (K 3))))))) (B 136 (B 131 (axC 127 (L jSDx) jSFL jSGB (L (O (Q (S (K 4) (V 4))) (Q (S (V 4) (K 5)))))) (azD 131 jSB5 (O jSFH (Q (S (V 4) (K 6)))) jSJC (O (Q (S jSF jSAP)) (Q (S jSAP jSAY))) (O (Q (S (K 3) jSDz)) (Q (S jSDz (K 4)))))) (axI 136 (L (O (Q (S (K 3) jSAP)) (Q (S jSAP (K 4))))) (L jSI1) (L (O (Q (S (K 3) jSBX)) (Q (S jSBX (K 4))))) (L jSF4) jSAq (L jSHK) jSFD (L (O (Q (S jSZ jSAN)) (Q (S jSAN (K 18))))) (L (O (Q (S (N (K 32)) jSP)) (Q (S jSP jSBC)))) (L jSJD))))))
abbrev jNG:=(B 55 (B 27 (B 13 (B 6 (axB 2 (axB 0 jSBx (L jSFN) jSAC) jSBi jSFO) (B 9 jSI4 jSI5)) (axM 13 (L jSFP) (L jSFQ) (L jSFR) jSBM jSAd jSBN jSC3 (L (Q jSFS)) (L jSFT) (L jSIl) jSCZ (L jSFU) jSFV jSC4)) (B 41 (axM 27 jSFW (L jSFX) jSFY jSFZ jSBR jSAx (L jSFa) (L jSFb) (L jSFc) jSFd jSBL (L (Q jSFe)) jSDI (L jSFf)) (B 48 (azF 41 jSFg jSFh jSFi jSC5 jSFj jSDF jSDH) (axF 48 jSFk (L jSFl) jSFn jSFo jSh (L jSDE) (L jSFp))))) (B 82 (B 68 (B 61 (axE 55 (L (Q jSFq)) jSV jSBP (L (Q jSCe)) (L (Q jSBB)) (L jSFr)) (azF 61 jSFs (Q jSFt) (Q jSFu) (Q jSI7) (Q jSFv) jSFw jSFx)) (axM 68 (L jSFy) (L (Q (S jSA (A (A (S (A (A (S (A (A (A (S (S (C 14 0) (C 5 1)) (C 19 2)) (C 7 3)) (C 6 4)) (C 3 5)) (C 7 6)) (C 49 7)) (C 12 25)) (C 8 10)) (C 6 11)) (C 8 29))))) (L (O (Q (S (N (K 32)) jSP)) jSF3)) (L (O (Q jSDa) (Q (S jSP (K 32))))) (L jSF0) jSF2 (L jSDo) (L (O (Q (S (K 0) (S jSC1 jSA7))) (Q (S (S jSC1 jSA7) (K 1))))) (L jSDp) jSAq (L jSI8) jSi (L jSF4) (L jSD0))) (B 96 (axM 82 (L (O (Q (S (K 0) jSDy)) (Q (S jSDy (K 1))))) jSm jSFD (L jSIv) jSF7 (L jSF6) jSAG jSBW jSAO (L (O (Q (S (N (K 22)) jSAf)) (Q (S jSAf jSB6)))) jSF1 (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 64))))) (L (O (Q (S jSA (V 5))) (Q (S (V 5) (K 0))))) (L (O (Q (S (K 8) jSa)) (Q (S jSa (K 10)))))) (axM 96 (L jSI9) (L (O (Q (S jSBD jSJ)) (Q (S jSJ (N (K 9)))))) (L (O (Q (S (K 9) jSBX)) (Q (S jSBX (K 10))))) jSF5 (L (O (Q (S (K 20) jSBB)) (Q (S jSBB (K 22))))) (L jSDT) (L jSIu) (L jSDL) jSF8 (L jSDJ) jSF9 (L (O (Q (S (K 0) jSJ)) jSCV)) (L jSCd) (L jSI3)))))
abbrev jNH:=(B 62 (B 31 (B 15 (axN 0 jSBx jSV (L (Q (A (D 7) jSH))) jS7 jSBL jSC0 (L (Q (V 3))) jSBi jSBy jSAv jS8 (L (Q (S jSDb jSN))) (L (Q jSDc)) jSCK jSBk) (axO 15 jSCL jSW jSh jSCM jSBN (L (Q (A jSCO (C 3 17)))) (L (O (Q (S jSDb (C 3 17))) (P (Q (A (S jSEv jS6) jSN)) (Q (S (A jSEw jS6) jSN))))) (L (O jSs (O (Q jSEx) (Q (S (S (D 2) jSK) jSC))))) (L jSH7) (L (Q (A jSCQ jSAu))) (L (Q (S jSCR jSAu))) (L jSH8) (L jSH9) (L jSIB) jSDd (L (O jSE4 (Q jSM))))) (B 46 (axN 31 (L (Q jSID)) jSCS (L jSIE) (L (Q jSIF)) (L (Q jSIG)) jSDe (L (Q jSIH)) jSDf (L (Q (S (K 2) (V 27)))) (L (O (Q (D 20)) (Q (A jSI jSM)))) (L jSC6) (L (O (Q (A (D 19) jSX)) (Q (S (A jSF jSG) jSX)))) (L (O (Q (A (S jSF (V 0)) jSd)) (Q jSAe))) (L jSII) (L (O (Q (D 23)) (Q (A jSI jSa))))) (B 54 (azG 46 (O (Q jSIJ) jSIK) jSIL (O jSIM (Q jSIN)) jSIO (O (Q (D 26)) (Q (A jSI jSX))) (O (Q (S jSY jSr)) (Q (A (K 4) jSr))) (O (Q (A (A (S jSF jSJ) jSK) (C 2 22))) (Q (S jSP (C 2 22)))) (O (Q jSIP) (Q jSIQ))) (B 58 (azC 54 (O (Q (A (S (K 4) (C 5 10)) jSK)) (Q (S (A jSY (C 5 10)) jSK))) (O (Q (S (S (K 8) (V 0)) jSd)) (Q (A (A jSBU (V 0)) jSd))) (O (Q (A (S (S (A (S (K 4) (C 4 9)) jS3) jSG) (C 4 23)) jSX)) (Q (S (A (A (S (A jSY (C 4 9)) jS3) jSG) (C 4 23)) jSX))) jSIS) (axC 58 (L (O (Q jSDg) (O jSBm (O (Q (S jSD1 (K 6))) (Q (S (K 4) jSD1)))))) (L (O (Q jSDg) (O jSBm (O (Q (S jSD1 (K 8))) (Q (S (K 6) jSD1)))))) jSIa (L (O (Q jSCb) jSCU))))))) (B 93 (B 77 (axN 62 (L (Q jSCz)) (L (Q (A (S (A jSDj jSU) jSG) jSX))) (L (Q (A (S (A jSDj jSU) jSM) (V 27)))) (L jSCX) (L (Q (A (A (A (S (A (S (S (A (A (S (C 2 0) (C 3 2)) jSc) (C 6 4)) jSk) jSd) (C 13 7)) (C 4 8)) (C 2 9)) (C 3 11)) jSQ))) jSAd (L jSIW) (L (Q (A jSCN jSO))) (L (Q (A jSCP jSN))) (L jSIA) jSIX (L jSIY) (L jSIZ) (L jSIc) (L jSC9)) (axO 77 (L jSCW) (L (O jSAV (Q (D 9)))) jSBP jSV jSAv (L (Q jSFF)) jSDd (L (O jSDG (Q jSG))) (L jSIC) jSFA (L (O (Q jSCY) (Q (S (S (S (A jSAw jST) (V 5)) jS6) (V 1))))) (L jSId) (L (Q (S jSH (V 11)))) (L (O (Q jSFJ) jSIe)) (L (Q (A (A (A (S (A (S (A (A (S (S (C 5 0) (C 2 1)) (C 6 2)) (C 4 3)) (C 7 4)) (C 4 6)) (C 21 7)) (C 1 8)) (C 14 9)) (C 6 11)) (C 7 13)))) (L (Q (A (A (S (A (S (S (A (A (S (S (C 59 0) (C 42 1)) (C 15 2)) (C 20 3)) (C 34 4)) (C 17 5)) (C 5 6)) (C 244 7)) (C 42 8)) (C 52 9)) (C 26 13)))))) (B 109 (axO 93 (L (Q (A jSDj jSa))) jSAx jSDe jSBR (L jSFG) (L (Q jSX)) jSDf (L (T (A (A (A (S (A (A (A (S (C 25 0) (C 50 2)) (C 23 3)) (C 42 4)) (C 4 5)) (C 23 6)) (C 100 7)) (C 74 9)) (C 37 13)) (K 0))) (L (O (Q (S (K 2) jSBT)) (Q (S jSBT (K 3))))) (L jSJA) (L jSIf) (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 36))))) jSGA (L (O (Q (S jSZ jSDl)) (Q (S jSDl (K 20))))) (L (O (Q (S (K 20) jSB1)) (Q (S jSB1 (K 24))))) (L (O (Q (S (K 28) jSP)) (Q (S jSP (K 32)))))) (B 117 (axG 109 (L jSDT) (L jSH2) jSAF (L (O (Q (S (K 8) jSB1)) (Q (S jSB1 (K 12))))) (L (O (Q (S (K 0) (V 24))) (Q (S (V 24) (K 2))))) (L jSIg) (L (O (Q (S (K 0) jSB0)) (Q (S jSB0 (K 1))))) jSFL) (azG 117 (O (Q (S (K 0) jSBT)) (Q (S jSBT (K 1)))) jSCd jSDM (O (Q (S (K 4) jSQ)) (Q (S jSQ (K 5)))) jSIi jSJD (O (Q (S (K 24) jSP)) (Q (S jSP (K 28)))) (O (Q (S (N (K 7)) jSJ)) (Q (S jSJ jSAM))))))))
abbrev jNI:=(B 12 (B 6 (B 3 jSCf jSJE) (axE 6 jSj jSV jSb jS4 jS2 jSAg)) (axK 12 jSAr jSAs (L jSGE) jSo (L (O jSs jSJG)) jSAh jSB7 jSD2 jSp (L jSB8) jSGF jS9))
abbrev jNJ:=(B 7 (B 3 jSCf (axB 4 jSGG jSV jSb)) (axF 8 jSGH jSAg jSBE jSAi (L jSD3) jSB7 jSD2))
abbrev jNK:=(B 20 (B 10 (B 5 jSBa (B 7 (B 6 jSn jSAZ) jSJJ)) (B 15 (axC 10 jSAI jSBG jSW jSGK) (axD 15 jSAR jSAD jSb jSAg jSBE))) (B 30 (axI 20 jSe jSAj jSBH jSo jSB7 jSD2 jS9 (L jSB9) jSAG (L jSCg)) (axI 30 jSAF jSp jSAO jSBI jSAq jSf jSAA jSBb jSi jSBo)))
abbrev jNL:=(B 31 (B 15 (B 7 (B 3 jSCA (B 5 (B 4 jSAd jSAQ) jSD5)) (axF 8 jSGL jSh jSW jSAc jS7 jSAR jSAD)) (axO 15 jSb jS4 jS2 jS8 jSAg (L jSGM) jSBE jSe jSv jSAk jSAl jSAm jSAn jSD2 jSGN jSAo)) (B 46 (axN 31 jSAa jSi (L jSB5) (L jSD6) jSGO (L jSCh) (L jSB9) jSAG jSAX jSGP jSAA jSf jSm jSAt jSAS) (axO 46 jSGQ jSAz (L jSCB) jSBq jSBr (L jSD7) (L jSD8) (L jSB8) jSGR jSGS jSBs jSGT jSGU jSGV (L jSJK) jSGW)))
abbrev jNM:=(B 12 (B 6 (B 3 jSCf jSJE) (axE 6 jSj jSAI jS4 jS2 jSAg jSAr)) (axL 12 jSAs (L jSGE) jSo jSBc jSAh jSA0 jSBd jSD9 jSp (L jSB8) (L jSCi) jSGF jS9))
abbrev jNN:=(B 10 (B 5 jSGX (B 7 (B 6 jSh jSAI) jSJL)) (axJ 10 jSAg jSBE jSAi (L jSJM) jSBe jSA0 jSBd (L jSEB) jSD9 (L jSCC) jSGY))
abbrev jNO:=(B 13 (B 6 (B 3 jSCf (axB 3 jSn jSAZ jSj)) (axF 6 jSh jSAI jSb jSAg jSBE jSe jSv)) (axM 13 jSAj jSA1 jSo jSA0 jSBd jSD9 jSp (L jSCi) jSAS jSAz jS9 jSBb (L jSD0) jSAq))
abbrev jNP:=(B 46 (B 23 (B 11 (B 5 jSBa jSJO) (B 17 (B 14 (axB 11 jSBG jSAc jS7) jSJP) (axE 17 jS4 jS2 jS8 jSAg (L jSGM) jSBE))) (B 34 (axJ 23 jSe jSv jSAk jSAl jSAm jSAn jSA2 (L (Q jSM)) jSA0 jSBd (L jSEB)) (axK 34 jSD9 jSGN (L jSD7) jSAa jSAz jSm (L jSGZ) (L jSD6) jSf jSAX jSAO jSAo))) (B 69 (B 57 (axJ 46 jSAA jSGP jSAt jSi jSBW (L jSCB) (L jSJQ) (L jSCC) (L jSED) jSBr (L jSB5)) (axK 57 (L jSCh) (L jSJR) (L jSGa) jSBs jSGS (L jSB8) jSGT (L (O (Q (S (K 1) jSCD)) (Q (S jSCD (K 2))))) jSBq jSAS (L (O (Q (S (K 3) jSG)) (Q (S jSG (K 4))))) jSAF)) (B 81 (axK 69 (L jSCj) (L jSGb) (L jSJS) (L jSD8) jSGR (L (O (Q (S (K 26) jSD)) (Q (S jSD (K 28))))) jSGV (L jSJK) jSGU jSGc (L jSJT) (L (O (Q (S (K 17) jSR)) (Q (S jSR (K 18)))))) (axK 81 (L (O (Q (S (K 46) jSD)) (Q (S jSD (K 48))))) (L (O (Q (S (K 64) jSAH)) (Q (S jSAH (K 80))))) (L jSEE) (L jSGd) (L (O (Q (S (K 13) jSC)) (Q (S jSC (K 14))))) jSGe (L jSJU) (L jSCk) jSGW (L jSJV) (L jSCi) jSAG))))
abbrev jNQ:=(B 22 (B 11 (B 5 jSBa (axB 7 (axB 5 jSBp jSn jSAZ) jSBZ jSGf)) (axJ 11 jSh jSAI jSBG jSW jS7 jSAR jSAD jSb jS4 jS2 jSAg)) (B 33 (axJ 22 jSAr jSAs (L jSGE) jSo jSBc jSAh jSA3 jSBJ jSBt jSBu jSEF) (axJ 33 (L jSB8) jSGF jSp jSBI (L jSJW) jSBf jS9 jSBv (L (O (Q (S (K 0) (V 9))) (Q (S (V 9) (K 8))))) jSm jSGg)))
abbrev jNR:=(B 15 (B 7 (B 3 jSCA (axB 4 jSGh jSj jSV)) (B 11 (axC 7 jSh jSAI jSW jS7) jSJX)) (axO 15 jS2 jSAg jSBE jSe jSAi (L (O jSGD (Q (S (S (A jST (V 8)) (V 6)) (V 4))))) jSBe jSA3 jSBt jSBu jSEF jSAF jSBv (L (O (Q (S (K 1) jSQ)) (Q (S jSQ (K 2))))) (L jSCh) jSGY))
abbrev jNS:=(B 16 (B 8 (B 4 jSJY (axC 4 jSn jSAZ jSj jSV)) (axG 8 jSh jSAI jSW jS7 jSAR jSAD jSb jSAg)) (axP 16 jSBE jSe jSAj jSA1 jSBH jSo jSA3 jSBJ jSBu jSEF jSp jSBI jSBf jSBv jSAA jS9 jSAq))
abbrev jNT:=(B 53 (B 26 (B 13 (B 6 jSCl (B 9 jSEH (axB 10 jSEC jSBG jSW))) (B 19 (B 16 (B 14 jSAc jSGi) (axB 16 jSAD jSb jS4)) (axF 19 jS2 jS8 jSAg (L jSGM) jSBE jSe jSv))) (B 39 (axL 26 jSAk jSAl jSAm jSAn jSA2 jSA3 jSBJ jSBt jSBu jSEF jSGN jSAa (L (O jSGC (Q jSDB)))) (axM 39 (L jSGZ) jSAo jSi (L jSJZ) (L (O (Q (S jSC (K 4))) (O (Q (S (K 2) jSC)) jSEI))) jSf jSAX jSAO jSAA (L jSJa) (L jSD0) jSAt (L jSJQ) jSAF))) (B 80 (B 66 (axL 53 jSGP (L jSCB) (L jSB5) jSAz (L jSD7) jSBf jSBv jSm (L jSD6) (L jSCh) jSGB jSBq (L jSGb)) (axM 66 jSBr jSAS (L jSCC) (L jSJR) jSGO jSBW (L jSCg) (L jSED) (L jSB8) jSGT (L jSGj) (L jSGd) (L (O (Q (S jSC (K 6))) (O (Q (S (K 4) jSC)) jSEI))) (L jSJb))) (B 93 (axL 80 (L jSJC) jSGS (L jSGa) (L jSJB) (L jSJV) (L (O (Q (S (K 10) jSL)) (Q (S jSL (K 11))))) (L (O (Q (S jSBD jSG)) (Q (S jSG jSY)))) (L (O (Q (S jSC (K 10))) (O (Q (S (K 8) jSC)) jSEI))) jSGV jSGR (L jSGk) (L jSJc) (L jSJd)) (axM 93 (L jSJT) (L (O (Q (S (N (K 14)) jSG)) (Q (S jSG jSBU)))) (L jSJe) (L (O (Q (S (K 8) jSL)) (Q (S jSL (K 9))))) (L (O (Q (S (K 13) jSL)) (Q (S jSL (K 14))))) (L (O (Q (S jSBU jSG)) (Q (S jSG jSBD)))) jSGl (L jSJf) (L jSDx) (L jSEE) (L jSCj) (L jSJU) (L jSJg) jSGW))))
abbrev jNU:=(B 10 (B 5 (B 2 jSEA (axB 2 jSAQ jSn jSAZ)) (axD 5 jSBZ jSj jSV jSb jS4)) (axI 10 jS2 jSA4 jSAr jSAs jSo (L (O jSs jSJG)) jSAh jSB7 jSEJ jSp))
abbrev jNV:=(B 6 (B 3 jSCf (axB 3 jSn jSj jSV)) (B 9 (B 7 jSb jSGH) (axC 9 jSw jSAi jSB7 jSEJ)))
abbrev jNW:=(B 19 (B 9 (B 4 jSEK (B 6 (B 5 jSAQ jSn) jSGm)) (B 14 (B 11 jSEC (axB 11 jSBG jSW jSAc)) (B 16 jSGi (axB 16 jSAD jSb jSw)))) (B 29 (axI 19 jSAj jSBH jSo jSB7 jSEJ jS9 (L jSB9) jSAG jSp (L jSCg)) (axI 29 jSAF jSAO jSBI (L jSCm) jSf jSAq jSAA jSBb jSi jSBo)))
abbrev jNX:=(B 12 (B 6 (axE 0 jSBn jSBY jSAd jSAQ jSn jSj) (B 9 (B 7 jSV jSGH) (axB 9 jSw jSAk jSAl))) (axK 12 jSAm jSAn jSEJ jSBq jSm jSAS jSf jSBs jSBK jSAo jSAA jSAt))
abbrev jNg:=(B 17 (B 8 jSEW (axF 9 jSGt jSV jSb jSA5 jSAb jSA4 (B 16 (L jSCn) jSW))) (B 25 (B 21 jSJ3 (axC 21 jSBc jSAh jSGp (L (O (Q jSJ4) (Q jSJ5))))) (axH 25 (L jSJ6) jSEX jSGx jSBo (L (O (Q (S jSY jSE)) (Q (S jSE jSF)))) (L (O (Q (S jSAM jSy)) (Q (S jSy jSF)))) jSi jSA6 jSp)))
abbrev jNh:=(B 8 (B 4 jSGy jSJ7) (axH 8 jSA4 jSAC jSw jSAi (L jSD3) jSBw (L (Q jSGz)) jSCv jSEX))
abbrev jNi:=(B 19 (B 9 jSJ8 (B 14 (B 11 jSEY (axB 11 jSA5 jSAb jSW)) (axD 14 jSAC jSw jSe jSv jSAj))) (B 28 (axH 19 jSA1 (L jSFM) (L jSEP) jSo jSBw jSA0 (L (Q jSGz)) (L (O jSCV jSJ9)) jSEX) (axI 28 jS9 (L jSKA) jSA6 jSp jSAz jSm jSf (L jSB3) jSBo (L (O (Q (S jSF jSEZ)) (Q (S jSEZ jSI)))))))
abbrev jNj:=(B 45 (B 22 (B 11 (B 5 jSBa (axB 7 jSJN jSV jSEY)) (B 16 (axD 11 jSA5 jSCa jSAb jSBM jSAW) (B 19 jSKB (axB 19 jSe jSv jSAk)))) (B 33 (axJ 22 jSAl jSAm jSAn jSA2 (L jSG0) jSBw (L jSEa) (L (O (Q (S jSAL (V 7))) (Q jSCG))) (L (Q (S jSG (K 1)))) (L (Q jSGz)) (L (O (Q (S (C 8 19) jSH)) (Q (S jSH (C 16 19)))))) (axK 33 jSCv (L jSKC) (L jSKD) jSEX jSG1 jSAa jSAG jSG2 jSAS (L jSCt) jSf (L jSEb)))) (B 68 (B 56 (axJ 45 (L jSCr) (L jSEc) jSGQ jSm jSG3 (L jSEd) (L jSEe) (L jSCq) jSAt (L jSEf) (L jSEg)) (axK 56 (L jSCw) jSAX (L jSCs) jSAA jSBK jSAo (L jSKE) (L jSCB) (L jSEh) jSG4 (L jSEj) (L (O (Q (S jSBC jSz)) (Q (S jSz jSBU)))))) (B 79 (axJ 68 jSAz (L jSKF) (L jSCk) (L jSCj) (L jSCF) jSi jSBr (L (O (Q (S (N (K 24)) jSz)) (Q (S jSz jSB6)))) jSG5 (L (O (Q (S jSI jSO)) (Q (S jSO jSA)))) (L (O (Q (S (K 1) jSG)) (Q jSDB)))) (axK 79 (L jSEV) jSAF (L jSEl) jSG6 jSG7 (L jSJx) (L jSKG) (L jSGv) (L (O (Q (S (K 14) jSq)) (Q (S jSq jSZ)))) (L jSJt) jSG8 (L jSGw)))))
abbrev jNk:=(B 13 jSKI (axL 13 jSA4 jSAW jSW jSAC jSAr jSAs jSo jSAh jS8 jSEm jSA6 jSp (L jSCI)))
abbrev jNl:=(B 7 (B 3 (axB 0 jSBn jSGI jSAQ) (axB 4 jSGG jSV jSA5)) (axF 7 jSAb jSAW jSw jSAi jSBe jS8 jSEm))
abbrev jNm:=(B 16 (B 8 jSEW (axF 9 jSG9 jSh jSb jSAW jSW jSAC jSe)) (axO 16 jSv jSAj jSA1 jSBH jSo jS8 jSEm jSA6 jSp jSAz jS9 jSm (L jSCm) jSBb jSf (L jSCI)))
abbrev jNn:=(B 40 (B 20 (B 10 jSKJ (B 15 (B 12 jSCx jSKK) (axD 15 jSAW jSW jSAC jSw jSe))) (B 30 (axI 20 jSv jSAk jSAl jSAm jSAn jSA2 (L jSG0) (L jSEa) jSHA jS8) (axI 30 (L jSHB) (L (P (F jSH jSZ) (F jSZ jSH))) jSEm (L jSCs) (L jSEh) jSAS (L jSJ2) jSAG (L jSCq) jSAa))) (B 60 (B 50 (axI 40 jSf jSG3 jSm (L jSCw) jSAX (L jSEb) (L jSEj) (L jSCI) (L jSCr) jSAF) (axI 50 (L (O (Q (S jSY jS5)) (Q (S jS5 jSAM)))) (L jSKL) (L jSEd) jSG5 (L jSEc) jSAo (L jSEe) (L jSEf) jSBs (L jSKM))) (B 70 (axI 60 (L jSKN) (L (O (Q (S (K 10) jSCJ)) (Q (S jSCJ (K 11))))) (L (O (Q (S jSZ jSCG)) (Q (S jSCG (K 32))))) (L jSEg) jSAt (L (O (Q (S (K 4) jS5)) (Q (S jS5 (K 6))))) (L jSCC) (L (O (Q (S (K 8) jSz)) (Q (S jSz (K 12))))) jSAA (L jSKO)) (axJ 70 (L (O (Q (S (K 2) jS5)) (Q (S jS5 (K 4))))) jSHC (L (O (Q (S (K 2) jSCH)) (Q (S jSCH (K 4))))) jSAO jSi (L jSCt) jSBr (L (O (Q (S jSZ jSE)) (Q (S jSE (K 20))))) jSG4 (L jSEl) (L jSKP)))))
abbrev jNs:=(B 32 (B 16 (B 8 jSEW (axF 9 jSGt jSV jSAI jSBG jSW jSAc jS7)) (axO 16 jSAR jSAD jSb jS4 (L (Q jSO)) jS2 jSA4 (L jSCn) jSAr jSAs jSo jSBc jSAh jSEp (L jSHD) jSGp)) (B 48 (axO 32 (L jSJl) jSBJ jSBt jSBu jSEq (L (O (Q (S jSF jSAE)) (Q (S jSAE (K 0))))) jSBI jS9 (L jSJn) jSi (L jSJp) (L (O (Q (S jSY jSAE)) (Q (S jSAE jSF)))) (L (O (Q (S jSF jSx)) (Q (S jSx jSI)))) (L jSB9) jSAF jSAO) (axP 48 jSf jSAG (L jSDu) jSAX jSAq (L jSB3) jSp jSHE jSAa jSBW jSm (L (O (Q (S (K 6) jSu)) (Q (S jSu (K 8))))) (L (O (Q (S (K 4) jSu)) (Q (S jSu (K 6))))) (L jSCm) jSBb (L jSEU) jSGg)))
abbrev jNt:=(B 21 (B 10 (B 5 jSBa (B 7 jSD5 (axB 7 jSj jSV jSW))) (axJ 10 jS7 jSAR jSAD jSb jS4 jS2 jSw jSe jSv jSAi (L jSD3))) (B 32 (axJ 21 jSBe jSEp (L jSHD) jSA3 jSBJ jSBt jSEq (L jSKR) (L jSEU) jSf jSAa) (axJ 32 jSm (L jSKS) (L jSHF) jSHE jSAA jSi (L jSCh) (L (O (Q (S (K 4) jSx)) (Q (S jSx (K 6))))) (L jSKT) (L jSGZ) (L (O (Q (S (K 8) jSx)) (Q (S jSx (K 10))))))))
abbrev jNu:=(B 27 (B 13 (B 6 jSCl (B 9 jSJh (axB 10 jSGf jSh jSAI))) (B 20 (B 16 (B 14 jSW jSGi) (axC 16 jSAD jSb jSw jSe)) (axF 20 jSv jSAj jSA1 (L jSFM) (L jSEP) jSBH jSo))) (B 41 (axM 27 jSCp jSEp (L (Q (S (K 3) jSU))) (L (O jSCV (O jSFz (Q (S (A jSM jSU) (V 11)))))) jSA3 jSBJ jSEq jSf jSp jSBI (L jSHF) jS9 jSAq jSBv) (axM 41 (L (O (Q (S (K 12) jSEr)) (Q (S jSEr jSZ)))) (L jSB9) jSAO jSAG jSBb jSm jSBo jSBK (L (O (Q (S (K 28) jSEr)) (Q (S jSEr (K 32))))) (L jSCF) jSBf (L jSCm) (L jSCg) jSAS)))
abbrev jNv:=(B 51 (B 25 (B 12 (B 6 jSCl (B 9 jSEH (axB 9 jSh jSAI jSBG))) (B 18 (B 15 (B 13 jSW jSGK) (axB 15 jSAR jSAD jSb)) (axF 18 jS4 jS2 jSw jSe jSv jSAk jSAl))) (B 38 (axL 25 jSAm jSAn jSA2 jSEp (L jSHD) jSA3 jSBJ jSBt jSBu jSEq jSBq jSAa (L jSJa)) (axL 38 (L (O (Q (S (K 2) jSS)) (Q (S jSS (K 3))))) (L (O (Q (S jSAY jSM)) (Q (S jSM jSI)))) jSBs jSAF jSAX jSAA jSm jSBK jSAO (L (O (Q (S jSZ jSAE)) (Q (S jSAE (K 20))))) jSAo jSf (L jSB5)))) (B 76 (B 63 (B 57 (azE 51 jSCk jSJg jSEV jSJ1 (O jSGC (Q jSDB)) (O (Q (S (K 12) jSAE)) jSGr)) (axE 57 (L (O (Q (S jSAY jSBF)) (Q (S jSBF jSI)))) (L jSJZ) (L jSKT) jSBI (L jSD7) (L (O (Q (S jSA jSBF)) (Q (S jSBF (K 0))))))) (axL 63 (L jSKR) (L jSKS) (L jSHF) jSHE (L jSEU) jSGO (L jSGj) (L jSCg) jSBr jSGB jSBW (L jSCB) (L (O (Q (S (K 2) jSAB)) (Q (S jSAB (K 3))))))) (B 89 (axL 76 (L jSD8) jSAt (L jSED) (L jSCu) (L jSDu) (L jSD0) jSBf (L jSJy) jSBv (L jSGa) jSGl jSAS (L (O (Q (S jSI jSM)) (Q (S jSM jSA))))) (B 95 (azE 89 (O (Q jSES) (Q (S jSS (K 2)))) jSJb jSGk jSCF jSJe jSDx) (B 98 (axB 95 jSi (L (O (Q (S jSBD jSu)) (Q (S jSu jSY)))) (L (O (Q (S (K 40) jSx)) (Q (S jSx (K 42)))))) (azC 98 (O (Q (S (K 2) jSCD)) (Q (S jSCD (K 3)))) (O (Q (S jSZ jSx)) (Q (S jSx (K 18)))) (O (Q (S jSBU jSu)) (Q (S jSu jSBD))) jSGb))))))
abbrev jN0:=(B 12 (B 6 jSGs (axB 8 jSKH jSV jSCx)) (axK 12 jSAb jSA4 jSW (L jSAV) jSAr jSAs jSo jSBc jSAh jSEt jSA6 jSp))
abbrev jN1:=(B 5 jSGX (axE 5 jSA5 jSAb jSw jSAi jSBe jSEt))
abbrev jN2:=(axN 0 jSBn jSBY jSn jSAZ jSj jSb jSW (L jSAV) jSe jSv jSAj jSA1 jSBH jSEt jSA6)
abbrev jN3:=(B 101 (B 50 (B 25 (B 12 (B 6 jSCl (axB 8 jSEH jSh jSCx)) (axL 12 jSAb jSBM jSAW jSW (L jSAV) jSw jSe jSv jSAk jSAl jSAm jSAn jSA2)) (B 37 (axK 25 jSEt jSAo jSm jSAF jSAa (L jSCj) (L jSKO) jSf jSAt jSBK (L (O (Q (S (K 40) jSE)) (Q (S jSE (K 44))))) (L jSCF)) (B 43 (axE 37 jSAA (L (O (Q (S (K 62) jSy)) (Q (S jSy (K 64))))) (L jSGv) (L (O (Q (S (K 84) jSE)) (Q (S jSE (K 88))))) (L jSGw) (L (O (Q (S (K 104) jSE)) (Q (S jSE (K 108)))))) (azF 43 jSJv (O (Q (S (K 126) jSy)) (Q (S jSy (K 128)))) (O (Q (S (K 96) (V 7))) (Q (S (V 7) (K 112)))) (O (Q (S (K 148) jSE)) (Q (S jSE (K 152)))) (O (Q (S (K 112) (V 7))) (Q (S (V 7) (K 128)))) (O (Q (S (K 168) jSE)) (Q (S jSE (K 172)))) (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 144)))))))) (B 75 (B 62 (azK 50 (O (Q (S (K 190) jSy)) (Q (S jSy (K 192)))) (O (Q (S (K 144) (V 7))) (Q (S (V 7) (K 160)))) (O (Q (S (K 212) jSE)) (Q (S jSE (K 216)))) (O (Q (S (K 160) (V 7))) (Q (S (V 7) (K 176)))) (O (Q (S (K 232) jSE)) (Q (S jSE (K 236)))) (O (Q (S (K 176) (V 7))) (Q (S (V 7) (K 192)))) (O (Q (S (K 254) jSy)) (Q (S jSy (K 256)))) (O (Q (S (K 192) (V 7))) (Q (S (V 7) (K 208)))) (O (Q (S (K 276) jSE)) (Q (S jSE (K 280)))) (O (Q (S (K 208) (V 7))) (Q (S (V 7) (K 224)))) (O (Q (S (K 296) jSE)) (Q (S jSE (K 300)))) (O (Q (S (K 224) (V 7))) (Q (S (V 7) (K 240))))) (azL 62 (O (Q (S (K 318) jSy)) (Q (S jSy (K 320)))) (O (Q (S (K 240) (V 7))) (Q (S (V 7) (K 256)))) (O (Q (S (K 340) jSE)) (Q (S jSE (K 344)))) (O (Q (S (K 256) (V 7))) (Q (S (V 7) (K 272)))) (O (Q (S (K 360) jSE)) (Q (S jSE (K 364)))) (O (Q (S (K 272) (V 7))) (Q (S (V 7) (K 288)))) (O (Q (S (K 382) jSy)) (Q (S jSy (K 384)))) (O (Q (S (K 288) (V 7))) (Q (S (V 7) (K 304)))) (O (Q (S (K 404) jSE)) (Q (S jSE (K 408)))) (O (Q (S (K 304) (V 7))) (Q (S (V 7) (K 320)))) (O (Q (S (K 424) jSE)) (Q (S jSE (K 428)))) (O (Q (S (K 320) (V 7))) (Q (S (V 7) (K 336)))) (O (Q (S (K 446) jSy)) (Q (S jSy (K 448)))))) (B 88 (B 81 (azE 75 (O (Q (S (K 336) (V 7))) (Q (S (V 7) (K 352)))) (O (Q (S (K 468) jSE)) (Q (S jSE (K 472)))) (O (Q (S (K 352) (V 7))) (Q (S (V 7) (K 368)))) (O (Q (S (K 488) jSE)) (Q (S jSE (K 492)))) (O (Q (S (K 368) (V 7))) (Q (S (V 7) (K 384)))) jSEE) (B 84 (axB 81 (L jSCw) jSAX (L (O (Q (S (K 64) jSE)) (Q (S jSE (K 68)))))) (azC 84 (O (Q (S (K 128) jSE)) (Q (S jSE (K 132)))) (O (Q (S (K 192) jSE)) (Q (S jSE (K 196)))) (O (Q (S (K 256) jSE)) (Q (S jSE (K 260)))) jSCC))) (B 94 (axE 88 (L (O (Q (S jSF jSB)) (Q (S jSB jSAY)))) jSGe (L (O (Q (S (N (K 9)) jSB)) (Q (S jSB jSY)))) jSGc (L (O (Q (S (K 62) jSD)) (Q (S jSD (K 64))))) (L (O (Q (S (K 94) jSD)) (Q (S jSD (K 96)))))) (azF 94 (O (Q (S (K 126) jSD)) (Q (S jSD (K 128)))) (O (Q (S (K 158) jSD)) (Q (S jSD (K 160)))) (O (Q (S (K 190) jSD)) (Q (S jSD (K 192)))) (O (Q (S (K 222) jSD)) (Q (S jSD (K 224)))) (O (Q (S (K 254) jSD)) (Q (S jSD (K 256)))) (O (Q (S (K 384) (V 7))) (Q (S (V 7) (K 400)))) (O (Q (S (K 532) jSE)) (Q (S jSE (K 536))))))))) (B 151 (B 126 (B 113 (azK 101 (O (Q (S (K 400) (V 7))) (Q (S (V 7) (K 416)))) (O (Q (S (K 552) jSE)) (Q (S jSE (K 556)))) (O (Q (S (K 416) (V 7))) (Q (S (V 7) (K 432)))) (O (Q (S (K 286) jSD)) (Q (S jSD (K 288)))) (O (Q (S (K 432) (V 7))) (Q (S (V 7) (K 448)))) (O (Q (S (K 596) jSE)) (Q (S jSE (K 600)))) (O (Q (S (K 448) (V 7))) (Q (S (V 7) (K 464)))) (O (Q (S (K 616) jSE)) (Q (S jSE (K 620)))) (O (Q (S (K 464) (V 7))) (Q (S (V 7) (K 480)))) (O (Q (S (K 318) jSD)) (Q (S jSD (K 320)))) (O (Q (S (K 480) (V 7))) (Q (S (V 7) (K 496)))) (O (Q (S (K 660) jSE)) (Q (S jSE (K 664))))) (azL 113 (O (Q (S (K 496) (V 7))) (Q (S (V 7) (K 512)))) (O (Q (S (K 680) jSE)) (Q (S jSE (K 684)))) (O (Q (S (K 512) (V 7))) (Q (S (V 7) (K 528)))) (O (Q (S (K 350) jSD)) (Q (S jSD (K 352)))) (O (Q (S (K 528) (V 7))) (Q (S (V 7) (K 544)))) (O (Q (S (K 724) jSE)) (Q (S jSE (K 728)))) (O (Q (S (K 544) (V 7))) (Q (S (V 7) (K 560)))) (O (Q (S (K 744) jSE)) (Q (S jSE (K 748)))) (O (Q (S (K 560) (V 7))) (Q (S (V 7) (K 576)))) (O (Q (S (K 382) jSD)) (Q (S jSD (K 384)))) (O (Q (S (K 576) (V 7))) (Q (S (V 7) (K 592)))) (O (Q (S (K 788) jSE)) (Q (S jSE (K 792)))) (O (Q (S (K 592) (V 7))) (Q (S (V 7) (K 608)))))) (B 138 (azK 126 (O (Q (S (K 808) jSE)) (Q (S jSE (K 812)))) (O (Q (S (K 608) (V 7))) (Q (S (V 7) (K 624)))) (O (Q (S (K 414) jSD)) (Q (S jSD (K 416)))) (O (Q (S (K 624) (V 7))) (Q (S (V 7) (K 640)))) (O (Q (S (K 852) jSE)) (Q (S jSE (K 856)))) (O (Q (S (K 640) (V 7))) (Q (S (V 7) (K 656)))) (O (Q (S (K 872) jSE)) (Q (S jSE (K 876)))) (O (Q (S (K 656) (V 7))) (Q (S (V 7) (K 672)))) (O (Q (S (K 446) jSD)) (Q (S jSD (K 448)))) (O (Q (S (K 672) (V 7))) (Q (S (V 7) (K 688)))) (O (Q (S (K 916) jSE)) (Q (S jSE (K 920)))) (O (Q (S (K 688) (V 7))) (Q (S (V 7) (K 704))))) (B 144 (axE 138 jSAS jSBs (L (O (Q (S jSBD jSB)) (Q (S jSB (N (K 9)))))) (L jSJu) (L (O (Q (S (N (K 26)) jSB)) (Q (S jSB (N (K 25)))))) (L (O (Q (S (K 72) jSD)) (Q (S jSD (K 74)))))) (azF 144 (O (Q (S (N (K 42)) jSB)) (Q (S jSB (N (K 41))))) (O (Q (S (K 104) jSD)) (Q (S jSD (K 106)))) (O (Q (S (N (K 58)) jSB)) (Q (S jSB (N (K 57))))) (O (Q (S (K 136) jSD)) (Q (S jSD (K 138)))) (O (Q (S (N (K 74)) jSB)) (Q (S jSB (N (K 73))))) (O (Q (S (K 168) jSD)) (Q (S jSD (K 170)))) (O (Q (S (N (K 90)) jSB)) (Q (S jSB (N (K 89))))))))) (B 176 (B 163 (azK 151 (O (Q (S (K 200) jSD)) (Q (S jSD (K 202)))) (O (Q (S (N (K 106)) jSB)) (Q (S jSB (N (K 105))))) (O (Q (S (K 232) jSD)) (Q (S jSD (K 234)))) (O (Q (S (N (K 122)) jSB)) (Q (S jSB (N (K 121))))) (O (Q (S (K 264) jSD)) (Q (S jSD (K 266)))) (O (Q (S (N (K 138)) jSB)) (Q (S jSB (N (K 137))))) (O (Q (S (K 296) jSD)) (Q (S jSD (K 298)))) (O (Q (S (N (K 154)) jSB)) (Q (S jSB (N (K 153))))) (O (Q (S (K 328) jSD)) (Q (S jSD (K 330)))) (O (Q (S (N (K 170)) jSB)) (Q (S jSB (N (K 169))))) (O (Q (S jSB6 jSB)) (Q (S jSB (N (K 19))))) (O (Q (S (N (K 25)) jSB)) (Q (S jSB (N (K 24)))))) (azL 163 (O (Q (S (N (K 36)) jSB)) (Q (S jSB (N (K 35))))) (O (Q (S (N (K 41)) jSB)) (Q (S jSB (N (K 40))))) (O (Q (S (N (K 52)) jSB)) (Q (S jSB (N (K 51))))) (O (Q (S (N (K 57)) jSB)) (Q (S jSB (N (K 56))))) (O (Q (S (N (K 68)) jSB)) (Q (S jSB (N (K 67))))) (O (Q (S (N (K 73)) jSB)) (Q (S jSB (N (K 72))))) (O (Q (S (N (K 84)) jSB)) (Q (S jSB (N (K 83))))) (O (Q (S (N (K 89)) jSB)) (Q (S jSB (N (K 88))))) (O (Q (S (N (K 100)) jSB)) (Q (S jSB (N (K 99))))) (O (Q (S (N (K 105)) jSB)) (Q (S jSB (N (K 104))))) (O (Q (S jSAY jSAB)) (Q (S jSAB jSI))) (O (Q (S (K 6) jS1)) (Q (S jS1 (K 7)))) (O (Q (S (N (K 19)) jSB)) (Q (S jSB (N (K 18))))))) (B 189 (B 182 (azE 176 (O (Q (S (N (K 24)) jSB)) (Q (S jSB (N (K 23))))) (O (Q (S (N (K 35)) jSB)) (Q (S jSB (N (K 34))))) (O (Q (S (N (K 40)) jSB)) (Q (S jSB (N (K 39))))) (O (Q (S (N (K 51)) jSB)) (Q (S jSB (N (K 50))))) (O (Q (S (N (K 56)) jSB)) (Q (S jSB (N (K 55))))) (O (Q (S jSF jSAB)) (Q (S jSAB jSAY)))) (axF 182 (L (O (Q (S jSY jSB)) (Q (S jSB (N (K 7)))))) (L jSKP) (L (O (Q (S (K 3) jS1)) (Q (S jS1 (K 4))))) (L jSJw) (L (O (Q (S (K 52) jSD)) (Q (S jSD (K 54))))) (L (O (Q (S (K 84) jSD)) (Q (S jSD (K 86))))) jSi)) (B 195 (axE 189 (L jSJz) (L (O (Q (S (N (K 31)) jSB)) (Q (S jSB (N (K 30)))))) (L (O (Q (S (N (K 47)) jSB)) (Q (S jSB (N (K 46)))))) (L (O (Q (S (N (K 63)) jSB)) (Q (S jSB (N (K 62)))))) jSBq (L jSCk)) (azF 195 jSJ0 (O (Q (S (K 18) jSR)) (Q (S jSR (K 19)))) (O (Q (S (K 29) jSR)) (Q (S jSR (K 30)))) (O (Q (S (K 34) jSR)) (Q (S jSR (K 35)))) (O (Q (S (K 45) jSR)) (Q (S jSR (K 46)))) (O (Q (S (K 50) jSR)) (Q (S jSR (K 51)))) jSCu))))))
end
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev nG:=Proof.sum 12 2
abbrev nI:=Proof.sum 12 3
abbrev nK:=Proof.sum 13 5
abbrev nM:=Proof.sum 12 4
abbrev nP:=Proof.sum 13 6
abbrev nS:=jI 399113
abbrev nT:=jI 263816
abbrev nW:=jI 1669
abbrev nZ:=jI 2436
abbrev nAA:=jI 1209877
abbrev nAD:=jI 395017
abbrev nAE:=jI 1074709
abbrev nAF:=jI 1209878
abbrev nAI:=jI 1209879
abbrev nAJ:=jI 1476117
abbrev nAK:=jI 263817
abbrev nAM:=jI 1611287
abbrev nAN:=jI 1205781
abbrev nAO:=jI 1881625
abbrev nAP:=jI 1746457
abbrev nAR:=jI 1340951
abbrev nAS:=jI 1345046
abbrev nAT:=jI 1476120
abbrev nAU:=jI 263432
abbrev nAV:=jI 1471891
abbrev nAW:=jI 2016790
abbrev nAY:=jI 1476118
abbrev nAZ:=jI 1476121
abbrev nAa:=jI 1611290
abbrev nAd:=jI 263815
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
abbrev nAr:=jI 939540
abbrev nAs:=Proof.sum 14 5
abbrev nAt:=jI 1201551
abbrev nAu:=jI 1345047
abbrev nAv:=jI 1476119
abbrev nAw:=jI 1480218
abbrev nAx:=jI 1615381
abbrev nAy:=jI 1615385
abbrev nA2:=jI 263814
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
abbrev nBa:=jI 1209876
abbrev nBb:=jI 1340947
abbrev nBc:=jI 1340950
abbrev nBd:=jI 1471890
abbrev nBe:=jI 1476122
abbrev nBf:=jI 1480215
abbrev nBg:=jI 1607190
abbrev nBh:=jI 1746455
abbrev nBi:=jI 2016791
abbrev nBp:=jI 533901
abbrev nBq:=jI 804372
abbrev nBr:=jI 939542
abbrev nBs:=Proof.sum 14 6
abbrev nBt:=jI 1070614
abbrev nBu:=jI 1205782
abbrev nBv:=jI 1345043
abbrev nBx:=jI 1607316
abbrev nBy:=jI 1611289
abbrev nBz:=jI 1615384
abbrev nB0:=jI 1668
abbrev nB1:=jI 1750553
abbrev nCB:=jI 1201554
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
abbrev nCR:=jI 263944
abbrev nCS:=jI 263945
abbrev nCX:=jI 1062287
abbrev nCY:=jI 1074707
abbrev nCZ:=jI 1074710
abbrev nCa:=jI 1201552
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
abbrev nCt:=jI 394636
abbrev nCu:=jI 394637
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
abbrev nDP:=jI 263045
abbrev nDR:=jI 263563
abbrev nDS:=jI 263818
abbrev nDT:=jI 263946
abbrev nDX:=jI 394763
abbrev nDY:=jI 398985
abbrev nDh:=jI 939411
abbrev nDi:=jI 1201553
abbrev nDj:=jI 1201555
abbrev nDk:=jI 1205779
abbrev nDm:=jI 1336850
abbrev nDn:=jI 1340949
abbrev nDp:=jI 1443351
abbrev nDq:=jI 1467796
abbrev nDr:=jI 1472018
abbrev nDs:=jI 1472023
abbrev nDt:=jI 1472026
abbrev nDu:=jI 1615386
abbrev nDv:=jI 1615387
abbrev nDw:=jI 1738133
abbrev nDx:=jI 1742356
abbrev nDz:=jI 1746454
abbrev nD1:=jI 1877522
abbrev nD2:=jI 1877526
abbrev nD3:=jI 1877527
abbrev nD4:=jI 1881621
abbrev nD7:=jI 2012696
abbrev nD8:=jI 2012697
abbrev nEI:=jI 394887
abbrev nEJ:=jI 394890
abbrev nEL:=jI 804373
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
abbrev nEZ:=jI 1340954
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
abbrev nEs:=jI 1881620
abbrev nEu:=jI 2012694
abbrev nEw:=jI 2020887
abbrev nEx:=jI 2020889
abbrev nEz:=jI 2147864
abbrev nE2:=jI 2283034
abbrev nE3:=jI 2291224
abbrev nE9:=jI 263302
abbrev nFF:=jI 398986
abbrev nFH:=jI 787984
abbrev nFI:=jI 787987
abbrev nFJ:=jI 787988
abbrev nFK:=jI 787989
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
abbrev nFa:=jI 132742
abbrev nFb:=jI 1336721
abbrev nFd:=jI 1340820
abbrev nFe:=jI 1467794
abbrev nFf:=jI 1471887
abbrev nFg:=jI 1472022
abbrev nFh:=jI 1472143
abbrev nFk:=jI 1475990
abbrev nFl:=jI 1476115
abbrev nFn:=jI 1602838
abbrev nFo:=jI 1606802
abbrev nFp:=jI 1607058
abbrev nFq:=jI 1607059
abbrev nFr:=jI 1607188
abbrev nFs:=jI 1607192
abbrev nFt:=jI 1611154
abbrev nFu:=jI 1742360
abbrev nFv:=jI 1746459
abbrev nFx:=jI 2004372
abbrev nFy:=jI 2012692
abbrev nF9:=jI 2418200
abbrev nGO:=jI 394255
abbrev nGP:=jI 394380
abbrev nGU:=jI 529804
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
abbrev nGr:=jI 1209624
abbrev nGs:=jI 1209882
abbrev nGt:=jI 1312277
abbrev nGu:=jI 1312279
abbrev nGw:=jI 1336466
abbrev nGx:=jI 1336720
abbrev nGy:=jI 1336723
abbrev nG1:=jI 1340819
abbrev nG2:=jI 1340823
abbrev nG3:=jI 1340953
abbrev nG4:=jI 1344918
abbrev nG5:=jI 1467922
abbrev nG6:=jI 1475730
abbrev nG7:=jI 1476114
abbrev nHA:=jI 1479961
abbrev nHB:=jI 1574422
abbrev nHC:=jI 1606799
abbrev nHD:=jI 1606934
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
abbrev nHT:=jI 1881370
abbrev nHW:=jI 1885721
abbrev nHY:=jI 2012180
abbrev nHb:=jI 2151961
abbrev nHd:=jI 2156055
abbrev nHg:=jI 2287122
abbrev nHh:=jI 2287129
abbrev nHv:=jI 263564
abbrev nIB:=jI 395018
abbrev nIC:=jI 398475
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
abbrev nJO:=jI 1611153
abbrev nJP:=jI 1611160
abbrev nJQ:=jI 1611284
abbrev nJS:=jI 1615129
abbrev nJU:=jI 1742225
abbrev nJV:=jI 1742226
abbrev nJW:=jI 1742231
abbrev nJX:=jI 1742359
abbrev nJY:=jI 1742362
abbrev nJZ:=jI 1746323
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
abbrev nJt:=jI 2151962
abbrev nJv:=jI 2279058
abbrev nJx:=jI 2287126
abbrev nJz:=jI 2291227
abbrev nKA:=jI 263304
abbrev nKC:=jI 263562
abbrev nKD:=jI 264072
abbrev nKa:=jI 394638
abbrev nKb:=jI 394889
abbrev nKe:=jI 398731
abbrev nKf:=jI 398859
abbrev nKg:=jI 399114
abbrev nKq:=jI 525831
abbrev nKr:=jI 529805
abbrev nKs:=jI 529931
abbrev nKt:=jI 533644
abbrev nKu:=jI 533899
abbrev nKv:=jI 533903
abbrev nKw:=jI 534031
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
abbrev nLI:=jI 1074712
abbrev nLJ:=jI 1181204
abbrev nLK:=jI 1181209
abbrev nLL:=jI 1197458
abbrev nLM:=jI 1201294
abbrev nLN:=jI 1201681
abbrev nLO:=jI 1201687
abbrev nLQ:=jI 1201813
abbrev nLR:=jI 1205527
abbrev nLS:=jI 1205645
abbrev nLT:=jI 1205649
abbrev nLU:=jI 1205650
abbrev nLV:=jI 1209489
abbrev nLW:=jI 1209874
abbrev nLX:=jI 1312025
abbrev nLY:=jI 1312281
abbrev nLa:=jI 1336465
abbrev nLb:=jI 1336856
abbrev nLc:=jI 1336858
abbrev nLe:=jI 1340561
abbrev nLg:=jI 1340814
abbrev nLh:=jI 1340815
abbrev nLi:=jI 1340817
abbrev nLj:=jI 1340946
abbrev nLk:=jI 1341070
abbrev nLm:=jI 1344915
abbrev nLn:=jI 1345040
abbrev nLp:=jI 1443350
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
abbrev nL4:=jI 1606807
abbrev nL5:=jI 1607186
abbrev nL9:=jI 1611031
abbrev nMA:=jI 1611159
abbrev nMB:=jI 1611410
abbrev nMD:=jI 1615379
abbrev nME:=jI 1734036
abbrev nMF:=jI 1734038
abbrev nMG:=jI 1738135
abbrev nMI:=jI 1742100
abbrev nMJ:=jI 1742104
abbrev nMK:=jI 1742228
abbrev nML:=jI 1742354
abbrev nMM:=jI 1742358
abbrev nMO:=jI 1746069
abbrev nMP:=jI 1746200
abbrev nMQ:=jI 1746451
abbrev nMR:=jI 1750297
abbrev nMS:=jI 1750298
abbrev nMU:=jI 1873302
abbrev nMV:=jI 1877014
abbrev nMW:=jI 1877396
abbrev nMY:=jI 1877401
abbrev nMa:=jI 1881369
abbrev nMb:=jI 1885464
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
abbrev nMp:=jI 2143635
abbrev nMq:=jI 2147349
abbrev nMr:=jI 2147861
abbrev nMs:=jI 2151958
abbrev nMt:=jI 2156057
abbrev nMx:=jI 2278804
abbrev nMy:=jI 2278933
abbrev nMz:=jI 2282646
abbrev nM0:=jI 2282903
abbrev nM1:=jI 2283032
abbrev nM4:=jI 2287124
abbrev nM5:=jI 2287127
abbrev nM6:=jI 2287130
abbrev nM7:=jI 2291225
abbrev nNG:=jI 2422295
abbrev nNS:=jI 2557465
abbrev nNZ:=jI 263303
abbrev nNb:=jI 263307
abbrev nNe:=jI 2692632
abbrev nN6:=jI 398217
abbrev nN9:=jI 398733
abbrev nOA:=jI 398862
abbrev nOB:=jI 398984
abbrev nON:=jI 525582
abbrev nOO:=jI 525704
abbrev nOQ:=jI 525840
abbrev nOR:=jI 525961
abbrev nOU:=jI 529547
abbrev nOW:=jI 534284
abbrev nOX:=jI 534286
abbrev nOZ:=jI 656781
abbrev nOa:=jI 656916
abbrev nOb:=jI 656917
abbrev nOd:=jI 668944
abbrev nOe:=jI 669197
abbrev nOf:=jI 787858
abbrev nOg:=jI 787990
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
abbrev nOu:=jI 1074455
abbrev nOv:=jI 1074456
abbrev nOw:=jI 1181074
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
abbrev nPD:=jI 1209488
abbrev nPE:=jI 1209744
abbrev nPF:=jI 1209745
abbrev nPG:=jI 1209747
abbrev nPH:=jI 1210001
abbrev nPI:=jI 1312274
abbrev nPJ:=jI 1328528
abbrev nPL:=jI 1336463
abbrev nPM:=jI 1336719
abbrev nPP:=jI 1340944
abbrev nPR:=jI 1344785
abbrev nPS:=jI 1344794
abbrev nPT:=jI 1344916
abbrev nPU:=jI 1443355
abbrev nPV:=jI 1463700
abbrev nPW:=jI 1467540
abbrev nPX:=jI 1471638
abbrev nPZ:=jI 1471888
abbrev nPb:=jI 1475731
abbrev nPc:=jI 1475863
abbrev nPf:=jI 1480211
abbrev nPg:=jI 1602701
abbrev nPi:=jI 1603092
abbrev nPj:=jI 1603093
abbrev nPl:=jI 1606801
abbrev nPn:=jI 1606936
abbrev nPo:=jI 1606937
abbrev nPp:=jI 1607054
abbrev nPq:=jI 1607056
abbrev nPr:=jI 1607061
abbrev nPt:=jI 1607310
abbrev nPw:=jI 1611033
abbrev nPx:=jI 1611034
abbrev nPy:=jI 1611158
abbrev nPz:=jI 1615122
abbrev nP0:=jI 1615252
abbrev nP1:=jI 1615253
abbrev nP2:=jI 1705364
abbrev nP3:=jI 1705493
abbrev nP4:=jI 1705494
abbrev nP7:=jI 1738128
abbrev nP8:=jI 1738258
abbrev nP9:=jI 1738261
abbrev nQA:=jI 1738262
abbrev nQB:=jI 1742106
abbrev nQC:=jI 1742229
abbrev nQD:=jI 1742361
abbrev nQE:=jI 1742479
abbrev nQF:=jI 1742482
abbrev nQH:=jI 1746066
abbrev nQI:=jI 1746072
abbrev nQJ:=jI 1746203
abbrev nQL:=jI 1750294
abbrev nQM:=jI 1750416
abbrev nQN:=jI 1750424
abbrev nQR:=jI 1869206
abbrev nQS:=jI 1873303
abbrev nQT:=jI 1873433
abbrev nQU:=jI 1877011
abbrev nQW:=jI 1877394
abbrev nQX:=jI 1877528
abbrev nQZ:=jI 1881109
abbrev nQa:=jI 1881489
abbrev nQb:=jI 1881494
abbrev nQc:=jI 1881627
abbrev nQd:=jI 1885466
abbrev nQg:=jI 2000279
abbrev nQh:=jI 2004118
abbrev nQi:=jI 2004499
abbrev nQj:=jI 2008468
abbrev nQk:=jI 2008598
abbrev nQl:=jI 2008719
abbrev nQn:=jI 2012438
abbrev nQo:=jI 2012690
abbrev nQq:=jI 2016537
abbrev nQs:=jI 2020890
abbrev nQt:=jI 2143254
abbrev nQv:=jI 2151705
abbrev nQw:=jI 2151954
abbrev nQx:=jI 2151959
abbrev nQy:=jI 2151960
abbrev nQ2:=jI 2155927
abbrev nQ4:=jI 2156054
abbrev nQ5:=jI 2156056
abbrev nQ6:=jI 2156060
abbrev nRB:=jI 2270744
abbrev nRC:=jI 2274454
abbrev nRG:=jI 2282902
abbrev nRH:=jI 2283029
abbrev nRI:=jI 2283031
abbrev nRL:=jI 2286996
abbrev nRN:=jI 2291226
abbrev nRT:=jI 2409875
abbrev nRV:=jI 2413719
abbrev nRW:=jI 2413973
abbrev nRa:=jI 2422036
abbrev nRb:=jI 2422296
abbrev nRc:=jI 2422297
abbrev nRd:=jI 2491930
abbrev nRu:=jI 2823704
