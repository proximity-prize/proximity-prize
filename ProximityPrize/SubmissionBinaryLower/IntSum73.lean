import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ugQ
open Int.Internal.Linear
open Lean (RArray)
abbrev A4w:ℤ:=4503599627370496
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
--AG_BIN6_FASTPEEL73_V3
inductive Proof where
 | step (i:Nat) (l r:Proof)
 | sum (bits n k:Nat)
 | c (h k:Nat)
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
 | .c h k=>over (CRW (uqs initial g) (11+(h>>>17)+1) (h % 128) (GBf 11 h k))
 | .step i p q=>valid initial (follow g i false) p && valid initial (follow g i true) q
theorem impossible {c:Context} {initial g:AZV} (h₀:known c initial)
 (t:Proof) (h:known c g) (check:valid initial g t):False:=by
 induction t generalizing g with
 | sum b n k=>
   exact AKg (nonpos (u1y h₀ h) b n k) check
 | c h k=>
   exact AKg (nonpos (u1y h₀ h) _ _ _) check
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
theorem OkI (c:Context) (t:RArray Lh) (p:Proof)
 (h:present c t) (cert:valid t.get t.get p):False:=
 impossible (load h) p (load h) cert
end ProximityPrize.SubmissionBinaryLower.ugQ

namespace ProximityPrize.SubmissionBinaryLower.FastSum73
open Int.Internal.Linear
open Lean (RArray)
open ugQ (Code Lh Proof Can seen present encode atom coeff inc diff mul row extract combine AKg over BDq A4w)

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

noncomputable def APR (e:Expr):N3:=
  @Expr.rec (fun _=>N3)
    (fun k=>@Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩)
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

def Bjq (p neg r:Nat):Bool:=
  Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add r p) (Nat.add neg 4503599627370495)

noncomputable def Dae (init cur:RArray AA2) (b mask:Nat):
    Nat→Nat→Nat→Nat→Nat→Bool:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Bool)
    (fun _ p neg r=>Bjq p neg r)
    (fun _ ih rem p neg r=>
      let a:=Nat.shiftRight (Nat.land rem mask) 11
      let s:=Nat.beq (Nat.land rem 1) 1
      let idx:=Nat.land (Nat.shiftRight rem 1) 511
      let ef:=AcZ (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land rem 1024) 0) init cur) idx
      @AKO.casesOn (fun _=>Bool) (BSD s ef) fun vn vm vr=>
        @Bool.casesOn (fun _=>Bool) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

def A4C (v:AKO):Code:=
  ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩

theorem DPC (p n r:Nat):
    A4C (BTp p n r)=⟨(p:Int) -(n:Int),(r:Int)⟩:=by
  unfold BTp A4C
  by_cases h:n≤p
  · rw [Nat.ble_eq.mpr h];simp;omega
  · have hb:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw [hb];simp;omega

def Ae3 (c:Context):AA2→Prop
  | .atom v=>Can c (A4C v)
  | .alt l r=>Ae3 c l∨Ae3 c r
  | .both l r=>Ae3 c l∧Ae3 c r

def Ad5 (c:Context):RArray AA2→Prop
  | .leaf ef=>Ae3 c ef
  | .branch _ l r=>Ad5 c l∧Ad5 c r

theorem Ia6 (k:Int):APR (.num k)=
    @Int.casesOn (fun _=>N3) k (fun m=>⟨m,0,m⟩) (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩):=rfl
theorem Ia8 (i:Nat):APR (.var i)=⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩:=rfl
theorem Ia4 (a b:Expr):APR (.add a b)=
    @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>
      @N3.casesOn (fun _=>N3) (APR b) fun bp bn br=>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩):=rfl
theorem Ia7 (a b:Expr):APR (.sub a b)=
    @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>
      @N3.casesOn (fun _=>N3) (APR b) fun bp bn br=>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩):=rfl
theorem Ia5 (a:Expr):APR (.neg a)=
    @N3.casesOn (fun _=>N3) (APR a) (fun ap an ar=>⟨an,ap,ar⟩):=rfl
theorem Iaq (k:Int) (a:Expr):APR (.mulL k a)=
    @Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl
theorem Iar (a:Expr) (k:Int):APR (.mulR a k)=
    @Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m ap,Nat.mul m an,Nat.mul m ar⟩)
      (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) (APR a) fun ap an ar=>⟨Nat.mul m' an,Nat.mul m' ap,Nat.mul m' ar⟩):=rfl

theorem A5Y:∀ (e:Expr),
    ((APR e).p:Int) -((APR e).n:Int)=(encode e).val∧((APR e).r:Int)=(encode e).rad
  | .num k=>by
    rw [Ia6]
    cases k with
    | ofNat m=>simp [encode,atom]
    | negSucc m=>
      simp only [encode,atom,Nat.cast_zero,zero_sub]
      rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
      exact ⟨by push_cast;ring,by push_cast;ring⟩
  | .var i=>by
    rw [Ia8]
    simp only [encode,coeff,Nat.cast_zero,sub_zero]
    refine ⟨?_,rfl⟩
    change ((1<<<(52*(i+1)):Nat):Int)=A4w ^ (i+1)
    rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,pow_mul]
    norm_num [A4w]
  | .add a b=>by
    have ha:=A5Y a;have hb:=A5Y b
    rw [Ia4]
    cases h1:APR a;cases h2:APR b
    rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
    simp only [encode,inc,Nat.add_eq,Nat.cast_add]
    exact ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  | .sub a b=>by
    have ha:=A5Y a;have hb:=A5Y b
    rw [Ia7]
    cases h1:APR a;cases h2:APR b
    rw [h1] at ha;rw [h2] at hb;dsimp only at ha hb ⊢
    simp only [encode,diff,Nat.add_eq,Nat.cast_add]
    exact ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  | .neg a=>by
    have ha:=A5Y a
    rw [Ia5]
    cases h1:APR a;rw [h1] at ha;dsimp only at ha ⊢
    simp only [encode,mul,abs_neg,abs_one,one_mul,neg_one_mul]
    exact ⟨by linarith [ha.1],ha.2⟩
  | .mulL k a=>by
    have ha:=A5Y a
    rw [Iaq]
    cases h1:APR a;rw [h1] at ha;dsimp only at ha
    cases k with
    | ofNat m=>
      dsimp only
      simp only [encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
      exact ⟨by rw [← ha.1];ring,by rw [← ha.2]⟩
    | negSucc m=>
      dsimp only
      simp only [encode,mul,Nat.mul_eq,Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
      exact ⟨by rw [← ha.1];push_cast;ring,by rw [← ha.2];push_cast;ring⟩
  | .mulR a k=>by
    have ha:=A5Y a
    rw [Iar]
    cases h1:APR a;rw [h1] at ha;dsimp only at ha
    cases k with
    | ofNat m=>
      dsimp only
      simp only [encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
      exact ⟨by rw [← ha.1];ring,by rw [← ha.2]⟩
    | negSucc m=>
      dsimp only
      simp only [encode,mul,Nat.mul_eq,Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
      exact ⟨by rw [← ha.1];push_cast;ring,by rw [← ha.2];push_cast;ring⟩

theorem BrW {c:Context}:∀ {f:Lh},seen c f→Ae3 c (DD3 f)
  | .le a b,h=>by
    have ha:=A5Y a;have hb:=A5Y b
    have hex:Can c (row (.le a b)):=extract h false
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
        simp only [row,diff,Nat.add_eq,Nat.cast_add]
        congr 1<;>linarith [ha.1,hb.1,ha.2,hb.2]
  | .lt a b,h=>by
    have ha:=A5Y a;have hb:=A5Y b
    have hex:Can c (row (.lt a b)):=extract h false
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
        simp only [row,diff,inc,atom,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
        congr 1
        · linarith [ha.1,hb.1]
        · have: |(1:Int)| =1:=by decide
          linarith [ha.2,hb.2,this]
  | .alt l r,h=>h.imp BrW BrW
  | .both l r,h=>⟨BrW h.1,BrW h.2⟩

theorem CCe {c:Context}:∀ {t:RArray Lh},present c t→Ad5 c (CCx t)
  | .leaf _,h=>BrW h
  | .branch _ _ _,h=>⟨CCe h.1,CCe h.2⟩

theorem CWN {c:Context}:∀ {t:RArray AA2},Ad5 c t→∀ i,Ae3 c (Biw t i)
  | .leaf _,h,_=>h
  | .branch mid _ _,h,i=>by
    change Ae3 c (@Bool.casesOn (fun _=>AA2) (Nat.blt i mid) (Biw _ i) (Biw _ i))
    cases Nat.blt i mid
    · exact CWN h.2 i
    · exact CWN h.1 i

theorem BmE {c:Context} {t:RArray AA2} (h:Ad5 c t) (i:Nat):
    Ae3 c (AcZ t i):=by
  have heq:AcZ t i=Biw t i:=by cases i<;>rfl
  rw [heq];exact CWN h i

theorem BTf {c:Context}:∀ {t:RArray AA2},Ad5 c t→∀ i {v},
    Ae3 c v→Ad5 c (A1I t i v)
  | .leaf _,_,_,_,hv=>hv
  | .branch mid _ _,h,i,v,hv=>by
    change Ad5 c (@Bool.casesOn (fun _=>RArray AA2) (Nat.blt i mid)
      (.branch mid _ (A1I _ i v)) (.branch mid (A1I _ i v) _))
    cases Nat.blt i mid
    · exact ⟨h.1,BTf h.2 i hv⟩
    · exact ⟨BTf h.1 i hv,h.2⟩

theorem DO7 {c:Context}:∀ {ef:AA2},Ae3 c ef→
    Ae3 c (A4v false ef)∨Ae3 c (A4v true ef)
  | .atom _,h=>Or.inl h
  | .alt _ _,h=>h
  | .both _ _,h=>Or.inl h

theorem DO8 {c:Context}:∀ {ef:AA2},Ae3 c ef→∀ s,
    Can c (A4C (BSD s ef))
  | .atom _,h,_=>h
  | .alt _ _,_,_=>BDq c
  | .both l r,h,s=>by
    cases s with
    | false=>
      cases l with
      | atom v=>exact h.1
      | alt _ _=>exact BDq c
      | both _ _=>exact BDq c
    | true=>
      cases r with
      | atom v=>exact h.2
      | alt _ _=>exact BDq c
      | both _ _=>exact BDq c

theorem CcW {c:Context} {p neg r:Nat} (hc:Can c ⟨(p:Int) -neg,r⟩)
    (ho:Bjq p neg r=true):False:=by
  unfold Bjq at ho
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at ho
  apply AKg hc
  simp only [over,Bool.and_eq_true,decide_eq_true_eq,A4w]
  omega

theorem Cwp {c:Context} {p neg r a:Nat} {v:AKO}
    (hc:Can c ⟨(p:Int) -neg,r⟩) (hv:Can c (A4C v)):
    (v.neg=false→Can c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) -neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩)∧
    (v.neg=true→Can c ⟨(p:Int) -(Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
  have AZ0:=combine a hv hc
  constructor
  · intro hf
    convert AZ0 using 1
    simp only [inc,mul,A4C,hf,Bool.false_eq_true,↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring
  · intro ht
    convert AZ0 using 1
    simp only [inc,mul,A4C,ht,↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring

theorem FkR {c:Context} {init cur:RArray AA2}
    (h0:Ad5 c init) (h1:Ad5 c cur) (b mask:Nat):
    ∀ (n rem p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      Dae init cur b mask n rem p neg r=true→False
  | 0,_,p,neg,r,hc,h=>CcW hc h
  | n+1,rem,p,neg,r,hc,h=>by
    change (let a:=Nat.shiftRight (Nat.land rem mask) 11
      let s:=Nat.beq (Nat.land rem 1) 1
      let idx:=Nat.land (Nat.shiftRight rem 1) 511
      let ef:=AcZ (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land rem 1024) 0) init cur) idx
      @AKO.casesOn (fun _=>Bool) (BSD s ef) fun vn vm vr=>
        @Bool.casesOn (fun _=>Bool) vn
          (Dae init cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (Dae init cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true at h
    dsimp only at h
    set trSel:=@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land rem 1024) 0) init cur
    have FKY:Ad5 c trSel:=by
      show Ad5 c (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land rem 1024) 0) init cur)
      cases Nat.beq (Nat.land rem 1024) 0
      · exact h0
      · exact h1
    have hp:=DO8 (BmE FKY (Nat.land (Nat.shiftRight rem 1) 511)) (Nat.beq (Nat.land rem 1) 1)
    have AZ0:=@Cwp c p neg r (Nat.shiftRight (Nat.land rem mask) 11)
      (BSD (Nat.beq (Nat.land rem 1) 1) (AcZ trSel (Nat.land (Nat.shiftRight rem 1) 511))) hc hp
    cases hv:BSD (Nat.beq (Nat.land rem 1) 1) (AcZ trSel (Nat.land (Nat.shiftRight rem 1) 511)) with
    | mk vn vm vr=>
      rw [hv] at h AZ0
      cases vn with
      | false=>exact FkR h0 h1 b mask n _ _ _ _ (AZ0.1 rfl) h
      | true=>exact FkR h0 h1 b mask n _ _ _ _ (AZ0.2 rfl) h

noncomputable def EV4 (init cur:RArray AA2) (w mw q mq t mt mt1 tr B1L step:Nat) (q0:Bool):
    Nat→Nat→Nat→Nat→Nat→Nat→Bool:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat→Bool)
    (fun _ _ p neg r=>Bjq p neg r)
    (fun _ ih pos k p neg r=>
      let g:=Nat.land k mt
      let ZU:=Nat.beq (Nat.add g 1) mt1
      let O1:=@Bool.casesOn (fun _=>Nat) ZU g (Nat.land (Nat.shiftRight k t) 2047)
      let rem:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) ZU t tr)
      let wid:=@Bool.casesOn (fun _=>Nat) q0
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
      let D3g:=@Bool.casesOn (fun _=>Nat) q0
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
      let u:=@Bool.casesOn (fun _=>Nat) q0 (Nat.shiftRight rem 1) rem
      let j:=Nat.add pos (Nat.shiftLeft O1 B1L)
      let a:=Nat.add (Nat.land u D3g) 1
      let s:=Nat.beq (Nat.land j 1) 1
      let idx:=Nat.land (Nat.shiftRight j 1) 511
      let ef:=AcZ (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur) idx
      let pos':=Nat.add j step
      let k':=Nat.shiftRight u wid
      @AKO.casesOn (fun _=>Bool) (BSD s ef) fun vn vm vr=>
        @Bool.casesOn (fun _=>Bool) vn
          (ih pos' k' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih pos' k' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

theorem FC4 {c:Context} {init cur:RArray AA2}
    (h0:Ad5 c init) (h1:Ad5 c cur)
    (w mw q mq t mt mt1 tr B1L step:Nat) (q0:Bool):
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      EV4 init cur w mw q mq t mt mt1 tr B1L step q0 n pos k p neg r=true→False
  | 0,_,_,p,neg,r,hc,h=>CcW hc h
  | n+1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k mt
      let ZU:=Nat.beq (Nat.add g 1) mt1
      let O1:=@Bool.casesOn (fun _=>Nat) ZU g (Nat.land (Nat.shiftRight k t) 2047)
      let rem:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) ZU t tr)
      let wid:=@Bool.casesOn (fun _=>Nat) q0
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
      let D3g:=@Bool.casesOn (fun _=>Nat) q0
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
      let u:=@Bool.casesOn (fun _=>Nat) q0 (Nat.shiftRight rem 1) rem
      let j:=Nat.add pos (Nat.shiftLeft O1 B1L)
      let a:=Nat.add (Nat.land u D3g) 1
      let s:=Nat.beq (Nat.land j 1) 1
      let idx:=Nat.land (Nat.shiftRight j 1) 511
      let ef:=AcZ (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur) idx
      let pos':=Nat.add j step
      let k':=Nat.shiftRight u wid
      @AKO.casesOn (fun _=>Bool) (BSD s ef) fun vn vm vr=>
        @Bool.casesOn (fun _=>Bool) vn
          (EV4 init cur w mw q mq t mt mt1 tr B1L step q0 n pos' k' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (EV4 init cur w mw q mq t mt mt1 tr B1L step q0 n pos' k' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true at h
    dsimp only at h
    set g:=Nat.land k mt
    set ZU:=Nat.beq (Nat.add g 1) mt1
    set O1:=@Bool.casesOn (fun _=>Nat) ZU g (Nat.land (Nat.shiftRight k t) 2047)
    set rem:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) ZU t tr)
    set wid:=@Bool.casesOn (fun _=>Nat) q0 (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) w q) w
    set D3g:=@Bool.casesOn (fun _=>Nat) q0 (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land rem 1) 0) mw mq) mw
    set u:=@Bool.casesOn (fun _=>Nat) q0 (Nat.shiftRight rem 1) rem
    set j:=Nat.add pos (Nat.shiftLeft O1 B1L)
    set a:=Nat.add (Nat.land u D3g) 1
    set s:=Nat.beq (Nat.land j 1) 1
    set idx:=Nat.land (Nat.shiftRight j 1) 511
    set trSel:=@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur
    have FKY:Ad5 c trSel:=by
      show Ad5 c (@Bool.casesOn (fun _=>RArray AA2) (Nat.beq (Nat.land j 1024) 0) init cur)
      cases Nat.beq (Nat.land j 1024) 0
      · exact h0
      · exact h1
    have hp:=DO8 (BmE FKY idx) s
    have AZ0:=@Cwp c p neg r a (BSD s (AcZ trSel idx)) hc hp
    cases hv:BSD s (AcZ trSel idx) with
    | mk vn vm vr=>
      rw [hv] at h AZ0
      cases vn with
      | false=>exact FC4 h0 h1 w mw q mq t mt mt1 tr B1L step q0 n _ _ _ _ _ (AZ0.1 rfl) h
      | true=>exact FC4 h0 h1 w mw q mq t mt mt1 tr B1L step q0 n _ _ _ _ _ (AZ0.2 rfl) h

noncomputable def EXN (init:RArray AA2) (p:Proof) (cur:RArray AA2):Bool:=
  @Proof.rec (fun _=>RArray AA2→Bool)
    (fun i _ _ ihl ihr cur=>
      let ef:=AcZ cur i
      ihl (A1I cur i (A4v false ef)) && ihr (A1I cur i (A4v true ef)))
    (fun b n k cur=>Dae init cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (fun h k cur=>
      let w:=Nat.shiftRight h 17
      let q:=Nat.land (Nat.shiftRight h 12) 31
      let t:=Nat.land (Nat.shiftRight h 8) 15
      let B1L:=Nat.land (Nat.shiftRight h 7) 1
      let n:=Nat.land h 127
      let mt1:=Nat.shiftLeft 1 t
      EV4 init cur w (Nat.sub (Nat.shiftLeft 1 w) 1) q (Nat.sub (Nat.shiftLeft 1 q) 1)
        t (Nat.sub mt1 1) mt1 (Nat.add t 11) B1L (Nat.shiftLeft 1 B1L) (Nat.beq q 0) n 0 k 0 0 0)
    p cur

noncomputable def Ia0 (et:RArray AA2) (p:Proof):Bool:=
  EXN et p et

noncomputable def FE1 (t:RArray Lh) (p:Proof):Bool:=
  Ia0 (CCx t) p

theorem FDF {c:Context} {init:RArray AA2} (h0:Ad5 c init):
    ∀ (p:Proof) (cur:RArray AA2),Ad5 c cur→EXN init p cur=true→False
  | .step i l r,cur,h1,h=>by
    change (EXN init l (A1I cur i (A4v false (AcZ cur i))) &&
      EXN init r (A1I cur i (A4v true (AcZ cur i))))=true at h
    rw [Bool.and_eq_true] at h
    have hold:Ae3 c (AcZ cur i):=BmE h1 i
    rcases DO7 hold with hl | hr
    · exact FDF h0 l _ (BTf h1 i hl) h.1
    · exact FDF h0 r _ (BTf h1 i hr) h.2
  | .sum b n k,cur,h1,h=>
    FkR h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (BDq c) h
  | .c h k,cur,h1,RI=>
    FC4 h0 h1 _ _ _ _ _ _ _ _ _ _ _ _ 0 k 0 0 0 (BDq c) RI

theorem WO (c:Context) (t:RArray Lh) (p:Proof)
 (h:present c t) (cert:FE1 t p=true):False:=
 FDF (CCe h) p (CCx t) (CCe h) cert

inductive Cw7 where
  | step (i:Nat) (l r:Cw7)
  | chunk (cfg depth k:Nat)

def LHL (neg:Bool) (u v:Nat):Nat:=
  let sh:=Nat.mul 52 (Nat.add v 1)
  let borrow:=Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d:=Nat.add (Nat.land (Nat.shiftRight u sh) 4503599627370495) borrow
  @Bool.casesOn (fun _=>Nat) (Nat.beq d 4503599627370496)
    (@Bool.casesOn (fun _=>Nat) (Nat.blt d 2251799813685248)
      (Nat.add (Nat.shiftLeft (Nat.sub 4503599627370496 d) 1) (@Bool.casesOn (fun _=>Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) neg 0 1)))
    0

def Eph (p neg:Nat) (rn:Bool) (rm v:Nat):Nat:=
  let GXm:=Nat.blt p neg
  let I6C:=@Bool.casesOn (fun _=>Nat) GXm (Nat.sub p neg) (Nat.sub neg p)
  let ta:=LHL GXm I6C v
  let tr:=LHL rn rm v
  let rmg:=Nat.shiftRight tr 1
  @Bool.casesOn (fun _=>Nat) (Nat.beq rmg 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
      (Nat.div (Nat.shiftRight ta 1) rmg)
      0)
    0

def FpX (k:Nat) (f:Nat→Nat→Nat):Nat:=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
        (let bl:=Nat.land (Nat.shiftRight k 3) 63
         let rem:=Nat.shiftRight k 9
         f (Nat.land rem (Nat.sub (Nat.shiftLeft 1 bl) 1)) (Nat.shiftRight rem bl))
        (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
      (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
    (f 1 (Nat.shiftRight k 1))

noncomputable def HUr (cur:RArray AA2) (K2:Bool) (xb K4 vb vmask:Nat):
    Nat→Nat→Nat→Nat→Nat→Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat)
    (fun k p neg r=>@Bool.casesOn (fun _=>Nat) (Bjq p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r=>
      let x:=Nat.land k K4
      let k1:=Nat.shiftRight k xb
      let v:=Nat.land k1 vmask
      let k2:=Nat.shiftRight k1 vb
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
        let a:=Eph p neg vn vm v
        @Bool.casesOn (fun _=>Nat) vn
          (ih k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def GVN (cur:RArray AA2) (K2:Bool) (ts mts xb K4 vb vmask:Nat):
    Nat→Nat→Nat→Nat→Nat→Nat→Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat→Nat)
    (fun _ k p neg r=>
      let DJm:=Nat.land k 31
      HUr cur K2 xb K4 vb vmask DJm (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r=>
      let g:=Nat.land k mts
      let CHO:=Nat.beq g mts
      let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
      let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts xb))
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      FpX k1 fun a k2=>
        @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
          @Bool.casesOn (fun _=>Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def Fka (ib imask K5 xmaskE K6 xmaskO vb vmask:Nat):
    Nat→RArray AA2→Nat→Nat:=
  @Nat.rec (fun _=>RArray AA2→Nat→Nat)
    (fun _ _=>0)
    (fun _ ih cur k=>
      let k1:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let K2:=Nat.beq (Nat.land k1 1) 1
         let Ef0:=Nat.land (Nat.shiftRight k1 1) 15
         let K8:=Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts:=@Bool.casesOn (fun _=>Nat) K8 2 3
         let mts:=@Bool.casesOn (fun _=>Nat) K8 3 7
         let xb:=@Bool.casesOn (fun _=>Nat) K2 K5 K6
         let K4:=@Bool.casesOn (fun _=>Nat) K2 xmaskE xmaskO
         GVN cur K2 ts mts xb K4 vb vmask Ef0 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx:=Nat.land k1 imask
         let ef:=AcZ cur idx
         let K9:=ih (A1I cur idx (A4v false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _=>Nat) K9 0 fun k2=>
           ih (A1I cur idx (A4v true ef)) k2))

noncomputable def HSC (p:Cw7) (cur:RArray AA2):Bool:=
  @Cw7.rec (fun _=>RArray AA2→Bool)
    (fun i _ _ ihl ihr cur=>
      let ef:=AcZ cur i
      ihl (A1I cur i (A4v false ef)) && ihr (A1I cur i (A4v true ef)))
    (fun cfg depth k cur=>
      let ib:=Nat.land cfg 15
      let K5:=Nat.land (Nat.shiftRight cfg 4) 15
      let K6:=Nat.land (Nat.shiftRight cfg 8) 15
      let vb:=Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (Fka ib (Nat.sub (Nat.shiftLeft 1 ib) 1)
        K5 (Nat.sub (Nat.shiftLeft 1 K5) 1)
        K6 (Nat.sub (Nat.shiftLeft 1 K6) 1)
        vb (Nat.sub (Nat.shiftLeft 1 vb) 1) depth cur k))
    p cur

noncomputable def LJd (t:RArray Lh) (p:Cw7):Bool:=
  HSC p (CCx t)

theorem LFv {k:Nat} {f:Nat→Nat→Nat}
    (hf:∀ w k',f w k' ≠ 0→False) (h:FpX k f ≠ 0):False:=by
  unfold FpX at h
  cases h1:Nat.beq (Nat.land k 1) 0
  · rw [h1] at h;dsimp only at h
    cases h2:Nat.beq (Nat.land k 3) 1
    · rw [h2] at h;dsimp only at h
      cases h3:Nat.beq (Nat.land k 7) 3
      · rw [h3] at h;dsimp only at h;exact hf _ _ h
      · rw [h3] at h;dsimp only at h;exact hf _ _ h
    · rw [h2] at h;dsimp only at h;exact hf _ _ h
  · rw [h1] at h;dsimp only at h;exact hf _ _ h

theorem IaH {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    (K2:Bool) (xb K4 vb vmask:Nat):
    ∀ (n k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      HUr cur K2 xb K4 vb vmask n k p neg r ≠ 0→False
  | 0,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Bjq p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho:Bjq p neg r with
    | false=>rw [ho] at h;exact h rfl
    | true=>exact CcW hc ho
  | n+1,k,p,neg,r,hc,h=>by
    change (let x:=Nat.land k K4
      let k1:=Nat.shiftRight k xb
      let v:=Nat.land k1 vmask
      let k2:=Nat.shiftRight k1 vb
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
        let a:=Eph p neg vn vm v
        @Bool.casesOn (fun _=>Nat) vn
          (HUr cur K2 xb K4 vb vmask n k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (HUr cur K2 xb K4 vb vmask n k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set x:=Nat.land k K4
    set idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
    have hp:=DO8 (BmE A9R idx) s
    cases hv:BSD s (AcZ cur idx) with
    | mk vn vm vr=>
      rw [hv] at h hp
      have AZ0:=@Cwp c p neg r (Eph p neg vn vm (Nat.land (Nat.shiftRight k xb) vmask)) ⟨vn,vm,vr⟩ hc hp
      cases vn with
      | false=>exact IaH A9R K2 xb K4 vb vmask n _ _ _ _ (AZ0.1 rfl) h
      | true=>exact IaH A9R K2 xb K4 vb vmask n _ _ _ _ (AZ0.2 rfl) h

theorem IaJ {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    (K2:Bool) (ts mts xb K4 vb vmask:Nat):
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      GVN cur K2 ts mts xb K4 vb vmask n pos k p neg r ≠ 0→False
  | 0,_,k,p,neg,r,hc,h=>
    IaH A9R K2 xb K4 vb vmask (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n+1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k mts
      let CHO:=Nat.beq g mts
      let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
      let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts xb))
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      FpX k1 fun a k2=>
        @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
          @Bool.casesOn (fun _=>Nat) vn
            (GVN cur K2 ts mts xb K4 vb vmask n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (GVN cur K2 ts mts xb K4 vb vmask n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g:=Nat.land k mts
    set CHO:=Nat.beq g mts
    set x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
    set idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
    have hp:=DO8 (BmE A9R idx) s
    refine LFv (fun a k2 ha=>?_) h
    cases hv:BSD s (AcZ cur idx) with
    | mk vn vm vr=>
      rw [hv] at ha hp
      have AZ0:=@Cwp c p neg r a ⟨vn,vm,vr⟩ hc hp
      cases vn with
      | false=>exact IaJ A9R K2 ts mts xb K4 vb vmask n _ _ _ _ _ (AZ0.1 rfl) ha
      | true=>exact IaJ A9R K2 ts mts xb K4 vb vmask n _ _ _ _ _ (AZ0.2 rfl) ha

theorem IZU {c:Context} (ib imask K5 xmaskE K6 xmaskO vb vmask:Nat):
    ∀ (depth:Nat) (cur:RArray AA2) (k:Nat),
      Ad5 c cur→
      Fka ib imask K5 xmaskE K6 xmaskO vb vmask depth cur k ≠ 0→False
  | 0,_,_,_,h=>h rfl
  | depth+1,cur,k,A9R,h=>by
    change (let k1:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let K2:=Nat.beq (Nat.land k1 1) 1
         let Ef0:=Nat.land (Nat.shiftRight k1 1) 15
         let K8:=Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts:=@Bool.casesOn (fun _=>Nat) K8 2 3
         let mts:=@Bool.casesOn (fun _=>Nat) K8 3 7
         let xb:=@Bool.casesOn (fun _=>Nat) K2 K5 K6
         let K4:=@Bool.casesOn (fun _=>Nat) K2 xmaskE xmaskO
         GVN cur K2 ts mts xb K4 vb vmask Ef0 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx:=Nat.land k1 imask
         let ef:=AcZ cur idx
         let K9:=Fka ib imask K5 xmaskE K6 xmaskO vb vmask depth (A1I cur idx (A4v false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _=>Nat) K9 0 fun k2=>
           Fka ib imask K5 xmaskE K6 xmaskO vb vmask depth (A1I cur idx (A4v true ef)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false=>
      rw [htag] at h;dsimp only at h
      exact IaJ A9R _ _ _ _ _ _ _ _ 0 _ 0 0 0 (BDq c) h
    | true=>
      rw [htag] at h;dsimp only at h
      set idx:=Nat.land (Nat.shiftRight k 1) imask
      have hold:Ae3 c (AcZ cur idx):=BmE A9R idx
      cases Bv9:Fka ib imask K5 xmaskE K6 xmaskO vb vmask depth
          (A1I cur idx (A4v false (AcZ cur idx))) (Nat.shiftRight (Nat.shiftRight k 1) ib) with
      | zero=>rw [Bv9] at h;exact h rfl
      | succ k2=>
        rw [Bv9] at h;dsimp only at h
        rcases DO7 hold with hl | hr
        · exact IZU ib imask K5 xmaskE K6 xmaskO vb vmask depth _ _
            (BTf A9R idx hl) (by rw [Bv9];exact Nat.succ_ne_zero k2)
        · exact IZU ib imask K5 xmaskE K6 xmaskO vb vmask depth _ _
            (BTf A9R idx hr) h

theorem IZS {c:Context}:∀ (p:Cw7) (cur:RArray AA2),
    Ad5 c cur→HSC p cur=true→False
  | .step i l r,cur,A9R,h=>by
    change (HSC l (A1I cur i (A4v false (AcZ cur i))) &&
      HSC r (A1I cur i (A4v true (AcZ cur i))))=true at h
    rw [Bool.and_eq_true] at h
    rcases DO7 (BmE A9R i) with hl | hr
    · exact IZS l _ (BTf A9R i hl) h.1
    · exact IZS r _ (BTf A9R i hr) h.2
  | .chunk cfg depth k,cur,A9R,h=>by
    change Nat.blt 0 (Fka (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k)=true at h
    have AGG:=Nat.blt_eq.mp h
    exact IZU _ _ _ _ _ _ _ _ depth cur k A9R (Nat.ne_of_gt AGG)

theorem Ac5 (c:Context) (t:RArray Lh) (p:Cw7)
    (h:present c t) (cert:LJd t p=true):False:=
  IZS p (CCx t) (CCe h) cert

noncomputable def GSA (cur:RArray AA2) (xv p neg r:Nat)
    (f:Nat→Nat→Nat→Nat):Nat:=
  let idx:=Nat.land (Nat.shiftRight xv 1) 511
  let s:=Nat.beq (Nat.land xv 1) 1
  let v:=Nat.shiftRight xv 10
  @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
    let a:=Eph p neg vn vm v
    @Bool.casesOn (fun _=>Nat) vn
      (f (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
      (f p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))

noncomputable def HT7 (cur:RArray AA2) (cont:Nat→Nat→Nat→Nat):
    Nat→Nat→Nat→Nat→Nat→Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat)
    (fun _ p neg r=>cont p neg r)
    (fun _ ih seq p neg r=>
      @Bool.casesOn (fun _=>Nat) (Nat.beq seq 0)
        (let xv:=Nat.sub (Nat.land seq 32767) 1
         let idx:=Nat.land (Nat.shiftRight xv 1) 511
         let s:=Nat.beq (Nat.land xv 1) 1
         let v:=Nat.shiftRight xv 10
         @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
           let a:=Eph p neg vn vm v
           @Bool.casesOn (fun _=>Nat) vn
             (ih (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (cont p neg r))

noncomputable def Eq0 (cur:RArray AA2) (K3:Nat) (tok p neg r:Nat)
    (f:Nat→Nat→Nat→Nat):Nat:=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land tok 32768) 0)
    (let seq:=Nat.land (Nat.shiftRight K3 (Nat.shiftLeft (Nat.land tok 32767) 6)) 1152921504606846975
     HT7 cur f 4 seq p neg r)
    (GSA cur tok p neg r f)

noncomputable def Fks (cur:RArray AA2) (K2:Bool) (cbS K3 xb K4 vb vmask:Nat):
    Nat→Nat→Nat→Nat→Nat→Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat)
    (fun k p neg r=>@Bool.casesOn (fun _=>Nat) (Bjq p neg r) 0 (Nat.add k 1))
    (fun _ ih k p neg r=>
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
          (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
            (let k0:=Nat.shiftRight k 3
             let x:=Nat.land k0 K4
             let k1:=Nat.shiftRight k0 xb
             let v:=Nat.land k1 vmask
             let k2:=Nat.shiftRight k1 vb
             let xv:=Nat.add (@Bool.casesOn (fun _=>Nat) K2 (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
             GSA cur xv p neg r (ih k2))
            (let K7:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
             let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
             Eq0 cur K3 tok p neg r (ih (Nat.shiftRight k 10))))
          (let K7:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
           let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
           Eq0 cur K3 tok p neg r (ih (Nat.shiftRight k 8))))
        (let K7:=Nat.land (Nat.shiftRight k 1) 15
         let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
         Eq0 cur K3 tok p neg r (ih (Nat.shiftRight k 5))))

noncomputable def GSf (cur:RArray AA2) (K2:Bool) (cbS K3 ts mts xb K4 vb vmask:Nat):
    Nat→Nat→Nat→Nat→Nat→Nat→Nat:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat→Nat)
    (fun _ k p neg r=>
      let DJm:=Nat.land k 31
      Fks cur K2 cbS K3 xb K4 vb vmask DJm (Nat.shiftRight k 5) p neg r)
    (fun _ ih pos k p neg r=>
      let g:=Nat.land k mts
      let CHO:=Nat.beq g mts
      let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
      let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts xb))
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      FpX k1 fun a k2=>
        @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
          @Bool.casesOn (fun _=>Nat) vn
            (ih (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (ih (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))

noncomputable def FkC (cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask:Nat):
    Nat→RArray AA2→Nat→Nat:=
  @Nat.rec (fun _=>RArray AA2→Nat→Nat)
    (fun _ _=>0)
    (fun _ ih cur k=>
      let k1:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let K2:=Nat.beq (Nat.land k1 1) 1
         let Ef0:=Nat.land (Nat.shiftRight k1 1) 15
         let K8:=Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts:=@Bool.casesOn (fun _=>Nat) K8 2 3
         let mts:=@Bool.casesOn (fun _=>Nat) K8 3 7
         let xb:=@Bool.casesOn (fun _=>Nat) K2 K5 K6
         let K4:=@Bool.casesOn (fun _=>Nat) K2 xmaskE xmaskO
         GSf cur K2 cbS K3 ts mts xb K4 vb vmask Ef0 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx:=Nat.land k1 imask
         let ef:=AcZ cur idx
         let K9:=ih (A1I cur idx (A4v false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _=>Nat) K9 0 fun k2=>
           ih (A1I cur idx (A4v true ef)) k2))

noncomputable def HRm (cbS K3:Nat) (p:Cw7) (cur:RArray AA2):Bool:=
  @Cw7.rec (fun _=>RArray AA2→Bool)
    (fun i _ _ ihl ihr cur=>
      let ef:=AcZ cur i
      ihl (A1I cur i (A4v false ef)) && ihr (A1I cur i (A4v true ef)))
    (fun cfg depth k cur=>
      let ib:=Nat.land cfg 15
      let K5:=Nat.land (Nat.shiftRight cfg 4) 15
      let K6:=Nat.land (Nat.shiftRight cfg 8) 15
      let vb:=Nat.land (Nat.shiftRight cfg 12) 15
      Nat.blt 0 (FkC cbS K3 ib (Nat.sub (Nat.shiftLeft 1 ib) 1)
        K5 (Nat.sub (Nat.shiftLeft 1 K5) 1)
        K6 (Nat.sub (Nat.shiftLeft 1 K6) 1)
        vb (Nat.sub (Nat.shiftLeft 1 vb) 1) depth cur k))
    p cur

noncomputable def LFu (t:RArray Lh) (cbS K3:Nat) (p:Cw7):Bool:=
  HRm cbS K3 p (CCx t)

theorem LEA {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    {xv p neg r:Nat} {f:Nat→Nat→Nat→Nat}
    (hc:Can c ⟨(p:Int) -neg,r⟩)
    (hf:∀ (p' n' r':Nat),Can c ⟨(p':Int) -n',r'⟩→f p' n' r' ≠ 0→False)
    (h:GSA cur xv p neg r f ≠ 0):False:=by
  unfold GSA at h
  dsimp only at h
  set idx:=Nat.land (Nat.shiftRight xv 1) 511
  set s:=Nat.beq (Nat.land xv 1) 1
  have hp:=DO8 (BmE A9R idx) s
  cases hv:BSD s (AcZ cur idx) with
  | mk vn vm vr=>
    rw [hv] at h hp
    have AZ0:=@Cwp c p neg r (Eph p neg vn vm (Nat.shiftRight xv 10)) ⟨vn,vm,vr⟩ hc hp
    cases vn with
    | false=>exact hf _ _ _ (AZ0.1 rfl) h
    | true=>exact hf _ _ _ (AZ0.2 rfl) h

theorem IZ0 {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    (cont:Nat→Nat→Nat→Nat)
    (hf:∀ (p' n' r':Nat),Can c ⟨(p':Int) -n',r'⟩→cont p' n' r' ≠ 0→False):
    ∀ (d seq p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      HT7 cur cont d seq p neg r ≠ 0→False
  | 0,_,p,neg,r,hc,h=>hf p neg r hc h
  | d+1,seq,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq seq 0)
      (let xv:=Nat.sub (Nat.land seq 32767) 1
       let idx:=Nat.land (Nat.shiftRight xv 1) 511
       let s:=Nat.beq (Nat.land xv 1) 1
       let v:=Nat.shiftRight xv 10
       @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
         let a:=Eph p neg vn vm v
         @Bool.casesOn (fun _=>Nat) vn
           (HT7 cur cont d (Nat.shiftRight seq 15) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
           (HT7 cur cont d (Nat.shiftRight seq 15) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
      (cont p neg r)) ≠ 0 at h
    cases hb:Nat.beq seq 0 with
    | true=>rw [hb] at h;exact hf p neg r hc h
    | false=>
      rw [hb] at h;dsimp only at h
      set xv:=Nat.sub (Nat.land seq 32767) 1
      set idx:=Nat.land (Nat.shiftRight xv 1) 511
      set s:=Nat.beq (Nat.land xv 1) 1
      have hp:=DO8 (BmE A9R idx) s
      cases hv:BSD s (AcZ cur idx) with
      | mk vn vm vr=>
        rw [hv] at h hp
        have AZ0:=@Cwp c p neg r (Eph p neg vn vm (Nat.shiftRight xv 10)) ⟨vn,vm,vr⟩ hc hp
        cases vn with
        | false=>exact IZ0 A9R cont hf d _ _ _ _ (AZ0.1 rfl) h
        | true=>exact IZ0 A9R cont hf d _ _ _ _ (AZ0.2 rfl) h

theorem Iac {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur) (K3:Nat)
    {tok p neg r:Nat} {f:Nat→Nat→Nat→Nat}
    (hc:Can c ⟨(p:Int) -neg,r⟩)
    (hf:∀ (p' n' r':Nat),Can c ⟨(p':Int) -n',r'⟩→f p' n' r' ≠ 0→False)
    (h:Eq0 cur K3 tok p neg r f ≠ 0):False:=by
  unfold Eq0 at h
  cases hb:Nat.beq (Nat.land tok 32768) 0 with
  | false=>
    rw [hb] at h;dsimp only at h
    exact IZ0 A9R f hf 4 _ p neg r hc h
  | true=>
    rw [hb] at h;dsimp only at h
    exact LEA A9R hc hf h

theorem GRQ {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    (K2:Bool) (cbS K3 xb K4 vb vmask:Nat):
    ∀ (n k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      Fks cur K2 cbS K3 xb K4 vb vmask n k p neg r ≠ 0→False
  | 0,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Bjq p neg r) 0 (Nat.add k 1)) ≠ 0 at h
    cases ho:Bjq p neg r with
    | false=>rw [ho] at h;exact h rfl
    | true=>exact CcW hc ho
  | n+1,k,p,neg,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
          (let k0:=Nat.shiftRight k 3
           let x:=Nat.land k0 K4
           let k1:=Nat.shiftRight k0 xb
           let v:=Nat.land k1 vmask
           let k2:=Nat.shiftRight k1 vb
           let xv:=Nat.add (@Bool.casesOn (fun _=>Nat) K2 (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
           GSA cur xv p neg r (Fks cur K2 cbS K3 xb K4 vb vmask n k2))
          (let K7:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
           let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
           Eq0 cur K3 tok p neg r (Fks cur K2 cbS K3 xb K4 vb vmask n (Nat.shiftRight k 10))))
        (let K7:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
         let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
         Eq0 cur K3 tok p neg r (Fks cur K2 cbS K3 xb K4 vb vmask n (Nat.shiftRight k 8))))
      (let K7:=Nat.land (Nat.shiftRight k 1) 15
       let tok:=Nat.land (Nat.shiftRight cbS (Nat.shiftLeft K7 4)) 65535
       Eq0 cur K3 tok p neg r (Fks cur K2 cbS K3 xb K4 vb vmask n (Nat.shiftRight k 5)))) ≠ 0 at h
    cases h1:Nat.beq (Nat.land k 1) 0 with
    | true=>
      rw [h1] at h;dsimp only at h
      exact Iac A9R K3 hc
        (fun p' n' r' hc' h'=>GRQ A9R K2 cbS K3 xb K4 vb vmask n _ p' n' r' hc' h') h
    | false=>
      rw [h1] at h;dsimp only at h
      cases h2:Nat.beq (Nat.land k 3) 1 with
      | true=>
        rw [h2] at h;dsimp only at h
        exact Iac A9R K3 hc
          (fun p' n' r' hc' h'=>GRQ A9R K2 cbS K3 xb K4 vb vmask n _ p' n' r' hc' h') h
      | false=>
        rw [h2] at h;dsimp only at h
        cases h3:Nat.beq (Nat.land k 7) 3 with
        | true=>
          rw [h3] at h;dsimp only at h
          exact Iac A9R K3 hc
            (fun p' n' r' hc' h'=>GRQ A9R K2 cbS K3 xb K4 vb vmask n _ p' n' r' hc' h') h
        | false=>
          rw [h3] at h;dsimp only at h
          exact LEA A9R hc
            (fun p' n' r' hc' h'=>GRQ A9R K2 cbS K3 xb K4 vb vmask n _ p' n' r' hc' h') h

theorem IZY {c:Context} {cur:RArray AA2} (A9R:Ad5 c cur)
    (K2:Bool) (cbS K3 ts mts xb K4 vb vmask:Nat):
    ∀ (n pos k p neg r:Nat),Can c ⟨(p:Int) -neg,r⟩→
      GSf cur K2 cbS K3 ts mts xb K4 vb vmask n pos k p neg r ≠ 0→False
  | 0,_,k,p,neg,r,hc,h=>
    GRQ A9R K2 cbS K3 xb K4 vb vmask (Nat.land k 31) (Nat.shiftRight k 5) p neg r hc h
  | n+1,pos,k,p,neg,r,hc,h=>by
    change (let g:=Nat.land k mts
      let CHO:=Nat.beq g mts
      let x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
      let k1:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) CHO ts (Nat.add ts xb))
      let idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
      let s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
      FpX k1 fun a k2=>
        @AKO.casesOn (fun _=>Nat) (BSD s (AcZ cur idx)) fun vn vm vr=>
          @Bool.casesOn (fun _=>Nat) vn
            (GSf cur K2 cbS K3 ts mts xb K4 vb vmask n (Nat.add x 1) k2 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
            (GSf cur K2 cbS K3 ts mts xb K4 vb vmask n (Nat.add x 1) k2 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) ≠ 0 at h
    dsimp only at h
    set g:=Nat.land k mts
    set CHO:=Nat.beq g mts
    set x:=@Bool.casesOn (fun _=>Nat) CHO (Nat.add pos g) (Nat.land (Nat.shiftRight k ts) K4)
    set idx:=@Bool.casesOn (fun _=>Nat) K2 x (Nat.shiftRight x 1)
    set s:=@Bool.casesOn (fun _=>Bool) K2 false (Nat.beq (Nat.land x 1) 1)
    have hp:=DO8 (BmE A9R idx) s
    refine LFv (fun a k2 ha=>?_) h
    cases hv:BSD s (AcZ cur idx) with
    | mk vn vm vr=>
      rw [hv] at ha hp
      have AZ0:=@Cwp c p neg r a ⟨vn,vm,vr⟩ hc hp
      cases vn with
      | false=>exact IZY A9R K2 cbS K3 ts mts xb K4 vb vmask n _ _ _ _ _ (AZ0.1 rfl) ha
      | true=>exact IZY A9R K2 cbS K3 ts mts xb K4 vb vmask n _ _ _ _ _ (AZ0.2 rfl) ha

theorem IZR {c:Context} (cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask:Nat):
    ∀ (depth:Nat) (cur:RArray AA2) (k:Nat),
      Ad5 c cur→
      FkC cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth cur k ≠ 0→False
  | 0,_,_,_,h=>h rfl
  | depth+1,cur,k,A9R,h=>by
    change (let k1:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let K2:=Nat.beq (Nat.land k1 1) 1
         let Ef0:=Nat.land (Nat.shiftRight k1 1) 15
         let K8:=Nat.beq (Nat.land (Nat.shiftRight k1 5) 1) 1
         let ts:=@Bool.casesOn (fun _=>Nat) K8 2 3
         let mts:=@Bool.casesOn (fun _=>Nat) K8 3 7
         let xb:=@Bool.casesOn (fun _=>Nat) K2 K5 K6
         let K4:=@Bool.casesOn (fun _=>Nat) K2 xmaskE xmaskO
         GSf cur K2 cbS K3 ts mts xb K4 vb vmask Ef0 0 (Nat.shiftRight k1 6) 0 0 0)
        (let idx:=Nat.land k1 imask
         let ef:=AcZ cur idx
         let K9:=FkC cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth (A1I cur idx (A4v false ef)) (Nat.shiftRight k1 ib)
         @Nat.casesOn (fun _=>Nat) K9 0 fun k2=>
           FkC cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth (A1I cur idx (A4v true ef)) k2)) ≠ 0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false=>
      rw [htag] at h;dsimp only at h
      exact IZY A9R _ cbS K3 _ _ _ _ _ _ _ 0 _ 0 0 0 (BDq c) h
    | true=>
      rw [htag] at h;dsimp only at h
      set idx:=Nat.land (Nat.shiftRight k 1) imask
      have hold:Ae3 c (AcZ cur idx):=BmE A9R idx
      cases Bv9:FkC cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth
          (A1I cur idx (A4v false (AcZ cur idx))) (Nat.shiftRight (Nat.shiftRight k 1) ib) with
      | zero=>rw [Bv9] at h;exact h rfl
      | succ k2=>
        rw [Bv9] at h;dsimp only at h
        rcases DO7 hold with hl | hr
        · exact IZR cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth _ _
            (BTf A9R idx hl) (by rw [Bv9];exact Nat.succ_ne_zero k2)
        · exact IZR cbS K3 ib imask K5 xmaskE K6 xmaskO vb vmask depth _ _
            (BTf A9R idx hr) h

theorem IZO {c:Context} (cbS K3:Nat):∀ (p:Cw7) (cur:RArray AA2),
    Ad5 c cur→HRm cbS K3 p cur=true→False
  | .step i l r,cur,A9R,h=>by
    change (HRm cbS K3 l (A1I cur i (A4v false (AcZ cur i))) &&
      HRm cbS K3 r (A1I cur i (A4v true (AcZ cur i))))=true at h
    rw [Bool.and_eq_true] at h
    rcases DO7 (BmE A9R i) with hl | hr
    · exact IZO cbS K3 l _ (BTf A9R i hl) h.1
    · exact IZO cbS K3 r _ (BTf A9R i hr) h.2
  | .chunk cfg depth k,cur,A9R,h=>by
    change Nat.blt 0 (FkC cbS K3 (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth cur k)=true at h
    have AGG:=Nat.blt_eq.mp h
    exact IZR cbS K3 _ _ _ _ _ _ _ _ depth cur k A9R (Nat.ne_of_gt AGG)

theorem A0y (c:Context) (t:RArray Lh) (cbS K3:Nat) (p:Cw7)
    (h:present c t) (cert:LFu t cbS K3 p=true):False:=
  IZO cbS K3 p (CCx t) (CCe h) cert
end ProximityPrize.SubmissionBinaryLower.FastSum73

namespace ProximityPrize.SubmissionBinaryLower.ugQ
theorem WO (c:Int.Internal.Linear.Context) (t:Lean.RArray Lh) (p:Proof)
 (h:present c t) (cert:FastSum73.FE1 t p=true):False:=
 FastSum73.WO c t p h cert
abbrev Cw7:=FastSum73.Cw7
abbrev pS:=FastSum73.Cw7.step
abbrev pC:=FastSum73.Cw7.chunk
theorem Ac5 (c:Int.Internal.Linear.Context) (t:Lean.RArray Lh) (p:Cw7)
 (h:present c t) (cert:FastSum73.LJd t p=true):False:=
 FastSum73.Ac5 c t p h cert
theorem A0y (c:Int.Internal.Linear.Context) (t:Lean.RArray Lh) (cbS K3:Nat) (p:Cw7)
 (h:present c t) (cert:FastSum73.LFu t cbS K3 p=true):False:=
 FastSum73.A0y c t cbS K3 p h cert
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
abbrev jI (h k:Nat):Proof:=
 Proof.c h k
end ProximityPrize.SubmissionBinaryLower.ugQ
namespace ProximityPrize.SubmissionBinaryLower.ugQ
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
abbrev BSl:=(L (Q (V 7)))
abbrev jSC:=(V 15)
abbrev Bnd:=(S (K 1) jSC)
abbrev Ai8:=(L (Q Bnd))
abbrev A8d:=(L (Q (V 11)))
abbrev BzT:=(S (K 1) (V 7))
abbrev Bp4:=(L (Q (S BzT (V 11))))
abbrev jSg:=(S (V 3) (V 6))
abbrev BKM:=(L (Q jSg))
abbrev jSH:=(V 16)
abbrev AwW:=(L (Q jSH))
abbrev jSk:=(C 2 5)
abbrev BzN:=(A jSk (C 4 14))
abbrev Cs6:=(L (Q (S BzN jSH)))
abbrev jST:=(C 2 7)
abbrev B2v:=(A (V 0) jST)
abbrev BN1:=(S B2v jSH)
abbrev BZc:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jS0:=(C 2 4)
abbrev BMj:=(L (Q (S (A (K 1) jS0) (V 5))))
abbrev B6o:=(L (Q (A (A (S (D 3) jS0) (C 3 5)) (V 7))))
abbrev jSL:=(V 14)
abbrev A8e:=(L (Q jSL))
abbrev AtX:=(L (Q (V 2)))
abbrev jSh:=(L (Q (V 9)))
abbrev Bdv:=(L (Q (S (A (D 1) (C 2 2)) (V 5))))
abbrev jSK:=(V 12)
abbrev A8f:=(L (Q (A (A (V 0) (C 3 7)) jSK)))
abbrev jSr:=(C 4 10)
abbrev jSN:=(V 17)
abbrev Bkp:=(A (K 1) (C 4 12))
abbrev BzO:=(L (Q (A Bkp jSN)))
abbrev AkU:=(C 4 7)
abbrev Bbk:=(A (C (-2) 1) AkU)
abbrev A6o:=(C 3 16)
abbrev jSc:=(C 2 3)
abbrev Bbl:=(A (A jSc jST) jSr)
abbrev B2w:=(L (Q (A Bbl jSH)))
abbrev jSl:=(C 2 10)
abbrev Cs7:=(A (A (S (V 3) (V 5)) (V 7)) jSl)
abbrev Amw:=(C 2 14)
abbrev Cl5:=(S (S (A (D 3) (V 5)) (V 7)) jSl)
abbrev jSs:=(Q (D 2))
abbrev jSJ:=(V 10)
abbrev Cs8:=(S (S (D 2) (V 9)) jSJ)
abbrev C1U:=(A (S (A (V 3) (V 4)) (V 5)) jSJ)
abbrev Aq2:=(C 4 4)
abbrev Cl6:=(A (A (S (A (A (K 2) jSc) Aq2) jSk) jST) jSr)
abbrev jS6:=(C 2 15)
abbrev Bdw:=(S (A (A (D 0) jSc) jSr) (C 4 11))
abbrev A5E:=(C 2 18)
abbrev Bbm:=(A (S (S (V 0) jSc) jSr) (C 4 11))
abbrev Clp:=(A (S (A (V 1) jSc) (V 5)) jSr)
abbrev AyS:=(C 2 19)
abbrev Clq:=(A (S (A (D 3) (V 5)) jSl) jSK)
abbrev jSM:=(V 20)
abbrev C1S:=(A (S (S (V 3) (V 5)) (V 9)) jSJ)
abbrev jSS:=(V 21)
abbrev BzP:=(O (Q (D 18)) (Q (D 19)))
abbrev Clr:=(Q (S jSM jSS))
abbrev Cls:=(Q (A (D 19) jSM))
abbrev jSt:=(C 2 13)
abbrev Bbn:=(L (Q (S (A (S (A (A (A (S (C 15 0) (C 20 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 50 7)) (C 2 8))))
abbrev jSU:=(V 22)
abbrev jSA:=(N (K 1))
abbrev BzQ:=(O (Q (S jSA (V 4))) (Q (V 4)))
abbrev jSY:=(N (K 8))
abbrev jSO:=(V 18)
abbrev jSF:=(N (K 4))
abbrev BiZ:=(Q (S (S (A (V 3) jSC) (V 7)) jSH))
abbrev BAO:=(Q (D 16))
abbrev Dr3:=(S (A (A BN1 (V 6)) jSC) (V 7))
abbrev BN2:=(A (S (S jSH (V 3)) jSC) (V 7))
abbrev Aqi:=(Q (D 15))
abbrev BwA:=(S (V 5) jS0)
abbrev Bdx:=(Q (S BwA (K 1)))
abbrev jSP:=(S jSJ jSK)
abbrev A6p:=(Q (D 8))
abbrev BzR:=(Q (S (V 7) (K 1)))
abbrev AmV:=(C 2 16)
abbrev B6n:=(O (Q (A (D 10) jSA)) (Q (S jSJ (K 0))))
abbrev BgO:=(Q (S jSJ (K 1)))
abbrev BgP:=(O (Q (A (D 10) (K 0))) BgO)
abbrev B2x:=(Q (S (V 4) (K 2)))
abbrev Clt:=(L (O (Q (A (D 4) (K 1))) B2x))
abbrev jSG:=(V 19)
abbrev B6p:=(S jSG (K 2))
abbrev CJD:=(S (V 8) (K 2))
abbrev Clu:=(Q (S jSF jSG))
abbrev B2y:=(Q (S jSG (K 0)))
abbrev Dr4:=(A (S jSJ (C 1 12)) jSU)
abbrev Clv:=(Q (S (V 3) (K 2)))
abbrev Bdy:=(O (Q (D 3)) (O Clv (Q (S (V 6) (K 1)))))
abbrev B2z:=(O (Q (D 14)) (Q (D 9)))
abbrev BRH:=(L (Q (V 6)))
abbrev jSd:=(C 2 6)
abbrev BAP:=(L (Q (S (V 7) (V 8))))
abbrev jSV:=(L (Q (V 8)))
abbrev AyT:=(L (Q (S (K 1) (V 6))))
abbrev Clw:=(S (A (S (V 3) (V 5)) jSl) jSK)
abbrev Clx:=(S (A (A (D 3) (V 5)) (V 9)) jSJ)
abbrev B20:=(O (Q (S jSO jSG)) (Q jSO))
abbrev BzU:=(Q (S jSG jSM))
abbrev B6q:=(O BzU (Q (S jSG jSS)))
abbrev Cl7:=(L (O jSs (Q (A (A (C (-2) 2) (V 1)) (V 5)))))
abbrev Bdz:=(A (D 1) jST)
abbrev B21:=(L (Q (S jSC (V 11))))
abbrev Bnb:=(L (Q jSU))
abbrev B22:=(O (Q (S (K 0) (V 4))) (Q (S (V 4) (K 1))))
abbrev De1:=(O (Q (S jSA (S (V 0) (V 3)))) (Q (S (S (V 0) (V 3)) (K 0))))
abbrev jSQ:=(V 13)
abbrev BzV:=(A (V 0) jSK)
abbrev B6r:=(O (Q (S jSA BzV)) (Q (S BzV (K 0))))
abbrev CAk:=(O (Q (S (K 0) BzV)) (Q (S BzV (K 1))))
abbrev Asw:=(S (V 0) jSd)
abbrev Clo:=(S jSP Amw)
abbrev De2:=(O (Q (S (K 2) jSg)) (Q (S jSg (K 4))))
abbrev AuM:=(L (Q (S (K 1) jSL)))
abbrev jSW:=(L (Q jSC))
abbrev CfQ:=(A jSk (C 4 13))
abbrev CJE:=(S B2v jSC)
abbrev Bd0:=(L (Q jSQ))
abbrev Azo:=(C 2 17)
abbrev DTC:=(Q (A (S Clp jSt) A5E))
abbrev DTD:=(S (A (S (D 1) jSc) (V 5)) jSr)
abbrev De3:=(Q (S (A DTD jSt) A5E))
abbrev CAl:=(L (Q (A (S Clw jSt) jSG)))
abbrev COm:=(L (Q (S (A Clx jSQ) jSM)))
abbrev DTE:=(A (S (S (A (A (S (S (C 9 0) (V 1)) (C 10 2)) jSc) Aq2) (V 5)) (C 3 6)) (C 31 7))
abbrev Bkq:=(A (D 5) jS0)
abbrev A5q:=(S jSQ (V 9))
abbrev jSa:=(V 23)
abbrev De4:=(A (S A5q jSa) (M (-2) A5q))
abbrev DTF:=(A (S jSN (V 24)) (M 2 jSP))
abbrev B23:=(A (S jSU jSQ) (V 9))
abbrev EeS:=(Q (A (A B23 jSM) (V 24)))
abbrev De5:=(A (A (S (A B23 jSM) jSO) jSN) (V 25))
abbrev BBD:=(M 4 jSP)
abbrev Dr5:=(A (S (A jSN jSG) BBD) (C 8 13))
abbrev DTG:=(Q (A (S (A (K 1) jSr) jSL) jSH))
abbrev DTH:=(O (Q (S CfQ (C 3 15))) (P (Q (A (S Cs7 jSt) jSC)) (Q (S (A Cl5 jSt) jSC))))
abbrev De6:=(O (Q (A C1U jSQ)) (Q (S (S (A Cl6 (C 8 13)) Amw) jSC)))
abbrev DTI:=(Q (S (A Clq jSt) jSG))
abbrev DTJ:=(Q (A (S C1S jSQ) jSM))
abbrev BKN:=(Q (D 17))
abbrev DTK:=(O BzU (Q (A (D 18) jSG)))
abbrev DTL:=(S (S (A (V 3) jSL) (V 7)) jSC)
abbrev DTM:=(S (A (A CJE (V 6)) jSL) (V 7))
abbrev De7:=(O (Q DTL) (O Aqi (O (Q (S DTM (K 2))) (Q (S (K 0) DTM)))))
abbrev De8:=(S (A (S (S jSC (V 3)) jSL) (V 7)) (K 0))
abbrev DTN:=(O (Q DTL) (O Aqi (O (Q (S De8 (K 2))) (Q (S (K 0) De8)))))
abbrev COn:=(Q (S (K 1) (V 8)))
abbrev CfR:=(A (A (D 16) (C 3 7)) (V 3))
abbrev jS3:=(C 4 15)
abbrev DTO:=(S (A (A (D 16) jS3) AkU) jSL)
abbrev DTP:=(O (Q CfR) (O (Q DTO) (Q (A (A (A (A (D 16) jS6) (V 3)) jST) (V 7)))))
abbrev De9:=(O (Q (S jSN jSO)) (Q jSN))
abbrev DTQ:=(O (Q (A (D 17) jSO)) (Q jSO))
abbrev DTR:=(O (Q (S jSO jSG)) (Q (S jSO jSM)))
abbrev DTS:=(S (S (S jS0 (V 5)) (C 4 12)) (C 4 2))
abbrev DTT:=(O jSs (O (Q (S (S jSH (C 4 9)) (C 4 2))) (Q DTS)))
abbrev DTU:=(O (Q DTO) (Q (A (S (A (A (A (D 16) jS6) jSc) jST) (C 3 5)) jS0)))
abbrev DTV:=(A (A (A (S (A (S (S (A (A (S (S (C 15 0) (C 3 1)) (C 13 2)) (C 5 3)) (C 13 4)) (C 7 5)) (C 3 6)) (C 50 7)) (C 24 8)) (C 13 9)) (C 3 10)) (C 23 11))
abbrev DTW:=(A (S (A (S (S (A (A (S (S (C 8 0) (C 1 1)) (C 8 2)) (C 3 3)) (C 9 4)) (C 4 5)) (C 5 6)) (C 31 7)) (C 17 8)) jSl)
abbrev DTX:=(A (A (S (A (S (S (A (A (S (S (C 17 0) (C 3 1)) (C 16 2)) (C 5 3)) (C 10 4)) (C 5 5)) (C 6 6)) (C 59 7)) (C 16 8)) jSl) (C 7 11))
abbrev A1B:=(L (Q jSa))
abbrev BAQ:=(L (Q (V 24)))
abbrev Dr6:=(O (Q (S jSA (S jSC (V 2)))) (Q (S (S jSC (V 2)) (K 0))))
abbrev DfA:=(O (Q (S jSA (S (V 0) jSC))) (Q (S (S (V 0) jSC) (K 0))))
abbrev B6s:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 2))))
abbrev Dr7:=(O (Q (S jSF (S jSP (C 2 20)))) (Q (S (S jSP (C 2 20)) (K 0))))
abbrev Dr8:=(O (Q (S jSF A5q)) (Q (S A5q (K 0))))
abbrev B6t:=(Q (S (V 8) (K 1)))
abbrev Aq3:=(L (O (Q (S (K 0) (V 8))) B6t))
abbrev BBE:=(A (S Aq2 (C 3 0)) jSd)
abbrev jSI:=(N (K 2))
abbrev CAm:=(M 2 (A (S (V 0) (V 3)) (V 6)))
abbrev DfB:=(O (Q (S jSF CAm)) (Q (S CAm (K 0))))
abbrev DfC:=(A (S jSN (C 4 20)) jSG)
abbrev DfD:=(O (Q (S jSI (S jSg Aq2))) (Q (S (S jSg Aq2) (K 0))))
abbrev DfE:=(S (S (C 4 13) jSN) jSO)
abbrev DfF:=(O (Q (S jSF DfE)) (Q (S DfE (K 0))))
abbrev DfG:=(O (Q (S jSI (S Aq2 (C 6 1)))) (Q (S (S Aq2 (C 6 1)) (K 0))))
abbrev Deo:=(O (Q (S jSF (S jSt jSO))) (Q (S (S jSt jSO) (K 0))))
abbrev D7S:=(Q (A (S (V 1) (C 2 2)) (V 5)))
abbrev BAR:=(S (V 0) jSk)
abbrev BPk:=(A (S (V 4) jSJ) jSK)
abbrev BRE:=(S (V 0) Aq2)
abbrev Deq:=(O (Q (S jSA BRE)) (Q (S BRE (K 0))))
abbrev B6u:=(A (C 3 0) jSr)
abbrev Der:=(S (A (S (V 0) (V 2)) jSK) jSJ)
abbrev CAn:=(A (V 0) jSl)
abbrev CAo:=(S (C 2 0) (C 4 1))
abbrev B6v:=(S (V 5) (V 1))
abbrev CfS:=(L (O (Q (S jSI B6v)) (Q (S B6v (K 0)))))
abbrev B6w:=(S (K 0) jSP)
abbrev CfT:=(Q (S jSP (K 8)))
abbrev Des:=(S (S (V 0) (C 4 20)) jSd)
abbrev Det:=(S (S (C 2 20) jSO) jSN)
abbrev AsT:=(S (V 0) (C 2 2))
abbrev Deu:=(O (Q (S jSA (V 1))) (Q (S (V 1) (K 0))))
abbrev jS7:=(L (Q (S (K 1) jSH)))
abbrev jS8:=(L (Q jSN))
abbrev CAp:=(A jSk jS3)
abbrev B6x:=(S B2v jSN)
abbrev Dev:=(O (Q (A C1U jSC)) (Q (S (S (A Cl6 (C 8 15)) AmV) jSN)))
abbrev Dew:=(Q (A (S Clp jS6) (C 2 20)))
abbrev Dex:=(Q (S (A DTD jS6) (C 2 20)))
abbrev Cl8:=(A (S Clw jS6) jSS)
abbrev DfH:=(Q (S (A Clq jS6) jSS))
abbrev DfI:=(Q (A (S C1S jSC) jSU))
abbrev B6y:=(L (Q (S (A Clx jSC) jSU)))
abbrev DsF:=(O Clr (Q (S jSM jSU)))
abbrev DsG:=(S (A (A (K 2) (V 9)) jSQ) jSC)
abbrev DfJ:=(Q (A (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 2 1)) (C 10 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 34 7)) (C 2 8)) (C 4 9)) (V 11)) jSt))
abbrev DsH:=(A (A (S (A (S (A (A (S (S (C 3 0) (V 1)) (C 3 2)) jSc) jS0) (C 3 6)) (C 13 7)) (V 8)) (C 6 9)) (C 3 13))
abbrev DfK:=(A (A (S (A (S (A (A (S (C 13 0) (C 20 2)) (C 6 3)) (C 12 4)) (C 4 6)) (C 52 7)) (C 8 8)) (C 16 9)) (C 8 13))
abbrev CEu:=(L (Q (S (K 2) jSa)))
abbrev DfL:=(A (S (A (V 9) jSQ) jSC) jSa)
abbrev Cl9:=(Q (S (K 2) (V 24)))
abbrev jSX:=(V 26)
abbrev CAq:=(L (Q (S (K 2) jSX)))
abbrev DfM:=(O (Q (S (D 0) jSc)) (Q (A (A jSF (V 0)) jSc)))
abbrev DfN:=(A (S (A jSF (V 9)) jSC) jSa)
abbrev DfO:=(Q (S (A (D 9) jSC) jSa))
abbrev DfP:=(O (Q (D 7)) (Q (A jSA (V 7))))
abbrev DfQ:=(Q (A (S (V 9) jSC) jSa))
abbrev DfR:=(S (A (S jSF (V 9)) jSC) jSa)
abbrev Ap7:=(N (K 3))
abbrev DfS:=(O (Q (S (K 1) (V 4))) (Q (A jSI (V 4))))
abbrev DfT:=(A (A (S jSY jSJ) jSK) (C 2 22))
abbrev DfU:=(S (S (A (K 4) jSJ) jSK) (C 2 22))
abbrev C1b:=(Q (S (K 5) (V 4)))
abbrev Amx:=(N (K 6))
abbrev BCF:=(N (K 12))
abbrev CEv:=(S (S (A (V 3) jSH) (V 7)) jSN)
abbrev DfV:=(S (A (A B6x (V 6)) jSH) (V 7))
abbrev DfW:=(O (Q CEv) (O BKN (O (Q (S DfV (K 2))) (Q (S (K 0) DfV)))))
abbrev CAr:=(S jSG (V 30))
abbrev DfX:=(A (S jSU (V 31)) (M (-2) (S jSC (V 9))))
abbrev DfY:=(A (S jSS (V 29)) (C (-2) 21))
abbrev CTo:=(S (V 30) jSX)
abbrev DfZ:=(A (S jSG (C 1 24)) (V 29))
abbrev Dfa:=(Q (A (S (A (K 1) jSr) jSH) jSO))
abbrev Dfb:=(L (O (Q (D 19)) (Q (D 20))))
abbrev D7W:=(O (Q (S jSS jSU)) (Q (A (D 20) jSS)))
abbrev CmA:=(A (S (S jSN (V 3)) jSH) (V 7))
abbrev DsI:=(O (Q CEv) (O BKN (O (Q (S (S CmA (K 0)) (K 2))) (Q (S (K 0) (S CmA (K 0)))))))
abbrev DsJ:=(L (O BAO (O Aqi Bdx)))
abbrev C9r:=(A (A (D 18) (C 3 7)) (V 3))
abbrev DsK:=(S (A (A (D 18) (C 4 17)) AkU) jSH)
abbrev DsL:=(O (Q C9r) (O (Q DsK) (Q (A (A (A (A (D 18) Azo) (V 3)) jST) (V 7)))))
abbrev DsM:=(O jSs (O (Q (S (S jSO (C 4 9)) (C 4 2))) (Q DTS)))
abbrev D7X:=(O (Q DsK) (Q (A (S (A (A (A (D 18) Azo) jSc) jST) (C 3 5)) jS0)))
abbrev CJF:=(A (S jSQ jSC) (V 9))
abbrev CTp:=(S jSG jS3)
abbrev CAs:=(S jSG jSX)
abbrev A0Y:=(A (A (S (A jSP jSr) jSC) (V 9)) jSa)
abbrev CJG:=(S (M 2 jSP) (C 3 22))
abbrev Bnc:=(S (S jSC (V 9)) jSa)
abbrev COo:=(S jSP (M 3 Bnc))
abbrev BBF:=(S Asw (M 4 (S jSC (V 9))))
abbrev C1c:=(Q (S (K 0) jSa))
abbrev CAt:=(O C1c (Q (S jSa (K 2))))
abbrev CTq:=(O (Q (S (K 0) BwA)) Bdx)
abbrev CAu:=(S (S BBD (C 3 0)) jSd)
abbrev CAv:=(S (K 0) jSX)
abbrev CmB:=(L (O (Q (S (K 3) (V 4))) (Q (S (V 4) (K 4)))))
abbrev DsN:=(O (Q (S (K 4) Bnc)) (Q (S Bnc (K 8))))
abbrev CmC:=(Q (S (V 11) (K 1)))
abbrev Bd1:=(O (Q (S (K 0) (V 11))) CmC)
abbrev BC8:=(L (O (Q (S (K 0) jSH)) (Q (S jSH (K 1)))))
abbrev Aic:=(L (O (Q (S (K 0) jSQ)) (Q (S jSQ (K 1)))))
abbrev BRF:=(S (A jSG jSS) (V 24))
abbrev DsO:=(O (Q (S (K 4) BRF)) (Q (S BRF (K 8))))
abbrev jSZ:=(K 16)
abbrev DsP:=(S (A (A jSP jSG) jSS) (V 25))
abbrev DsQ:=(O (Q (S (K 1) BAR)) (Q (S BAR (K 2))))
abbrev CmD:=(Q (S jSC (V 7)))
abbrev D7Y:=(B 2 (B 1 BSl (L CmD)) (B 3 Ai8 BKM))
abbrev CmE:=(B 5 BRH AyT)
abbrev CAw:=(S B2v (C 2 28))
abbrev CmF:=(Q (A (S (A jSk (K 1)) (V 3)) (V 7)))
abbrev Cs9:=(Q (A (S (A jSk jSU) (V 3)) (V 7)))
abbrev CmG:=(Q (A (S (S jSN (C 4 16)) AkU) jSC))
abbrev CtA:=(A (A Bnd jSr) jSN)
abbrev EM4:=(S (A (S AkU jSC) (C 4 16)) jSN)
abbrev CmH:=(O (Q (S (A (A (V 3) (C 3 7)) AmV) jSN)) (Q EM4))
abbrev DsR:=(O (Q (S (A (V 3) (C 3 7)) jSN)) (O (Q EM4) (Q (S (S (S (A (A AmV jSc) jST) jSk) jSU) jSN))))
abbrev CmI:=(Q (S (K 1) jSU))
abbrev CmJ:=(L (O (Q (S (A (A (V 3) jSl) (V 7)) (V 28))) (Q (A (S (S (A (A (V 3) jSl) (V 7)) (V 5)) Amw) jSH))))
abbrev CEw:=(A (V 5) Amw)
abbrev CmK:=(L (O (Q (S (S CEw jSH) (V 28))) (Q (S (S (S (S CEw jSH) (V 7)) (V 3)) jSl))))
abbrev CmL:=(O jSs (Q (S (A jSN (K 1)) (C 4 2))))
abbrev CmM:=(L (O jSs (O (Q (S (S jSN (C 4 24)) (C 4 2))) (Q (S (S Bkq (C 4 12)) (C 4 2))))))
abbrev CmN:=(L (O jSs (O (Q (S (S (D 24) jSJ) (V 2))) (Q (S (S (D 23) jSK) (V 2))))))
abbrev CmO:=(O (Q (A (A (S (S (A (V 4) (C 2 23)) (V 5)) jSL) (V 3)) jSJ)) (Q (A (A (S (S (A (A (S (A jS0 (C 4 23)) (V 5)) (V 3)) jSl) (V 28)) jSC) (V 7)) (K 1))))
abbrev C9s:=(O (Q (D 14)) (Q (A (S (S (A (A (V 3) jS0) (C 4 23)) jSH) (V 7)) jSC)))
abbrev C1d:=(O (Q (S (S (A (A Bnd (V 7)) (V 5)) jS0) (K 1))) (O (Q (S (V 3) jSH)) (Q (S (S (A jSk jSU) (V 3)) AmV))))
abbrev CtB:=(L (O BiZ (Q (S BN2 (K 2)))))
abbrev C1e:=(S (S (K 1) (V 11)) (V 7))
abbrev DsS:=(S (S (A (V 0) (C 4 11)) jSc) jSr)
abbrev C1f:=(P (F A5E DsS) (F DsS A5E))
abbrev D7Z:=(S (S (A CEw jSK) (V 3)) jSl)
abbrev C9t:=(P (F jSM D7Z) (F D7Z jSM))
abbrev DsT:=(S (S (S CEw (V 1)) jSc) jSr)
abbrev CtC:=(P (F AyS DsT) (F DsT AyS))
abbrev DsU:=(S (S (A (A (V 5) jSL) (V 9)) (V 3)) jSJ)
abbrev CtD:=(P (F jSS DsU) (F DsU jSS))
abbrev CtE:=(O (Q (S jSG jSO)) (Q jSG))
abbrev C1g:=(L (O (Q (S jSS jSM)) (Q (S jSS jSG))))
abbrev DeZ:=(O Clr (Q (S jSM jSG)))
abbrev C1h:=(Q (S jSa (K 1)))
abbrev Dea:=(L (O Aqi (O C1h (Q Bkq))))
abbrev CtF:=(L (O Aqi (O (Q (S jSL (K 1))) (Q (D 22)))))
abbrev C1i:=(O (Q (S jST (V 1))) (Q (S (A (S (S AmV (V 5)) Amw) jST) (V 1))))
abbrev CtG:=(S (A A6o AkU) (C 2 1))
abbrev Bia:=(S (V 25) (V 4))
abbrev A3j:=(A (V 25) (V 4))
abbrev CtH:=(O (Q (S Bia Amw)) (Q (S Bia (C 2 23))))
abbrev CtI:=(O (Q (A (A (S (V 25) jSL) (V 7)) jSJ)) (Q (A (S (A (A (S (A (S (C 2 25) (V 5)) (V 3)) jSU) (V 7)) jSl) (V 28)) (K 1))))
abbrev D7a:=(P (F jSX (S jSP (V 27))) (F (S jSP (V 27)) jSX))
abbrev CtJ:=(A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) (V 3)) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))
abbrev CtK:=(A (A (S (A (S (A (S (A (A (S (S (C 12 0) (C 4 1)) (C 10 2)) (V 3)) Aq2) (V 6)) (C 49 7)) (C 8 8)) (C 4 25)) jSl) jSK) (C 2 29))
abbrev CtL:=(A (A (S (A (A (A (S (S (S (C 7 0) (C 3 1)) (C 6 2)) (V 4)) jSk) (C 24 7)) (C 3 25)) jSl) (C 2 11)) (C 2 29))
abbrev CtM:=(Q (A (V 29) (V 30)))
abbrev CtN:=(Q (S (K 1) (V 30)))
abbrev DsV:=(A (A (S (V 29) jSS) jSG) (K 1))
abbrev C1j:=(O (Q (A (A (V 29) jSG) (K 1))) (Q DsV))
abbrev C9u:=(Q (S (D 10) (K 1)))
abbrev C1V:=(O C9u (Q jSJ))
abbrev CEx:=(O (Q (S (K 0) jSO)) (Q (S jSO (K 1))))
abbrev C9q:=(L (O (Q (S jSA (V 4))) (Q (S (V 4) (K 0)))))
abbrev C1W:=(L (O (Q (S jSA (V 29))) (Q (S (V 29) (K 0)))))
abbrev Amy:=(S (A jSO jSM) (V 30))
abbrev AxI:=(L (O (Q (S (K 0) (V 6))) (Q (S (V 6) (K 1)))))
abbrev DIm:=(Q (S jSP (K 0)))
abbrev DsW:=(O (Q (S jSI jSP)) DIm)
abbrev D7b:=(O (Q (S (K 0) Amy)) (Q (S Amy (K 2))))
abbrev AmW:=(L (O (Q (S (K 0) jSL)) (Q (S jSL (K 1)))))
abbrev jSf:=(L (O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 1)))))
abbrev BVk:=(S jSk (V 3))
abbrev DsX:=(O (Q (S (K 0) BVk)) (Q (S BVk (K 1))))
abbrev BZY:=(O (Q (S (K 0) (V 3))) (Q (S (V 3) (K 1))))
abbrev AkS:=(L (O (Q (S (K 0) jSC)) (Q (S jSC (K 1)))))
abbrev DsY:=(O (Q (S (K 0) (V 25))) (Q (S (V 25) (K 1))))
abbrev DsZ:=(O (Q (S (K 0) CAn)) (Q (S CAn (K 1))))
abbrev C1X:=(O (Q (S (K 0) BN1)) (Q (S BN1 (K 1))))
abbrev Dsa:=(O (Q (S jSA (S (V 0) jSH))) (Q (S (S (V 0) jSH) (K 0))))
abbrev CAx:=(A jSr (V 3))
abbrev C1Y:=(L (O (Q (S (K 0) jSU)) (Q (S jSU (K 1)))))
abbrev jSi:=(L (O (Q (S (K 0) (V 2))) (Q (S (V 2) (K 1)))))
abbrev A6q:=(N jSZ)
abbrev DIn:=(O (Q (S jSI (V 0))) (Q (S (V 0) (K 0))))
abbrev BC9:=(S jSH (V 2))
abbrev C1Z:=(L (O (Q (S jSA BC9)) (Q (S BC9 (K 0)))))
abbrev ApC:=(A jSr jSH)
abbrev EeT:=(O (Q (S jSA ApC)) (Q (S ApC (K 0))))
abbrev D7c:=(O (Q (S (K 2) jSa)) (Q (S jSa (K 4))))
abbrev Dr9:=(O (Q (S (K 0) ApC)) (Q (S ApC (K 1))))
abbrev C1a:=(L (O (Q (S (K 0) (V 7))) BzR))
abbrev CJH:=(Q (S (V 5) (K 1)))
abbrev jSm:=(L (O (Q (S (K 0) (V 5))) CJH))
abbrev BVl:=(A (V 2) jSK)
abbrev D7U:=(O (Q (S (K 1) BC9)) (Q (S BC9 (K 2))))
abbrev DS6:=(L (O (Q (S (K 1) ApC)) (Q (S ApC (K 2)))))
abbrev DsA:=(O (Q (S jSA BVl)) (Q (S BVl (K 0))))
abbrev CJI:=(O (Q (S (K 3) jSL)) (Q (S jSL (K 4))))
abbrev C9v:=(L (O (Q (S Ap7 jSJ)) (Q (S jSJ jSI))))
abbrev DsB:=(O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 2))))
abbrev D7V:=(B 7 AwW (B 8 Cs6 (L (Q BN1))))
abbrev DsC:=(B 11 (B 10 (L (Q CAw)) (L (Q (S (C 2 28) jSH)))) (B 12 (L (Q BwA)) BMj))
abbrev Ezl:=(S (A (A jSA (V 0)) jST) jSH)
abbrev DsD:=(A (S (A (S (A (S (A (A (S (S (C 34 0) (C 10 1)) (C 36 2)) (C 12 3)) (C 12 4)) (C 12 6)) (C 115 7)) (C 12 8)) (C 12 25)) (C 9 10)) (C 10 29))
abbrev CEy:=(S (C 4 14) A6o)
abbrev Ezm:=(O (Q (S jSA CEy)) (Q (S CEy (K 0))))
abbrev DsE:=(O (Q (S (K 2) ApC)) (Q (S ApC (K 3))))
abbrev A5F:=(N (K 10))
abbrev CJJ:=(S (V 2) jS0)
abbrev Dsb:=(O (Q (S jSF jSJ)) (Q (S jSJ Ap7)))
abbrev D7d:=(O (Q (S (K 4) jSL)) (Q (S jSL (K 5))))
abbrev C1k:=(L (O (Q (S (K 2) jSL)) (Q (S jSL (K 3)))))
abbrev BVm:=(O (Q (S (K 1) jSL)) (Q (S jSL (K 2))))
abbrev Dsc:=(O (Q (S (K 5) jSL)) (Q (S jSL (K 6))))
abbrev Dsd:=(O (Q (S (N (K 5)) jSJ)) (Q (S jSJ jSF)))
abbrev C1l:=(Q (S (K 0) jSG))
abbrev CEp:=(O C1l (Q (S jSG (K 1))))
abbrev BgN:=(N (K 20))
abbrev CEq:=(S CmA jSk)
abbrev BKO:=(L (Q (V 0)))
abbrev BGW:=(L (Q (V 1)))
abbrev AlX:=(L (Q (S (S (K 1) (V 0)) (V 2))))
abbrev Bsv:=(B 1 BKO (B 2 BGW AlX))
abbrev jSn:=(L (Q (S (K 1) (V 5))))
abbrev Aq4:=(L (Q (V 4)))
abbrev BFF:=(L (Q (A (V 3) (V 0))))
abbrev Dse:=(B 4 jSn (B 5 Aq4 BFF))
abbrev jS1:=(S jSc (V 6))
abbrev jSj:=(L (Q (S (A (S jS1 (C 4 2)) (C 3 0)) (V 1))))
abbrev Dsf:=(A (S (A (V 9) (V 3)) (V 4)) (V 6))
abbrev jSb:=(L (P (F jSJ Dsf) (F Dsf jSJ)))
abbrev jS4:=(L (Q (A jSK jSO)))
abbrev jS2:=(L (Q (S (K 1) jSO)))
abbrev AvM:=(L (Q (S (K 8) jSN)))
abbrev AzE:=(L (P (F (V 7) (K 0)) (Q (V 7))))
abbrev DIp:=(Q (S (A (V 4) (V 0)) (V 6)))
abbrev A3i:=(L DIp)
abbrev DIq:=(O (Q (V 6)) (Q (A (V 3) (V 6))))
abbrev jSo:=(L (O jSs B2x))
abbrev ENB:=(O (Q (V 6)) (Q (S (A (V 3) (V 6)) (K 1))))
abbrev AxF:=(L (O (Q (A (S (A jSK (V 3)) (V 4)) (V 6))) (Q (S (A (S jSK (V 3)) (V 4)) (V 6)))))
abbrev Dsg:=(A (A (S (S (S (A jSK jSJ) (V 9)) (V 8)) jST) (V 6)) (V 4))
abbrev BSi:=(L (Q (A (A Dsg (V 5)) (K 1))))
abbrev AkT:=(S (V 7) jSN)
abbrev CEr:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 92000 0) (C 108053 2)) (C 30000 3)) (C 59300 4)) (C 29300 5)) (C 3400 6)) (C 55225 7)) (C 30000 12)) (M 2000 AkT)))))
abbrev jSD:=(S (V 4) (V 5))
abbrev jSp:=(L (O (Q (S jSI jSD)) (Q (S jSD (K 0)))))
abbrev BVn:=(O (Q (S (K 0) jSN)) (Q (S jSN (K 8))))
abbrev C1m:=(L (O (Q (S A6q AkT)) (Q (S AkT (K 0)))))
abbrev jS9:=(L (O (Q (S (K 0) jSD)) (Q (S jSD (K 2)))))
abbrev C1n:=(B 4 jSn jSj)
abbrev C1o:=(B 8 jS4 jS2)
abbrev A3k:=(L (Q (S (V 7) (K 8))))
abbrev A5G:=(S (V 4) (V 7))
abbrev Avp:=(L (Q A5G))
abbrev Dsh:=(Q (S (A (V 4) (V 0)) jST))
abbrev CI8:=(O (Q (S (A (V 6) (V 4)) jST)) Dsh)
abbrev C1p:=(L (Q (S (V 0) (V 1))))
abbrev C9w:=(B 1 BKO C1p)
abbrev BFG:=(B 2 C9w (B 3 BGW (B 4 AtX AlX)))
abbrev Dsi:=(B 8 jSj (B 9 jSV jSh))
abbrev Ak3:=(L (Q (A jSQ (V 0))))
abbrev A5r:=(L (Q (A jSL (V 0))))
abbrev C9x:=(B 14 AwW jS7)
abbrev Ap6:=(L (P (F (V 4) (A jSL jS6)) (F (A jSL jS6) (V 4))))
abbrev Ag8:=(L (P (F (A (V 8) jSQ) (A Amw jSH)) (F (A Amw jSH) (A (V 8) jSQ))))
abbrev jSe:=(L (P (F (V 9) (K 0)) (Q (V 9))))
abbrev CEs:=(S (V 4) (V 6))
abbrev Avq:=(L (P (F (V 3) CEs) (F CEs (V 3))))
abbrev BCE:=(L (P (F jSJ (K 0)) (Q jSJ)))
abbrev jSu:=(S jSQ (V 6))
abbrev BVo:=(O (Q (S jSI jSu)) (Q (S jSu (K 0))))
abbrev Bd2:=(O (Q (S jSF jSu)) (Q (S jSu jSI)))
abbrev A5s:=(L (O (Q (S (K 0) jSu)) (Q (S jSu (K 2)))))
abbrev Ahk:=(L (O (Q (S (K 0) jS1)) (Q (S jS1 (K 1)))))
abbrev BFH:=(L (O (Q (S jSA jSg)) (Q (S jSg (K 0)))))
abbrev BN3:=(L (O (Q (S (K 2) jSD)) (Q (S jSD (K 4)))))
abbrev BZZ:=(B 1 BKO (B 2 C1p BGW))
abbrev BMk:=(L (Q (V 5)))
abbrev CI9:=(B 6 BMk jSn)
abbrev C1q:=(B 8 jSj jSV)
abbrev C1r:=(O (Q (S (K 7) (V 7))) (O (Q (S (V 7) (K 9))) (O C1b (O (Q (S (V 4) (K 7))) (O (Q (S (K 9) (V 6))) (O (Q (S (V 6) (K 11))) (O (Q (S (K 4) (V 3))) (O (Q (S (V 3) (K 6))) (O (Q (S (V 0) (K 1))) (O (Q (S (D 0) (K 1))) (O B6t (O (Q (S (D 8) (K 1))) (O CJH (O (Q (S (D 5) (K 1))) (Q (S jSQ (K 3)))))))))))))))))
abbrev jSv:=(L (O jSs CJH))
abbrev Avr:=(L (P (F (V 6) (S (A jST (V 8)) (V 4))) (F (S (A jST (V 8)) (V 4)) (V 6))))
abbrev AxG:=(L (Q (S (S (A jS0 (V 0)) (C 4 2)) (V 6))))
abbrev AyR:=(L (Q (S (A (A (S (A AkU Aq2) jSk) (C 5 0)) (K 2)) (C 5 6))))
abbrev Axu:=(L (O jSs B6t))
abbrev C1t:=(L (O (Q (S (K 0) AkT)) (Q (S AkT jSZ))))
abbrev Ai7:=(S (V 4) (V 3))
abbrev AxH:=(L (O (Q (S (K 0) Ai7)) (Q (S Ai7 (K 1)))))
abbrev AtW:=(L (O (Q (S jSA jSK)) (Q (S jSK (K 0)))))
abbrev AzD:=(S jSJ jSO)
abbrev CJA:=(O (Q (S (K 8) AzD)) (Q (S AzD (K 10))))
abbrev C1u:=(L (O (Q (S Amx jSu)) (Q (S jSu jSF))))
abbrev Bd3:=(O (Q Bnd) (Q (S jSC (K 2))))
abbrev C9y:=(L (O (Q (S (K 4) jSD)) (Q (S jSD (K 6)))))
abbrev A1A:=(L (O (Q (S jSA Ai7)) (Q (S Ai7 (K 0)))))
abbrev Aq1:=(L (O (Q (S jSA jS1)) (Q (S jS1 (K 0)))))
abbrev jSR:=(S (A jSK jSJ) (V 7))
abbrev C9z:=(L (O (Q (S jSI jSR)) (Q (S jSR jSA))))
abbrev A1C:=(L (O (Q (S jSA jSR)) (Q (S jSR (K 0)))))
abbrev BVq:=(O (Q (S (K 0) jSR)) (Q (S jSR (K 1))))
abbrev BMl:=(L (O (Q (S (K 1) Ai7)) (Q (S Ai7 (K 2)))))
abbrev BN4:=(L (O (Q (S (K 1) jSR)) (Q (S jSR (K 2)))))
abbrev CEt:=(O (Q (S jSI A5G)) (Q (S A5G jSA)))
abbrev CJB:=(O (Q (S (K 10) jSD)) (Q (S jSD (K 12))))
abbrev C1v:=(L (O (Q (S (K 30) AzD)) (Q (S AzD (K 32)))))
abbrev C90:=(L (O (Q (S jSZ AkT)) (Q (S AkT (K 32)))))
abbrev BSk:=(L (O (Q (S (K 8) jSD)) (Q (S jSD (K 10)))))
abbrev DIr:=(L (O (Q (S (K 14) jSD)) (Q (S jSD jSZ))))
abbrev DIs:=(L (O (Q (S (K 9) jSR)) (Q (S jSR (K 10)))))
abbrev C91:=(L (O (Q (S (K 32) AkT)) (Q (S AkT (K 48)))))
abbrev Dsj:=(O (Q (S (K 24) jSD)) (Q (S jSD (K 26))))
abbrev C92:=(L (O (Q (S (K 5) jSR)) (Q (S jSR (K 6)))))
abbrev BI7:=(L (O jSs (Q (D 6))))
abbrev A3h:=(L (Q (S (K 1) jSM)))
abbrev BKL:=(L (Q (A (S jSG jSQ) jSM)))
abbrev CJC:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 159500 0) (C 154033 2)) (C 45750 3)) (C 77950 4)) (C 32200 5)) (C 31350 6)) (C 45750 7)) (C 45750 12)) (M 4250 AkT)) (C 3600 19)))))
abbrev Axt:=(S jSu jSM)
abbrev Bib:=(O (Q (S jSI Axt)) (Q (S Axt (K 0))))
abbrev CfG:=(B 1 BKO BGW)
abbrev EM3:=(B 2 CfG (B 3 AlX C1n))
abbrev D7e:=(B 8 jSb (B 9 jS4 jS2))
abbrev FSK:=(O DIp (Q (S (S (A (V 6) (V 4)) jST) (V 8))))
abbrev BMi:=(L (Q (S (A jS0 (V 0)) (V 6))))
abbrev CfH:=(O (Q (D 10)) (O Dsh (O (Q (A (S (S jSG jSQ) jSJ) (K 1))) (O (Q (A (A (A (S (S AyS jSt) jST) (V 4)) (V 0)) (K 2))) (Q (A (A (S jSG jS0) (V 5)) (V 8)))))))
abbrev BVr:=(O (Q (S jSI Ai7)) (Q (S Ai7 jSA)))
abbrev DIt:=(L (O (Q (S (K 6) jSD)) (Q (S jSD (K 8)))))
abbrev A4R:=(L (Q (S (A (A (V 4) (V 0)) jSK) (V 7))))
abbrev Dsk:=(B 6 BMk (B 7 jSn jSj))
abbrev Cs2:=(B 10 jSh Ak3)
abbrev D7f:=(B 8 Dsk (B 9 jSV Cs2))
abbrev D7g:=(B 15 Ap6 (B 16 Ag8 jSb))
abbrev A5p:=(L (O jSs COn))
abbrev C93:=(O (Q (S (K 2) jSC)) (Q (S jSC (K 3))))
abbrev jSB:=(S (V 3) (V 7))
abbrev Dsl:=(O (Q (S jSI jSB)) (Q (S jSB jSA)))
abbrev COp:=(O (Q (S jSA jSQ)) (Q (S jSQ (K 0))))
abbrev Dsm:=(O (Q (S jSA jSB)) (Q (S jSB (K 0))))
abbrev D7Q:=(O (Q (S (K 3) jSC)) (Q (S jSC (K 4))))
abbrev BUI:=(S (V 6) (V 7))
abbrev BgQ:=(O (Q (S (K 1) jS1)) (Q (S jS1 (K 2))))
abbrev Dei:=(O COn (Q CJD))
abbrev D7h:=(O (Q (S Amx Axt)) (Q (S Axt jSF)))
abbrev DIu:=(L (O (Q (S (K 30) jSD)) (Q (S jSD (K 32)))))
abbrev Dsn:=(O (Q (S (K 48) AkT)) (Q (S AkT (K 64))))
abbrev Cs3:=(O (Q (S (K 2) jS1)) (Q (S jS1 (K 3))))
abbrev Drz:=(O (Q (S (K 5) jSC)) (Q (S jSC (K 6))))
abbrev DIv:=(L (O (Q (S (K 4) jS1)) (Q (S jS1 (K 5)))))
abbrev D7i:=(O (Q (S (N (K 7)) jSB)) (Q (S jSB Amx)))
abbrev Bic:=(O (Q (S (K 2) jSR)) (Q (S jSR (K 3))))
abbrev D7j:=(O (Q (S (K 8) jSC)) (Q (S jSC (K 9))))
abbrev DIw:=(B 10 jSj jSV)
abbrev A2u:=(L (Q (A (A jSG jSC) (K 1))))
abbrev A8c:=(L (O (Q (A (A (S Dsg jS3) (V 5)) jSH)) (Q (S jSR jSG))))
abbrev BN5:=(L (O (Q (S (S (S (S (A (S (S (A (A (V 9) (V 8)) jST) (V 6)) (V 4)) jS3) (V 5)) jSH) jSK) jSJ)) (Q (S (S (S (A (S (S (A (A (V 9) (V 8)) (V 7)) (V 6)) (V 4)) jS3) (V 5)) jSH) jSG))))
abbrev BRG:=(L (O (Q (S (S (A jSG (V 7)) jSK) jSJ)) (Q (A (A (S (A (A (S (S (S jSG (V 7)) (V 9)) (V 8)) (V 6)) (V 4)) jS3) (V 5)) jSH))))
abbrev CJK:=(L (Q (S jSA (A (S (A (A (S (S (S (A (A (S (C 1485036 0) (C 1406020 2)) (C 374585 3)) (C 846610 4)) (C 353635 5)) (C 334454 6)) (C 374585 7)) (C 374585 12)) (M 55774 AkT)) (C 59195 13)) (C 4766 19)))))
abbrev D7k:=(O (Q (S jSI AzD)) (Q (S AzD (K 0))))
abbrev Bdt:=(L (O (Q (S jSA jSG)) B2y))
abbrev BVp:=(L (O (Q (S jSI jSG)) B2y))
abbrev DIx:=(L (O (Q (S (K 2) jSu)) (Q (S jSu (K 4)))))
abbrev Dej:=(B 4 AlX jSn)
abbrev D7l:=(B 13 (B 12 Ap6 Ag8) (B 14 jSb jS4))
abbrev Dso:=(B 2 CfG (B 3 AtX AlX))
abbrev CTr:=(B 5 AlX BMk)
abbrev Bid:=(B 3 BZZ (B 4 AtX CTr))
abbrev COq:=(B 7 jSn C1q)
abbrev C94:=(B 15 jS7 Ap6)
abbrev Dsp:=(O (Q (S jSY jSu)) (Q (S jSu Amx)))
abbrev CJL:=(O CmD (Q (S (S (D 19) jSC) (K 1))))
abbrev D7m:=(O (Q (S (K 2) jSG)) (Q (S jSG (K 4))))
abbrev DIy:=(O Clu (Q (S jSG jSI)))
abbrev Dsq:=(O (Q (S Amx jSG)) (Q (S jSG jSF)))
abbrev DIz:=(O (Q (S (K 6) jSC)) (Q (S jSC (K 7))))
abbrev D7n:=(O (Q (S jSC (K 8))) (O (Q (S (K 6) jSC)) CJL))
abbrev D7o:=(O (Q (S (K 11) jSC)) (Q (S jSC (K 12))))
abbrev Dsr:=(O (Q (S (K 7) jSL)) (Q (S jSL (K 8))))
abbrev DI0:=(L (O (Q (S jSY jSG)) (Q (S jSG Amx))))
abbrev D7p:=(O (Q (S (K 6) jSL)) (Q (S jSL (K 7))))
abbrev Dss:=(O (Q (S (K 4) jSG)) (Q (S jSG (K 6))))
abbrev BAN:=(L (O (Q (A (S (S (V 3) (V 8)) jST) jSd)) (Q (A (S jSc (V 4)) jSd))))
abbrev CJM:=(L (Q (S jSA (A (S (S (A (A (S (C 800 0) (C 1452 2)) (C 400 3)) (C 800 4)) (C 400 5)) (C 775 7)) (C 400 12)))))
abbrev jSw:=(L (Q (S (V 7) jSZ)))
abbrev CTs:=(B 2 C9w (B 3 BGW AtX))
abbrev DI1:=(B 7 Aq4 C1q)
abbrev Bie:=(O (Q (S jSA (V 3))) (Q (S (V 3) (K 0))))
abbrev CZQ:=(Q (S (V 7) (K 32)))
abbrev BBC:=(L (O (Q (S jSZ (V 7))) CZQ))
abbrev D7q:=(B 7 jSn (B 8 Aq4 BFF))
abbrev ENC:=(B 14 Ap6 (B 15 Ag8 jSb))
abbrev BwB:=(O BzR (O (Q (S (D 7) (K 1))) (O (Q (D 4)) (O B2x (O (Q (D 6)) (Q (S (V 6) (K 2))))))))
abbrev Dr0:=(Q (S (K 15) jSS))
abbrev Dek:=(Q (S (K 1) jSa))
abbrev CfI:=(L (Q (A jSM (K 8))))
abbrev END:=(O (Q (S jSS (K 8))) (Q (A jSM (K 4))))
abbrev Dst:=(A (S (S jSc (K 2)) (V 4)) jSd)
abbrev DI2:=(L (O jSs (O (Q (A (S (V 3) (K 1)) jSd)) (Q Dst))))
abbrev D7r:=(O jSs (O (Q (S (S (K 1) jSd) (V 3))) (Q Dst)))
abbrev Cly:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 1294 0) (C 1452 2)) (C 363 3)) (C 888 4)) (C 443 5)) (C 4 6)) (C 726 7)) (C 363 12)) (C 41 13)) (C 363 20)))))
abbrev Bif:=(A (V 5) jSJ)
abbrev CZR:=(S Bif (V 9))
abbrev Aib:=(S CZR jSS)
abbrev ENE:=(O (Q (S A6q Aib)) (Q (S Aib (K 0))))
abbrev jSx:=(S (S jSJ (V 9)) jSO)
abbrev ENF:=(O (Q (S jSI jSx)) (Q (S jSx (K 0))))
abbrev Bbi:=(S jSS jSa)
abbrev EeW:=(O (Q (S (K 12) Bbi)) (Q (S Bbi jSZ)))
abbrev ENG:=(O (Q (S jSA (V 6))) (Q (S (V 6) (K 0))))
abbrev D7R:=(Q (S (K 0) Aib))
abbrev DTA:=(Q (S Aib jSZ))
abbrev DI3:=(B 3 BZZ (B 4 AlX (B 5 BMk jSn)))
abbrev CZS:=(O (Q (A (A (S (S (V 11) (V 8)) jST) (V 6)) (V 4))) (Q (A (A (S (C 2 11) jST) (V 4)) (V 0))))
abbrev BzS:=(L (Q jSS))
abbrev Ezn:=(A (S (S jSM (V 11)) (V 5)) jSU)
abbrev C1T:=(S (S (V 11) (V 7)) (V 24))
abbrev EeX:=(S (S (A (V 11) (V 5)) (V 7)) jSU)
abbrev Ezo:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 1))))
abbrev jSq:=(S (M 3 jSD) jST)
abbrev Bp5:=(O (Q (S jSI jSq)) (Q (S jSq (K 0))))
abbrev BSj:=(S (M 3 (S Bif jSa)) AkU)
abbrev Cl0:=(S (S CZR (V 7)) jSS)
abbrev Bsw:=(O (Q (S jSF jSq)) (Q (S jSq jSI)))
abbrev BwC:=(O (Q (S (K 0) jSq)) (Q (S jSq (K 2))))
abbrev Bp6:=(O (Q (S (K 2) jSq)) (Q (S jSq (K 4))))
abbrev DI4:=(B 9 BFF jSj)
abbrev Cl1:=(S (K 1) jSS)
abbrev Cl2:=(L (Q (S jSA (A (A (S (S (S (A (A (S (S (C 2022304 0) (C 605536 1)) (C 1788864 2)) (C 692976 3)) (C 626336 4)) (C 251536 5)) (C 246528 6)) (C 643743 7)) (C 692976 12)) (C 159088 19)))))
abbrev BN0:=(S Ai7 jSS)
abbrev Del:=(L (O (Q (S (K 0) BN0)) (Q (S BN0 (K 2)))))
abbrev CTt:=(O (Q (S (K 0) CEs)) (Q (S CEs (K 1))))
abbrev CZT:=(O (Q (S (K 0) jSK)) (Q (S jSK (K 1))))
abbrev ENH:=(O (Q (S (K 6) jSR)) (Q (S jSR (K 7))))
abbrev BZa:=(O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 48))))
abbrev DI5:=(O (Q (S (K 48) (V 7))) (Q (S (V 7) (K 64))))
abbrev ENI:=(O (Q (S (K 40) jSD)) (Q (S jSD (K 42))))
abbrev DI6:=(O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 80))))
abbrev ENJ:=(O (Q (S (K 80) (V 7))) (Q (S (V 7) (K 96))))
abbrev ENK:=(O (Q (S (K 20) jSD)) (Q (S jSD (K 22))))
abbrev ENL:=(O (Q (S (K 4) jSR)) (Q (S jSR (K 5))))
abbrev ENM:=(O (Q (S (K 3) jSR)) (Q (S jSR (K 4))))
abbrev ENN:=(O (Q (S (N (K 15)) jSB)) (Q (S jSB (N (K 14)))))
abbrev EM5:=(O (Q (S (K 13) jSR)) (Q (S jSR (K 14))))
abbrev EeU:=(O (Q (S jSA jSL)) (Q (S jSL (K 0))))
abbrev Bsx:=(O (Q (S Ap7 jS1)) (Q (S jS1 jSI)))
abbrev EM6:=(O (Q (S (K 0) (V 1))) (Q (S (V 1) (K 1))))
abbrev CTu:=(B 4 CTs (B 6 CTr (B 7 jSn Aq4)))
abbrev A4S:=(L (Q (A jSK jSQ)))
abbrev AwV:=(L (Q (S (K 1) jSQ)))
abbrev EM7:=(B 19 (B 18 Ai8 AzE) (B 20 A3i jSo))
abbrev EeV:=(S (S (S (V 9) (V 5)) jSJ) (K 1))
abbrev F2R:=(S (A (A jSO (V 5)) jSJ) (V 9))
abbrev EM8:=(O (Q CZR) (Q (A (A (S (S jSO (V 5)) jSJ) (V 9)) (K 2))))
abbrev COr:=(L (Q (S jSA (A (A (S (S (S (A (A (S (C 55100 0) (C 54813 2)) (C 24900 3)) (C 20400 4)) (C 9100 5)) (C 4400 6)) (C 23200 7)) (C 11300 12)) (C 13600 18)))))
abbrev jSE:=(S CZR jSC)
abbrev DTB:=(L (O (Q (S jSF jSE)) (Q (S jSE (K 0)))))
abbrev jSy:=(S (S jSJ (V 9)) jSQ)
abbrev A5D:=(L (O (Q (S (K 0) jSE)) (Q (S jSE (K 4)))))
abbrev Dem:=(B 2 CfG (B 3 AlX jSn))
abbrev EM9:=(B 6 (B 5 jSj jSV) (B 7 A4S AwV))
abbrev BXp:=(L (O (Q (D 7)) (Q (S (V 7) jSH))))
abbrev C95:=(S jSH (C 8 19))
abbrev Bp7:=(L (Q (A (A jSO jSG) jSC)))
abbrev FSJ:=(B 4 Dso (B 6 (B 5 BMk jSn) DI1))
abbrev CZU:=(B 10 jSh jSb)
abbrev ENA:=(O C9u (O (Q (D 11)) (Q (A (A (S jSO (V 11)) jSG) jSM))))
abbrev COs:=(S (S (A (V 5) (V 11)) (V 7)) jSM)
abbrev EeY:=(O (Q (S jSI COs)) (Q (S COs (K 0))))
abbrev ENO:=(B 17 jSW (B 18 Ai8 jSw))
abbrev DIo:=(Q (S jSH jSZ))
abbrev CZV:=(O (Q (S jSH (V 7))) (Q (S (V 7) AmV)))
abbrev Bdu:=(S (V 7) A6o)
abbrev ENP:=(O (Q (S (S (S (V 7) (V 5)) jSJ) jSO)) (Q (S (S (A Bif jSO) (V 7)) AyS)))
abbrev ENQ:=(O (Q (S (S (S (A (V 7) AyS) (V 5)) jSJ) jSO)) (Q (S (S (A Bif jSO) (V 7)) (C 4 19))))
abbrev Deb:=(L (O (Q (S (K 6) jSq)) (Q (S jSq (K 8)))))
abbrev Dec:=(L (O (Q (S (K 4) jSq)) (Q (S jSq (K 6)))))
abbrev jSz:=(S (M 3 (S Bif jSC)) AkU)
abbrev CZW:=(O (Q (S jSF jSz)) (Q (S jSz (K 0))))
abbrev CfJ:=(O (Q (S (K 0) jSz)) (Q (S jSz (K 4))))
abbrev DS7:=(L (O (Q (S BCF jSz)) (Q (S jSz jSY))))
abbrev jS5:=(S (S (C 3 10) (C 3 13)) AkU)
abbrev CfK:=(O (Q (S jSF jS5)) (Q (S jS5 jSI)))
abbrev Cl3:=(O (Q (S (K 0) jS5)) (Q (S jS5 (K 2))))
abbrev DIl:=(O (Q (S jSI jS5)) (Q (S jS5 (K 0))))
abbrev CfL:=(O (Q (S (K 4) jSz)) (Q (S jSz (K 8))))
abbrev BVs:=(S (V 8) jSL)
abbrev Bp8:=(O (Q (S (K 0) BVs)) (Q (S BVs (K 2))))
abbrev ENR:=(O (Q (S (K 12) jSE)) (Q (S jSE jSZ)))
abbrev Cl4:=(O (Q (S jSY jSz)) (Q (S jSz jSF)))
abbrev CTv:=(S (C 3 3) jST)
abbrev DS8:=(L (O (Q (S jSA CTv)) (Q (S CTv (K 0)))))
abbrev CfM:=(O (Q (S Amx jS5)) (Q (S jS5 jSF)))
abbrev EeZ:=(O (Q (S (K 14) jSy)) (Q (S jSy jSZ)))
abbrev CTw:=(S (C 3 6) AkU)
abbrev DS9:=(L (O (Q (S jSA CTw)) (Q (S CTw (K 0)))))
abbrev CfN:=(O (Q (S (K 0) CTw)) (Q (S CTw (K 1))))
abbrev Ded:=(L (O (Q (S (K 10) jSq)) (Q (S jSq (K 12)))))
abbrev Dee:=(L (O (Q (S (K 8) jSq)) (Q (S jSq (K 10)))))
abbrev ENS:=(O (Q (S (N (K 36)) jSz)) (Q (S jSz (N (K 32)))))
abbrev Deg:=(L (O (Q (S (K 12) jSq)) (Q (S jSq (K 14)))))
abbrev D7s:=(B 7 Aq4 (B 8 BFF jSj))
abbrev ENT:=(B 6 DI3 (B 9 D7s (B 11 (B 10 jSV jSb) (B 12 A4S AwV))))
abbrev CTx:=(L (Q (S jSA (A (A (S (A (S (S (S (A (A (S (S (C 18302038941 0) (C 9437893904 1)) (C 15299719616 2)) (C 4718946952 3)) (C 8136035797 4)) (C 3417088845 5)) (C 3172846107 6)) (C 4718946952 7)) (C 241933251 8)) (C 241933251 14)) (C 4718946952 12)) (C 569129893 17)))))
abbrev Bbj:=(O (Q (S jSI BVs)) (Q (S BVs (K 0))))
abbrev Deh:=(B 9 jSj jSV)
abbrev ENU:=(B 5 BFG (B 7 CI9 Dsi))
abbrev Bp9:=(B 11 jSb A4S)
abbrev ENV:=(B 13 Bd0 (B 14 AwV A8e))
abbrev Dey:=(L (O (Q (S jSH (V 7))) (O (Q Bdu) (Q (S jSN (V 7))))))
abbrev Dez:=(Q (A (S jSN (V 7)) jSH))
abbrev ENW:=(O (Q (S (K 0) (S (C 3 4) jST))) (Q (S (S (C 3 4) jST) (K 1))))
abbrev BZb:=(S (V 3) AmV)
abbrev Eea:=(O (Q (S jSA BZb)) (Q (S BZb (K 0))))
abbrev ENX:=(O (Q (S (K 0) Bdu)) (Q (S Bdu jSZ)))
abbrev D7t:=(O (Q (S (K 20) jSE)) (Q (S jSE (K 24))))
abbrev Dr1:=(L (O (Q (S (K 0) CTv)) (Q (S CTv (K 1)))))
abbrev D7u:=(O (Q (S Ap7 jSB)) (Q (S jSB jSI)))
abbrev Cs4:=(L (Q (A jSO jSC)))
abbrev Cs5:=(L (Q (S jSA (A (A (A (S (A (S (S (S (A (A (S (C 5831375680 0) (C 5620137451 2)) (C 2617931920 3)) (C 1993901250 4)) (C 700403130 5)) (C 1517298430 6)) (C 1272229840 7)) (C 357210430 8)) (C 357210430 14)) (C 1293498120 12)) (C 331108450 17)) (C 1324433800 18)))))
abbrev Eeb:=(O (Q (S jSA jSO)) (Q (S jSO (K 0))))
abbrev CfO:=(L (Q (S (K 3) jSS)))
abbrev DI7:=(Q (A jSM jSS))
abbrev CZX:=(L (Q (S jSA (A (S (A (S (S (S (A (A (S (C 29200 0) (C 36542 2)) (C 16200 3)) (C 16200 4)) (C 7400 5)) (C 2800 6)) (C 15425 7)) (C 4400 12)) (C 2200 13)) (C 11800 20)))))
abbrev De0:=(L (O (Q (S (K 0) jSx)) (Q (S jSx (K 2)))))
abbrev D7v:=(O (Q (S (K 4) Aib)) (Q (S Aib (K 8))))
abbrev D7w:=(O (Q (S jSA BUI)) (Q (S BUI (K 0))))
abbrev Dr2:=(O D7R (Q (S Aib (K 4))))
abbrev D7x:=(O (Q (S (K 8) Aib)) (Q (S Aib (K 12))))
abbrev CZY:=(S (A (V 5) (V 11)) jSU)
abbrev C9p:=(L (Q (S jSA (A (A (A (S (S (S (A (A (S (C 88552400 0) (C 99711623 2)) (C 32565225 3)) (C 49841075 4)) (C 20724950 5)) (C 17857075 6)) (C 31702950 7)) (C 29116125 12)) (C 1074725 17)) (C 3449100 18)))))
abbrev D7T:=(L (P (F jSH (C 4 19)) (F (C 4 19) jSH)))
abbrev CfP:=(L (Q (S jSA (A (S (S (S (A (A (S (C 46176 0) (C 48400 2)) (C 7900 3)) (C 32100 4)) (C 14381 5)) (C 6676 6)) (C 17719 7)) (C 17719 12)))))
abbrev jNB:=(B 52 (B 26 (B 13 (B 6 (B 3 (B 1 jSV (B 2 (L (Q (A (D 7) jSL))) AuM)) (B 4 A8d (B 5 Bp4 (L (Q (A (D 11) jSL)))))) (B 9 (B 7 BKM (B 8 BRH AyT)) (B 11 (B 10 jSW (L (Q (S CfQ jSC)))) (B 12 (L (Q CJE)) BZc)))) (B 19 (B 16 (B 14 BMj (B 15 B6o Bd0)) (B 17 jSh (B 18 Bdv A8f))) (B 22 (B 20 (L (O (Q Bdz) (Q (A (S (A (S (D 1) (V 5)) jST) jSt) jS6)))) (B 21 (L (Q (A Bbl jSC))) (L (Q (A Bdw Azo))))) (B 24 (B 23 (L (Q (S Bbm Azo))) (L DTC)) (B 25 (L De3) CAl))))) (B 39 (B 32 (B 29 (B 27 COm (B 28 (L (Q (A DTE (C 3 11)))) (L (O (Q (S (V 9) jSQ)) (Q (A (S jSF (V 9)) jSQ)))))) (B 30 (L (Q (A (A (S (A (S (S (A (A (S (C 10 0) (C 6 1)) (C 3 3)) Aq2) (C 6 5)) (C 11 6)) (C 49 7)) (C 21 8)) jSl) (C 9 11)))) (B 31 (L (O (Q (D 14)) (O (Q Bkq) (Q (S jSQ (K 1)))))) (L (Q (A (A (A (S (S (D 3) jSl) jSG) (V 5)) jSt) jSK)))))) (B 35 (B 33 (L (Q (S (S (S (A (A (V 3) jSJ) jSM) (V 5)) jSQ) (V 9)))) (B 34 (L (Q BzT)) (L (O (Q (A (S (V 25) jSO) jSY)) (Q (S (S jSO (V 25)) (K 0))))))) (B 37 (B 36 (L (O (Q (S jSY De4)) (Q (S De4 (K 0))))) (L (O (Q (S jSY DTF)) (Q (S DTF (K 0)))))) (B 38 (L (Q (S (K 4) jSa))) (L (Q (S (K 4) (V 24)))))))) (B 45 (B 42 (B 40 (L (Q (S (K 4) (V 25)))) (B 41 (L (O (Q (D 24)) (Q (S (V 24) (K 4))))) (L (Q (A B23 jSa))))) (B 43 (L EeS) (B 44 (L (Q De5)) (L (O (Q (S (K 0) (A Asw AkU))) (Q (S (A Asw AkU) (K 4)))))))) (B 48 (B 46 (L (O (Q (S (K 0) Dr5)) (Q (S Dr5 (K 8))))) (B 47 (L DTG) (L (Q (A Bkp jSH))))) (B 50 (B 49 (L (Q (A Bbk (C 3 15)))) (L DTH)) (B 51 (L (O jSs (O (Q Cs8) (Q (S (S (D 2) jSK) jSQ))))) (L De6))))))) (B 78 (B 65 (B 58 (B 55 (B 53 (L DTI) (B 54 (L DTJ) (L (O BKN (Q (D 18)))))) (B 56 (L DTK) (B 57 Bbn (L De7)))) (B 61 (B 59 (L DTN) (B 60 (L COn) (L (O A6p BzR)))) (B 63 (B 62 (L DTP) (L BgP)) (B 64 Clt (L (O (Q CJD) (O A6p (O Aqi (Q (S CJE (K 1))))))))))) (B 71 (B 68 (B 66 (L Bdy) (B 67 BAP AyT)) (B 69 CAl (B 70 COm (L De9)))) (B 74 (B 72 (L DTQ) (B 73 (L DTR) Cl7)) (B 76 (B 75 (L DTT) (L (O (Q CfR) DTU))) (B 77 (L (Q (A (S (A (A (S (A (S (A (S (C 2 0) (C 2 1)) (C 1 2)) (C 1 3)) (C 1 4)) (C 1 6)) (C 8 7)) (C 2 9)) (C 1 10)) (C 1 22)))) (L (Q DTV))))))) (B 91 (B 84 (B 81 (B 79 (L (Q (A DTW (C 24 11)))) (B 80 (L (Q DTX)) A1B)) (B 82 BAQ (B 83 (L (Q (V 25))) (L (Q (S (K 4) (V 25))))))) (B 87 (B 85 (L (Q (A B23 jSa))) (B 86 (L EeS) (L (Q De5)))) (B 89 (B 88 (L (T (A (A (A (S (A (S (A (S (C 118 0) (C 74 1)) (C 20 3)) (C 54 5)) (C 1392 7)) (C 1180 8)) (C 1888 9)) (C 1888 11)) (C 19 22)) (K 0))) (L Dr6)) (B 90 (L DfA) (L B6s))))) (B 98 (B 94 (B 92 (L Dr7) (B 93 (L Dr8) Aq3)) (B 96 (B 95 (L (O (Q (S (K 4) BBE)) (Q (S BBE (K 8))))) (L (O (Q (S jSI (S (S (V 1) (V 5)) (V 0)))) (Q (S (S (S (V 1) (V 5)) (V 0)) (K 0)))))) (B 97 (L (O (Q (S jSI (S jSg BBD))) (Q (S (S jSg BBD) (K 0))))) (L DfB)))) (B 101 (B 99 (L (O (Q (S jSY DfC)) (Q (S DfC (K 0))))) (B 100 (L DfD) (L (O (Q (S jSI (S (V 0) jSN))) (Q (S (S (V 0) jSN) (K 0))))))) (B 103 (B 102 (L DfF) (L (O (Q (S jSF (S jSP jSM))) (Q (S (S jSP jSM) (K 0)))))) (B 104 (L DfG) (L Deo))))))))
abbrev jNC:=(B 57 (B 28 (B 14 (B 7 (B 3 (B 1 A8d (B 2 BKM BRH)) (B 5 (B 4 AyT jSW) (B 6 (L (Q (S CfQ jSC))) (L (Q CJE))))) (B 10 (B 8 BMj (B 9 B6o (L (O (Q (D 13)) (Q (D 9)))))) (B 12 (B 11 (L (O jSs D7S)) A8f) (B 13 (L (Q (A Bbl jSC))) (L (Q (A Bdw Azo))))))) (B 21 (B 17 (B 15 (L (Q (S Bbm Azo))) (B 16 (L DTC) CAl)) (B 19 (B 18 COm Bbn) (B 20 (L (Q (A DTE (C 3 11)))) (L (O (Q (S (A (A jSF (V 0)) jSd) jSN)) (Q (A (S (D 0) jSd) jSN))))))) (B 24 (B 22 (L (O (Q (A (S (K 0) jSQ) (V 9))) (Q (S A5q (K 8))))) (B 23 BSl (L (Q (A (D 7) jSL))))) (B 26 (B 25 AuM BZc) (B 27 Bd0 jSh))))) (B 42 (B 35 (B 31 (B 29 Bdv (B 30 (L DTG) (L (Q (A Bkp jSH))))) (B 33 (B 32 (L (Q (A Bbk (C 3 15)))) (L DTH)) (B 34 (L De6) (L DTI)))) (B 38 (B 36 (L DTJ) (B 37 (L (O BKN (Q (D 18)))) (L DTK))) (B 40 (B 39 (L BzQ) (L De7)) (B 41 (L DTN) (L (O (Q (D 14)) (O (Q (D 13)) Bdx))))))) (B 49 (B 45 (B 43 (L DTP) (B 44 (L B6n) (L BgP))) (B 47 (B 46 Clt (L Bdy)) (B 48 BAP jSV))) (B 53 (B 51 (B 50 AyT (L De3)) (B 52 CAl COm)) (B 55 (B 54 (L De9) (L DTQ)) (B 56 (L DTR) (L (O (Q Bdz) (Q (S (S (S (A jS6 jST) (V 5)) jSt) (V 1))))))))))) (B 85 (B 71 (B 64 (B 60 (B 58 (L DTT) (B 59 (L (Q (S jSL (V 11)))) (L (O (Q CfR) DTU)))) (B 62 (B 61 (L (Q (A (A (S (A (S (A (A (S (C 7 0) (C 9 2)) jSc) (C 3 4)) jSd) (C 24 7)) (C 8 8)) (C 1 10)) (C 2 11)))) (L (Q DTV))) (B 63 (L (Q (A DTW (C 24 11)))) (L (Q DTX))))) (B 67 (B 65 (L (T (A (A (S (A (S (A (S (C 9 0) (C 12 2)) jSc) (C 12 4)) (C 8 5)) (C 12 6)) (C 40 7)) (C 144 11)) (K 0))) (B 66 (L (O (Q (S jSA BAR)) (Q (S BAR (K 0))))) (L De1))) (B 69 (B 68 (L Dr6) (L (O (Q (S jSA (S (V 2) (V 0)))) (Q (S (S (V 2) (V 0)) (K 0)))))) (B 70 (L (O (Q (S jSA BPk)) (Q (S BPk (K 0))))) (L DfG))))) (B 78 (B 74 (B 72 (L DfA) (B 73 (L Dr7) (L (O (Q (S jSF (S A5q jSM))) (Q (S (S A5q jSM) (K 0))))))) (B 76 (B 75 (L B6r) (L Deq)) (B 77 (L (O (Q (S jSA B6u)) (Q (S B6u (K 0))))) (L (O (Q (S jSA Der)) (Q (S Der (K 0)))))))) (B 81 (B 79 (L DfD) (B 80 (L (O (Q (S jSA CAn)) (Q (S CAn (K 0))))) (L DfB))) (B 83 (B 82 (L (O (Q (S jSA (S (V 4) jSM))) (Q (S (S (V 4) jSM) (K 0))))) (L (O (Q (S (K 0) CAm)) (Q (S CAm (K 4)))))) (B 84 (L Dr8) (L (O Clu B2y))))))) (B 99 (B 92 (B 88 (B 86 (L (O (Q (S (K 0) BBE)) (Q (S BBE (K 4))))) (B 87 (L (O (Q (S jSY A5q)) (Q (S A5q (K 0))))) (L (O (Q (S (K 0) CAo)) (Q (S CAo (K 4))))))) (B 90 (B 89 (L (O (Q (S jSF BBE)) (Q (S BBE (K 0))))) CfS) (B 91 (L (O (Q B6w) CfT)) (L (O (Q (S jSF (S jSN BBD))) (Q (S (S jSN BBD) (K 0)))))))) (B 95 (B 93 (L (O (Q (S jSY (S Asw Aq2))) (Q (S (S Asw Aq2) jSF)))) (B 94 (L (O (Q (S (K 0) BPk)) (Q (S BPk (K 1))))) (L DfF))) (B 97 (B 96 (L (O (Q (S (K 0) (S (C 2 0) (C 3 17)))) (Q (S (S (C 2 0) (C 3 17)) (K 4))))) (L (O (Q (S jSI (S jSk (C 3 0)))) (Q (S (S jSk (C 3 0)) (K 0)))))) (B 98 (L (O (Q (S jSF Des)) (Q (S Des (K 0))))) (L (O (Q (S (K 0) (S jS0 (C 2 20)))) (Q (S (S jS0 (C 2 20)) (K 2))))))))) (B 106 (B 102 (B 100 (L (O (Q (S jSA (A (V 0) jSr))) (Q (S (A (V 0) jSr) (K 0))))) (B 101 (L (O (Q (S jSF Det)) (Q (S Det (K 0))))) (L (O (Q (S jSA AsT)) (Q (S AsT (K 0))))))) (B 104 (B 103 (L (O (Q (S jSF CAo)) (Q (S CAo (K 0))))) (L (O (Q (S jSF Asw)) (Q (S Asw (K 0)))))) (B 105 (L (O (Q (S jSF (A (M 2 B6v) Azo))) (Q (S (A (M 2 B6v) Azo) (K 0))))) (L (O (Q (S jSA (S (V 0) jSc))) (Q (S (S (V 0) jSc) (K 0)))))))) (B 110 (B 108 (B 107 (L (O (Q (S jSY (A jSP A5E))) (Q (S (A jSP A5E) (K 0))))) (L (O (Q (S jSA (S (C 2 0) (C 3 3)))) (Q (S (S (C 2 0) (C 3 3)) (K 0)))))) (B 109 (L (O (Q (S jSI BRE)) (Q (S BRE (K 0))))) (L Deo))) (B 112 (B 111 (L Deu) (L (O (Q (S jSI BPk)) (Q (S BPk jSA))))) (B 113 (L (O (Q (S (K 8) BBE)) (Q (S BBE (K 12))))) (L (O (Q (S jSF (A B6u jSd))) (Q (S (A B6u jSd) (K 0))))))))))))
abbrev jND:=(B 80 (B 40 (B 20 (B 10 (B 5 (B 2 (B 1 BSl (L (Q (A (D 7) jSH)))) (B 3 jS7 (B 4 A8d Bp4))) (B 7 (B 6 (L (Q (V 3))) BKM) (B 8 BRH (B 9 AyT jS8)))) (B 15 (B 12 (B 11 (L (Q (S CAp jSN))) (L (Q B6x))) (B 13 BZc (B 14 BMj B6o))) (B 17 (B 16 jSW AtX) (B 18 jSh (B 19 Bdv (L (O jSs D7S))))))) (B 30 (B 25 (B 22 (B 21 A8f (L (O (Q Bdz) (Q (A (S (A (S (D 1) (V 5)) jST) jS6) Azo))))) (B 23 (L (Q (A Bbk (C 3 17)))) (B 24 (L (Q (A Bbl jSN))) (L Dev)))) (B 27 (B 26 (L (Q (A Bdw AyS))) (L (Q (S Bbm AyS)))) (B 28 (L Dew) (B 29 (L Dex) (L (Q Cl8)))))) (B 35 (B 32 (B 31 (L DfH) (L DfI)) (B 33 B6y (B 34 (L (O BzU (Q jSG))) (L DsF)))) (B 37 (B 36 (L (Q DsG)) Bbn) (B 38 (L DfJ) (B 39 (L (Q (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 7 1)) (V 2)) (C 4 3)) (C 9 4)) (C 7 5)) jSd) (C 39 7)) (C 6 8)) (C 10 9)) (C 5 13)))) (L (Q DsH)))))))) (B 60 (B 50 (B 45 (B 42 (B 41 (L (Q (A (A (S (A (S (A (A (S (C 11 0) (C 16 2)) (C 4 3)) (C 8 4)) jSd) (C 40 7)) (C 4 8)) (C 8 9)) (C 4 13)))) (L (Q DfK))) (B 43 A1B (B 44 CEu (L (Q DfL))))) (B 47 (B 46 BAQ (L Cl9)) (B 48 (L (Q jSX)) (B 49 CAq (L (O (Q (S (V 9) jSC)) (Q (A (S jSI (V 9)) jSC)))))))) (B 55 (B 52 (B 51 (L BzQ) (L (O jSs (Q (A jSA (V 2)))))) (B 53 (L DfM) (B 54 (L (O (Q (D 4)) (Q (A jSA (V 4))))) (L (O (Q (S (S jSF (V 0)) jSd)) (Q (A (V 0) jSd))))))) (B 57 (B 56 (L (O (Q DfN) DfO)) (L DfP)) (B 58 (L (O DfQ (Q DfR))) (B 59 (L (O (Q (S (K 2) (V 4))) (Q (A Ap7 (V 4))))) (L DfS)))))) (B 70 (B 65 (B 62 (B 61 (L (O (Q (S (A (S (A (S jSF jSJ) jSK) jSS) (V 24)) jSX)) (Q (A (S (A jSP jSS) (V 24)) jSX)))) (L (O (Q DfT) (Q DfU)))) (B 63 (L (O C1b (Q (A Amx (V 4))))) (B 64 (L (O (Q (A (S (K 8) (V 0)) jSd)) (Q (S (A BCF (V 0)) jSd)))) (L (O (Q (A (S (K 4) (V 0)) jSc)) (Q (S (A jSY (V 0)) jSc))))))) (B 67 (B 66 (L (O (Q (S (A (S (S (A (A (S (C (-4) 9) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)) (Q (A (S (A (A (S (S (A (A jSF (C 4 9)) jSJ) jSK) jS3) jSS) (C 4 23)) (V 24)) jSX)))) (L DfW)) (B 68 (L (O (Q (A (D 2) (K 1))) (Q (S (V 2) (K 2))))) (B 69 (L (O (Q (A (N jSP) (K 4))) CfT)) (L (O (Q (A (N (A CAr (C (-2) 19))) jSF)) (Q (S (A CAr (C (-2) 19)) (K 0))))))))) (B 75 (B 72 (B 71 (L (O (Q (A (N (A CAr (C (-2) 22))) jSF)) (Q (S (A CAr (C (-2) 22)) (K 0))))) (L (O BAO (O (Q Bkq) (Q (S jSC (K 1))))))) (B 73 (L (O (Q (A (N DfX) jSF)) (Q (S DfX (K 0))))) (B 74 (L (O (Q (A (N DfY) jSF)) (Q (S DfY (K 0))))) (L (O (Q (A (N CTo) jSF)) (Q (S CTo (K 0)))))))) (B 77 (B 76 (L (O (Q (A (N CTo) (K 0))) (Q (S CTo (K 4))))) (L (Q BzT))) (B 78 (L COn) (B 79 (L (O (Q CJD) (O A6p (O BKN (Q (S B6x (K 1))))))) (L (O (Q (A (S (V 31) jSU) (K 4))) (Q (S (S jSU (V 31)) (K 8)))))))))))) (B 120 (B 100 (B 90 (B 85 (B 82 (B 81 (L (O (Q (S (K 0) DfZ)) (Q (S DfZ (K 4))))) (L (Q (S (K 2) (V 29))))) (B 83 (L (Q (S (K 2) (V 30)))) (B 84 (L (Q (S (K 2) (V 31)))) (L (O (Q (D 31)) (Q (S (V 31) (K 2)))))))) (B 87 (B 86 (L (Q (V 29))) (L (Q (V 30)))) (B 88 (L (Q (V 31))) (B 89 (L Bdy) (L (O (Q (S (K 1) (V 3))) (O (Q (S (V 3) (K 3))) (Q (D 6))))))))) (B 95 (B 92 (B 91 (L (O (Q (S CAp (C 3 17))) (P (Q (S (S (S (S (A (V 5) jS6) jSN) (V 7)) (V 3)) jSl)) (Q (A (A (A (A (S (D 5) jS6) jSN) (V 7)) (V 3)) jSl))))) (L Dfa)) (B 93 (L (Q (A Bkp jSO))) (B 94 Dfb (L D7W)))) (B 97 (B 96 (L DsI) DsJ) (B 98 (L DsL) (B 99 (L B6n) (L BgP)))))) (B 110 (B 105 (B 102 (B 101 (L (O Aqi (Q (D 9)))) BAP) (B 103 jSV (B 104 AyT (L (Q Cl8))))) (B 107 (B 106 B6y (L (O Cls (Q jSM)))) (B 108 (L DsM) (B 109 (L (Q (S jSH (V 11)))) (L (O Aqi (Q (S (A (S (A (A (V 3) jS0) jS3) (V 7)) jSH) jSN)))))))) (B 115 (B 112 (B 111 (L (O (Q C9r) D7X)) (L (Q (A CJF jSa)))) (B 113 A1B (B 114 CEu BAQ))) (B 117 (B 116 (L Cl9) (L (Q (V 25)))) (B 118 (L (Q (S (K 2) (V 25)))) (B 119 (L (Q jSX)) CAq)))))) (B 140 (B 130 (B 125 (B 122 (B 121 (L (T (A (A (S (A (S (S (A (A (S (C 23 0) (C 17 1)) (C 21 3)) (C 90 4)) (C 51 5)) (C 7 6)) (C 138 7)) (C 72 8)) (C 161 9)) (C 10 13)) (K 0))) (L (O (Q (S jSI (S (V 0) (C 2 22)))) (Q (S (S (V 0) (C 2 22)) (K 0)))))) (B 123 (L (O (Q (S jSI CTp)) (Q (S CTp (K 0))))) (B 124 (L (O (Q (S jSF (S CAs jS3))) (Q (S (S CAs jS3) (K 0))))) (L (O (Q (S (K 0) A0Y)) (Q (S A0Y (K 4)))))))) (B 127 (B 126 (L (O (Q (S jSI CJG)) (Q (S CJG (K 0))))) (L (O (Q (S (K 0) COo)) (Q (S COo (K 4)))))) (B 128 (L (O (Q (S (K 0) BBF)) (Q (S BBF (K 4))))) (B 129 (L CAt) (L (O (Q (S jSI (S (V 0) jS3))) (Q (S (S (V 0) jS3) (K 0))))))))) (B 135 (B 132 (B 131 (L (O (Q (S jSF A0Y)) (Q (S A0Y (K 0))))) (L CTq)) (B 133 (L (O (Q (S jSF CJG)) (Q (S CJG jSI)))) (B 134 (L (O (Q (S jSF CAu)) (Q (S CAu (K 0))))) (L (O (Q (S jSF (A (S jS3 jSG) jSX))) (Q (S (A (S jS3 jSG) jSX) (K 0)))))))) (B 137 (B 136 (L (O (Q (S (K 4) COo)) (Q (S COo (K 8))))) (L (O (Q CAv) (Q (S jSX (K 2)))))) (B 138 (L (O (Q (S jSF CTp)) (Q (S CTp jSI)))) (B 139 CmB (L (O (Q (S (K 4) BBF)) (Q (S BBF (K 8)))))))))) (B 150 (B 145 (B 142 (B 141 (L (O (Q (S (K 0) CAu)) (Q (S CAu (K 4))))) (L (O (Q (S (K 2) (S (V 0) (C 4 13)))) (Q (S (S (V 0) (C 4 13)) (K 4)))))) (B 143 (L (O (Q (S (K 8) BBF)) (Q (S BBF (K 12))))) (B 144 (L DsN) (L (O (Q (S jSI (S (C 2 22) (V 0)))) (Q (S (S (C 2 22) (V 0)) (K 0)))))))) (B 147 (B 146 (L (O (Q (S jSF BBF)) (Q (S BBF (K 0))))) (L (O (Q (S (K 0) (S BBD (M 3 Asw)))) (Q (S (S BBD (M 3 Asw)) (K 4)))))) (B 148 (L CAk) (B 149 (L (O (Q (S jSY A0Y)) (Q (S A0Y jSF)))) (L Bd1))))) (B 155 (B 152 (B 151 BC8 (L (O (Q (S (K 0) (M 2 (S (V 0) jSG)))) (Q (S (M 2 (S (V 0) jSG)) (K 4)))))) (B 153 Aic (B 154 (L DsO) (L (O (Q (S jSZ DsP)) (Q (S DsP (K 20)))))))) (B 157 (B 156 (L (O (Q (S (K 4) A0Y)) (Q (S A0Y (K 8))))) (L (O (Q (S (K 8) Bnc)) (Q (S Bnc (K 12)))))) (B 158 (L DsQ) (B 159 (L (O (Q (S (K 8) A0Y)) (Q (S A0Y (K 12))))) (L B6r)))))))))
abbrev jNE:=(B 70 (B 35 (B 17 (B 8 (B 4 D7Y (B 6 CmE (B 7 AwW Cs6))) (B 12 (B 10 (B 9 (L (Q BN1)) (L (Q CAw))) (B 11 (L (Q (S (C 2 28) jSH))) (L (Q (S (A jSH (K 1)) (C 2 28)))))) (B 14 (B 13 (L (Q BwA)) BMj) (B 15 (L CmF) (B 16 (L Cs9) (L CmG)))))) (B 26 (B 21 (B 19 (B 18 A8e AtX) (B 20 A8f BzO)) (B 23 (B 22 (L (Q CtA)) (L CmH)) (B 24 (L DsR) (B 25 Bnb (L CmI))))) (B 30 (B 28 (B 27 CmJ B2w) (B 29 CmK (L CmL))) (B 32 (B 31 CmM CmN) (B 33 BAQ (B 34 A1B (L CmO))))))) (B 52 (B 43 (B 39 (B 37 (B 36 (L C9s) (L C1d)) (B 38 CtB A8d)) (B 41 (B 40 (L (Q C1e)) B21) (B 42 (L C1f) (L C9t)))) (B 47 (B 45 (B 44 (L CtC) (L CtD)) (B 46 (L BzP) (L CtE))) (B 49 (B 48 (L B20) (L B6q)) (B 50 C1g (B 51 (L DeZ) Dea))))) (B 61 (B 56 (B 54 (B 53 CtF jSh) (B 55 (L B2z) (L C1i))) (B 58 (B 57 (L (Q CtG)) jSV) (B 59 BAP (B 60 (L (Q Bia)) (L (Q A3j)))))) (B 65 (B 63 (B 62 (L CtH) (L CtI)) (B 64 (L (Q (S (K 8) (V 27)))) (L (Q (V 27))))) (B 67 (B 66 (L D7a) (L (Q CtJ))) (B 68 (L (Q CtK)) (B 69 (L (Q (A (A (A (A (S (A (S (A (S (S (A (A (S (S (C 15 0) (C 8 1)) (C 11 2)) (V 3)) (C 13 4)) (V 5)) (V 6)) (C 66 7)) (C 21 8)) (C 11 25)) (C 6 10)) (C 38 11)) (C 2 12)) (C 7 29)) jSX))) (L (Q CtL))))))))) (B 105 (B 87 (B 78 (B 74 (B 72 (B 71 (L CtM) (L (Q (V 30)))) (B 73 (L CtN) (L C1j))) (B 76 (B 75 (L (O (Q (A (A (V 29) jSO) (K 1))) (Q DsV))) (L (Q (S jSA (A (A (A (A (S (A (A (S (A (A (A (S (S (C 98 0) (C 35 1)) (C 113 2)) (C 45 3)) (C 56 4)) (C 25 5)) (C 45 6)) (C 392 7)) (C 106 25)) (C 59 10)) (C 42 11)) (C 28 12)) (C 60 29)) (C 9 26)))))) (B 77 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) (K 8))))) (L (O (Q B6w) CfT))))) (B 82 (B 80 (B 79 (L C1V) (L CAt)) (B 81 (L CEx) (L (O (Q CAv) (Q (S jSX jSZ)))))) (B 84 (B 83 C9q C1W) (B 85 (L (O (Q (S jSI Amy)) (Q (S Amy (K 0))))) (B 86 (L (O (Q (S jSA jSM)) (Q (S jSM (K 0))))) AxI))))) (B 96 (B 91 (B 89 (B 88 (L Deu) (L DsW)) (B 90 (L Bd1) (L D7b))) (B 93 (B 92 (L CAk) AmW) (B 94 jSf (B 95 (L DsX) (L BZY))))) (B 100 (B 98 (B 97 (L (O (Q (S (K 0) jSN)) (Q (S jSN (K 1))))) AkS) (B 99 (L DsY) (L DsZ))) (B 102 (B 101 (L C1X) (L (O (Q (S jSA (V 0))) (Q (S (V 0) (K 0)))))) (B 103 (L Dsa) (B 104 (L (O (Q (S (K 0) CAx)) (Q (S CAx (K 1))))) C1Y)))))) (B 122 (B 113 (B 109 (B 107 (B 106 (L (O (Q (S (K 0) (A (C 2 12) AmV))) (Q (S (A (C 2 12) AmV) (K 1))))) (L (O (Q (S (K 0) (A jSH jSK))) (Q (S (A jSH jSK) (K 1)))))) (B 108 (L (O (Q (S jSY jSP)) DIm)) jSi)) (B 111 (B 110 (L (O (Q (S A6q jSX)) (Q (S jSX (K 0))))) (L DIn)) (B 112 C1Z (L EeT)))) (B 117 (B 115 (B 114 (L D7c) (L Dr9)) (B 116 C1a (L (O (Q (S (K 2) A3j)) (Q (S A3j (K 4))))))) (B 119 (B 118 (L B6s) jSm) (B 120 (L (O (Q (S jSF AsT)) (Q (S AsT jSI)))) (B 121 (L (O (Q (S Ap7 BVl)) (Q (S BVl jSI)))) (L (O (Q (S Amx AsT)) (Q (S AsT jSF))))))))) (B 131 (B 126 (B 124 (B 123 (L D7U) (L (O (Q (S jSI jSJ)) (Q (S jSJ jSA))))) (B 125 (L CTq) DS6)) (B 128 (B 127 (L B22) (L DsA)) (B 129 (L (O (Q (S (K 1) BVk)) (Q (S BVk (K 2))))) (B 130 (L (O (Q (S (K 1) CAx)) (Q (S CAx (K 2))))) (L (O BiZ (O BAO (O (Q (S (K 2) BN2)) (Q (S BN2 (K 4))))))))))) (B 135 (B 133 (B 132 (L CJI) (L (O (Q (S (K 0) CAw)) (Q (S CAw (K 2)))))) (B 134 (L (O (Q (S jSI (A jSg jSl))) (Q (S (A jSg jSl) jSA)))) C9v)) (B 137 (B 136 (L (O (Q (S jSA BVk)) (Q (S BVk (K 0))))) (L (O (Q (S (K 2) Amy)) (Q (S Amy (K 4)))))) (B 138 (L (O (Q (S (K 4) Amy)) (Q (S Amy (K 6))))) (B 139 (L (O (Q (S (K 4) jSg)) (Q (S jSg (K 6))))) (L DsB)))))))))
abbrev jNF:=(B 73 (B 36 (B 18 (B 9 (B 4 D7Y (B 6 CmE D7V)) (B 13 DsC (B 15 (B 14 (L CmF) (L Cs9)) (B 16 (L CmG) (B 17 A8e AtX))))) (B 27 (B 22 (B 20 (B 19 A8f BzO) (B 21 (L (Q CtA)) (L CmH))) (B 24 (B 23 Bnb (L CmI)) (B 25 CmJ (B 26 B2w CmK)))) (B 31 (B 29 (B 28 (L CmL) CmM) (B 30 CmN BAQ)) (B 33 (B 32 A1B (L CmO)) (B 34 (L C9s) (B 35 (L C1d) CtB)))))) (B 54 (B 45 (B 40 (B 38 (B 37 A8d (L (Q C1e))) (B 39 B21 (L C1f))) (B 42 (B 41 (L C9t) (L CtC)) (B 43 (L CtD) (B 44 (L BzP) (L CtE))))) (B 49 (B 47 (B 46 (L B20) (L B6q)) (B 48 C1g (L DeZ))) (B 51 (B 50 Dea CtF) (B 52 jSh (B 53 (L B2z) (L C1i)))))) (B 63 (B 58 (B 56 (B 55 (L (Q CtG)) jSV) (B 57 BAP (L (O A6p (O (Q (A jSA (V 3))) (Q Ezl)))))) (B 60 (B 59 (L (O A6p (O BAO (Q Ezl)))) (L (Q Bia))) (B 61 (L (Q A3j)) (B 62 (L CtH) (L CtI))))) (B 68 (B 65 (B 64 (L (Q (S jSZ (V 27)))) (L D7a)) (B 66 (L (Q CtJ)) (B 67 (L (Q CtK)) (L (O A6p (O (Q (D 3)) (O Clv (O (Q (A (V 0) (K 1))) (O (Q (S (D 0) (K 3))) (Q jSJ)))))))))) (B 70 (B 69 (L (Q DsD)) (L (Q CtL))) (B 71 (L CtM) (B 72 (L (Q (V 30))) (L CtN)))))))) (B 109 (B 91 (B 82 (B 77 (B 75 (B 74 (L C1j) (L (Q (S jSA (A (A (A (S (A (S (A (S (S (A (A (S (S (C 104 0) (C 25 1)) (C 89 2)) (C 25 3)) (C 49 4)) (C 19 5)) (C 25 6)) (C 351 7)) (C 32 8)) (C 11 25)) jSr) (C 8 12)) (C 6 29)) (C 4 26)))))) (B 76 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) jSZ)))) (L (O (Q (N jSg)) (Q (S jSg (K 2))))))) (B 79 (B 78 (L C1V) AmW) (B 80 (L (O C1c C1h)) (B 81 (L CAt) (L (O (Q B6w) (Q (S jSP jSZ)))))))) (B 86 (B 84 (B 83 (L BZY) jSm) (B 85 C9q (L CTq))) (B 88 (B 87 (L B22) C1Y) (B 89 (L (O (Q (S (K 0) (V 29))) (Q (S (V 29) (K 1))))) (B 90 (L DsZ) C1a))))) (B 100 (B 95 (B 93 (B 92 AkS C1Z) (B 94 (L (O (Q (S (K 0) A3j)) (Q (S A3j (K 2))))) (L DsA))) (B 97 (B 96 (L Dsa) (L Ezm)) (B 98 (L DIn) (B 99 (L D7b) (L Bd1))))) (B 104 (B 102 (B 101 C1W (L DsW)) (B 103 (L (O (Q (S (N (K 32)) jSX)) (Q (S jSX (K 0))))) (L DsE))) (B 106 (B 105 (L (O (Q (S (K 4) jSa)) (Q (S jSa (K 6))))) (L (O (Q CAv) (Q (S jSX (K 1)))))) (B 107 (L (O (Q (S jSI ApC)) (Q (S ApC jSA)))) (B 108 (L (O (Q (S A5F AsT)) (Q (S AsT jSY)))) (L (O BiZ (O BAO (O (Q (S (K 20) BN2)) (Q (S BN2 (K 22))))))))))))) (B 127 (B 118 (B 113 (B 111 (B 110 (L (O (Q (S (K 20) Amy)) (Q (S Amy (K 22))))) (L (O (Q (S (K 22) Amy)) (Q (S Amy (K 24)))))) (B 112 (L Dr9) (L (O (Q CAv) (Q (S jSX (K 32))))))) (B 115 (B 114 (L (O (Q (S (K 14) jSa)) (Q (S jSa jSZ)))) (L (O (Q (S (K 32) jSX)) (Q (S jSX (K 64)))))) (B 116 (L EeT) (B 117 (L D7c) (L (O (Q (S (K 2) CJJ)) (Q (S CJJ (K 3))))))))) (B 122 (B 120 (B 119 (L (O (Q (S BCF AsT)) (Q (S AsT A5F)))) (L (O (Q (S (K 6) (V 4))) (Q (S (V 4) (K 7)))))) (B 121 DS6 (L (O (Q (S (K 1) (V 4))) B2x)))) (B 124 (B 123 C9v (L (O (Q (S (N (K 5)) BVl)) (Q (S BVl jSF))))) (B 125 (L Dsb) (B 126 (L D7d) (L (O (Q (S (K 2) (V 4))) (Q (S (V 4) (K 3)))))))))) (B 136 (B 131 (B 129 (B 128 (L CJI) CmB) (B 130 C1k (L (O (Q (S (K 4) (V 4))) (Q (S (V 4) (K 5))))))) (B 133 (B 132 (L BVm) (L (O C1b (Q (S (V 4) (K 6)))))) (B 134 (L Dsc) (B 135 (L (O (Q (S jSF ApC)) (Q (S ApC Ap7)))) (L (O (Q (S (K 3) CJJ)) (Q (S CJJ (K 4))))))))) (B 141 (B 138 (B 137 (L (O (Q (S (K 3) ApC)) (Q (S ApC (K 4))))) (L D7U)) (B 139 (L (O (Q (S (K 3) BC9)) (Q (S BC9 (K 4))))) (B 140 (L C1X) AxI))) (B 143 (B 142 (L De2) CfS) (B 144 (L (O (Q (S jSZ Amy)) (Q (S Amy (K 18))))) (B 145 (L (O (Q (S (N (K 32)) jSP)) (Q (S jSP A6q)))) (L Dsd)))))))))
abbrev jNG:=(B 55 (B 27 (B 13 (B 6 (B 3 (B 1 BSl (B 2 (L CmD) Ai8)) (B 4 BKM CmE)) (B 9 D7V DsC)) (B 20 (B 16 (B 14 (L CmF) (B 15 (L Cs9) (L CmG))) (B 18 (B 17 A8e AtX) (B 19 A8f BzO))) (B 23 (B 21 (L (Q CtA)) (B 22 (L CmH) (L DsR))) (B 25 (B 24 Bnb (L CmI)) (B 26 CmJ B2w))))) (B 41 (B 34 (B 30 (B 28 CmK (B 29 (L CmL) CmM)) (B 32 (B 31 CmN BAQ) (B 33 A1B (L CmO)))) (B 37 (B 35 (L C9s) (B 36 (L C1d) CtB)) (B 39 (B 38 A8d (L (Q C1e))) (B 40 B21 (L C1f))))) (B 48 (B 44 (B 42 (L C9t) (B 43 (L CtC) (L CtD))) (B 46 (B 45 (L BzP) (L CtE)) (B 47 (L B20) (L B6q)))) (B 51 (B 49 C1g (B 50 (L DeZ) Dea)) (B 53 (B 52 CtF jSh) (B 54 (L B2z) (L C1i))))))) (B 82 (B 68 (B 61 (B 58 (B 56 (L (Q CtG)) (B 57 jSV BAP)) (B 59 (L (Q Bia)) (B 60 (L (Q A3j)) (L CtH)))) (B 64 (B 62 (L CtI) (B 63 (L (Q CtJ)) (L (Q CtK)))) (B 66 (B 65 (L (Q DsD)) (L (Q CtL))) (B 67 (L CtM) (L CtN))))) (B 75 (B 71 (B 69 (L C1j) (B 70 (L (Q (S jSA (A (A (S (A (A (S (A (A (A (S (S (C 14 0) (C 5 1)) (C 19 2)) (C 7 3)) (C 6 4)) (C 3 5)) (C 7 6)) (C 49 7)) (C 12 25)) (C 8 10)) (C 6 11)) (C 8 29))))) (L (O (Q (S (N (K 32)) jSP)) DIm)))) (B 73 (B 72 (L (O (Q B6w) (Q (S jSP (K 32))))) (L C1V)) (B 74 C1W (L CAt)))) (B 78 (B 76 (L (O (Q (S (K 0) (S BzN A6o))) (Q (S (S BzN A6o) (K 1))))) (B 77 (L CTq) AxI)) (B 80 (B 79 (L Ezm) jSi) (B 81 (L C1X) (L CEp)))))) (B 96 (B 89 (B 85 (B 83 (L (O (Q (S (K 0) CEy)) (Q (S CEy (K 1))))) (B 84 jSm CfS)) (B 87 (B 86 (L DsY) C1Z) (B 88 (L DIn) AkS))) (B 92 (B 90 BC8 (B 91 AmW (L (O (Q (S (N (K 22)) AsT)) (Q (S AsT BgN)))))) (B 94 (B 93 C9q (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 64)))))) (B 95 (L (O (Q (S jSA (V 5))) (Q (S (V 5) (K 0))))) (L (O (Q (S (K 8) jSa)) (Q (S jSa (K 10))))))))) (B 103 (B 99 (B 97 (L DsE) (B 98 (L (O (Q (S A5F jSJ)) (Q (S jSJ (N (K 9)))))) (L (O (Q (S (K 9) BC9)) (Q (S BC9 (K 10))))))) (B 101 (B 100 C1Y (L (O (Q (S (K 20) A3j)) (Q (S A3j (K 22)))))) (B 102 (L B6s) (L DsX)))) (B 106 (B 104 (L B6r) (B 105 C1a (L B22))) (B 108 (B 107 DS6 (L (O (Q (S (K 0) jSJ)) BgO))) (B 109 (L Bd1) (L DsB))))))))
abbrev jNH:=(B 62 (B 31 (B 15 (B 7 (B 3 (B 1 BSl (B 2 jSV (L (Q (A (D 7) jSH))))) (B 5 (B 4 jS7 A8d) (B 6 Bp4 (L (Q (V 3)))))) (B 11 (B 9 (B 8 BKM BRH) (B 10 AyT jS8)) (B 13 (B 12 (L (Q (S CAp jSN))) (L (Q B6x))) (B 14 BZc BMj)))) (B 23 (B 19 (B 17 (B 16 B6o jSW) (B 18 jSh Bdv)) (B 21 (B 20 A8f (L (Q (A Bbk (C 3 17))))) (B 22 (L (O (Q (S CAp (C 3 17))) (P (Q (A (S Cs7 jS6) jSN)) (Q (S (A Cl5 jS6) jSN))))) (L (O jSs (O (Q Cs8) (Q (S (S (D 2) jSK) jSC)))))))) (B 27 (B 25 (B 24 (L Dev) (L (Q (A Bdw AyS)))) (B 26 (L (Q (S Bbm AyS))) (L Dew))) (B 29 (B 28 (L Dex) (L DfI)) (B 30 B6y (L (O Cls (Q jSM)))))))) (B 46 (B 38 (B 34 (B 32 (L (Q DsG)) (B 33 Bbn (L DfJ))) (B 36 (B 35 (L (Q DsH)) (L (Q DfK))) (B 37 CEu (L (Q DfL))))) (B 42 (B 40 (B 39 CAq (L (Q (S (K 2) (V 27))))) (B 41 (L (O (Q (D 20)) (Q (A jSI jSM)))) (L BzQ))) (B 44 (B 43 (L (O (Q (A (D 19) jSX)) (Q (S (A jSF jSG) jSX)))) (L (O (Q (A (S jSF (V 0)) jSd)) (Q Asw)))) (B 45 (L DfM) (L (O (Q (D 23)) (Q (A jSI jSa)))))))) (B 54 (B 50 (B 48 (B 47 (L (O (Q DfN) DfO)) (L DfP)) (B 49 (L (O DfQ (Q DfR))) (L DfS))) (B 52 (B 51 (L (O (Q (D 26)) (Q (A jSI jSX)))) (L (O (Q (S jSY jSr)) (Q (A (K 4) jSr))))) (B 53 (L (O (Q (A (A (S jSF jSJ) jSK) (C 2 22))) (Q (S jSP (C 2 22))))) (L (O (Q DfT) (Q DfU)))))) (B 58 (B 56 (B 55 (L (O (Q (A (S (K 4) (C 5 10)) jSK)) (Q (S (A jSY (C 5 10)) jSK)))) (L (O (Q (S (S (K 8) (V 0)) jSd)) (Q (A (A BCF (V 0)) jSd))))) (B 57 (L (O (Q (A (S (S (A (S (K 4) (C 4 9)) jS3) jSG) (C 4 23)) jSX)) (Q (S (A (A (S (A jSY (C 4 9)) jS3) jSG) (C 4 23)) jSX)))) (L DfW))) (B 60 (B 59 (L (O (Q CEv) (O BKN (O (Q (S CEq (K 6))) (Q (S (K 4) CEq)))))) (L (O (Q CEv) (O BKN (O (Q (S CEq (K 8))) (Q (S (K 6) CEq))))))) (B 61 DsJ (L (O (Q Bkq) Bdx)))))))) (B 93 (B 77 (B 69 (B 65 (B 63 (L (Q BzT)) (B 64 (L (Q (A (S (A CJF jSU) jSG) jSX))) (L (Q (A (S (A CJF jSU) jSM) (V 27)))))) (B 67 (B 66 (L Bdy) (L (Q (A (A (A (S (A (S (S (A (A (S (C 2 0) (C 3 2)) jSc) (C 6 4)) jSk) jSd) (C 13 7)) (C 4 8)) (C 2 9)) (C 3 11)) jSQ)))) (B 68 AtX (L Dfa)))) (B 73 (B 71 (B 70 (L (Q (A Bkp jSO))) (L (Q (A Bbl jSN)))) (B 72 (L DfH) Dfb)) (B 75 (B 74 (L D7W) (L DsI)) (B 76 (L DsL) (L B6n))))) (B 85 (B 81 (B 79 (B 78 (L BgP) (L (O Aqi (Q (D 9))))) (B 80 BAP jSV)) (B 83 (B 82 AyT (L (Q Cl8))) (B 84 B6y (L (O BzU (Q jSG)))))) (B 89 (B 87 (B 86 (L DsF) Cl7) (B 88 (L (O (Q Bdz) (Q (S (S (S (A Azo jST) (V 5)) jS6) (V 1))))) (L DsM))) (B 91 (B 90 (L (Q (S jSH (V 11)))) (L (O (Q C9r) D7X))) (B 92 (L (Q (A (A (A (S (A (S (A (A (S (S (C 5 0) (C 2 1)) (C 6 2)) (C 4 3)) (C 7 4)) (C 4 6)) (C 21 7)) (C 1 8)) (C 14 9)) (C 6 11)) (C 7 13)))) (L (Q (A (A (S (A (S (S (A (A (S (S (C 59 0) (C 42 1)) (C 15 2)) (C 20 3)) (C 34 4)) (C 17 5)) (C 5 6)) (C 244 7)) (C 42 8)) (C 52 9)) (C 26 13))))))))) (B 109 (B 101 (B 97 (B 95 (B 94 (L (Q (A CJF jSa))) A1B) (B 96 CEu BAQ)) (B 99 (B 98 (L Cl9) (L (Q jSX))) (B 100 CAq (L (T (A (A (A (S (A (A (A (S (C 25 0) (C 50 2)) (C 23 3)) (C 42 4)) (C 4 5)) (C 23 6)) (C 100 7)) (C 74 9)) (C 37 13)) (K 0)))))) (B 105 (B 103 (B 102 (L (O (Q (S (K 2) BAR)) (Q (S BAR (K 3))))) (L Dsb)) (B 104 (L DsN) (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 36))))))) (B 107 (B 106 C9v (L (O (Q (S jSZ CAs)) (Q (S CAs (K 20)))))) (B 108 (L (O (Q (S (K 20) BRF)) (Q (S BRF (K 24))))) (L (O (Q (S (K 28) jSP)) (Q (S jSP (K 32))))))))) (B 117 (B 113 (B 111 (B 110 (L B6s) (L Deq)) (B 112 Aic (L (O (Q (S (K 8) BRF)) (Q (S BRF (K 12))))))) (B 115 (B 114 (L (O (Q (S (K 0) (V 24))) (Q (S (V 24) (K 2))))) (L DsO)) (B 116 (L (O (Q (S (K 0) BRE)) (Q (S BRE (K 1))))) CmB))) (B 121 (B 119 (B 118 (L (O (Q (S (K 0) BAR)) (Q (S BAR (K 1))))) (L Bd1)) (B 120 (L CAk) (L (O (Q (S (K 4) jSQ)) (Q (S jSQ (K 5))))))) (B 123 (B 122 (L DsQ) (L Dsd)) (B 124 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L (O (Q (S (N (K 7)) jSJ)) (Q (S jSJ Amx)))))))))))
abbrev jNI:=(B 12 (B 6 (B 3 Bsv Dse) (B 9 (B 7 jSj (B 8 jSV jSb)) (B 10 jS4 (B 11 jS2 AvM)))) (B 18 (B 15 (B 13 AzE (B 14 A3i (L DIq))) (B 16 jSo (B 17 (L (O jSs ENB)) AxF))) (B 21 (B 19 BSi (B 20 CEr jSp)) (B 22 (L BVn) (B 23 C1m jS9)))))
abbrev jNJ:=(B 7 (B 3 Bsv (B 5 C1n (B 6 jSV jSb))) (B 11 (B 9 C1o (B 10 AvM A3k)) (B 13 (B 12 Avp (L CI8)) (B 14 BSi CEr))))
abbrev jNK:=(B 20 (B 10 (B 5 BFG (B 7 (B 6 jSn Aq4) Dsi)) (B 15 (B 12 (B 11 Ak3 A5r) (B 13 jSW C9x)) (B 17 (B 16 Ap6 Ag8) (B 18 jSb (B 19 AvM A3k))))) (B 30 (B 25 (B 22 (B 21 jSe Avq) (B 23 BCE (B 24 jSo BSi))) (B 27 (B 26 CEr jS9) (B 28 (L BVo) (B 29 AkS (L Bd2))))) (B 35 (B 32 (B 31 Aic jSp) (B 33 AmW (B 34 A5s AxI))) (B 37 (B 36 jSf Ahk) (B 38 BFH (B 39 jSi BN3))))))
abbrev jNL:=(B 31 (B 15 (B 7 (B 3 BZZ (B 5 (B 4 AtX AlX) CI9)) (B 11 (B 9 C1q (B 10 jSh jSW)) (B 13 (B 12 AwW jS7) (B 14 Ap6 Ag8)))) (B 23 (B 19 (B 17 (B 16 jSb jS4) (B 18 jS2 jS8)) (B 21 (B 20 AvM (L C1r)) (B 22 A3k jSe))) (B 27 (B 25 (B 24 jSv Avr) (B 26 AxG AyR)) (B 29 (B 28 Axu CEr) (B 30 C1t AxH))))) (B 46 (B 38 (B 34 (B 32 AtW (B 33 jSi (L BVm))) (B 36 (B 35 (L CJA) C1u) (B 37 (L Bd3) (L BVo)))) (B 42 (B 40 (B 39 AkS Aq3) (B 41 C9y Ahk)) (B 44 (B 43 jSf jSm) (B 45 A1A Aq1)))) (B 54 (B 50 (B 48 (B 47 C9z A1C) (B 49 (L BVq) BMl)) (B 52 (B 51 BN4 (L CEt)) (B 53 (L CJB) (L BVn)))) (B 58 (B 56 (B 55 C1v C90) (B 57 BSk DIr)) (B 60 (B 59 DIs C91) (B 61 (L Dsj) C92))))))
abbrev jNM:=(B 12 (B 6 (B 3 Bsv Dse) (B 9 (B 7 jSj (B 8 Ak3 jS4)) (B 10 jS2 (B 11 AvM AzE)))) (B 18 (B 15 (B 13 A3i (B 14 (L DIq) jSo)) (B 16 BI7 (B 17 AxF A3h))) (B 21 (B 19 BKL (B 20 CJC jSp)) (B 23 (B 22 (L BVn) (L Bib)) (B 24 C1m jS9)))))
abbrev jNN:=(B 10 (B 5 EM3 (B 7 (B 6 jSh Ak3) D7e)) (B 15 (B 12 (B 11 AvM A3k) (B 13 Avp (B 14 (L FSK) BMi))) (B 18 (B 16 A3h (B 17 BKL (L CfH))) (B 19 CJC (B 20 (L BVr) DIt)))))
abbrev jNO:=(B 13 (B 6 (B 3 Bsv (B 4 jSn (B 5 Aq4 jSj))) (B 9 (B 7 jSh (B 8 Ak3 jSb)) (B 11 (B 10 AvM A3k) (B 12 jSe jSv)))) (B 20 (B 16 (B 14 Avq (B 15 A4R jSo)) (B 18 (B 17 A3h BKL) (B 19 CJC jSp))) (B 23 (B 21 (L Bib) (B 22 Aq1 A1C)) (B 25 (B 24 jS9 BFH) (B 26 (L CEp) AxI)))))
abbrev jNP:=(B 46 (B 23 (B 11 (B 5 BFG D7f) (B 17 (B 14 (B 12 A5r (B 13 AwW jS7)) D7g) (B 20 (B 18 jS4 (B 19 jS2 jS8)) (B 21 AvM (B 22 (L C1r) A3k))))) (B 34 (B 28 (B 25 (B 24 jSe jSv) (B 26 Avr (B 27 AxG AyR))) (B 31 (B 29 Axu (B 30 A5p (L (Q jSM)))) (B 32 A3h (B 33 BKL (L CfH))))) (B 40 (B 37 (B 35 CJC (B 36 C1t (L CEt))) (B 38 AtW (B 39 A1C jSm))) (B 43 (B 41 (L C93) (B 42 (L CJA) jSf)) (B 44 Aq3 (B 45 AmW AxH)))))) (B 69 (B 57 (B 51 (B 48 (B 47 Ahk C9y) (B 49 A1A (B 50 jSi BC8))) (B 54 (B 52 (L BVq) (B 53 (L Dsl) (L BVr))) (B 55 (L COp) (B 56 BN4 (L BVm))))) (B 63 (B 60 (B 58 (L Bd3) (B 59 (L Dsm) (L D7Q))) (B 61 BSk (B 62 C90 (L BVn)))) (B 66 (B 64 DIr (B 65 (L (O (Q (S (K 1) BUI)) (Q (S BUI (K 2))))) BMl)) (B 67 Aq1 (B 68 (L (O (Q (S (K 3) jSG)) (Q (S jSG (K 4))))) Aic))))) (B 81 (B 75 (B 72 (B 70 (L BgQ) (B 71 (L Dei) (L D7h))) (B 73 (L CJB) (B 74 C1v (L (O (Q (S (K 26) jSD)) (Q (S jSD (K 28)))))))) (B 78 (B 76 C91 (B 77 (L Dsj) DIs)) (B 79 DIu (B 80 (L Dsn) (L (O (Q (S (K 17) jSR)) (Q (S jSR (K 18))))))))) (B 87 (B 84 (B 82 (L (O (Q (S (K 46) jSD)) (Q (S jSD (K 48))))) (B 83 (L (O (Q (S (K 64) AkT)) (Q (S AkT (K 80))))) (L Cs3))) (B 85 (L Drz) (B 86 (L (O (Q (S (K 13) jSC)) (Q (S jSC (K 14))))) DIv))) (B 90 (B 88 (L D7i) (B 89 (L Bic) C92)) (B 91 (L D7j) (B 92 (L Bib) AkS)))))))
abbrev jNQ:=(B 22 (B 11 (B 5 BFG (B 8 (B 6 BMk (B 7 jSn Aq4)) (B 9 BFF DIw))) (B 16 (B 13 (B 12 jSh Ak3) (B 14 A5r (B 15 jSW jS7))) (B 19 (B 17 Ap6 (B 18 Ag8 jSb)) (B 20 jS4 (B 21 jS2 AvM))))) (B 33 (B 27 (B 24 (B 23 AzE A3i) (B 25 (L DIq) (B 26 jSo BI7))) (B 30 (B 28 AxF (B 29 A2u A8c)) (B 31 BN5 (B 32 BRG CJK)))) (B 38 (B 35 (B 34 (L BVn) C1m) (B 36 jSp (B 37 A5s (L D7k)))) (B 41 (B 39 Bdt (B 40 jS9 BVp)) (B 42 (L (O (Q (S (K 0) (V 9))) (Q (S (V 9) (K 8))))) (B 43 jSm DIx))))))
abbrev jNR:=(B 15 (B 7 (B 3 BZZ (B 5 Dej (B 6 jSj jSV))) (B 11 (B 9 (B 8 jSh Ak3) (B 10 jSW jS7)) D7l)) (B 23 (B 19 (B 17 (B 16 jS2 AvM) (B 18 A3k jSe)) (B 21 (B 20 Avp (L (O DIp (Q (S (S (A jST (V 8)) (V 6)) (V 4)))))) (B 22 BMi A2u))) (B 27 (B 25 (B 24 BN5 BRG) (B 26 CJK Aic)) (B 29 (B 28 BVp (L (O (Q (S (K 1) jSQ)) (Q (S jSQ (K 2)))))) (B 30 (L Bd3) DIt)))))
abbrev jNS:=(B 16 (B 8 (B 4 Dso (B 6 (B 5 jSn Aq4) (B 7 jSj jSV))) (B 12 (B 10 (B 9 jSh Ak3) (B 11 jSW jS7)) (B 14 (B 13 Ap6 Ag8) (B 15 jSb AvM)))) (B 24 (B 20 (B 18 (B 17 A3k jSe) (B 19 Avq A4R)) (B 22 (B 21 BCE jSo) (B 23 A2u A8c))) (B 28 (B 26 (B 25 BRG CJK) (B 27 jSp A5s)) (B 30 (B 29 Bdt BVp) (B 31 Ahk (B 32 jS9 AxI))))))
abbrev jNT:=(B 53 (B 26 (B 13 (B 6 Bid (B 9 COq (B 11 Cs2 (B 12 A5r jSW)))) (B 19 (B 16 (B 14 AwW C94) (B 17 Ag8 (B 18 jSb jS4))) (B 22 (B 20 jS2 (B 21 jS8 AvM)) (B 24 (B 23 (L C1r) A3k) (B 25 jSe jSv))))) (B 39 (B 32 (B 29 (B 27 Avr (B 28 AxG AyR)) (B 30 Axu (B 31 A5p A2u))) (B 35 (B 33 A8c (B 34 BN5 BRG)) (B 37 (B 36 CJK C1t) (B 38 AtW (L (O C1l (Q B6p))))))) (B 46 (B 42 (B 40 (L C93) (B 41 AxH jSi)) (B 44 (B 43 (L Dsp) (L (O (Q (S jSC (K 4))) (O (Q (S (K 2) jSC)) CJL)))) (B 45 jSf Aq3))) (B 49 (B 47 AmW (B 48 Ahk (L D7m))) (B 51 (B 50 (L CEp) A1A) (B 52 (L Dsl) Aic)))))) (B 80 (B 66 (B 59 (B 56 (B 54 C9y (B 55 (L BVq) (L BVm))) (B 57 A1C (B 58 (L CEt) Bdt))) (B 62 (B 60 BVp (B 61 jSm (L CJA))) (B 64 (B 63 (L Bd3) C1k) (B 65 BMl (L Dei))))) (B 73 (B 69 (B 67 BN4 (B 68 Aq1 (L BVr))) (B 71 (B 70 (L Dsm) C1u) (B 72 BC8 (L Bd2)))) (B 76 (B 74 (L COp) (B 75 (L BVn) DIr)) (B 78 (B 77 (L DIy) (L Drz)) (B 79 (L (O (Q (S jSC (K 6))) (O (Q (S (K 4) jSC)) CJL))) (L Dsq)))))) (B 93 (B 86 (B 83 (B 81 (L Dsc) (B 82 C90 (L D7Q))) (B 84 (L D7d) (B 85 (L D7j) (L (O (Q (S (K 10) jSL)) (Q (S jSL (K 11)))))))) (B 89 (B 87 (L (O (Q (S A5F jSG)) (Q (S jSG jSY)))) (B 88 (L (O (Q (S jSC (K 10))) (O (Q (S (K 8) jSC)) CJL))) C91)) (B 91 (B 90 C1v (L DIz)) (B 92 (L D7n) (L D7o))))) (B 100 (B 96 (B 94 (L Dsn) (B 95 (L (O (Q (S (N (K 14)) jSG)) (Q (S jSG BCF)))) (L Dsr))) (B 98 (B 97 (L (O (Q (S (K 8) jSL)) (Q (S jSL (K 9))))) (L (O (Q (S (K 13) jSL)) (Q (S jSL (K 14)))))) (B 99 (L (O (Q (S BCF jSG)) (Q (S jSG A5F)))) DI0))) (B 103 (B 101 (L D7p) (B 102 (L CJI) (L Cs3))) (B 105 (B 104 (L BgQ) (L D7i)) (B 106 (L Dss) C92)))))))
abbrev jNU:=(B 10 (B 5 (B 2 CfG (B 3 AlX (B 4 jSn Aq4))) (B 7 (B 6 BFF jSj) (B 8 jSV (B 9 jSb jS4)))) (B 15 (B 12 (B 11 jS2 BAN) (B 13 AzE (B 14 A3i jSo))) (B 17 (B 16 (L (O jSs ENB)) AxF) (B 18 BSi (B 19 CJM jSp)))))
abbrev jNV:=(B 6 (B 3 Bsv (B 4 jSn (B 5 jSj jSV))) (B 9 (B 7 jSb C1o) (B 11 (B 10 jSw Avp) (B 12 BSi CJM))))
abbrev jNW:=(B 19 (B 9 (B 4 CTs (B 6 (B 5 AlX jSn) DI1)) (B 14 (B 11 Cs2 (B 12 A5r (B 13 jSW AwW))) (B 16 C94 (B 17 Ag8 (B 18 jSb jSw))))) (B 29 (B 24 (B 21 (B 20 Avq BCE) (B 22 jSo (B 23 BSi CJM))) (B 26 (B 25 jS9 (L BVo)) (B 27 AkS (B 28 jSp (L Bd2))))) (B 34 (B 31 (B 30 Aic AmW) (B 32 A5s (B 33 (L Bie) jSf))) (B 36 (B 35 AxI Ahk) (B 37 BFH (B 38 jSi BN3))))))
abbrev jNX:=(B 12 (B 6 (B 3 (B 1 BKO (B 2 BGW AtX)) (B 4 AlX (B 5 jSn jSj))) (B 9 (B 7 jSV C1o) (B 10 jSw (B 11 Avr AxG)))) (B 18 (B 15 (B 13 AyR (B 14 Axu CJM)) (B 16 BMl (B 17 jSm Aq1))) (B 21 (B 19 jSf (B 20 BSk BBC)) (B 22 AxH (B 23 Ahk A1A)))))
abbrev jNg:=(B 17 (B 8 CTu (B 12 (B 10 DI4 (B 11 jSV jSb)) (B 14 (B 13 A4S AwV) (B 15 BAN (B 16 (L BwB) jSW))))) (B 25 (B 21 EM7 (B 23 (B 22 BI7 AxF) (B 24 DI2 (L (O (Q EeV) (Q F2R)))))) (B 29 (B 27 (B 26 (L EM8) COr) (B 28 DTB BN3)) (B 31 (B 30 (L (O (Q (S jSY jSE)) (Q (S jSE jSF)))) (L (O (Q (S Amx jSy)) (Q (S jSy jSF))))) (B 32 jSi (B 33 A5D jSp))))))
abbrev jNh:=(B 8 (B 4 Dem EM9) (B 12 (B 10 (B 9 BAN Ai8) (B 11 jSw Avp)) (B 14 (B 13 (L CI8) BXp) (B 15 (L (Q C95)) (B 16 Bp7 COr)))))
abbrev jNi:=(B 19 (B 9 FSJ (B 14 (B 11 CZU (B 12 A4S (B 13 AwV jSW))) (B 16 (B 15 Ai8 jSw) (B 17 jSe (B 18 jSv Avq))))) (B 28 (B 23 (B 21 (B 20 A4R (L CmC)) (B 22 (L CZS) jSo)) (B 25 (B 24 BXp A3h) (B 26 (L (Q C95)) (B 27 (L (O BgO ENA)) COr)))) (B 33 (B 30 (B 29 jS9 (L EeY)) (B 31 A5D (B 32 jSp A1C))) (B 35 (B 34 jSm jSf) (B 36 (L BZY) (B 37 BN3 (L (O (Q (S jSF COs)) (Q (S COs jSI))))))))))
abbrev jNj:=(B 45 (B 22 (B 11 (B 5 BFG (B 8 Dsk (B 9 jSV CZU))) (B 16 (B 13 (B 12 A4S Bd0) (B 14 AwV (B 15 A8e AuM))) (B 19 ENO (B 20 jSe (B 21 jSv Avr))))) (B 33 (B 27 (B 24 (B 23 AxG AyR) (B 25 Axu (B 26 A5p (L DIo)))) (B 30 (B 28 BXp (B 29 (L CZV) (L (O (Q (S AmV (V 7))) (Q Bdu))))) (B 31 (L (Q (S jSG (K 1)))) (B 32 (L (Q C95)) (L (O (Q (S (C 8 19) jSH)) (Q (S jSH (C 16 19))))))))) (B 39 (B 36 (B 34 Bp7 (B 35 (L ENP) (L ENQ))) (B 37 COr (B 38 Deb AtW))) (B 42 (B 40 AkS (B 41 Dec Aq1)) (B 43 (L Bp6) (B 44 jSf (L CZW))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L Bsw) (L CfJ)) (B 48 C9z (B 49 jSm DS7))) (B 53 (B 51 (L CfK) (B 52 (L Cl3) (L Bp5))) (B 54 A1A (B 55 (L DIl) (L CfL))))) (B 62 (B 59 (B 57 (L Bp8) (B 58 Aq3 (L BwC))) (B 60 Ahk (B 61 BBC AxH))) (B 65 (B 63 (L ENR) (B 64 (L BVq) (L Cl4))) (B 66 DS8 (B 67 (L CfM) (L (O (Q (S A6q jSz)) (Q (S jSz BCF))))))))) (B 79 (B 73 (B 70 (B 69 A1C (L EeZ)) (B 71 (L Bic) (B 72 (L BgQ) (L BZa)))) (B 76 (B 74 jSi (B 75 BN4 (L (O (Q (S (N (K 24)) jSz)) (Q (S jSz BgN)))))) (B 77 DS9 (B 78 (L (O (Q (S jSI jSO)) (Q (S jSO jSA)))) (L (O (Q (S (K 1) jSG)) (Q B6p))))))) (B 85 (B 82 (B 80 (L CZT) (B 81 Aic (L CfN))) (B 83 Ded (B 84 Dee (L ENL)))) (B 88 (B 86 (L ENS) (B 87 (L DI5) (L (O (Q (S (K 14) jSq)) (Q (S jSq jSZ)))))) (B 89 (L ENH) (B 90 Deg (L DI6))))))))
abbrev jNk:=(B 13 ENT (B 19 (B 16 (B 14 BAN (B 15 AuM jSW)) (B 17 Ai8 (B 18 AzE A3i))) (B 22 (B 20 jSo (B 21 AxF jS8)) (B 24 (B 23 CTx A5D) (B 25 jSp (L Bbj))))))
abbrev jNl:=(B 7 (B 3 (B 1 BKO (B 2 C1p AlX)) (B 5 C1n (B 6 jSV A4S))) (B 10 (B 8 AwV (B 9 AuM jSw)) (B 12 (B 11 Avp BMi) (B 13 jS8 CTx))))
abbrev jNm:=(B 16 (B 8 CTu (B 12 (B 10 Deh (B 11 jSh jSb)) (B 14 (B 13 AuM jSW) (B 15 Ai8 jSe)))) (B 24 (B 20 (B 18 (B 17 jSv Avq) (B 19 A4R BCE)) (B 22 (B 21 jSo jS8) (B 23 CTx A5D))) (B 28 (B 26 (B 25 jSp A1C) (B 27 jS9 jSm)) (B 30 (B 29 (L Bie) BFH) (B 31 jSf (L Bbj))))))
abbrev jNn:=(B 40 (B 20 (B 10 ENU (B 15 (B 12 Bp9 ENV) (B 17 (B 16 AuM jSW) (B 18 Ai8 (B 19 jSw jSe))))) (B 30 (B 25 (B 22 (B 21 jSv Avr) (B 23 AxG (B 24 AyR Axu))) (B 27 (B 26 A5p (L DIo)) (B 28 (L CZV) (B 29 Dey jS8)))) (B 35 (B 32 (B 31 (L Dez) (L (P (F jSH jSZ) (F jSZ jSH)))) (B 33 CTx (B 34 (L BwC) (L Cl4)))) (B 37 (B 36 Aq1 (L EM6)) (B 38 AkS (B 39 (L Bp5) AtW)))))) (B 60 (B 50 (B 45 (B 42 (B 41 jSf DS7) (B 43 jSm (B 44 (L Bp8) Aq3))) (B 47 (B 46 (L CZW) (L CfM)) (B 48 (L Bbj) (B 49 (L Bsw) Aic)))) (B 55 (B 52 (B 51 (L (O (Q (S jSY jS5)) (Q (S jS5 Amx)))) (L ENW)) (B 53 (L CfK) (B 54 DS9 (L CfJ)))) (B 57 (B 56 AxH (L Cl3)) (B 58 (L DIl) (B 59 BSk (L Eea)))))) (B 70 (B 65 (B 62 (B 61 (L ENX) (L (O (Q (S (K 10) BZb)) (Q (S BZb (K 11)))))) (B 63 (L (O (Q (S jSZ Bdu)) (Q (S Bdu (K 32))))) (B 64 (L CfL) A1A))) (B 67 (B 66 (L (O (Q (S (K 4) jS5)) (Q (S jS5 (K 6))))) (L BVr)) (B 68 (L (O (Q (S (K 8) jSz)) (Q (S jSz (K 12))))) (B 69 Ahk (L D7t))))) (B 75 (B 72 (B 71 (L (O (Q (S (K 2) jS5)) (Q (S jS5 (K 4))))) Dr1) (B 73 (L (O (Q (S (K 2) BVs)) (Q (S BVs (K 4))))) (B 74 AmW jSi))) (B 78 (B 76 (L Bp6) (B 77 BN4 (L (O (Q (S jSZ jSE)) (Q (S jSE (K 20))))))) (B 79 DS8 (B 80 (L CfN) (L D7u))))))))
abbrev jNs:=(B 32 (B 16 (B 8 CTu (B 12 (B 10 DI4 (B 11 jSV Ak3)) (B 14 (B 13 A5r jSW) (B 15 AwW jS7)))) (B 24 (B 20 (B 18 (B 17 Ap6 Ag8) (B 19 jSb jS4)) (B 22 (B 21 (L (Q jSO)) jS2) (B 23 BAN (L BwB)))) (B 28 (B 26 (B 25 AzE A3i) (B 27 jSo BI7)) (B 30 (B 29 AxF CfO) (B 31 (L DI7) DI2))))) (B 48 (B 40 (B 36 (B 34 (B 33 (L D7r) A8c) (B 35 BN5 BRG)) (B 38 (B 37 CZX (L (O (Q (S jSF Aib)) (Q (S Aib (K 0)))))) (B 39 A5s jS9))) (B 44 (B 42 (B 41 (L ENF) jSi) (B 43 (L ENG) (L (O (Q (S jSY Aib)) (Q (S Aib jSF)))))) (B 46 (B 45 (L (O (Q (S jSF jSx)) (Q (S jSx jSI)))) (L BVo)) (B 47 Aic AmW)))) (B 56 (B 52 (B 50 (B 49 jSf AkS) (B 51 (L CEx) Aq3)) (B 54 (B 53 AxI (L BZY)) (B 55 jSp De0))) (B 60 (B 58 (B 57 AtW BC8) (B 59 jSm (L (O (Q (S (K 6) jSu)) (Q (S jSu (K 8))))))) (B 62 (B 61 (L (O (Q (S (K 4) jSu)) (Q (S jSu (K 6))))) (L Bie)) (B 63 BFH (B 64 (L CTt) DIx)))))))
abbrev jNt:=(B 21 (B 10 (B 5 BFG (B 7 CI9 (B 8 jSj (B 9 jSV jSW)))) (B 15 (B 12 (B 11 jS7 Ap6) (B 13 Ag8 (B 14 jSb jS4))) (B 18 (B 16 jS2 (B 17 jSw jSe)) (B 19 jSv (B 20 Avp (L CI8)))))) (B 32 (B 26 (B 23 (B 22 BMi CfO) (B 24 (L DI7) (B 25 A2u A8c))) (B 29 (B 27 BN5 (B 28 CZX (L D7v))) (B 30 (L CTt) (B 31 jSf AtW)))) (B 37 (B 34 (B 33 jSm (L D7w)) (B 35 (L Dr2) (B 36 De0 Ahk))) (B 40 (B 38 jSi (B 39 (L Bd3) (L (O (Q (S (K 4) jSx)) (Q (S jSx (K 6))))))) (B 41 (L D7x) (B 42 (L C93) (L (O (Q (S (K 8) jSx)) (Q (S jSx (K 10)))))))))))
abbrev jNu:=(B 27 (B 13 (B 6 Bid (B 9 D7q (B 11 DIw (B 12 jSh Ak3)))) (B 20 (B 16 (B 14 jSW C94) (B 18 (B 17 Ag8 jSb) (B 19 jSw jSe))) (B 23 (B 21 jSv (B 22 Avq A4R)) (B 25 (B 24 (L CmC) (L CZS)) (B 26 BCE jSo))))) (B 41 (B 34 (B 30 (B 28 BzS (B 29 CfO (L (Q (S (K 3) jSU))))) (B 32 (B 31 (L (O BgO (O C9u (Q (S (A jSM jSU) (V 11)))))) A2u) (B 33 A8c CZX))) (B 37 (B 35 jSf (B 36 jSp A5s)) (B 39 (B 38 (L Dr2) jS9) (B 40 AxI BVp)))) (B 48 (B 44 (B 42 (L (O (Q (S (K 12) CZY)) (Q (S CZY jSZ)))) (B 43 (L BVo) AmW)) (B 46 (B 45 AkS BFH) (B 47 jSm BN3))) (B 51 (B 49 BBC (B 50 (L (O (Q (S (K 28) CZY)) (Q (S CZY (K 32))))) (L BZa))) (B 53 (B 52 Bdt (L Bie)) (B 54 (L Bd2) Aq1))))))
abbrev jNv:=(B 51 (B 25 (B 12 (B 6 Bid (B 9 COq (B 10 jSh (B 11 Ak3 A5r)))) (B 18 (B 15 (B 13 jSW C9x) (B 16 Ap6 (B 17 Ag8 jSb))) (B 21 (B 19 jS4 (B 20 jS2 jSw)) (B 23 (B 22 jSe jSv) (B 24 Avr AxG))))) (B 38 (B 31 (B 28 (B 26 AyR (B 27 Axu A5p)) (B 29 CfO (B 30 (L DI7) A2u))) (B 34 (B 32 A8c (B 33 BN5 BRG)) (B 36 (B 35 CZX BMl) (B 37 AtW (L D7m))))) (B 44 (B 41 (B 39 (L (O (Q (S (K 2) jSS)) (Q (S jSS (K 3))))) (B 40 (L (O (Q (S Ap7 jSM)) (Q (S jSM jSI)))) BSk)) (B 42 Aic (B 43 Aq3 Ahk))) (B 47 (B 45 jSm (B 46 BBC AmW)) (B 49 (B 48 (L (O (Q (S jSZ Aib)) (Q (S Aib (K 20))))) AxH) (B 50 jSf (L BVm))))))) (B 76 (B 63 (B 57 (B 54 (B 52 (L Bic) (B 53 (L Dss) (L CZT))) (B 55 (L EeU) (B 56 (L (O C1l (Q B6p))) (L (O (Q (S (K 12) Aib)) DTA))))) (B 60 (B 58 (L (O (Q (S Ap7 A5G)) (Q (S A5G jSI)))) (B 59 (L Dsp) (L D7x))) (B 61 A5s (B 62 (L CEt) (L (O (Q (S jSA A5G)) (Q (S A5G (K 0))))))))) (B 69 (B 66 (B 64 (L D7v) (B 65 (L D7w) (L Dr2))) (B 67 De0 (B 68 (L CTt) C1u))) (B 72 (B 70 (L DIy) (B 71 (L Bd2) BN4)) (B 74 (B 73 C1k BC8) (B 75 (L BVq) (L (O (Q (S (K 2) Ai7)) (Q (S Ai7 (K 3)))))))))) (B 89 (B 82 (B 79 (B 77 (L CJB) (B 78 A1A (L COp))) (B 80 (L Bsx) (B 81 (L CEx) (L CEp)))) (B 85 (B 83 Bdt (B 84 (L ENM) BVp)) (B 87 (B 86 (L D7Q) DI0) (B 88 Aq1 (L (O (Q (S jSI jSM)) (Q (S jSM jSA)))))))) (B 95 (B 92 (B 90 (L (O (Q Cl1) (Q (S jSS (K 2))))) (B 91 (L Dsq) (L DIz))) (B 93 (L BZa) (B 94 (L Dsr) (L CJI)))) (B 98 (B 96 jSi (B 97 (L (O (Q (S A5F jSu)) (Q (S jSu jSY)))) (L (O (Q (S (K 40) jSx)) (Q (S jSx (K 42))))))) (B 100 (B 99 (L (O (Q (S (K 2) BUI)) (Q (S BUI (K 3))))) (L (O (Q (S jSZ jSx)) (Q (S jSx (K 18)))))) (B 101 (L (O (Q (S BCF jSu)) (Q (S jSu A5F)))) (L Dei))))))))
abbrev jN0:=(B 12 (B 6 DI3 (B 9 D7s (B 10 jSV Bp9))) (B 18 (B 15 (B 13 AwV (B 14 BAN jSW)) (B 16 (L Aqi) (B 17 AzE A3i))) (B 21 (B 19 jSo (B 20 BI7 AxF)) (B 22 CfP (B 23 A5D jSp)))))
abbrev jN1:=(B 5 EM3 (B 8 (B 6 A4S (B 7 AwV jSw)) (B 9 Avp (B 10 BMi CfP))))
abbrev jN2:=(B 7 (B 3 (B 1 BKO (B 2 BGW jSn)) (B 5 (B 4 Aq4 jSj) (B 6 jSb jSW))) (B 11 (B 9 (B 8 (L Aqi) jSe) (B 10 jSv Avq)) (B 13 (B 12 A4R BCE) (B 14 CfP A5D))))
abbrev jN3:=(B 101 (B 50 (B 25 (B 12 (B 6 Bid (B 9 COq (B 10 jSh Bp9))) (B 18 (B 15 (B 13 AwV (B 14 A8e AuM)) (B 16 jSW (B 17 (L Aqi) jSw))) (B 21 (B 19 jSe (B 20 jSv Avr)) (B 23 (B 22 AxG AyR) (B 24 Axu A5p))))) (B 37 (B 31 (B 28 (B 26 CfP (B 27 AxH jSm)) (B 29 Aic (B 30 AtW (L BgQ)))) (B 34 (B 32 (L D7t) (B 33 jSf A1A)) (B 35 BBC (B 36 (L (O (Q (S (K 40) jSE)) (Q (S jSE (K 44))))) (L BZa))))) (B 43 (B 40 (B 38 Ahk (B 39 (L (O (Q (S (K 62) jSy)) (Q (S jSy (K 64))))) (L DI5))) (B 41 (L (O (Q (S (K 84) jSE)) (Q (S jSE (K 88))))) (B 42 (L DI6) (L (O (Q (S (K 104) jSE)) (Q (S jSE (K 108)))))))) (B 46 (B 44 (L ENJ) (B 45 (L (O (Q (S (K 126) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 96) (V 7))) (Q (S (V 7) (K 112))))))) (B 48 (B 47 (L (O (Q (S (K 148) jSE)) (Q (S jSE (K 152))))) (L (O (Q (S (K 112) (V 7))) (Q (S (V 7) (K 128)))))) (B 49 (L (O (Q (S (K 168) jSE)) (Q (S jSE (K 172))))) (L (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 144))))))))))) (B 75 (B 62 (B 56 (B 53 (B 51 (L (O (Q (S (K 190) jSy)) (Q (S jSy (K 192))))) (B 52 (L (O (Q (S (K 144) (V 7))) (Q (S (V 7) (K 160))))) (L (O (Q (S (K 212) jSE)) (Q (S jSE (K 216))))))) (B 54 (L (O (Q (S (K 160) (V 7))) (Q (S (V 7) (K 176))))) (B 55 (L (O (Q (S (K 232) jSE)) (Q (S jSE (K 236))))) (L (O (Q (S (K 176) (V 7))) (Q (S (V 7) (K 192)))))))) (B 59 (B 57 (L (O (Q (S (K 254) jSy)) (Q (S jSy (K 256))))) (B 58 (L (O (Q (S (K 192) (V 7))) (Q (S (V 7) (K 208))))) (L (O (Q (S (K 276) jSE)) (Q (S jSE (K 280))))))) (B 60 (L (O (Q (S (K 208) (V 7))) (Q (S (V 7) (K 224))))) (B 61 (L (O (Q (S (K 296) jSE)) (Q (S jSE (K 300))))) (L (O (Q (S (K 224) (V 7))) (Q (S (V 7) (K 240))))))))) (B 68 (B 65 (B 63 (L (O (Q (S (K 318) jSy)) (Q (S jSy (K 320))))) (B 64 (L (O (Q (S (K 240) (V 7))) (Q (S (V 7) (K 256))))) (L (O (Q (S (K 340) jSE)) (Q (S jSE (K 344))))))) (B 66 (L (O (Q (S (K 256) (V 7))) (Q (S (V 7) (K 272))))) (B 67 (L (O (Q (S (K 360) jSE)) (Q (S jSE (K 364))))) (L (O (Q (S (K 272) (V 7))) (Q (S (V 7) (K 288)))))))) (B 71 (B 69 (L (O (Q (S (K 382) jSy)) (Q (S jSy (K 384))))) (B 70 (L (O (Q (S (K 288) (V 7))) (Q (S (V 7) (K 304))))) (L (O (Q (S (K 404) jSE)) (Q (S jSE (K 408))))))) (B 73 (B 72 (L (O (Q (S (K 304) (V 7))) (Q (S (V 7) (K 320))))) (L (O (Q (S (K 424) jSE)) (Q (S jSE (K 428)))))) (B 74 (L (O (Q (S (K 320) (V 7))) (Q (S (V 7) (K 336))))) (L (O (Q (S (K 446) jSy)) (Q (S jSy (K 448)))))))))) (B 88 (B 81 (B 78 (B 76 (L (O (Q (S (K 336) (V 7))) (Q (S (V 7) (K 352))))) (B 77 (L (O (Q (S (K 468) jSE)) (Q (S jSE (K 472))))) (L (O (Q (S (K 352) (V 7))) (Q (S (V 7) (K 368))))))) (B 79 (L (O (Q (S (K 488) jSE)) (Q (S jSE (K 492))))) (B 80 (L (O (Q (S (K 368) (V 7))) (Q (S (V 7) (K 384))))) (L Cs3)))) (B 84 (B 82 (L Bp8) (B 83 Aq3 (L (O (Q (S (K 64) jSE)) (Q (S jSE (K 68))))))) (B 86 (B 85 (L (O (Q (S (K 128) jSE)) (Q (S jSE (K 132))))) (L (O (Q (S (K 192) jSE)) (Q (S jSE (K 196)))))) (B 87 (L (O (Q (S (K 256) jSE)) (Q (S jSE (K 260))))) (L BVr))))) (B 94 (B 91 (B 89 (L (O (Q (S jSF jSB)) (Q (S jSB Ap7)))) (B 90 DIv (L (O (Q (S (N (K 9)) jSB)) (Q (S jSB jSY)))))) (B 92 DIu (B 93 (L (O (Q (S (K 62) jSD)) (Q (S jSD (K 64))))) (L (O (Q (S (K 94) jSD)) (Q (S jSD (K 96)))))))) (B 97 (B 95 (L (O (Q (S (K 126) jSD)) (Q (S jSD (K 128))))) (B 96 (L (O (Q (S (K 158) jSD)) (Q (S jSD (K 160))))) (L (O (Q (S (K 190) jSD)) (Q (S jSD (K 192))))))) (B 99 (B 98 (L (O (Q (S (K 222) jSD)) (Q (S jSD (K 224))))) (L (O (Q (S (K 254) jSD)) (Q (S jSD (K 256)))))) (B 100 (L (O (Q (S (K 384) (V 7))) (Q (S (V 7) (K 400))))) (L (O (Q (S (K 532) jSE)) (Q (S jSE (K 536)))))))))))) (B 151 (B 126 (B 113 (B 107 (B 104 (B 102 (L (O (Q (S (K 400) (V 7))) (Q (S (V 7) (K 416))))) (B 103 (L (O (Q (S (K 552) jSE)) (Q (S jSE (K 556))))) (L (O (Q (S (K 416) (V 7))) (Q (S (V 7) (K 432))))))) (B 105 (L (O (Q (S (K 286) jSD)) (Q (S jSD (K 288))))) (B 106 (L (O (Q (S (K 432) (V 7))) (Q (S (V 7) (K 448))))) (L (O (Q (S (K 596) jSE)) (Q (S jSE (K 600)))))))) (B 110 (B 108 (L (O (Q (S (K 448) (V 7))) (Q (S (V 7) (K 464))))) (B 109 (L (O (Q (S (K 616) jSE)) (Q (S jSE (K 620))))) (L (O (Q (S (K 464) (V 7))) (Q (S (V 7) (K 480))))))) (B 111 (L (O (Q (S (K 318) jSD)) (Q (S jSD (K 320))))) (B 112 (L (O (Q (S (K 480) (V 7))) (Q (S (V 7) (K 496))))) (L (O (Q (S (K 660) jSE)) (Q (S jSE (K 664))))))))) (B 119 (B 116 (B 114 (L (O (Q (S (K 496) (V 7))) (Q (S (V 7) (K 512))))) (B 115 (L (O (Q (S (K 680) jSE)) (Q (S jSE (K 684))))) (L (O (Q (S (K 512) (V 7))) (Q (S (V 7) (K 528))))))) (B 117 (L (O (Q (S (K 350) jSD)) (Q (S jSD (K 352))))) (B 118 (L (O (Q (S (K 528) (V 7))) (Q (S (V 7) (K 544))))) (L (O (Q (S (K 724) jSE)) (Q (S jSE (K 728)))))))) (B 122 (B 120 (L (O (Q (S (K 544) (V 7))) (Q (S (V 7) (K 560))))) (B 121 (L (O (Q (S (K 744) jSE)) (Q (S jSE (K 748))))) (L (O (Q (S (K 560) (V 7))) (Q (S (V 7) (K 576))))))) (B 124 (B 123 (L (O (Q (S (K 382) jSD)) (Q (S jSD (K 384))))) (L (O (Q (S (K 576) (V 7))) (Q (S (V 7) (K 592)))))) (B 125 (L (O (Q (S (K 788) jSE)) (Q (S jSE (K 792))))) (L (O (Q (S (K 592) (V 7))) (Q (S (V 7) (K 608)))))))))) (B 138 (B 132 (B 129 (B 127 (L (O (Q (S (K 808) jSE)) (Q (S jSE (K 812))))) (B 128 (L (O (Q (S (K 608) (V 7))) (Q (S (V 7) (K 624))))) (L (O (Q (S (K 414) jSD)) (Q (S jSD (K 416))))))) (B 130 (L (O (Q (S (K 624) (V 7))) (Q (S (V 7) (K 640))))) (B 131 (L (O (Q (S (K 852) jSE)) (Q (S jSE (K 856))))) (L (O (Q (S (K 640) (V 7))) (Q (S (V 7) (K 656)))))))) (B 135 (B 133 (L (O (Q (S (K 872) jSE)) (Q (S jSE (K 876))))) (B 134 (L (O (Q (S (K 656) (V 7))) (Q (S (V 7) (K 672))))) (L (O (Q (S (K 446) jSD)) (Q (S jSD (K 448))))))) (B 136 (L (O (Q (S (K 672) (V 7))) (Q (S (V 7) (K 688))))) (B 137 (L (O (Q (S (K 916) jSE)) (Q (S jSE (K 920))))) (L (O (Q (S (K 688) (V 7))) (Q (S (V 7) (K 704))))))))) (B 144 (B 141 (B 139 Aq1 (B 140 BSk (L (O (Q (S A5F jSB)) (Q (S jSB (N (K 9)))))))) (B 142 (L ENI) (B 143 (L (O (Q (S (N (K 26)) jSB)) (Q (S jSB (N (K 25)))))) (L (O (Q (S (K 72) jSD)) (Q (S jSD (K 74)))))))) (B 147 (B 145 (L (O (Q (S (N (K 42)) jSB)) (Q (S jSB (N (K 41)))))) (B 146 (L (O (Q (S (K 104) jSD)) (Q (S jSD (K 106))))) (L (O (Q (S (N (K 58)) jSB)) (Q (S jSB (N (K 57)))))))) (B 149 (B 148 (L (O (Q (S (K 136) jSD)) (Q (S jSD (K 138))))) (L (O (Q (S (N (K 74)) jSB)) (Q (S jSB (N (K 73))))))) (B 150 (L (O (Q (S (K 168) jSD)) (Q (S jSD (K 170))))) (L (O (Q (S (N (K 90)) jSB)) (Q (S jSB (N (K 89)))))))))))) (B 176 (B 163 (B 157 (B 154 (B 152 (L (O (Q (S (K 200) jSD)) (Q (S jSD (K 202))))) (B 153 (L (O (Q (S (N (K 106)) jSB)) (Q (S jSB (N (K 105)))))) (L (O (Q (S (K 232) jSD)) (Q (S jSD (K 234))))))) (B 155 (L (O (Q (S (N (K 122)) jSB)) (Q (S jSB (N (K 121)))))) (B 156 (L (O (Q (S (K 264) jSD)) (Q (S jSD (K 266))))) (L (O (Q (S (N (K 138)) jSB)) (Q (S jSB (N (K 137))))))))) (B 160 (B 158 (L (O (Q (S (K 296) jSD)) (Q (S jSD (K 298))))) (B 159 (L (O (Q (S (N (K 154)) jSB)) (Q (S jSB (N (K 153)))))) (L (O (Q (S (K 328) jSD)) (Q (S jSD (K 330))))))) (B 161 (L (O (Q (S (N (K 170)) jSB)) (Q (S jSB (N (K 169)))))) (B 162 (L (O (Q (S BgN jSB)) (Q (S jSB (N (K 19)))))) (L (O (Q (S (N (K 25)) jSB)) (Q (S jSB (N (K 24)))))))))) (B 169 (B 166 (B 164 (L (O (Q (S (N (K 36)) jSB)) (Q (S jSB (N (K 35)))))) (B 165 (L (O (Q (S (N (K 41)) jSB)) (Q (S jSB (N (K 40)))))) (L (O (Q (S (N (K 52)) jSB)) (Q (S jSB (N (K 51)))))))) (B 167 (L (O (Q (S (N (K 57)) jSB)) (Q (S jSB (N (K 56)))))) (B 168 (L (O (Q (S (N (K 68)) jSB)) (Q (S jSB (N (K 67)))))) (L (O (Q (S (N (K 73)) jSB)) (Q (S jSB (N (K 72))))))))) (B 172 (B 170 (L (O (Q (S (N (K 84)) jSB)) (Q (S jSB (N (K 83)))))) (B 171 (L (O (Q (S (N (K 89)) jSB)) (Q (S jSB (N (K 88)))))) (L (O (Q (S (N (K 100)) jSB)) (Q (S jSB (N (K 99)))))))) (B 174 (B 173 (L (O (Q (S (N (K 105)) jSB)) (Q (S jSB (N (K 104)))))) (L (O (Q (S Ap7 Ai7)) (Q (S Ai7 jSI))))) (B 175 (L (O (Q (S (K 6) jS1)) (Q (S jS1 (K 7))))) (L (O (Q (S (N (K 19)) jSB)) (Q (S jSB (N (K 18))))))))))) (B 189 (B 182 (B 179 (B 177 (L (O (Q (S (N (K 24)) jSB)) (Q (S jSB (N (K 23)))))) (B 178 (L (O (Q (S (N (K 35)) jSB)) (Q (S jSB (N (K 34)))))) (L (O (Q (S (N (K 40)) jSB)) (Q (S jSB (N (K 39)))))))) (B 180 (L (O (Q (S (N (K 51)) jSB)) (Q (S jSB (N (K 50)))))) (B 181 (L (O (Q (S (N (K 56)) jSB)) (Q (S jSB (N (K 55)))))) (L (O (Q (S jSF Ai7)) (Q (S Ai7 Ap7))))))) (B 185 (B 183 (L (O (Q (S jSY jSB)) (Q (S jSB (N (K 7)))))) (B 184 (L D7u) (L (O (Q (S (K 3) jS1)) (Q (S jS1 (K 4))))))) (B 187 (B 186 (L ENK) (L (O (Q (S (K 52) jSD)) (Q (S jSD (K 54)))))) (B 188 (L (O (Q (S (K 84) jSD)) (Q (S jSD (K 86))))) jSi)))) (B 195 (B 192 (B 190 (L ENN) (B 191 (L (O (Q (S (N (K 31)) jSB)) (Q (S jSB (N (K 30)))))) (L (O (Q (S (N (K 47)) jSB)) (Q (S jSB (N (K 46)))))))) (B 193 (L (O (Q (S (N (K 63)) jSB)) (Q (S jSB (N (K 62)))))) (B 194 BMl (L Bic)))) (B 198 (B 196 (L EM5) (B 197 (L (O (Q (S (K 18) jSR)) (Q (S jSR (K 19))))) (L (O (Q (S (K 29) jSR)) (Q (S jSR (K 30))))))) (B 200 (B 199 (L (O (Q (S (K 34) jSR)) (Q (S jSR (K 35))))) (L (O (Q (S (K 45) jSR)) (Q (S jSR (K 46)))))) (B 201 (L (O (Q (S (K 50) jSR)) (Q (S jSR (K 51))))) (L Bsx)))))))))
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
end ProximityPrize.SubmissionBinaryLower.ugQ
