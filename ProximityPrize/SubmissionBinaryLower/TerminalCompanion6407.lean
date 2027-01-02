import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.b9Q
variable {E:Type*} [Field E] [CharP E 2]
lemma bPu (K D G b f c d W a yd zd:E)
  (h:D=d*W) (k:W=G*zd+b*yd)
  (j:K=a*b^2*c^2+(d^2*f)*G*W*c):
  D^2*c*f+zd*K=zd*a*b^2*c^2+b*D*c*f*yd*d:=by
 have g:D^2+zd*d^2*G*W=b*D*yd*d:=by
  rw[h]
  calc
   _=d^2*W*(W+G*zd):=by ring
   _=_:=by
    have e:W+G*zd=b*yd:=by
     rw[k,add_comm (G*zd) (b*yd),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw[e]
    ring
 linear_combination zd*j+c*f*g
lemma identity (K k S D V Z G b d c f e W a yd zd:E)
  (s:K≠0) (r:D≠0)
  (m:k=K^2) (n:S=k*c) (j:D=e*W)
  (o:V=K/D^2) (q:Z=b/D^3) (l:f=e^2*d)
  (p:W=G*zd+b*yd)
  (g:K=a*b^2*c^2+f*G*W*c):
  V*S*d+zd*(D*V)^4=
   zd*a*Z^2*S^2/V+(b/D)*S*d*yd*e*V:=by
 rw[l] at g
 have h:=bPu K D G b d c e W a yd zd j p g
 rw[o,q,n,m]
 calc
  _=(K^3/D^4)*(D^2*c*d+zd*K):=by field_simp<;>ring
  _=(K^3/D^4)*(zd*a*b^2*c^2+b*D*c*d*yd*e):=by rw[h]
  _=_:=by field_simp<;>ring
end ProximityPrize.SubmissionBinaryLower.b9Q
-- CUTSUMF_ENGINE_V1_BEGIN
namespace ProximityPrize.SubmissionBinaryLower.ar2
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec:= ℕ->ℤ
abbrev axx:= Vec->ℤ
def b5c (x:Vec):Vec:= fun i=> x (i + 1)
inductive SL (base:ℤ):ℤ->ℤ->axx->Prop
  | done {r:ℤ} (h:0<=r):SL base 0 r (fun _=> 0)
  | put {p r:ℤ} {f:axx} (a:ℤ) (ha: |a| ≤ r) (h:SL base p r f):
      SL base (a + base * p) r (fun x=> a * x 0 + f (b5c x))
lemma SL.weaken {base p r s f} (u:SL base p r f) (h:r<=s):SL base p s f:= by
  induction u with
  | done hn=> exact .done (hn.trans h)
  | put a ha _ ih=> exact .put a (ha.trans h) (ih h)
lemma SL.total {base p q r t f g} (u:SL base p r f) (v:SL base q t g):
    SL base (p + q) (r + t) (fun x=> f x + g x):= by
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
      have h:= SL.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw[show a + base * p + (b + base * q)= a + b + base * (p + q) by ring]
      convert h using 1
      funext x
      ring
lemma SL.scale {base p r f} (k:ℤ) (u:SL base p r f):
    SL base (k * p) (|k| * r) (fun x=> k * f x):= by
  induction u with
  | done h=>
    simp only[mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih=>
    have h:= SL.put (k * a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw[show k * (a + base * p)= k * a + base * (k * p) by ring]
    convert h using 1
    funext x
    ring
lemma SL.zero {base p r f} (j:0 < base) (u:SL base p r f)
    (bound:r < base) (b:p= 0) (x:Vec):f x= 0:= by
  induction u generalizing x with
  | done=> rfl
  | @put p r f a ha _ ih=>
    have t:= abs_lt.mp (lt_of_le_of_lt ha bound)
    have e:p= 0:= by
      by_contra d
      rcases lt_or_gt_of_ne d with h | g
      · have:p ≤ -1:= by omega
        nlinarith
      · have:1<=p:= by omega
        nlinarith
    have c:a= 0:= by rw[e,mul_zero,add_zero] at b;exact b
    simp only[c,zero_mul,zero_add]
    exact ih bound e _
structure Code where
  val:ℤ
  rad:ℤ
def coeff (base:ℤ) (i:ℕ):Code:= ⟨base ^ i,1⟩
def inc (u v:Code):Code:= ⟨u.val + v.val,u.rad + v.rad⟩
def mul (a:ℤ) (u:Code):Code:= ⟨a * u.val, |a| * u.rad⟩
def atom (n:ℤ):Code:= ⟨n, |n|⟩
def diff (u v:Code):Code:= ⟨u.val - v.val,u.rad + v.rad⟩
abbrev aew (base:ℤ) (q:Code) (f:axx):= SL base q.val q.rad f
lemma bzh (base:ℤ) (i:ℕ):aew base (coeff base i) (fun x=> x i):= by
  induction i with
  | zero=>
    have a:= SL.put (base:= base) 1 (show |(1:ℤ)| ≤ 1 by decide) (.done (by decide))
    simpa [aew,coeff] using a
  | succ i ih=>
    have a:= SL.put (base:= base) 0 (show |(0:ℤ)| ≤ (coeff base i).rad by simp[coeff]) ih
    simpa [aew,coeff,b5c,pow_succ'] using a
lemma aDN (base:ℤ) (n:ℤ):aew base (atom n) (fun x=> n * x 0):= by
  have a:= SL.put (base:= base) n (le_refl |n|) (.done (abs_nonneg n))
  simpa [aew,atom] using a
lemma b1W {base u v f g} (a:aew base u f) (b:aew base v g):
    aew base (inc u v) (fun x=> f x + g x):= a.total b
lemma bny {base u f} (k:ℤ) (a:aew base u f):
    aew base (mul k u) (fun x=> k * f x):= a.scale k
lemma azg {base u v f g} (a:aew base u f) (b:aew base v g):
    aew base (diff u v) (fun x=> f x - g x):= by
  have c:= a.total (b.scale (-1))
  simpa [aew,diff,sub_eq_add_neg] using c
def form (e:Expr):axx
  | x=> match e with
    | .num k=> k * x 0
    | .var i=> x (i + 1)
    | .add a b=> form a x + form b x
    | .sub a b=> form a x - form b x
    | .neg a=> -form a x
    | .mulL k a=> k * form a x
    | .mulR a k=> k * form a x
def encode (base:ℤ):Expr->Code
  | .num k=> atom k
  | .var i=> coeff base (i + 1)
  | .add a b=> inc (encode base a) (encode base b)
  | .sub a b=> diff (encode base a) (encode base b)
  | .neg a=> mul (-1) (encode base a)
  | .mulL k a=> mul k (encode base a)
  | .mulR a k=> mul k (encode base a)
lemma aLs (base:ℤ) (e:Expr):aew base (encode base e) (form e):= by
  induction e with
  | num k=> exact aDN base k
  | var i=> exact bzh base (i + 1)
  | add a b p q=> exact b1W p q
  | sub a b p q=> exact azg p q
  | neg a p=> simpa [encode,form] using bny (-1) p
  | mulL k a p=> exact bny k p
  | mulR a k p=> exact bny k p
def DJ (c:Context):Vec
  | 0=> 1
  | i + 1=> c.get i
lemma denote_eq (c:Context) (e:Expr):form e (DJ c)= e.denote c:= by
  induction e with
  | num k=> simp[form,DJ,Expr.denote]
  | var i=> rfl
  | add a b p q=> simp[form,Expr.denote,p,q]
  | sub a b p q=> simp[form,Expr.denote,p,q]
  | neg a p=> simp[form,Expr.denote,p]
  | mulL k a p=> simp[form,Expr.denote,p]
  | mulR a k p=> simp[form,Expr.denote,p,mul_comm]
inductive jE where
  | le:Expr->Expr->jE
  | lt:Expr->Expr->jE
  | alt:jE->jE->jE
  | both:jE->jE->jE
def seen (c:Context):jE->Prop
  | .le a b=> a.denote c<=b.denote c
  | .lt a b=> a.denote c < b.denote c
  | .alt a b=> seen c a\/seen c b
  | .both a b=> seen c a/\seen c b
def present (c:Context):RArray jE->Prop
  | .leaf f=> seen c f
  | .branch _ a b=> present c a/\present c b
def Can (base:ℤ) (c:Context) (q:Code):Prop:=
  ∃ f:axx,aew base q f/\f (DJ c)<=0
lemma aqO (base:ℤ) (c:Context):Can base c ⟨0,0⟩ :=
  ⟨fun _=> 0, .done (le_refl 0),le_refl 0⟩
lemma combine {base:ℤ} {c:Context} {u v:Code} (m:ℕ) (p:Can base c u) (q:Can base c v):
    Can base c (inc (mul (m:ℤ) u) v):= by
  obtain⟨f,a,s⟩ := p
  obtain⟨g,b,t⟩ := q
  exact⟨_,(a.scale (m:ℤ)).total b,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
lemma SK {base:ℤ} {c:Context} {x:Code} (g:0 < base) (p:Can base c x)
    (h1:0 < x.val) (h2:x.rad + x.val < base):False:= by
  obtain⟨f,a,u⟩ := p
  have d:= azg a (aDN base x.val)
  have b:(diff x (atom x.val)).rad < base:= by
    simpa [diff,atom,abs_of_pos h1] using h2
  have e:(diff x (atom x.val)).val= 0:= by simp[diff,atom]
  have z:= d.zero g b e (DJ c)
  have m:f (DJ c)= x.val:= by
    have:f (DJ c) - x.val * 1= 0:= by simpa [DJ] using z
    omega
  omega
structure N3 where
  p:Nat
  n:Nat
  r:Nat
structure OB where
  neg:Bool
  mag:Nat
  rad:Nat
inductive Ck where
  | atom:OB->Ck
  | alt:Ck->Ck->Ck
  | both:Ck->Ck->Ck
inductive aiP where
  | vsum:Nat->Nat->aiP
  | sum2:Nat->Nat->aiP
  | stepU:Nat->aiP->aiP->aiP
  | unpU:Nat->aiP->aiP
  | cutVU:Nat->Int->aiP->aiP->aiP
  | cutEU:Expr->Int->aiP->aiP->aiP
noncomputable def aaq (f:Nat) (e:Expr):N3:=
  @Expr.rec (fun _=> N3)
    (fun k=> @Int.casesOn (fun _=> N3) k
      (fun m=> ⟨m,0,m⟩)
      (fun m=> let d:= Nat.succ m;⟨0,d,d⟩))
    (fun i=> ⟨Nat.shiftLeft 1 (Nat.mul f (Nat.succ i)),0,1⟩)
    (fun _ _ x y=> @N3.casesOn (fun _=> N3) x fun b a c=>
      @N3.casesOn (fun _=> N3) y fun h g j=>
        ⟨Nat.add b h,Nat.add a g,Nat.add c j⟩)
    (fun _ _ x y=> @N3.casesOn (fun _=> N3) x fun b a c=>
      @N3.casesOn (fun _=> N3) y fun h g j=>
        ⟨Nat.add b g,Nat.add a h,Nat.add c j⟩)
    (fun _ x=> @N3.casesOn (fun _=> N3) x fun b a c=> ⟨a,b,c⟩)
    (fun k _ x=> @Int.casesOn (fun _=> N3) k
      (fun m=> @N3.casesOn (fun _=> N3) x fun b a c=>
        ⟨Nat.mul m b,Nat.mul m a,Nat.mul m c⟩)
      (fun m=> let d:= Nat.succ m; @N3.casesOn (fun _=> N3) x fun b a c=>
        ⟨Nat.mul d a,Nat.mul d b,Nat.mul d c⟩))
    (fun _ k x=> @Int.casesOn (fun _=> N3) k
      (fun m=> @N3.casesOn (fun _=> N3) x fun b a c=>
        ⟨Nat.mul m b,Nat.mul m a,Nat.mul m c⟩)
      (fun m=> let d:= Nat.succ m; @N3.casesOn (fun _=> N3) x fun b a c=>
        ⟨Nat.mul d a,Nat.mul d b,Nat.mul d c⟩))
    e
noncomputable def asx (p n r:Nat):OB:=
  @Bool.casesOn (fun _=> OB) (Nat.ble n p)
    ⟨true,Nat.sub n p,r⟩
    ⟨false,Nat.sub p n,r⟩
noncomputable def aRc (k:Int) (x:N3):N3:=
  @Int.casesOn (fun _=> N3) k
    (fun m=> @N3.casesOn (fun _=> N3) x fun c b d=>
      ⟨Nat.mul m c,Nat.mul m b,Nat.mul m d⟩)
    (fun m=> let a:= Nat.succ m; @N3.casesOn (fun _=> N3) x fun c b d=>
      ⟨Nat.mul a b,Nat.mul a c,Nat.mul a d⟩)
noncomputable def anq (a b:N3):OB:=
  @N3.casesOn (fun _=> OB) a fun d c e=>
    @N3.casesOn (fun _=> OB) b fun g f h=>
      asx (Nat.add d f) (Nat.add c g) (Nat.add e h)
noncomputable def apo (k:Int):N3:=
  @Int.casesOn (fun _=> N3) k
    (fun m=> ⟨m,0,m⟩)
    (fun m=> let a:= Nat.succ m;⟨0,a,a⟩)
noncomputable def aWP (c:Nat) (f:jE):Ck:=
  @jE.rec (fun _=> Ck)
    (fun a b=> .atom (anq (aaq c a) (aaq c b)))
    (fun a b=> @N3.casesOn (fun _=> Ck) (aaq c a) fun h g j=>
      @N3.casesOn (fun _=> Ck) (aaq c b) fun l k m=>
        .atom (asx (Nat.succ (Nat.add h k)) (Nat.add g l) (Nat.succ (Nat.add j m))))
    (fun _ _ d e=> .alt d e)
    (fun _ _ d e=> .both d e)
    f
noncomputable def awZ (a:Nat) (t:RArray jE):RArray Ck:=
  @RArray.rec jE (fun _=> RArray Ck)
    (fun f=> .leaf (aWP a f))
    (fun k _ _ b c=> .branch k b c)
    t
noncomputable def anp {α:Type} (t:RArray α) (i:Nat):α:=
  @RArray.rec α (fun _=> α)
    (fun x=> x)
    (fun k _ _ a b=> @Bool.casesOn (fun _=> α) (Nat.blt i k) b a)
    t
noncomputable def Sy {α:Type} (t:RArray α) (i:Nat):α:=
  @Nat.casesOn (fun _=> α) i (anp t 0) (fun j=> anp t (Nat.succ j))
noncomputable def aaB {α:Type} (t:RArray α) (i:Nat) (v:α):RArray α:=
  @RArray.rec α (fun _=> RArray α)
    (fun _=> .leaf v)
    (fun k a b c d=> @Bool.casesOn (fun _=> RArray α) (Nat.blt i k) (.branch k a d) (.branch k c b))
    t
noncomputable def aa9 (s:Bool) (a:Ck):Ck:=
  @Ck.casesOn (fun _=> Ck) a
    (fun v=> .atom v)
    (fun l r=> @Bool.casesOn (fun _=> Ck) s l r)
    (fun l r=> .both l r)
noncomputable def ayh (a:Ck):OB:=
  @Ck.casesOn (fun _=> OB) a
    (fun v=> v)
    (fun _ _=> ⟨false,0,0⟩)
    (fun _ _=> ⟨false,0,0⟩)
noncomputable def aui (a p b r:Nat):Bool:=
  Nat.ble (Nat.succ b) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add b a)
noncomputable def aoL (h:Ck):RArray Ck->Nat->Nat->RArray Ck × Nat:=
  @Ck.rec (fun _=> RArray Ck->Nat->Nat->RArray Ck × Nat)
    (fun v b a c=> (aaB b a (.atom v),c))
    (fun l r _ _ b a c=> (aaB b a (.alt l r),c))
    (fun _ _ e f b a c=>
      @Prod.casesOn (RArray Ck) Nat (fun _=> RArray Ck × Nat)
        (e b a (Nat.add c 1)) fun d g=>
        f d c g)
    h
noncomputable def aW7 (a:Nat) (b:RArray Ck) (i j:Nat):Bool:=
  @OB.casesOn (fun _=> Bool) (ayh (Sy b i)) fun h c e=>
    @OB.casesOn (fun _=> Bool) (ayh (Sy b j)) fun g d f=>
      @Bool.casesOn (fun _=> Bool) h
        (@Bool.casesOn (fun _=> Bool) g
          (aui a (Nat.add c d) 0 (Nat.add e f))
          (aui a c d (Nat.add e f)))
        (@Bool.casesOn (fun _=> Bool) g
          (aui a d c (Nat.add e f))
          false)
noncomputable def aDK (e:Nat) (f:RArray Ck) (n:Nat):
    Nat->Nat->Nat->Nat->Bool:=
  @Nat.rec (fun _=> Nat->Nat->Nat->Nat->Bool)
    (fun _ p c r=> aui e p c r)
    (fun _ k d p c r=>
      let g:= Nat.land d 127
      @Bool.casesOn (fun _=> Bool) (Nat.beq (Nat.land d 128) 0)
        (let q:= Nat.land (Nat.shiftRight d 8) 63
         let o:= Nat.mul q 8
         let m:= Nat.shiftRight d 14
         let a:= Nat.land m (Nat.sub (Nat.shiftLeft 1 o) 1)
         let b:= Nat.shiftRight m o
         @OB.casesOn (fun _=> Bool) (ayh (Sy f g)) fun l h j=>
           @Bool.casesOn (fun _=> Bool) l
             (k b (Nat.add p (Nat.mul a h)) c (Nat.add r (Nat.mul a j)))
             (k b p (Nat.add c (Nat.mul a h)) (Nat.add r (Nat.mul a j))))
        (let a:= Nat.land (Nat.shiftRight d 8) 255
         let b:= Nat.shiftRight d 16
         @OB.casesOn (fun _=> Bool) (ayh (Sy f g)) fun l h j=>
           @Bool.casesOn (fun _=> Bool) l
             (k b (Nat.add p (Nat.mul a h)) c (Nat.add r (Nat.mul a j)))
             (k b p (Nat.add c (Nat.mul a h)) (Nat.add r (Nat.mul a j)))))
    n
noncomputable def aDW (h c:Nat) (p:aiP):
    RArray Ck->Nat->Bool:=
  @aiP.rec (fun _=> RArray Ck->Nat->Bool)
    (fun n k a _=> aDK c a n k 0 0 0)
    (fun i j a _=> aW7 c a i j)
    (fun i _ _ d f a b=>
      let l:= Sy a i
      (@Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL (aa9 false l) a i b) fun q u=> d q u) &&
      (@Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL (aa9 true l) a i b) fun r w=> f r w))
    (fun i _ s a b=>
      let l:= Sy a i
      @Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL l a i b) fun o t=> s o t)
    (fun v k _ _ d f a b=>
      let m:N3:= ⟨Nat.shiftLeft 1 (Nat.mul h (Nat.succ v)),0,1⟩
      let g:= Nat.add b 1
      d (aaB a b (.atom (anq m (apo k)))) g &&
      f (aaB a b (.atom (anq (apo (Int.add k 1)) m))) g)
    (fun e k _ _ d f a b=>
      let m:= aaq h e
      let g:= Nat.add b 1
      d (aaB a b (.atom (anq m (apo k)))) g &&
      f (aaB a b (.atom (anq (apo (Int.add k 1)) m))) g)
    p
def akt (v:OB):Code:=
  ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
def aiM (x:N3):Code:=
  ⟨(x.p:Int) - (x.n:Int),(x.r:Int)⟩
def abL (base:ℤ) (c:Context):Ck->Prop
  | .atom v=> Can base c (akt v)
  | .alt l r=> abL base c l\/abL base c r
  | .both l r=> abL base c l/\abL base c r
def abX (base:ℤ) (c:Context):RArray Ck->Prop
  | .leaf v=> abL base c v
  | .branch _ a b=> abX base c a/\abX base c b
lemma bhA (p n r:Nat):akt (asx p n r)= ⟨(p:Int) - (n:Int),(r:Int)⟩ := by
  unfold asx akt
  by_cases h:n<=p
  · have a:Nat.ble n p= true:= Nat.ble_eq.mpr h
    rw[a];simp;omega
  · have a:Nat.ble n p= false:= by
      cases hc:Nat.ble n p with
      | false=> rfl
      | true=> exact absurd (Nat.ble_eq.mp hc) h
    rw[a];simp;omega
lemma blZ (a b:N3):
    akt (anq a b)= diff (aiM a) (aiM b):= by
  cases a with
  | mk ap an ar=>
    cases b with
    | mk bp bn br=>
      change akt (asx (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))= _
      rw[bhA]
      simp only[diff,aiM,Nat.add_eq,Nat.cast_add]
      congr 1 <;> ring
lemma byC (k:Int):aiM (apo k)= atom k:= by
  cases k with
  | ofNat m=> simp[apo,aiM,atom]
  | negSucc m=>
    simp only[apo,aiM,atom,Nat.cast_zero,zero_sub]
    rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
    congr 1 <;> (push_cast;ring)
lemma bFG (k:Int) (x:N3):aiM (aRc k x)= mul k (aiM x):= by
  cases x with
  | mk xp xn xr=>
    cases k with
    | ofNat m=>
      simp only[aRc,aiM,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,
        abs_of_nonneg (Int.natCast_nonneg m)]
      congr 1 <;> ring
    | negSucc m=>
      simp only[aRc,aiM,mul,Nat.mul_eq,Nat.cast_mul]
      rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
      congr 1 <;> (push_cast;ring)
lemma bW5 (k:Nat):((Nat.shiftLeft 1 k:Nat):Int)= (2:Int) ^ k:= by
  change (((1 <<< k:Nat):Int))= (2:Int) ^ k
  rw[Nat.shiftLeft_eq,one_mul,Nat.cast_pow];rfl
lemma alv (c:Nat): ∀ (e:Expr),aiM (aaq c e)= encode ((2:Int) ^ c) e
  | .num k=> byC k
  | .var i=> by
    change aiM ⟨Nat.shiftLeft 1 (Nat.mul c (Nat.succ i)),0,1⟩ = _
    simp only[aiM,encode,coeff,Nat.cast_zero,sub_zero]
    congr 1
    rw[bW5, ← pow_mul];rfl
  | .add a b=> by
    have d:= alv c a;have f:= alv c b
    change aiM (@N3.casesOn (fun _=> N3) (aaq c a) fun h g j=>
      @N3.casesOn (fun _=> N3) (aaq c b) fun m l n=>
        ⟨Nat.add h m,Nat.add g l,Nat.add j n⟩)= _
    cases h1:aaq c a;cases h2:aaq c b
    rw[h1] at d;rw[h2] at f
    simp only[encode,inc,aiM,Nat.add_eq,Nat.cast_add] at d f ⊢
    rw[← d, ← f];congr 1 <;> ring
  | .sub a b=> by
    have d:= alv c a;have f:= alv c b
    change aiM (@N3.casesOn (fun _=> N3) (aaq c a) fun h g j=>
      @N3.casesOn (fun _=> N3) (aaq c b) fun m l n=>
        ⟨Nat.add h l,Nat.add g m,Nat.add j n⟩)= _
    cases h1:aaq c a;cases h2:aaq c b
    rw[h1] at d;rw[h2] at f
    simp only[encode,diff,aiM,Nat.add_eq,Nat.cast_add] at d f ⊢
    rw[← d, ← f];congr 1 <;> ring
  | .neg a=> by
    have d:= alv c a
    change aiM (@N3.casesOn (fun _=> N3) (aaq c a) fun h g j=> ⟨g,h,j⟩)= _
    cases h1:aaq c a;rw[h1] at d
    simp only[encode,mul,aiM,abs_neg,abs_one,one_mul,neg_one_mul] at d ⊢
    rw[← d];congr 1 <;> ring
  | .mulL k a=> by
    change aiM (aRc k (aaq c a))= _
    rw[bFG,alv c a];rfl
  | .mulR a k=> by
    change aiM (aRc k (aaq c a))= _
    rw[bFG,alv c a];rfl
lemma aEN (d:Nat) {c:Context}:
    ∀ {f:jE},seen c f->abL ((2:Int) ^ d) c (aWP d f)
  | .le a b,h=> by
    change Can ((2:Int) ^ d) c (akt (anq (aaq d a) (aaq d b)))
    rw[blZ,alv,alv]
    refine⟨_,azg (aLs _ a) (aLs _ b), ?_⟩
    rw[denote_eq,denote_eq];exact sub_nonpos.mpr h
  | .lt a b,h=> by
    have p:= alv d a;have q:= alv d b
    show abL ((2:Int) ^ d) c (@N3.casesOn (fun _=> Ck) (aaq d a) fun g e j=>
      @N3.casesOn (fun _=> Ck) (aaq d b) fun m k n=>
        .atom (asx (Nat.succ (Nat.add g k)) (Nat.add e m) (Nat.succ (Nat.add j n))))
    cases h1:aaq d a with
    | mk g e j=>
      cases h2:aaq d b with
      | mk m k n=>
        rw[h1] at p;rw[h2] at q
        change Can ((2:Int) ^ d) c (akt (asx (Nat.succ (Nat.add g k)) (Nat.add e m) (Nat.succ (Nat.add j n))))
        rw[bhA]
        have s:aew ((2:Int) ^ d) (inc (diff (encode ((2:Int) ^ d) a) (encode ((2:Int) ^ d) b)) (atom 1))
            (fun x=> (form a x - form b x) + 1 * x 0):=
          b1W (azg (aLs _ a) (aLs _ b)) (aDN _ 1)
        refine⟨fun x=> (form a x - form b x) + 1 * x 0, ?_, ?_⟩
        · convert s using 1
          rw[← p, ← q]
          simp only[inc,diff,atom,aiM,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
          have o: |(1:Int)| = 1:= by decide
          congr 1 <;> linarith[o]
        · simp only[DJ,mul_one,denote_eq]
          have:a.denote c < b.denote c:= h
          omega
  | .alt l r,h=> h.imp (aEN d) (aEN d)
  | .both l r,h=> ⟨aEN d h.1,aEN d h.2⟩
lemma aF1 (d:Nat) {c:Context}:
    ∀ {t:RArray jE},present c t->abX ((2:Int) ^ d) c (awZ d t)
  | .leaf f,h=> aEN d h
  | .branch _ a b,h=> ⟨aF1 d h.1,aF1 d h.2⟩
lemma aOL {base:ℤ} {c:Context}: ∀ {t:RArray Ck},abX base c t → ∀ i,abL base c (anp t i)
  | .leaf _,h,_=> h
  | .branch _ _ _,h,i=> by
    show abL base c (@Bool.casesOn (fun _=> Ck) (Nat.blt i _) (anp _ i) (anp _ i))
    cases Nat.blt i _
    · exact aOL h.2 i
    · exact aOL h.1 i
lemma axt {base:ℤ} {c:Context} {t:RArray Ck} (h:abX base c t) (i:Nat):
    abL base c (Sy t i):= by
  cases i <;> exact aOL h _
lemma apF {base:ℤ} {c:Context}: ∀ {t:RArray Ck},abX base c t →
    ∀ (i:Nat) {v:Ck},abL base c v->abX base c (aaB t i v)
  | .leaf _,_,_,_,hv=> hv
  | .branch k a b,h,i,v,hv=> by
    show abX base c (@Bool.casesOn (fun _=> RArray Ck) (Nat.blt i k) (.branch k a (aaB b i v)) (.branch k (aaB a i v) b))
    cases Nat.blt i k
    · exact⟨h.1,apF h.2 i hv⟩
    · exact⟨apF h.1 i hv,h.2⟩
lemma aZh {base:ℤ} {c:Context} {a:Ck} (h:abL base c a):
    abL base c (aa9 false a)\/abL base c (aa9 true a):= by
  cases a with
  | atom _=> exact Or.inl h
  | alt _ _=> exact h
  | both _ _=> exact Or.inl h
lemma byr {base:ℤ} {c:Context} {a:Ck} (h:abL base c a):
    Can base c (akt (ayh a)):= by
  cases a with
  | atom _=> exact h
  | alt _ _=> exact aqO base c
  | both _ _=> exact aqO base c
lemma bss {base:ℤ} (c:Context) (b:N3) (d:axx) (a:aew base (aiM b) d) (k:Int):
    Can base c (akt (anq b (apo k))) ∨
    Can base c (akt (anq (apo (Int.add k 1)) b)):= by
  rw[blZ,blZ,byC,byC]
  rcases le_or_gt (d (DJ c)) k with h | h
  · left
    refine⟨_,azg a (aDN base k), ?_⟩
    simp only[DJ,mul_one];omega
  · right
    refine⟨_,azg (aDN base (Int.add k 1)) a, ?_⟩
    simp only[DJ,mul_one];change (k + 1) - d (DJ c)<=0;omega
lemma aIr {a:Nat} {c:Context} {p b r:Nat}
    (e:0 < (a:ℤ)) (f:Can (a:ℤ) c ⟨(p:Int) - b,r⟩)
    (d:aui a p b r= true):False:= by
  unfold aui at d
  simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at d
  apply SK e f
  · dsimp only;omega
  · dsimp only;omega
lemma aMW {base:ℤ} {c:Context} {p neg r a:Nat} {v:OB}
    (d:Can base c ⟨(p:Int) - neg,r⟩) (g:Can base c (akt v)):
    (v.neg= false->Can base c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) - neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩) ∧
    (v.neg= true->Can base c ⟨(p:Int) - (Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):= by
  have b:= combine a g d
  constructor
  · intro e
    convert b using 1
    simp only[inc,mul,akt,e,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro f
    convert b using 1
    simp only[inc,mul,akt,f, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
lemma aSA {base:ℤ} {c:Context}:
    ∀ (k:Ck) (e:RArray Ck) (d g:Nat),
      abX base c e->abL base c k->abX base c (aoL k e d g).1
  | .atom _,e,d,_,h1,h=> apF h1 d h
  | .alt _ _,e,d,_,h1,h=> apF h1 d h
  | .both a b,e,d,g,h1,h=> by
    change abX base c
      (@Prod.casesOn (RArray Ck) Nat (fun _=> RArray Ck × Nat)
        (aoL a e d (Nat.add g 1)) fun f j=>
        aoL b f g j).1
    have l:= aSA a e d (Nat.add g 1) h1 h.1
    cases heq:aoL a e d (Nat.add g 1) with
    | mk f j=>
      rw[heq] at l
      exact aSA b f g j l h.2
lemma cbs {a:Nat} {c:Context} {d:RArray Ck}
    (f:0 < (a:ℤ)) (h1:abX (a:ℤ) c d) (i j:Nat)
    (h:aW7 a d i j= true):False:= by
  have l:= byr (axt h1 i)
  have m:= byr (axt h1 j)
  unfold aW7 at h
  cases hvi:ayh (Sy d i) with
  | mk n1 g r1=>
    cases hvj:ayh (Sy d j) with
    | mk n2 k r2=>
      rw[hvi] at l h
      rw[hvj] at m h
      have b:= combine 1 m (combine 1 l (aqO (a:ℤ) c))
      cases n1 with
      | false=>
        cases n2 with
        | false=>
          have e:Can (a:ℤ) c ⟨((Nat.add g k:Nat):Int) - (0:Nat),(Nat.add r1 r2:Nat)⟩ := by
            convert b using 1
            simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
              Nat.cast_add,Nat.cast_zero,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact aIr f e h
        | true=>
          have e:Can (a:ℤ) c ⟨(g:Int) - (k:Nat),(Nat.add r1 r2:Nat)⟩ := by
            convert b using 1
            simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
              Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact aIr f e h
      | true=>
        cases n2 with
        | false=>
          have e:Can (a:ℤ) c ⟨(k:Int) - (g:Nat),(Nat.add r1 r2:Nat)⟩ := by
            convert b using 1
            simp only[inc,mul,akt,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,
              Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact aIr f e h
        | true=> cases h
lemma bYb {b:Nat} {c:Context} {j:RArray Ck}
    (n g p e r a:Nat) (l:Ck)
    (m:abL (b:ℤ) c l) (v:Can (b:ℤ) c ⟨(p:Int) - e,r⟩)
    (t: ∀ (k p0 f u:Nat),Can (b:ℤ) c ⟨(p0:Int) - f,u⟩ →
      aDK b j n k p0 f u= true->False)
    (h:(@OB.casesOn (fun _=> Bool) (ayh l) fun q o s=>
      @Bool.casesOn (fun _=> Bool) q
        (aDK b j n g (Nat.add p (Nat.mul a o)) e (Nat.add r (Nat.mul a s)))
        (aDK b j n g p (Nat.add e (Nat.mul a o)) (Nat.add r (Nat.mul a s))))= true):
    False:= by
  have w:= byr m
  have d:= @aMW (b:ℤ) c p e r a (ayh l) v w
  cases hv:ayh l with
  | mk q o s=>
    rw[hv] at h d
    cases q with
    | false=> exact t _ _ _ _ (d.1 rfl) h
    | true=> exact t _ _ _ _ (d.2 rfl) h
lemma cO9 (b:Nat) (d:RArray Ck) (n e p f r:Nat):
    aDK b d (n + 1) e p f r=
      let g:= Nat.land e 127
      @Bool.casesOn (fun _=> Bool) (Nat.beq (Nat.land e 128) 0)
        (let o:= Nat.land (Nat.shiftRight e 8) 63
         let m:= Nat.mul o 8
         let l:= Nat.shiftRight e 14
         let a:= Nat.land l (Nat.sub (Nat.shiftLeft 1 m) 1)
         let c:= Nat.shiftRight l m
         @OB.casesOn (fun _=> Bool) (ayh (Sy d g)) fun k h j=>
           @Bool.casesOn (fun _=> Bool) k
             (aDK b d n c (Nat.add p (Nat.mul a h)) f (Nat.add r (Nat.mul a j)))
             (aDK b d n c p (Nat.add f (Nat.mul a h)) (Nat.add r (Nat.mul a j))))
        (let a:= Nat.land (Nat.shiftRight e 8) 255
         let c:= Nat.shiftRight e 16
         @OB.casesOn (fun _=> Bool) (ayh (Sy d g)) fun k h j=>
           @Bool.casesOn (fun _=> Bool) k
             (aDK b d n c (Nat.add p (Nat.mul a h)) f (Nat.add r (Nat.mul a j)))
             (aDK b d n c p (Nat.add f (Nat.mul a h)) (Nat.add r (Nat.mul a j)))):= rfl
lemma byj {a:Nat} {c:Context} {e:RArray Ck}
    (f:0 < (a:ℤ)) (h1:abX (a:ℤ) c e):
    ∀ (n d p b r:Nat),Can (a:ℤ) c ⟨(p:Int) - b,r⟩ →
      aDK a e n d p b r= true->False
  | 0,_,p,b,r,hc,h=> aIr f hc h
  | n + 1,d,p,b,r,hc,h=> by
    rw[cO9] at h
    cases hflg:Nat.beq (Nat.land d 128) 0 with
    | false=>
      rw[hflg] at h
      exact bYb n _ p b r _ (Sy e (Nat.land d 127))
        (axt h1 _) hc (byj f h1 n) h
    | true=>
      rw[hflg] at h
      exact bYb n _ p b r _ (Sy e (Nat.land d 127))
        (axt h1 _) hc (byj f h1 n) h
lemma aIv (a b:Nat) (g:(b:ℤ)= (2:Int) ^ a)
    {c:Context}:
    ∀ (p:aiP) (d:RArray Ck) (f:Nat),
      abX (b:ℤ) c d->aDW a b p d f= true->False
  | .vsum n k,d,_,h1,h=> by
    have y:0 < (b:ℤ):= by rw[g];positivity
    exact byj y h1 n k 0 0 0 (aqO _ c) h
  | .sum2 i j,d,_,h1,h=> by
    have y:0 < (b:ℤ):= by rw[g];positivity
    exact cbs y h1 i j h
  | .stepU i l r,d,f,h1,h=> by
    change ((@Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL (aa9 false (Sy d i)) d i f) fun w A=> aDW a b l w A) &&
      (@Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL (aa9 true (Sy d i)) d i f) fun x B=> aDW a b r x B))= true at h
    rw[Bool.and_eq_true] at h
    rcases aZh (axt h1 i) with q | s
    · have m:= aSA (aa9 false (Sy d i)) d i f h1 q
      cases hq:aoL (aa9 false (Sy d i)) d i f with
      | mk w A=>
        rw[hq] at m h
        exact aIv a b g l w A m h.1
    · have m:= aSA (aa9 true (Sy d i)) d i f h1 s
      cases hq:aoL (aa9 true (Sy d i)) d i f with
      | mk x B=>
        rw[hq] at m h
        exact aIv a b g r x B m h.2
  | .unpU i p,d,f,h1,h=> by
    change (@Prod.casesOn (RArray Ck) Nat (fun _=> Bool)
        (aoL (Sy d i) d i f) fun u z=> aDW a b p u z)= true at h
    have m:= aSA (Sy d i) d i f h1 (axt h1 i)
    cases hq:aoL (Sy d i) d i f with
    | mk u z=>
      rw[hq] at m h
      exact aIv a b g p u z m h
  | .cutVU v k l r,d,f,h1,h=> by
    let t:N3:= ⟨Nat.shiftLeft 1 (Nat.mul a (Nat.succ v)),0,1⟩
    have o:aew (b:ℤ) (aiM t) (form (.var v)):= by
      rw[g]
      change aew ((2:Int) ^ a) (aiM (aaq a (.var v))) (form (.var v))
      rw[alv];exact aLs _ (.var v)
    change (aDW a b l (aaB d f (.atom (anq t (apo k)))) (Nat.add f 1) &&
      aDW a b r (aaB d f (.atom (anq (apo (Int.add k 1)) t))) (Nat.add f 1))= true at h
    rw[Bool.and_eq_true] at h
    rcases bss c t (form (.var v)) o k with q | s
    · exact aIv a b g l _ _ (apF h1 f (v:= .atom _) q) h.1
    · exact aIv a b g r _ _ (apF h1 f (v:= .atom _) s) h.2
  | .cutEU e k l r,d,f,h1,h=> by
    have o:aew (b:ℤ) (aiM (aaq a e)) (form e):= by
      rw[g,alv];exact aLs _ e
    change (aDW a b l (aaB d f (.atom (anq (aaq a e) (apo k)))) (Nat.add f 1) &&
      aDW a b r (aaB d f (.atom (anq (apo (Int.add k 1)) (aaq a e)))) (Nat.add f 1))= true at h
    rw[Bool.and_eq_true] at h
    rcases bss c (aaq a e) (form e) o k with q | s
    · exact aIv a b g l _ _ (apF h1 f (v:= .atom _) q) h.1
    · exact aIv a b g r _ _ (apF h1 f (v:= .atom _) s) h.2
lemma Hc (a:Nat) (c:Context) (t:RArray jE)
    (p:aiP) (e:Nat) (h:present c t)
    (b:aDW a (Nat.shiftLeft 1 a) p (awZ a t) e= true):False:= by
  have d:((Nat.shiftLeft 1 a:Nat):ℤ)= (2:Int) ^ a:= bW5 a
  exact aIv a (Nat.shiftLeft 1 a) d p (awZ a t) e
    (by rw[d];exact aF1 a h) b
noncomputable section
abbrev _L {α:Type}:= @RArray.leaf α
abbrev _B {α:Type}:= @RArray.branch α
abbrev _n:= Expr.num
abbrev _v:= Expr.var
abbrev _a:= Expr.add
abbrev _s:= Expr.sub
abbrev _m:= Expr.mulL
abbrev _g:= Expr.neg
abbrev jJ:= jE.le
abbrev _p (e:Expr):jE:= .le (.num 0) e
abbrev jQ:= jE.alt
abbrev Bp:= jE.both
abbrev _V:= aiP.vsum
abbrev _Z:= aiP.sum2
abbrev _J:= aiP.stepU
abbrev _U:= aiP.unpU
abbrev _C:= aiP.cutVU
abbrev _E:= aiP.cutEU
abbrev _F:= jE
abbrev _0:jE:= .le (.num 0) (.num 0)
lemma iX {c:Context}:seen c _0:= le_refl 0
abbrev oH:= Expr.var 0
abbrev oJ:= Expr.var 1
abbrev oA:= Expr.var 2
abbrev lT:= Expr.var 3
abbrev oD:= Expr.var 4
abbrev oW:= Expr.var 5
abbrev oI:= Expr.var 6
abbrev rM:= Expr.var 7
abbrev qE:= Expr.var 8
abbrev pR:= Expr.var 9
abbrev pI:= Expr.var 10
abbrev sZ:= Expr.var 11
abbrev rX:= Expr.var 12
abbrev tR:= Expr.var 13
abbrev Dl:= Expr.var 14
abbrev tP:= Expr.var 15
abbrev tS:= Expr.var 16
abbrev DP:= Expr.var 17
abbrev DO:= Expr.var 18
abbrev FS:= Expr.var 19
abbrev HU:= Expr.var 20
abbrev Qq:= Expr.var 21
abbrev abA:= Expr.var 22
abbrev abK:= Expr.var 23
abbrev afa:= Expr.var 24
abbrev ame:= Expr.var 25
abbrev ary:= Expr.var 26
