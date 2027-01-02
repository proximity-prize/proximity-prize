import ProximityPrize.SubmissionBinaryLower.RowDecoder74
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.tW
open Int.Internal.Linear
open Lean (RArray)
abbrev apH:ℤ:=4503599627370496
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
lemma SL.scale {p r f} (k:ℤ) (u:SL p r f):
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
lemma SL.zero {p r f} (u:SL p r f) (bound:r < apH) (b:p=0)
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
def coeff (i:ℕ):Code:=⟨apH^i,1⟩
def inc (u v:Code):Code:=⟨u.val + v.val,u.rad + v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a * u.val, |a| * u.rad⟩
def atom (n:ℤ):Code:=⟨n,|n|⟩
def diff (u v:Code):Code:=⟨u.val-v.val,u.rad + v.rad⟩
abbrev aew (q:Code) (f:axx):=SL q.val q.rad f
lemma bzh (i:ℕ):aew (coeff i) (fun x=>x i):=by
 induction i with
 | zero=>
  have a:=SL.put 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
  simpa [aew,coeff] using a
 | succ i ih=>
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
lemma extract {c:Context} {u:jE} (h:seen c u) (s:Bool):
 Can c (row (project s u)):=by
 have a:seen c (project s u):=by
  cases u<;>cases s<;>simp[project,seen] at *<;>tauto
 generalize project s u=v at a ⊢
 cases v with
 | le x y=>
   refine⟨_,azg (enc_ok x) (enc_ok y),?_⟩
   simp only[bG7]
   exact sub_nonpos.mpr a
 | lt x y=>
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
def over (x:Code):Bool:=
 decide (0 < x.val) && decide (x.rad + x.val < apH)
lemma SK {c:Context} {x:Code} (p:Can c x) (b:over x):False:=by
 obtain⟨f,a,u⟩ := p
 simp only[over,Bool.and_eq_true,decide_eq_true_eq] at b
 have d:=azg a (aDN x.val)
 have e:(diff x (atom x.val)).rad < apH:=by
  simpa [diff,atom,abs_of_pos b.1] using b.2
 have g:=d.zero e (sub_self _) (inputs c)
 simp only[inputs,mul_one,sub_eq_zero] at g
 exact b.1.not_ge (g ▸ u)
inductive Proof where
 | step (i:Nat) (l r:Proof)
 | sum (bits n k:Nat)
 | c (h k:Nat)
def present (c:Context):RArray jE->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\present c b
end ProximityPrize.SubmissionBinaryLower.tW
namespace ProximityPrize.SubmissionBinaryLower.byU
open Int.Internal.Linear
open Lean (RArray)
open tW (Code jE Proof Can seen present encode atom coeff inc diff mul row extract combine SK over aqO apH)
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure OB where
 neg:Bool
 mag:Nat
 rad:Nat
inductive Ck where
 | atom (v:OB)
 | alt (l r:Ck)
 | both (l r:Ck)
noncomputable def aaq (e:Expr):N3:=
  @Expr.rec (fun _=>N3)
    (fun k=> @Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let g:=Nat.succ m;⟨0,g,g⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩)
    (fun _ _ a b=> @N3.casesOn (fun _=>N3) a fun d c f=>
      @N3.casesOn (fun _=>N3) b fun j h l=>
        ⟨Nat.add d j,Nat.add c h,Nat.add f l⟩)
    (fun _ _ a b=> @N3.casesOn (fun _=>N3) a fun d c f=>
      @N3.casesOn (fun _=>N3) b fun j h l=>
        ⟨Nat.add d h,Nat.add c j,Nat.add f l⟩)
    (fun _ a=> @N3.casesOn (fun _=>N3) a fun d c f=>⟨c,d,f⟩)
    (fun k _ a=> @Int.casesOn (fun _=>N3) k
      (fun m=> @N3.casesOn (fun _=>N3) a fun d c f=>⟨Nat.mul m d,Nat.mul m c,Nat.mul m f⟩)
      (fun m=>let g:=Nat.succ m; @N3.casesOn (fun _=>N3) a fun d c f=>⟨Nat.mul g c,Nat.mul g d,Nat.mul g f⟩))
    (fun _ k a=> @Int.casesOn (fun _=>N3) k
      (fun m=> @N3.casesOn (fun _=>N3) a fun d c f=>⟨Nat.mul m d,Nat.mul m c,Nat.mul m f⟩)
      (fun m=>let g:=Nat.succ m; @N3.casesOn (fun _=>N3) a fun d c f=>⟨Nat.mul g c,Nat.mul g d,Nat.mul g f⟩))
    e
def asx (p n r:Nat):OB:=
 @Bool.casesOn (fun _=>OB) (Nat.ble n p)
  ⟨true,Nat.sub n p,r⟩
  ⟨false,Nat.sub p n,r⟩
noncomputable def aWP (f:jE):Ck:=
  @jE.rec (fun _=>Ck)
    (fun a b=>
      @N3.casesOn (fun _=>Ck) (aaq a) fun d c e=>
      @N3.casesOn (fun _=>Ck) (aaq b) fun h g j=>
        .atom (asx (Nat.add d g) (Nat.add c h) (Nat.add e j)))
    (fun a b=>
      @N3.casesOn (fun _=>Ck) (aaq a) fun d c e=>
      @N3.casesOn (fun _=>Ck) (aaq b) fun h g j=>
        .atom (asx (Nat.succ (Nat.add d g)) (Nat.add c h) (Nat.succ (Nat.add e j))))
    (fun _ _ l r=> .alt l r)
    (fun _ _ l r=> .both l r)
    f
noncomputable def awZ (t:RArray jE):RArray Ck:=
 @RArray.rec jE (fun _=>RArray Ck)
  (fun f=> .leaf (aWP f))
  (fun a _ _ l r=> .branch a l r) t
noncomputable def anp (t:RArray Ck) (i:Nat):Ck:=
 @RArray.rec Ck (fun _=>Ck)
  (fun x=>x)
  (fun a _ _ l r=> @Bool.casesOn (fun _=>Ck) (Nat.blt i a) r l) t
noncomputable def Sy (t:RArray Ck) (i:Nat):Ck:=
 @Nat.casesOn (fun _=>Ck) i (anp t 0) (fun j=>anp t (Nat.succ j))
noncomputable def aaB (t:RArray Ck) (i:Nat) (v:Ck):RArray Ck:=
  @RArray.rec Ck (fun _=>RArray Ck)
    (fun _=> .leaf v)
    (fun c a b l r=> @Bool.casesOn (fun _=>RArray Ck) (Nat.blt i c)
      (.branch c a r) (.branch c l b)) t
def aa9 (s:Bool) (a:Ck):Ck:=
 @Ck.casesOn (fun _=>Ck) a
  (fun v=> .atom v)
  (fun l r=> @Bool.casesOn (fun _=>Ck) s l r)
  (fun l r=> .both l r)
def ap9 (s:Bool) (a:Ck):OB:=
  @Ck.casesOn (fun _=>OB) a
    (fun v=>v)
    (fun _ _=>⟨false,0,0⟩)
    (fun l r=>
      @Bool.casesOn (fun _=>OB) s
        (@Ck.casesOn (fun _=>OB) l (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩))
        (@Ck.casesOn (fun _=>OB) r (fun v=>v) (fun _ _=>⟨false,0,0⟩) (fun _ _=>⟨false,0,0⟩)))
def aui (p a r:Nat):Bool:=
 Nat.ble (Nat.add a 1) p && Nat.ble (Nat.add r p) (Nat.add a 4503599627370495)
noncomputable def bm3 (e g:RArray Ck) (b f:Nat):
    Nat->Nat->Nat->Nat->Nat->Bool:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Bool)
    (fun _ p d r=>aui p d r)
    (fun _ j c p d r=>
      let a:=Nat.shiftRight (Nat.land c f) 11
      let s:=Nat.beq (Nat.land c 1) 1
      let h:=Nat.land (Nat.shiftRight c 1) 511
      let m:=Sy (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land c 1024) 0) e g) h
      @OB.casesOn (fun _=>Bool) (ap9 s m) fun n k l=>
        @Bool.casesOn (fun _=>Bool) n
          (j (Nat.shiftRight c b) (Nat.add p (Nat.mul a k)) d (Nat.add r (Nat.mul a l)))
          (j (Nat.shiftRight c b) p (Nat.add d (Nat.mul a k)) (Nat.add r (Nat.mul a l))))
def akt (v:OB):Code:=
 ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
lemma bhA (p n r:Nat):
    akt (asx p n r)=⟨(p:Int)-(n:Int),(r:Int)⟩ := by
  unfold asx akt
  by_cases h:n<=p
  ·rw[Nat.ble_eq.mpr h];simp;omega
  · have a:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw[a];simp;omega
def abL (c:Context):Ck->Prop
 | .atom v=>Can c (akt v)
 | .alt l r=>abL c l\/abL c r
 | .both l r=>abL c l/\abL c r
def abX (c:Context):RArray Ck->Prop
 | .leaf ef=>abL c ef
 | .branch _ l r=>abX c l/\abX c r
lemma eon (k:Int):aaq (.num k)=
 @Int.casesOn (fun _=>N3) k (fun m=>⟨m,0,m⟩) (fun m=>let a:=Nat.succ m;⟨0,a,a⟩):=rfl
lemma cPD (i:Nat):aaq (.var i)=⟨Nat.shiftLeft 1 (Nat.mul 52 (Nat.succ i)),0,1⟩ := rfl
lemma cPA (a b:Expr):aaq (.add a b)=
    @N3.casesOn (fun _=>N3) (aaq a) (fun d c e=>
      @N3.casesOn (fun _=>N3) (aaq b) fun g f h=>
        ⟨Nat.add d g,Nat.add c f,Nat.add e h⟩):=rfl
lemma cPC (a b:Expr):aaq (.sub a b)=
    @N3.casesOn (fun _=>N3) (aaq a) (fun d c e=>
      @N3.casesOn (fun _=>N3) (aaq b) fun g f h=>
        ⟨Nat.add d f,Nat.add c g,Nat.add e h⟩):=rfl
lemma cPB (a:Expr):aaq (.neg a)=
 @N3.casesOn (fun _=>N3) (aaq a) (fun c b d=>⟨b,c,d⟩):=rfl
lemma cPi (k:Int) (a:Expr):aaq (.mulL k a)=
 @Int.casesOn (fun _=>N3) k
  (fun m=> @N3.casesOn (fun _=>N3) (aaq a) fun c b d=>⟨Nat.mul m c,Nat.mul m b,Nat.mul m d⟩)
  (fun m=>let e:=Nat.succ m; @N3.casesOn (fun _=>N3) (aaq a) fun c b d=>⟨Nat.mul e b,Nat.mul e c,Nat.mul e d⟩):=rfl
lemma cPj (a:Expr) (k:Int):aaq (.mulR a k)=
 @Int.casesOn (fun _=>N3) k
  (fun m=> @N3.casesOn (fun _=>N3) (aaq a) fun c b d=>⟨Nat.mul m c,Nat.mul m b,Nat.mul m d⟩)
  (fun m=>let e:=Nat.succ m; @N3.casesOn (fun _=>N3) (aaq a) fun c b d=>⟨Nat.mul e b,Nat.mul e c,Nat.mul e d⟩):=rfl
lemma alv: ∀ (e:Expr),
  ((aaq e).p:Int)-((aaq e).n:Int)=(encode e).val/\((aaq e).r:Int)=(encode e).rad
 | .num k=>by
  rw[eon]
  cases k with
  | ofNat m=>simp[encode,atom]
  | negSucc m=>
   simp only[encode,atom,Nat.cast_zero,zero_sub]
   rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact⟨by push_cast;ring,by push_cast;ring⟩
 | .var i=>by
  rw[cPD]
  simp only[encode,coeff,Nat.cast_zero,sub_zero]
  refine⟨?_,rfl⟩
  change ((1 <<< (52 * (i + 1)):Nat):Int)=apH^(i + 1)
  rw[Nat.shiftLeft_eq,one_mul,Nat.cast_pow,pow_mul]
  norm_num[apH]
 | .add a b=>by
  have c:=alv a;have d:=alv b
  rw[cPA]
  cases h1:aaq a;cases h2:aaq b
  rw[h1] at c;rw[h2] at d;dsimp only at c d ⊢
  simp only[encode,inc,Nat.add_eq,Nat.cast_add]
  exact⟨by linarith[c.1,d.1],by linarith[c.2,d.2]⟩
 | .sub a b=>by
  have c:=alv a;have d:=alv b
  rw[cPC]
  cases h1:aaq a;cases h2:aaq b
  rw[h1] at c;rw[h2] at d;dsimp only at c d ⊢
  simp only[encode,diff,Nat.add_eq,Nat.cast_add]
  exact⟨by linarith[c.1,d.1],by linarith[c.2,d.2]⟩
 | .neg a=>by
  have c:=alv a
  rw[cPB]
  cases h1:aaq a;rw[h1] at c;dsimp only at c ⊢
  simp only[encode,mul,abs_neg,abs_one,one_mul,neg_one_mul]
  exact⟨by linarith[c.1],c.2⟩
 | .mulL k a=>by
  have c:=alv a
  rw[cPi]
  cases h1:aaq a;rw[h1] at c;dsimp only at c
  cases k with
  | ofNat m=>
   dsimp only
   simp only[encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
   exact⟨by rw[<- c.1];ring,by rw[<- c.2]⟩
  | negSucc m=>
   dsimp only
   simp only[encode,mul,Nat.mul_eq,Nat.cast_mul]
   rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact⟨by rw[<- c.1];push_cast;ring,by rw[<- c.2];push_cast;ring⟩
 | .mulR a k=>by
  have c:=alv a
  rw[cPj]
  cases h1:aaq a;rw[h1] at c;dsimp only at c
  cases k with
  | ofNat m=>
   dsimp only
   simp only[encode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,abs_of_nonneg (Int.natCast_nonneg m)]
   exact⟨by rw[<- c.1];ring,by rw[<- c.2]⟩
  | negSucc m=>
   dsimp only
   simp only[encode,mul,Nat.mul_eq,Nat.cast_mul]
   rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
   exact⟨by rw[<- c.1];push_cast;ring,by rw[<- c.2];push_cast;ring⟩
lemma aEN {c:Context}: ∀ {f:jE},seen c f->abL c (aWP f)
  | .le a b,h=>by
    have d:=alv a;have e:=alv b
    have p:Can c (row (.le a b)):=extract h false
    show abL c (@N3.casesOn (fun _=>Ck) (aaq a) fun j g k=>
      @N3.casesOn (fun _=>Ck) (aaq b) fun n m o=>
        .atom (asx (Nat.add j m) (Nat.add g n) (Nat.add k o)))
    cases h1:aaq a with
    | mk j g k=>
      cases h2:aaq b with
      | mk n m o=>
        rw[h1] at d;rw[h2] at e;dsimp only at d e ⊢
        change Can c (akt (asx (Nat.add j m) (Nat.add g n) (Nat.add k o)))
        rw[bhA]
        convert p using 1
        simp only[row,diff,Nat.add_eq,Nat.cast_add]
        congr 1<;>linarith[d.1,e.1,d.2,e.2]
  | .lt a b,h=>by
    have d:=alv a;have e:=alv b
    have p:Can c (row (.lt a b)):=extract h false
    show abL c (@N3.casesOn (fun _=>Ck) (aaq a) fun j g k=>
      @N3.casesOn (fun _=>Ck) (aaq b) fun n m o=>
        .atom (asx (Nat.succ (Nat.add j m)) (Nat.add g n) (Nat.succ (Nat.add k o))))
    cases h1:aaq a with
    | mk j g k=>
      cases h2:aaq b with
      | mk n m o=>
        rw[h1] at d;rw[h2] at e;dsimp only at d e ⊢
        change Can c (akt (asx (Nat.succ (Nat.add j m)) (Nat.add g n) (Nat.succ (Nat.add k o))))
        rw[bhA]
        convert p using 1
        simp only[row,diff,inc,atom,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
        congr 1
        ·linarith[d.1,e.1]
        · have: |(1:Int)| = 1:=by decide
          linarith[d.2,e.2,this]
  | .alt l r,h=>h.imp aEN aEN
  | .both l r,h=>⟨aEN h.1,aEN h.2⟩
lemma aF1 {c:Context}: ∀ {t:RArray jE},present c t->abX c (awZ t)
 | .leaf _,h=>aEN h
 | .branch _ _ _,h=>⟨aF1 h.1,aF1 h.2⟩
lemma aOL {c:Context}: ∀ {t:RArray Ck},abX c t -> ∀ i,abL c (anp t i)
 | .leaf _,h,_=>h
 | .branch mid _ _,h,i=>by
  change abL c (@Bool.casesOn (fun _=>Ck) (Nat.blt i mid) (anp _ i) (anp _ i))
  cases Nat.blt i mid
  ·exact aOL h.2 i
  ·exact aOL h.1 i
lemma axt {c:Context} {t:RArray Ck} (h:abX c t) (i:Nat):
  abL c (Sy t i):=by
 have a:Sy t i=anp t i:=by cases i<;>rfl
 rw[a];exact aOL h i
lemma apF {c:Context}: ∀ {t:RArray Ck},abX c t -> ∀ i {v},
    abL c v->abX c (aaB t i v)
  | .leaf _,_,_,_,hv=>hv
  | .branch mid _ _,h,i,v,hv=>by
    change abX c (@Bool.casesOn (fun _=>RArray Ck) (Nat.blt i mid)
      (.branch mid _ (aaB _ i v)) (.branch mid (aaB _ i v) _))
    cases Nat.blt i mid
    ·exact⟨h.1,apF h.2 i hv⟩
    ·exact⟨apF h.1 i hv,h.2⟩
lemma aZh {c:Context}: ∀ {a:Ck},abL c a ->
  abL c (aa9 false a)\/abL c (aa9 true a)
 | .atom _,h=>Or.inl h
 | .alt _ _,h=>h
 | .both _ _,h=>Or.inl h
lemma brK {c:Context}: ∀ {a:Ck},abL c a -> ∀ s,
  Can c (akt (ap9 s a))
 | .atom _,h,_=>h
 | .alt _ _,_,_=>aqO c
 | .both l r,h,s=>by
  cases s with
  | false=>
   cases l with
   | atom v=>exact h.1
   | alt _ _=>exact aqO c
   | both _ _=>exact aqO c
  | true=>
   cases r with
   | atom v=>exact h.2
   | alt _ _=>exact aqO c
   | both _ _=>exact aqO c
lemma aIr {c:Context} {p a r:Nat} (d:Can c ⟨(p:Int)-a,r⟩)
  (b:aui p a r=true):False:=by
 unfold aui at b
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at b
 apply SK d
 simp only[over,Bool.and_eq_true,decide_eq_true_eq,apH]
 omega
lemma aMW {c:Context} {p neg r a:Nat} {v:OB}
    (d:Can c ⟨(p:Int)-neg,r⟩) (g:Can c (akt v)):
    (v.neg=false->Can c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int)-neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩) /\
    (v.neg=true->Can c ⟨(p:Int)-(Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
  have b:=combine a g d
  constructor
  · intro e
    convert b using 1
    simp only[inc,mul,akt,e,Bool.false_eq_true, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring
  · intro f
    convert b using 1
    simp only[inc,mul,akt,f, ↓reduceIte,Nat.add_eq,Nat.mul_eq,
      Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1<;>ring
lemma crR {c:Context} {e g:RArray Ck}
    (h0:abX c e) (h1:abX c g) (b f:Nat):
    ∀ (n d p k r:Nat),Can c ⟨(p:Int)-k,r⟩ ->
      bm3 e g b f n d p k r=true->False
  | 0,_,p,k,r,hc,h=>aIr hc h
  | n + 1,d,p,k,r,hc,h=>by
    change (let a:=Nat.shiftRight (Nat.land d f) 11
      let s:=Nat.beq (Nat.land d 1) 1
      let o:=Nat.land (Nat.shiftRight d 1) 511
      let v:=Sy (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land d 1024) 0) e g) o
      @OB.casesOn (fun _=>Bool) (ap9 s v) fun t q u=>
        @Bool.casesOn (fun _=>Bool) t
          (bm3 e g b f n (Nat.shiftRight d b) (Nat.add p (Nat.mul a q)) k (Nat.add r (Nat.mul a u)))
          (bm3 e g b f n (Nat.shiftRight d b) p (Nat.add k (Nat.mul a q)) (Nat.add r (Nat.mul a u))))=true at h
    dsimp only at h
    set l:= @Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land d 1024) 0) e g
    have m:abX c l:=by
      show abX c (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land d 1024) 0) e g)
      cases Nat.beq (Nat.land d 1024) 0
      ·exact h0
      ·exact h1
    have w:=brK (axt m (Nat.land (Nat.shiftRight d 1) 511)) (Nat.beq (Nat.land d 1) 1)
    have j:= @aMW c p k r (Nat.shiftRight (Nat.land d f) 11)
      (ap9 (Nat.beq (Nat.land d 1) 1) (Sy l (Nat.land (Nat.shiftRight d 1) 511))) hc w
    cases hv:ap9 (Nat.beq (Nat.land d 1) 1) (Sy l (Nat.land (Nat.shiftRight d 1) 511)) with
    | mk t q u=>
      rw[hv] at h j
      cases t with
      | false=>exact crR h0 h1 b f n _ _ _ _ (j.1 rfl) h
      | true=>exact crR h0 h1 b f n _ _ _ _ (j.2 rfl) h
noncomputable def bOq (l n:RArray Ck) (w D q I t J x K e m:Nat) (z:Bool):
    Nat->Nat->Nat->Nat->Nat->Nat->Bool:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Bool)
    (fun _ _ p c r=>aui p c r)
    (fun _ B y k p c r=>
      let g:=Nat.land k J
      let b:=Nat.beq (Nat.add g 1) x
      let o:= @Bool.casesOn (fun _=>Nat) b g (Nat.land (Nat.shiftRight k t) 2047)
      let d:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) b t K)
      let A:= @Bool.casesOn (fun _=>Nat) z
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land d 1) 0) w q) w
      let h:= @Bool.casesOn (fun _=>Nat) z
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land d 1) 0) D I) D
      let u:= @Bool.casesOn (fun _=>Nat) z (Nat.shiftRight d 1) d
      let j:=Nat.add y (Nat.shiftLeft o e)
      let a:=Nat.add (Nat.land u h) 1
      let s:=Nat.beq (Nat.land j 1) 1
      let v:=Nat.land (Nat.shiftRight j 1) 511
      let H:=Sy (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land j 1024) 0) l n) v
      let f:=Nat.add j m
      let C:=Nat.shiftRight u A
      @OB.casesOn (fun _=>Bool) (ap9 s H) fun L E G=>
        @Bool.casesOn (fun _=>Bool) L
          (B f C (Nat.add p (Nat.mul a E)) c (Nat.add r (Nat.mul a G)))
          (B f C p (Nat.add c (Nat.mul a E)) (Nat.add r (Nat.mul a G))))
lemma caZ {c:Context} {d m:RArray Ck}
    (h0:abX c d) (h1:abX c m)
    (w C q I t J v K b f:Nat) (B:Bool):
    ∀ (n D k p x r:Nat),Can c ⟨(p:Int)-x,r⟩ ->
      bOq d m w C q I t J v K b f B n D k p x r=true->False
  | 0,_,_,p,x,r,hc,h=>aIr hc h
  | n + 1,D,k,p,x,r,hc,h=>by
    change (let g:=Nat.land k J
      let e:=Nat.beq (Nat.add g 1) v
      let G:= @Bool.casesOn (fun _=>Nat) e g (Nat.land (Nat.shiftRight k t) 2047)
      let l:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) e t K)
      let L:= @Bool.casesOn (fun _=>Nat) B
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land l 1) 0) w q) w
      let z:= @Bool.casesOn (fun _=>Nat) B
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land l 1) 0) C I) C
      let u:= @Bool.casesOn (fun _=>Nat) B (Nat.shiftRight l 1) l
      let j:=Nat.add D (Nat.shiftLeft G b)
      let a:=Nat.add (Nat.land u z) 1
      let s:=Nat.beq (Nat.land j 1) 1
      let A:=Nat.land (Nat.shiftRight j 1) 511
      let Q:=Sy (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land j 1024) 0) d m) A
      let E:=Nat.add j f
      let P:=Nat.shiftRight u L
      @OB.casesOn (fun _=>Bool) (ap9 s Q) fun N M O=>
        @Bool.casesOn (fun _=>Bool) N
          (bOq d m w C q I t J v K b f B n E P (Nat.add p (Nat.mul a M)) x (Nat.add r (Nat.mul a O)))
          (bOq d m w C q I t J v K b f B n E P p (Nat.add x (Nat.mul a M)) (Nat.add r (Nat.mul a O))))=true at h
    dsimp only at h
    set g:=Nat.land k J
    set e:=Nat.beq (Nat.add g 1) v
    set G:= @Bool.casesOn (fun _=>Nat) e g (Nat.land (Nat.shiftRight k t) 2047)
    set l:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) e t K)
    set L:= @Bool.casesOn (fun _=>Nat) B (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land l 1) 0) w q) w
    set z:= @Bool.casesOn (fun _=>Nat) B (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land l 1) 0) C I) C
    set u:= @Bool.casesOn (fun _=>Nat) B (Nat.shiftRight l 1) l
    set j:=Nat.add D (Nat.shiftLeft G b)
    set a:=Nat.add (Nat.land u z) 1
    set s:=Nat.beq (Nat.land j 1) 1
    set A:=Nat.land (Nat.shiftRight j 1) 511
    set y:= @Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land j 1024) 0) d m
    have H:abX c y:=by
      show abX c (@Bool.casesOn (fun _=>RArray Ck) (Nat.beq (Nat.land j 1024) 0) d m)
      cases Nat.beq (Nat.land j 1024) 0
      ·exact h0
      ·exact h1
    have R:=brK (axt H A) s
    have o:= @aMW c p x r a (ap9 s (Sy y A)) hc R
    cases hv:ap9 s (Sy y A) with
    | mk N M O=>
      rw[hv] at h o
      cases N with
      | false=>exact caZ h0 h1 w C q I t J v K b f B n _ _ _ _ _ (o.1 rfl) h
      | true=>exact caZ h0 h1 w C q I t J v K b f B n _ _ _ _ _ (o.2 rfl) h
noncomputable def aoZ (d:RArray Ck) (p:Proof) (a:RArray Ck):Bool:=
  @Proof.rec (fun _=>RArray Ck->Bool)
    (fun i _ _ f g a=>
      let j:=Sy a i
      f (aaB a i (aa9 false j)) && g (aaB a i (aa9 true j)))
    (fun b n k a=>bm3 d a b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (fun h k a=>
      let w:=Nat.shiftRight h 17
      let q:=Nat.land (Nat.shiftRight h 12) 31
      let t:=Nat.land (Nat.shiftRight h 8) 15
      let c:=Nat.land (Nat.shiftRight h 7) 1
      let n:=Nat.land h 127
      let e:=Nat.shiftLeft 1 t
      bOq d a w (Nat.sub (Nat.shiftLeft 1 w) 1) q (Nat.sub (Nat.shiftLeft 1 q) 1)
        t (Nat.sub e 1) e (Nat.add t 11) c (Nat.shiftLeft 1 c) (Nat.beq q 0) n 0 k 0 0 0)
    p a
noncomputable def eoc (a:RArray Ck) (p:Proof):Bool:=
 aoZ a p a
noncomputable def dy3 (t:RArray jE) (p:Proof):Bool:=
 eoc (awZ t) p
lemma cbg {c:Context} {d:RArray Ck} (h0:abX c d):
    ∀ (p:Proof) (a:RArray Ck),abX c a->aoZ d p a=true->False
  | .step i l r,a,h1,h=>by
    change (aoZ d l (aaB a i (aa9 false (Sy a i))) &&
      aoZ d r (aaB a i (aa9 true (Sy a i))))=true at h
    rw[Bool.and_eq_true] at h
    have e:abL c (Sy a i):=axt h1 i
    rcases aZh e with f | g
    ·exact cbg h0 l _ (apF h1 i f) h.1
    ·exact cbg h0 r _ (apF h1 i g) h.2
  | .sum b n k,a,h1,h=>
    crR h0 h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (aqO c) h
  | .c h k,a,h1,hok=>
    caZ h0 h1 _ _ _ _ _ _ _ _ _ _ _ _ 0 k 0 0 0 (aqO c) hok
lemma Ci (c:Context) (t:RArray jE) (p:Proof)
 (h:present c t) (a:dy3 t p=true):False:=
 cbg (aF1 h) p (awZ t) (aF1 h) a
inductive aZr where
 | step (i:Nat) (l r:aZr)
 | chunk (cfg depth k:Nat)
def fN0 (b:Bool) (u v:Nat):Nat:=
  let c:=Nat.mul 52 (Nat.add v 1)
  let a:=Nat.land (Nat.shiftRight u (Nat.sub c 1)) 1
  let d:=Nat.add (Nat.land (Nat.shiftRight u c) 4503599627370495) a
  @Bool.casesOn (fun _=>Nat) (Nat.beq d 4503599627370496)
    (@Bool.casesOn (fun _=>Nat) (Nat.blt d 2251799813685248)
      (Nat.add (Nat.shiftLeft (Nat.sub 4503599627370496 d) 1) (@Bool.casesOn (fun _=>Nat) b 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _=>Nat) b 0 1)))
    0
def bYW (p b:Nat) (h:Bool) (g v:Nat):Nat:=
  let a:=Nat.blt p b
  let c:= @Bool.casesOn (fun _=>Nat) a (Nat.sub p b) (Nat.sub b p)
  let e:=fN0 a c v
  let f:=fN0 h g v
  let d:=Nat.shiftRight f 1
  @Bool.casesOn (fun _=>Nat) (Nat.beq d 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land e 1) (Nat.land f 1))
      (Nat.div (Nat.shiftRight e 1) d)
      0)
    0
def cx5 (k:Nat) (f:Nat->Nat->Nat):Nat:=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
    (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
        (let b:=Nat.land (Nat.shiftRight k 3) 63
         let a:=Nat.shiftRight k 9
         f (Nat.land a (Nat.sub (Nat.shiftLeft 1 b) 1)) (Nat.shiftRight a b))
        (f (Nat.add 10 (Nat.land (Nat.shiftRight k 3) 63)) (Nat.shiftRight k 9)))
      (f (Nat.add 2 (Nat.land (Nat.shiftRight k 2) 7)) (Nat.shiftRight k 5)))
    (f 1 (Nat.shiftRight k 1))
noncomputable def dzX (f:RArray Ck) (b:Bool) (t e q d:Nat):
    Nat->Nat->Nat->Nat->Nat->Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun k p c r=> @Bool.casesOn (fun _=>Nat) (aui p c r) 0 (Nat.add k 1))
    (fun _ j k p c r=>
      let x:=Nat.land k e
      let l:=Nat.shiftRight k t
      let v:=Nat.land l d
      let m:=Nat.shiftRight l q
      let g:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      @OB.casesOn (fun _=>Nat) (ap9 s (Sy f g)) fun n h o=>
        let a:=bYW p c n h v
        @Bool.casesOn (fun _=>Nat) n
          (j m (Nat.add p (Nat.mul a h)) c (Nat.add r (Nat.mul a o)))
          (j m p (Nat.add c (Nat.mul a h)) (Nat.add r (Nat.mul a o))))
noncomputable def cRU (h:RArray Ck) (b:Bool) (o j w d z f:Nat):
    Nat->Nat->Nat->Nat->Nat->Nat->Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Nat)
    (fun _ k p e r=>
      let l:=Nat.land k 31
      dzX h b w d z f l (Nat.shiftRight k 5) p e r)
    (fun _ q n k p e r=>
      let g:=Nat.land k j
      let c:=Nat.beq g j
      let x:= @Bool.casesOn (fun _=>Nat) c (Nat.add n g) (Nat.land (Nat.shiftRight k o) d)
      let y:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) c o (Nat.add o w))
      let m:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      cx5 y fun a t=>
        @OB.casesOn (fun _=>Nat) (ap9 s (Sy h m)) fun A u v=>
          @Bool.casesOn (fun _=>Nat) A
            (q (Nat.add x 1) t (Nat.add p (Nat.mul a u)) e (Nat.add r (Nat.mul a v)))
            (q (Nat.add x 1) t p (Nat.add e (Nat.mul a u)) (Nat.add r (Nat.mul a v))))
noncomputable def csG (t f p c q d w g:Nat):
    Nat->RArray Ck->Nat->Nat:=
  @Nat.rec (fun _=>RArray Ck->Nat->Nat)
    (fun _ _=>0)
    (fun _ s b k=>
      let j:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let a:=Nat.beq (Nat.land j 1) 1
         let n:=Nat.land (Nat.shiftRight j 1) 15
         let l:=Nat.beq (Nat.land (Nat.shiftRight j 5) 1) 1
         let v:= @Bool.casesOn (fun _=>Nat) l 2 3
         let o:= @Bool.casesOn (fun _=>Nat) l 3 7
         let x:= @Bool.casesOn (fun _=>Nat) a p q
         let h:= @Bool.casesOn (fun _=>Nat) a c d
         cRU b a v o x h w g n 0 (Nat.shiftRight j 6) 0 0 0)
        (let e:=Nat.land j f
         let r:=Sy b e
         let m:=s (aaB b e (aa9 false r)) (Nat.shiftRight j t)
         @Nat.casesOn (fun _=>Nat) m 0 fun u=>
           s (aaB b e (aa9 true r)) u))
noncomputable def dwf (p:aZr) (a:RArray Ck):Bool:=
  @aZr.rec (fun _=>RArray Ck->Bool)
    (fun i _ _ f g a=>
      let h:=Sy a i
      f (aaB a i (aa9 false h)) && g (aaB a i (aa9 true h)))
    (fun b c k a=>
      let j:=Nat.land b 15
      let d:=Nat.land (Nat.shiftRight b 4) 15
      let e:=Nat.land (Nat.shiftRight b 8) 15
      let l:=Nat.land (Nat.shiftRight b 12) 15
      Nat.blt 0 (csG j (Nat.sub (Nat.shiftLeft 1 j) 1)
        d (Nat.sub (Nat.shiftLeft 1 d) 1)
        e (Nat.sub (Nat.shiftLeft 1 e) 1)
        l (Nat.sub (Nat.shiftLeft 1 l) 1) c a k))
    p a
noncomputable def fRy (t:RArray jE) (p:aZr):Bool:=
 dwf p (awZ t)
lemma fIy {k:Nat} {f:Nat->Nat->Nat}
    (a: ∀ w k',f w k'≠0->False) (h:cx5 k f≠0):False:=by
  unfold cx5 at h
  cases h1:Nat.beq (Nat.land k 1) 0
  · rw[h1] at h;dsimp only at h
    cases h2:Nat.beq (Nat.land k 3) 1
    · rw[h2] at h;dsimp only at h
      cases h3:Nat.beq (Nat.land k 7) 3
      ·rw[h3] at h;dsimp only at h;exact a _ _ h
      ·rw[h3] at h;dsimp only at h;exact a _ _ h
    ·rw[h2] at h;dsimp only at h;exact a _ _ h
  ·rw[h1] at h;dsimp only at h;exact a _ _ h
lemma em6 {c:Context} {g:RArray Ck} (l:abX c g)
    (b:Bool) (o e q d:Nat):
    ∀ (n k p f r:Nat),Can c ⟨(p:Int)-f,r⟩ ->
      dzX g b o e q d n k p f r≠0->False
  | 0,k,p,f,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (aui p f r) 0 (Nat.add k 1))≠0 at h
    cases ho:aui p f r with
    | false=>rw[ho] at h;exact h rfl
    | true=>exact aIr hc ho
  | n + 1,k,p,f,r,hc,h=>by
    change (let x:=Nat.land k e
      let z:=Nat.shiftRight k o
      let v:=Nat.land z d
      let A:=Nat.shiftRight z q
      let m:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      @OB.casesOn (fun _=>Nat) (ap9 s (Sy g m)) fun u t w=>
        let a:=bYW p f u t v
        @Bool.casesOn (fun _=>Nat) u
          (dzX g b o e q d n A (Nat.add p (Nat.mul a t)) f (Nat.add r (Nat.mul a w)))
          (dzX g b o e q d n A p (Nat.add f (Nat.mul a t)) (Nat.add r (Nat.mul a w))))≠0 at h
    dsimp only at h
    set x:=Nat.land k e
    set m:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have y:=brK (axt l m) s
    cases hv:ap9 s (Sy g m) with
    | mk u t w=>
      rw[hv] at h y
      have j:= @aMW c p f r (bYW p f u t (Nat.land (Nat.shiftRight k o) d)) ⟨u,t,w⟩ hc y
      cases u with
      | false=>exact em6 l b o e q d n _ _ _ _ (j.1 rfl) h
      | true=>exact em6 l b o e q d n _ _ _ _ (j.2 rfl) h
lemma em8 {c:Context} {o:RArray Ck} (m:abX c o)
    (b:Bool) (v j w d y e:Nat):
    ∀ (n u k p l r:Nat),Can c ⟨(p:Int)-l,r⟩ ->
      cRU o b v j w d y e n u k p l r≠0->False
  | 0,_,k,p,l,r,hc,h=>
    em6 m b w d y e (Nat.land k 31) (Nat.shiftRight k 5) p l r hc h
  | n + 1,u,k,p,l,r,hc,h=>by
    change (let g:=Nat.land k j
      let f:=Nat.beq g j
      let x:= @Bool.casesOn (fun _=>Nat) f (Nat.add u g) (Nat.land (Nat.shiftRight k v) d)
      let G:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) f v (Nat.add v w))
      let t:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      cx5 G fun a D=>
        @OB.casesOn (fun _=>Nat) (ap9 s (Sy o t)) fun A z B=>
          @Bool.casesOn (fun _=>Nat) A
            (cRU o b v j w d y e n (Nat.add x 1) D (Nat.add p (Nat.mul a z)) l (Nat.add r (Nat.mul a B)))
            (cRU o b v j w d y e n (Nat.add x 1) D p (Nat.add l (Nat.mul a z)) (Nat.add r (Nat.mul a B))))≠0 at h
    dsimp only at h
    set g:=Nat.land k j
    set f:=Nat.beq g j
    set x:= @Bool.casesOn (fun _=>Nat) f (Nat.add u g) (Nat.land (Nat.shiftRight k v) d)
    set t:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have E:=brK (axt m t) s
    refine fIy (fun a D C=> ?_) h
    cases hv:ap9 s (Sy o t) with
    | mk A z B=>
      rw[hv] at C E
      have q:= @aMW c p l r a ⟨A,z,B⟩ hc E
      cases A with
      | false=>exact em8 m b v j w d y e n _ _ _ _ _ (q.1 rfl) C
      | true=>exact em8 m b v j w d y e n _ _ _ _ _ (q.2 rfl) C
lemma els {c:Context} (o d m a n b p f:Nat):
    ∀ (e:Nat) (j:RArray Ck) (k:Nat),
      abX c j ->
      csG o d m a n b p f e j k≠0->False
  | 0,_,_,_,h=>h rfl
  | e + 1,j,k,hcur,h=>by
    change (let r:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let g:=Nat.beq (Nat.land r 1) 1
         let v:=Nat.land (Nat.shiftRight r 1) 15
         let s:=Nat.beq (Nat.land (Nat.shiftRight r 5) 1) 1
         let B:= @Bool.casesOn (fun _=>Nat) s 2 3
         let x:= @Bool.casesOn (fun _=>Nat) s 3 7
         let C:= @Bool.casesOn (fun _=>Nat) g m n
         let q:= @Bool.casesOn (fun _=>Nat) g a b
         cRU j g B x C q p f v 0 (Nat.shiftRight r 6) 0 0 0)
        (let l:=Nat.land r d
         let y:=Sy j l
         let u:=csG o d m a n b p f e (aaB j l (aa9 false y)) (Nat.shiftRight r o)
         @Nat.casesOn (fun _=>Nat) u 0 fun w=>
           csG o d m a n b p f e (aaB j l (aa9 true y)) w))≠0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false=>
      rw[htag] at h;dsimp only at h
      exact em8 hcur _ _ _ _ _ _ _ _ 0 _ 0 0 0 (aqO c) h
    | true=>
      rw[htag] at h;dsimp only at h
      set l:=Nat.land (Nat.shiftRight k 1) d
      have t:abL c (Sy j l):=axt hcur l
      cases hres:csG o d m a n b p f e
          (aaB j l (aa9 false (Sy j l))) (Nat.shiftRight (Nat.shiftRight k 1) o) with
      | zero=>rw[hres] at h;exact h rfl
      | succ w=>
        rw[hres] at h;dsimp only at h
        rcases aZh t with z | A
        · exact els o d m a n b p f e _ _
            (apF hcur l z) (by rw[hres];exact Nat.succ_ne_zero w)
        · exact els o d m a n b p f e _ _
            (apF hcur l A) h
lemma eln {c:Context}: ∀ (p:aZr) (a:RArray Ck),
    abX c a->dwf p a=true->False
  | .step i l r,a,hcur,h=>by
    change (dwf l (aaB a i (aa9 false (Sy a i))) &&
      dwf r (aaB a i (aa9 true (Sy a i))))=true at h
    rw[Bool.and_eq_true] at h
    rcases aZh (axt hcur i) with d | e
    ·exact eln l _ (apF hcur i d) h.1
    ·exact eln r _ (apF hcur i e) h.2
  | .chunk cfg depth k,a,hcur,h=>by
    change Nat.blt 0 (csG (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth a k)=true at h
    have b:=Nat.blt_eq.mp h
    exact els _ _ _ _ _ _ _ _ depth a k hcur (Nat.ne_of_gt b)
lemma ar7 (c:Context) (t:RArray jE) (p:aZr)
  (h:present c t) (a:fRy t p=true):False:=
 eln p (awZ t) (aF1 h) a
noncomputable def cPg (c:RArray Ck) (g p b r:Nat)
  (f:Nat->Nat->Nat->Nat):Nat:=
 let d:=Nat.land (Nat.shiftRight g 1) 511
 let s:=Nat.beq (Nat.land g 1) 1
 let v:=Nat.shiftRight g 10
 @OB.casesOn (fun _=>Nat) (ap9 s (Sy c d)) fun h e j=>
  let a:=bYW p b h e v
  @Bool.casesOn (fun _=>Nat) h
   (f (Nat.add p (Nat.mul a e)) b (Nat.add r (Nat.mul a j)))
   (f p (Nat.add b (Nat.mul a e)) (Nat.add r (Nat.mul a j)))
noncomputable def dzh (d:RArray Ck) (cont:Nat->Nat->Nat->Nat):
    Nat->Nat->Nat->Nat->Nat->Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun _ p b r=>cont p b r)
    (fun _ h c p b r=>
      @Bool.casesOn (fun _=>Nat) (Nat.beq c 0)
        (let g:=Nat.sub (Nat.land c 32767) 1
         let e:=Nat.land (Nat.shiftRight g 1) 511
         let s:=Nat.beq (Nat.land g 1) 1
         let v:=Nat.shiftRight g 10
         @OB.casesOn (fun _=>Nat) (ap9 s (Sy d e)) fun j f k=>
           let a:=bYW p b j f v
           @Bool.casesOn (fun _=>Nat) j
             (h (Nat.shiftRight c 15) (Nat.add p (Nat.mul a f)) b (Nat.add r (Nat.mul a k)))
             (h (Nat.shiftRight c 15) p (Nat.add b (Nat.mul a f)) (Nat.add r (Nat.mul a k))))
        (cont p b r))
noncomputable def b04 (b:RArray Ck) (d:Nat) (a p c r:Nat)
    (f:Nat->Nat->Nat->Nat):Nat:=
  @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land a 32768) 0)
    (let e:=Nat.land (Nat.shiftRight d (Nat.shiftLeft (Nat.land a 32767) 6)) 1152921504606846975
     dzh b f 4 e p c r)
    (cPg b a p c r f)
noncomputable def ctm (e:RArray Ck) (c:Bool) (g f s j q h:Nat):
    Nat->Nat->Nat->Nat->Nat->Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat)
    (fun k p b r=> @Bool.casesOn (fun _=>Nat) (aui p b r) 0 (Nat.add k 1))
    (fun _ l k p b r=>
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
          (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
            (let m:=Nat.shiftRight k 3
             let x:=Nat.land m j
             let n:=Nat.shiftRight m s
             let v:=Nat.land n h
             let o:=Nat.shiftRight n q
             let t:=Nat.add (@Bool.casesOn (fun _=>Nat) c (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
             cPg e t p b r (l o))
            (let a:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
             let d:=Nat.land (Nat.shiftRight g (Nat.shiftLeft a 4)) 65535
             b04 e f d p b r (l (Nat.shiftRight k 10))))
          (let a:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
           let d:=Nat.land (Nat.shiftRight g (Nat.shiftLeft a 4)) 65535
           b04 e f d p b r (l (Nat.shiftRight k 8))))
        (let a:=Nat.land (Nat.shiftRight k 1) 15
         let d:=Nat.land (Nat.shiftRight g (Nat.shiftLeft a 4)) 65535
         b04 e f d p b r (l (Nat.shiftRight k 5))))
noncomputable def cPM (h:RArray Ck) (b:Bool) (n m t j z d B f:Nat):
    Nat->Nat->Nat->Nat->Nat->Nat->Nat:=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Nat)
    (fun _ k p e r=>
      let l:=Nat.land k 31
      ctm h b n m z d B f l (Nat.shiftRight k 5) p e r)
    (fun _ u q k p e r=>
      let g:=Nat.land k j
      let c:=Nat.beq g j
      let x:= @Bool.casesOn (fun _=>Nat) c (Nat.add q g) (Nat.land (Nat.shiftRight k t) d)
      let A:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) c t (Nat.add t z))
      let o:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      cx5 A fun a v=>
        @OB.casesOn (fun _=>Nat) (ap9 s (Sy h o)) fun C w y=>
          @Bool.casesOn (fun _=>Nat) C
            (u (Nat.add x 1) v (Nat.add p (Nat.mul a w)) e (Nat.add r (Nat.mul a y)))
            (u (Nat.add x 1) v p (Nat.add e (Nat.mul a w)) (Nat.add r (Nat.mul a y))))
noncomputable def cq6 (p o v f r c s d y g:Nat):
    Nat->RArray Ck->Nat->Nat:=
  @Nat.rec (fun _=>RArray Ck->Nat->Nat)
    (fun _ _=>0)
    (fun _ u b k=>
      let j:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let a:=Nat.beq (Nat.land j 1) 1
         let n:=Nat.land (Nat.shiftRight j 1) 15
         let l:=Nat.beq (Nat.land (Nat.shiftRight j 5) 1) 1
         let x:= @Bool.casesOn (fun _=>Nat) l 2 3
         let q:= @Bool.casesOn (fun _=>Nat) l 3 7
         let z:= @Bool.casesOn (fun _=>Nat) a r s
         let h:= @Bool.casesOn (fun _=>Nat) a c d
         cPM b a p o x q z h y g n 0 (Nat.shiftRight j 6) 0 0 0)
        (let e:=Nat.land j f
         let t:=Sy b e
         let m:=u (aaB b e (aa9 false t)) (Nat.shiftRight j v)
         @Nat.casesOn (fun _=>Nat) m 0 fun w=>
           u (aaB b e (aa9 true t)) w))
noncomputable def bNN (g f:Nat) (p:aZr) (a:RArray Ck):Bool:=
  @aZr.rec (fun _=>RArray Ck->Bool)
    (fun i _ _ h j a=>
      let l:=Sy a i
      h (aaB a i (aa9 false l)) && j (aaB a i (aa9 true l)))
    (fun b c k a=>
      let m:=Nat.land b 15
      let d:=Nat.land (Nat.shiftRight b 4) 15
      let e:=Nat.land (Nat.shiftRight b 8) 15
      let n:=Nat.land (Nat.shiftRight b 12) 15
      Nat.blt 0 (cq6 g f m (Nat.sub (Nat.shiftLeft 1 m) 1)
        d (Nat.sub (Nat.shiftLeft 1 d) 1)
        e (Nat.sub (Nat.shiftLeft 1 e) 1)
        n (Nat.sub (Nat.shiftLeft 1 n) 1) c a k))
    p a
noncomputable def fIx (t:RArray jE) (b a:Nat) (p:aZr):Bool:=
 bNN b a p (awZ t)
lemma fAm {c:Context} {d:RArray Ck} (e:abX c d)
  {j p b r:Nat} {f:Nat->Nat->Nat->Nat}
  (q:Can c ⟨(p:Int)-b,r⟩)
  (k: ∀ (n m o:Nat),Can c ⟨(n:Int)-m,o⟩ -> f n m o≠0->False)
  (h:cPg d j p b r f≠0):False:=by
 unfold cPg at h
 dsimp only at h
 set g:=Nat.land (Nat.shiftRight j 1) 511
 set s:=Nat.beq (Nat.land j 1) 1
 have l:=brK (axt e g) s
 cases hv:ap9 s (Sy d g) with
 | mk vn vm vr=>
  rw[hv] at h l
  have a:= @aMW c p b r (bYW p b vn vm (Nat.shiftRight j 10)) ⟨vn,vm,vr⟩ q l
  cases vn with
  | false=>exact k _ _ _ (a.1 rfl) h
  | true=>exact k _ _ _ (a.2 rfl) h
lemma emo {c:Context} {f:RArray Ck} (j:abX c f)
    (cont:Nat->Nat->Nat->Nat)
    (o: ∀ (w u x:Nat),Can c ⟨(w:Int)-u,x⟩ -> cont w u x≠0->False):
    ∀ (d e p b r:Nat),Can c ⟨(p:Int)-b,r⟩ ->
      dzh f cont d e p b r≠0->False
  | 0,_,p,b,r,hc,h=>o p b r hc h
  | d + 1,e,p,b,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq e 0)
      (let l:=Nat.sub (Nat.land e 32767) 1
       let k:=Nat.land (Nat.shiftRight l 1) 511
       let s:=Nat.beq (Nat.land l 1) 1
       let v:=Nat.shiftRight l 10
       @OB.casesOn (fun _=>Nat) (ap9 s (Sy f k)) fun n m q=>
         let a:=bYW p b n m v
         @Bool.casesOn (fun _=>Nat) n
           (dzh f cont d (Nat.shiftRight e 15) (Nat.add p (Nat.mul a m)) b (Nat.add r (Nat.mul a q)))
           (dzh f cont d (Nat.shiftRight e 15) p (Nat.add b (Nat.mul a m)) (Nat.add r (Nat.mul a q))))
      (cont p b r))≠0 at h
    cases hb:Nat.beq e 0 with
    | true=>rw[hb] at h;exact o p b r hc h
    | false=>
      rw[hb] at h;dsimp only at h
      set l:=Nat.sub (Nat.land e 32767) 1
      set k:=Nat.land (Nat.shiftRight l 1) 511
      set s:=Nat.beq (Nat.land l 1) 1
      have t:=brK (axt j k) s
      cases hv:ap9 s (Sy f k) with
      | mk n m q=>
        rw[hv] at h t
        have g:= @aMW c p b r (bYW p b n m (Nat.shiftRight l 10)) ⟨n,m,q⟩ hc t
        cases n with
        | false=>exact emo j cont o d _ _ _ _ (g.1 rfl) h
        | true=>exact emo j cont o d _ _ _ _ (g.2 rfl) h
lemma enq {c:Context} {d:RArray Ck} (a:abX c d) (g:Nat)
  {e p b r:Nat} {f:Nat->Nat->Nat->Nat}
  (j:Can c ⟨(p:Int)-b,r⟩)
  (k: ∀ (m l n:Nat),Can c ⟨(m:Int)-l,n⟩ -> f m l n≠0->False)
  (h:b04 d g e p b r f≠0):False:=by
 unfold b04 at h
 cases hb:Nat.beq (Nat.land e 32768) 0 with
 | false=>
  rw[hb] at h;dsimp only at h
  exact emo a f k 4 _ p b r j h
 | true=>
  rw[hb] at h;dsimp only at h
  exact fAm a j k h
lemma cOd {c:Context} {j:RArray Ck} (f:abX c j)
    (a:Bool) (g e t d s b:Nat):
    ∀ (n k p l r:Nat),Can c ⟨(p:Int)-l,r⟩ ->
      ctm j a g e t d s b n k p l r≠0->False
  | 0,k,p,l,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (aui p l r) 0 (Nat.add k 1))≠0 at h
    cases ho:aui p l r with
    | false=>rw[ho] at h;exact h rfl
    | true=>exact aIr hc ho
  | n + 1,k,p,l,r,hc,h=>by
    change (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
      (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 3) 1)
        (@Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 7) 3)
          (let A:=Nat.shiftRight k 3
           let x:=Nat.land A d
           let B:=Nat.shiftRight A t
           let v:=Nat.land B b
           let C:=Nat.shiftRight B s
           let D:=Nat.add (@Bool.casesOn (fun _=>Nat) a (Nat.shiftLeft x 1) x) (Nat.shiftLeft v 10)
           cPg j D p l r (ctm j a g e t d s b n C))
          (let m:=Nat.add 80 (Nat.land (Nat.shiftRight k 3) 127)
           let q:=Nat.land (Nat.shiftRight g (Nat.shiftLeft m 4)) 65535
           b04 j e q p l r (ctm j a g e t d s b n (Nat.shiftRight k 10))))
        (let m:=Nat.add 16 (Nat.land (Nat.shiftRight k 2) 63)
         let q:=Nat.land (Nat.shiftRight g (Nat.shiftLeft m 4)) 65535
         b04 j e q p l r (ctm j a g e t d s b n (Nat.shiftRight k 8))))
      (let m:=Nat.land (Nat.shiftRight k 1) 15
       let q:=Nat.land (Nat.shiftRight g (Nat.shiftLeft m 4)) 65535
       b04 j e q p l r (ctm j a g e t d s b n (Nat.shiftRight k 5))))≠0 at h
    cases h1:Nat.beq (Nat.land k 1) 0 with
    | true=>
      rw[h1] at h;dsimp only at h
      exact enq f e hc
        (fun y w z o u=>cOd f a g e t d s b n _ y w z o u) h
    | false=>
      rw[h1] at h;dsimp only at h
      cases h2:Nat.beq (Nat.land k 3) 1 with
      | true=>
        rw[h2] at h;dsimp only at h
        exact enq f e hc
          (fun y w z o u=>cOd f a g e t d s b n _ y w z o u) h
      | false=>
        rw[h2] at h;dsimp only at h
        cases h3:Nat.beq (Nat.land k 7) 3 with
        | true=>
          rw[h3] at h;dsimp only at h
          exact enq f e hc
            (fun y w z o u=>cOd f a g e t d s b n _ y w z o u) h
        | false=>
          rw[h3] at h;dsimp only at h
          exact fAm f hc
            (fun y w z o u=>cOd f a g e t d s b n _ y w z o u) h
lemma elx {c:Context} {t:RArray Ck} (m:abX c t)
    (b:Bool) (q o y j z d A e:Nat):
    ∀ (n w k p l r:Nat),Can c ⟨(p:Int)-l,r⟩ ->
      cPM t b q o y j z d A e n w k p l r≠0->False
  | 0,_,k,p,l,r,hc,h=>
    cOd m b q o z d A e (Nat.land k 31) (Nat.shiftRight k 5) p l r hc h
  | n + 1,w,k,p,l,r,hc,h=>by
    change (let g:=Nat.land k j
      let f:=Nat.beq g j
      let x:= @Bool.casesOn (fun _=>Nat) f (Nat.add w g) (Nat.land (Nat.shiftRight k y) d)
      let I:=Nat.shiftRight k (@Bool.casesOn (fun _=>Nat) f y (Nat.add y z))
      let v:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
      let s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
      cx5 I fun a G=>
        @OB.casesOn (fun _=>Nat) (ap9 s (Sy t v)) fun C B D=>
          @Bool.casesOn (fun _=>Nat) C
            (cPM t b q o y j z d A e n (Nat.add x 1) G (Nat.add p (Nat.mul a B)) l (Nat.add r (Nat.mul a D)))
            (cPM t b q o y j z d A e n (Nat.add x 1) G p (Nat.add l (Nat.mul a B)) (Nat.add r (Nat.mul a D))))≠0 at h
    dsimp only at h
    set g:=Nat.land k j
    set f:=Nat.beq g j
    set x:= @Bool.casesOn (fun _=>Nat) f (Nat.add w g) (Nat.land (Nat.shiftRight k y) d)
    set v:= @Bool.casesOn (fun _=>Nat) b x (Nat.shiftRight x 1)
    set s:= @Bool.casesOn (fun _=>Bool) b false (Nat.beq (Nat.land x 1) 1)
    have H:=brK (axt m v) s
    refine fIy (fun a G E=> ?_) h
    cases hv:ap9 s (Sy t v) with
    | mk C B D=>
      rw[hv] at E H
      have u:= @aMW c p l r a ⟨C,B,D⟩ hc H
      cases C with
      | false=>exact elx m b q o y j z d A e n _ _ _ _ _ (u.1 rfl) E
      | true=>exact elx m b q o y j z d A e n _ _ _ _ _ (u.2 rfl) E
lemma ek7 {c:Context} (n m q d o a p b r f:Nat):
    ∀ (e:Nat) (j:RArray Ck) (k:Nat),
      abX c j ->
      cq6 n m q d o a p b r f e j k≠0->False
  | 0,_,_,_,h=>h rfl
  | e + 1,j,k,hcur,h=>by
    change (let t:=Nat.shiftRight k 1
      @Bool.casesOn (fun _=>Nat) (Nat.beq (Nat.land k 1) 0)
        (let g:=Nat.beq (Nat.land t 1) 1
         let x:=Nat.land (Nat.shiftRight t 1) 15
         let u:=Nat.beq (Nat.land (Nat.shiftRight t 5) 1) 1
         let D:= @Bool.casesOn (fun _=>Nat) u 2 3
         let z:= @Bool.casesOn (fun _=>Nat) u 3 7
         let E:= @Bool.casesOn (fun _=>Nat) g o p
         let s:= @Bool.casesOn (fun _=>Nat) g a b
         cPM j g n m D z E s r f x 0 (Nat.shiftRight t 6) 0 0 0)
        (let l:=Nat.land t d
         let A:=Sy j l
         let w:=cq6 n m q d o a p b r f e (aaB j l (aa9 false A)) (Nat.shiftRight t q)
         @Nat.casesOn (fun _=>Nat) w 0 fun y=>
           cq6 n m q d o a p b r f e (aaB j l (aa9 true A)) y))≠0 at h
    dsimp only at h
    cases htag:Nat.beq (Nat.land k 1) 0 with
    | false=>
      rw[htag] at h;dsimp only at h
      exact elx hcur _ n m _ _ _ _ _ _ _ 0 _ 0 0 0 (aqO c) h
    | true=>
      rw[htag] at h;dsimp only at h
      set l:=Nat.land (Nat.shiftRight k 1) d
      have v:abL c (Sy j l):=axt hcur l
      cases hres:cq6 n m q d o a p b r f e
          (aaB j l (aa9 false (Sy j l))) (Nat.shiftRight (Nat.shiftRight k 1) q) with
      | zero=>rw[hres] at h;exact h rfl
      | succ y=>
        rw[hres] at h;dsimp only at h
        rcases aZh v with B | C
        · exact ek7 n m q d o a p b r f e _ _
            (apF hcur l B) (by rw[hres];exact Nat.succ_ne_zero y)
        · exact ek7 n m q d o a p b r f e _ _
            (apF hcur l C) h
lemma ek6 {c:Context} (d b:Nat): ∀ (p:aZr) (a:RArray Ck),
    abX c a->bNN d b p a=true->False
  | .step i l r,a,hcur,h=>by
    change (bNN d b l (aaB a i (aa9 false (Sy a i))) &&
      bNN d b r (aaB a i (aa9 true (Sy a i))))=true at h
    rw[Bool.and_eq_true] at h
    rcases aZh (axt hcur i) with f | g
    ·exact ek6 d b l _ (apF hcur i f) h.1
    ·exact ek6 d b r _ (apF hcur i g) h.2
  | .chunk cfg depth k,a,hcur,h=>by
    change Nat.blt 0 (cq6 d b (Nat.land cfg 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land cfg 15)) 1)
      (Nat.land (Nat.shiftRight cfg 4) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 4) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 8) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 8) 15)) 1)
      (Nat.land (Nat.shiftRight cfg 12) 15) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight cfg 12) 15)) 1)
      depth a k)=true at h
    have e:=Nat.blt_eq.mp h
    exact ek7 d b _ _ _ _ _ _ _ _ depth a k hcur (Nat.ne_of_gt e)
lemma aBI (c:Context) (t:RArray jE) (b a:Nat) (p:aZr)
  (h:present c t) (d:fIx t b a p=true):False:=
 ek6 b a p (awZ t) (aF1 h) d
end ProximityPrize.SubmissionBinaryLower.byU
namespace ProximityPrize.SubmissionBinaryLower.tW
lemma Ci (c:Int.Internal.Linear.Context) (t:Lean.RArray jE) (p:Proof)
 (h:present c t) (a:byU.dy3 t p=true):False:=
 byU.Ci c t p h a
abbrev aZr:=byU.aZr
abbrev pS:=byU.aZr.step
abbrev pC:=byU.aZr.chunk
lemma ar7 (c:Int.Internal.Linear.Context) (t:Lean.RArray jE) (p:aZr)
 (h:present c t) (a:byU.fRy t p=true):False:=
 byU.ar7 c t p h a
lemma aBI (c:Int.Internal.Linear.Context) (t:Lean.RArray jE) (b a:Nat) (p:aZr)
 (h:present c t) (d:byU.fIx t b a p=true):False:=
 byU.aBI c t b a p h d
end ProximityPrize.SubmissionBinaryLower.tW
namespace ProximityPrize.SubmissionBinaryLower.tW
abbrev jI (h k:Nat):Proof:=
 Proof.c h k
end ProximityPrize.SubmissionBinaryLower.tW
namespace ProximityPrize.SubmissionBinaryLower.tW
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
private abbrev C (t:ℤ) (i:ℕ):=Expr.mulL t (.var i)
private abbrev D (i:ℕ):=Expr.neg (.var i)
abbrev avy:=(L (Q (V 7)))
abbrev Ol:=(V 15)
abbrev aDn:=(S (K 1) Ol)
abbrev agL:=(L (Q aDn))
abbrev aoC:=(L (Q (V 11)))
abbrev aH1:=(S (K 1) (V 7))
abbrev aEs:=(L (Q (S aH1 (V 11))))
abbrev jSg:=(S (V 3) (V 6))
abbrev asj:=(L (Q jSg))
abbrev RK:=(V 16)
abbrev akz:=(L (Q RK))
abbrev jSk:=(C 2 5)
abbrev aHU:=(A jSk (C 4 14))
abbrev a3S:=(L (Q (S aHU RK)))
abbrev jST:=(C 2 7)
abbrev aJi:=(A (V 0) jST)
abbrev auA:=(S aJi RK)
abbrev axX:=(L (Q (A (C (-2) 4) (V 5))))
abbrev jS0:=(C 2 4)
abbrev atb:=(L (Q (S (A (K 1) jS0) (V 5))))
abbrev aKD:=(L (Q (A (A (S (D 3) jS0) (C 3 5)) (V 7))))
abbrev XG:=(V 14)
abbrev aoD:=(L (Q XG))
abbrev ajj:=(L (Q (V 2)))
abbrev jSh:=(L (Q (V 9)))
abbrev azD:=(L (Q (S (A (D 1) (C 2 2)) (V 5))))
abbrev UQ:=(V 12)
abbrev aoE:=(L (Q (A (A (V 0) (C 3 7)) UQ)))
abbrev jSr:=(C 4 10)
abbrev VW:=(V 17)
abbrev aCd:=(A (K 1) (C 4 12))
abbrev aHV:=(L (Q (A aCd VW)))
abbrev ahi:=(C 4 7)
abbrev ayL:=(A (C (-2) 1) ahi)
abbrev anZ:=(C 3 16)
abbrev jSc:=(C 2 3)
abbrev ayM:=(A (A jSc jST) jSr)
abbrev aJj:=(L (Q (A ayM RK)))
abbrev jSl:=(C 2 10)
abbrev a3T:=(A (A (S (V 3) (V 5)) (V 7)) jSl)
abbrev ahS:=(C 2 14)
abbrev a0W:=(S (S (A (D 3) (V 5)) (V 7)) jSl)
abbrev jSs:=(Q (D 2))
abbrev Sl:=(V 10)
abbrev a3V:=(S (S (D 2) (V 9)) Sl)
abbrev a7e:=(A (S (A (V 3) (V 4)) (V 5)) Sl)
abbrev aix:=(C 4 4)
abbrev a0X:=(A (A (S (A (A (K 2) jSc) aix) jSk) jST) jSr)
abbrev jS6:=(C 2 15)
abbrev azE:=(S (A (A (D 0) jSc) jSr) (C 4 11))
abbrev ank:=(C 2 18)
abbrev ayN:=(A (S (S (V 0) jSc) jSr) (C 4 11))
abbrev a0J:=(A (S (A (V 1) jSc) (V 5)) jSr)
abbrev alb:=(C 2 19)
abbrev a0K:=(A (S (A (D 3) (V 5)) jSl) UQ)
abbrev jSM:=(V 20)
abbrev a67:=(A (S (S (V 3) (V 5)) (V 9)) Sl)
abbrev jSS:=(V 21)
abbrev aHW:=(O (Q (D 18)) (Q (D 19)))
abbrev a0L:=(Q (S jSM jSS))
abbrev a0M:=(Q (A (D 19) jSM))
abbrev jSt:=(C 2 13)
abbrev ayO:=(L (Q (S (A (S (A (A (A (S (C 15 0) (C 20 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 50 7)) (C 2 8))))
abbrev jSU:=(V 22)
abbrev IW:=(N (K 1))
abbrev aHX:=(O (Q (S IW (V 4))) (Q (V 4)))
abbrev jSY:=(N (K 8))
abbrev jSO:=(V 18)
abbrev PT:=(N (K 4))
abbrev aBr:=(Q (S (S (A (V 3) Ol) (V 7)) RK))
abbrev apa:=(Q (D 16))
abbrev atQ:=(A (S (S RK (V 3)) Ol) (V 7))
abbrev aiq:=(Q (D 15))
abbrev aGU:=(S (V 5) jS0)
abbrev azF:=(Q (S aGU (K 1)))
abbrev jSP:=(S Sl UQ)
abbrev an2:=(Q (D 8))
abbrev aHY:=(Q (S (V 7) (K 1)))
abbrev ahD:=(C 2 16)
abbrev aKC:=(O (Q (A (D 10) IW)) (Q (S Sl (K 0))))
abbrev aBs:=(Q (S Sl (K 1)))
abbrev aAA:=(O (Q (A (D 10) (K 0))) aBs)
abbrev aJk:=(Q (S (V 4) (K 2)))
abbrev a0N:=(L (O (Q (A (D 4) (K 1))) aJk))
abbrev Qx:=(V 19)
abbrev aMi:=(S Qx (K 2))
abbrev aQm:=(S (V 8) (K 2))
abbrev a0O:=(Q (S PT Qx))
abbrev aJl:=(Q (S Qx (K 0)))
abbrev a0P:=(Q (S (V 3) (K 2)))
abbrev azG:=(O (Q (D 3)) (O a0P (Q (S (V 6) (K 1)))))
abbrev aJm:=(O (Q (D 14)) (Q (D 9)))
abbrev au4:=(L (Q (V 6)))
abbrev jSd:=(C 2 6)
abbrev apb:=(L (Q (S (V 7) (V 8))))
abbrev jSV:=(L (Q (V 8)))
abbrev akO:=(L (Q (S (K 1) (V 6))))
abbrev a0Q:=(S (A (S (V 3) (V 5)) jSl) UQ)
abbrev a0R:=(S (A (A (D 3) (V 5)) (V 9)) Sl)
abbrev aJn:=(O (Q (S jSO Qx)) (Q jSO))
abbrev aH2:=(Q (S Qx jSM))
abbrev aKF:=(O aH2 (Q (S Qx jSS)))
abbrev a0Y:=(L (O jSs (Q (A (A (C (-2) 2) (V 1)) (V 5)))))
abbrev azH:=(A (D 1) jST)
abbrev aJo:=(L (Q (S Ol (V 11))))
abbrev aDi:=(L (Q jSU))
abbrev aJp:=(O (Q (S (K 0) (V 4))) (Q (S (V 4) (K 1))))
abbrev bpN:=(O (Q (S IW (S (V 0) (V 3)))) (Q (S (S (V 0) (V 3)) (K 0))))
abbrev jSQ:=(V 13)
abbrev aH3:=(A (V 0) UQ)
abbrev aKG:=(O (Q (S IW aH3)) (Q (S aH3 (K 0))))
abbrev aMj:=(O (Q (S (K 0) aH3)) (Q (S aH3 (K 1))))
abbrev ai5:=(S (V 0) jSd)
abbrev bpO:=(O (Q (S (K 2) jSg)) (Q (S jSg (K 4))))
abbrev ajs:=(L (Q (S (K 1) XG)))
abbrev jSW:=(L (Q Ol))
abbrev aYp:=(A jSk (C 4 13))
abbrev aQn:=(S aJi Ol)
abbrev azI:=(L (Q jSQ))
abbrev alq:=(C 2 17)
abbrev bkd:=(Q (A (S a0J jSt) ank))
abbrev bke:=(S (A (S (D 1) jSc) (V 5)) jSr)
abbrev bpP:=(Q (S (A bke jSt) ank))
abbrev aMk:=(L (Q (A (S a0Q jSt) Qx)))
abbrev aR5:=(L (Q (S (A a0R jSQ) jSM)))
abbrev bkf:=(A (S (S (A (A (S (S (C 9 0) (V 1)) (C 10 2)) jSc) aix) (V 5)) (C 3 6)) (C 31 7))
abbrev aCe:=(A (D 5) jS0)
abbrev anA:=(S jSQ (V 9))
abbrev jSa:=(V 23)
abbrev bpQ:=(A (S anA jSa) (M (-2) anA))
abbrev bkg:=(A (S VW (V 24)) (M 2 jSP))
abbrev aJq:=(A (S jSU jSQ) (V 9))
abbrev bUG:=(Q (A (A aJq jSM) (V 24)))
abbrev bpR:=(A (A (S (A aJq jSM) jSO) VW) (V 25))
abbrev apx:=(M 4 jSP)
abbrev bwj:=(A (S (A VW Qx) apx) (C 8 13))
abbrev bkh:=(Q (A (S (A (K 1) jSr) XG) RK))
abbrev bki:=(O (Q (S aYp (C 3 15))) (P (Q (A (S a3T jSt) Ol)) (Q (S (A a0W jSt) Ol))))
abbrev bpS:=(O (Q (A a7e jSQ)) (Q (S (S (A a0X (C 8 13)) ahS) Ol)))
abbrev bkj:=(Q (S (A a0K jSt) Qx))
abbrev bkk:=(Q (A (S a67 jSQ) jSM))
abbrev asl:=(Q (D 17))
abbrev bkl:=(O aH2 (Q (A (D 18) Qx)))
abbrev bkm:=(S (S (A (V 3) XG) (V 7)) Ol)
abbrev bkn:=(S (A (A aQn (V 6)) XG) (V 7))
abbrev bpT:=(O (Q bkm) (O aiq (O (Q (S bkn (K 2))) (Q (S (K 0) bkn)))))
abbrev bpU:=(S (A (S (S Ol (V 3)) XG) (V 7)) (K 0))
abbrev bko:=(O (Q bkm) (O aiq (O (Q (S bpU (K 2))) (Q (S (K 0) bpU)))))
abbrev aR6:=(Q (S (K 1) (V 8)))
abbrev aYq:=(A (A (D 16) (C 3 7)) (V 3))
abbrev jS3:=(C 4 15)
abbrev bkp:=(S (A (A (D 16) jS3) ahi) XG)
abbrev bkq:=(O (Q aYq) (O (Q bkp) (Q (A (A (A (A (D 16) jS6) (V 3)) jST) (V 7)))))
abbrev bpV:=(O (Q (S VW jSO)) (Q VW))
abbrev bkr:=(O (Q (A (D 17) jSO)) (Q jSO))
abbrev bks:=(O (Q (S jSO Qx)) (Q (S jSO jSM)))
abbrev bkt:=(S (S (S jS0 (V 5)) (C 4 12)) (C 4 2))
abbrev bku:=(O jSs (O (Q (S (S RK (C 4 9)) (C 4 2))) (Q bkt)))
abbrev bkv:=(O (Q bkp) (Q (A (S (A (A (A (D 16) jS6) jSc) jST) (C 3 5)) jS0)))
abbrev bkw:=(A (A (A (S (A (S (S (A (A (S (S (C 15 0) (C 3 1)) (C 13 2)) (C 5 3)) (C 13 4)) (C 7 5)) (C 3 6)) (C 50 7)) (C 24 8)) (C 13 9)) (C 3 10)) (C 23 11))
abbrev bkx:=(A (S (A (S (S (A (A (S (S (C 8 0) (C 1 1)) (C 8 2)) (C 3 3)) (C 9 4)) (C 4 5)) (C 5 6)) (C 31 7)) (C 17 8)) jSl)
abbrev bky:=(A (A (S (A (S (S (A (A (S (S (C 17 0) (C 3 1)) (C 16 2)) (C 5 3)) (C 10 4)) (C 5 5)) (C 6 6)) (C 59 7)) (C 16 8)) jSl) (C 7 11))
abbrev alR:=(L (Q jSa))
abbrev apc:=(L (Q (V 24)))
abbrev bwk:=(O (Q (S IW (S Ol (V 2)))) (Q (S (S Ol (V 2)) (K 0))))
abbrev bpW:=(O (Q (S IW (S (V 0) Ol))) (Q (S (S (V 0) Ol) (K 0))))
abbrev aKH:=(O (Q (S (K 0) jSg)) (Q (S jSg (K 2))))
abbrev bwl:=(O (Q (S PT (S jSP (C 2 20)))) (Q (S (S jSP (C 2 20)) (K 0))))
abbrev bwm:=(O (Q (S PT anA)) (Q (S anA (K 0))))
abbrev aKI:=(Q (S (V 8) (K 1)))
abbrev aiV:=(L (O (Q (S (K 0) (V 8))) aKI))
abbrev apy:=(A (S aix (C 3 0)) jSd)
abbrev Sr:=(N (K 2))
abbrev aMl:=(M 2 (A (S (V 0) (V 3)) (V 6)))
abbrev bpX:=(O (Q (S PT aMl)) (Q (S aMl (K 0))))
abbrev bpY:=(A (S VW (C 4 20)) Qx)
abbrev bpZ:=(O (Q (S Sr (S jSg aix))) (Q (S (S jSg aix) (K 0))))
abbrev bp3:=(S (S (C 4 13) VW) jSO)
abbrev bp4:=(O (Q (S PT bp3)) (Q (S bp3 (K 0))))
abbrev bp5:=(O (Q (S Sr (S aix (C 6 1)))) (Q (S (S aix (C 6 1)) (K 0))))
abbrev bpC:=(O (Q (S PT (S jSt jSO))) (Q (S (S jSt jSO) (K 0))))
abbrev bDh:=(Q (A (S (V 1) (C 2 2)) (V 5)))
abbrev apd:=(S (V 0) jSk)
abbrev auD:=(A (S (V 4) Sl) UQ)
abbrev au0:=(S (V 0) aix)
abbrev bpD:=(O (Q (S IW au0)) (Q (S au0 (K 0))))
abbrev aKJ:=(A (C 3 0) jSr)
abbrev bpE:=(S (A (S (V 0) (V 2)) UQ) Sl)
abbrev aMm:=(A (V 0) jSl)
abbrev aMn:=(S (C 2 0) (C 4 1))
abbrev aKK:=(S (V 5) (V 1))
abbrev aYr:=(L (O (Q (S Sr aKK)) (Q (S aKK (K 0)))))
abbrev aKL:=(S (K 0) jSP)
abbrev aYs:=(Q (S jSP (K 8)))
abbrev bpF:=(S (S (V 0) (C 4 20)) jSd)
abbrev bpG:=(S (S (C 2 20) jSO) VW)
abbrev aiW:=(S (V 0) (C 2 2))
abbrev bpH:=(O (Q (S IW (V 1))) (Q (S (V 1) (K 0))))
abbrev jS7:=(L (Q (S (K 1) RK)))
abbrev jS8:=(L (Q VW))
abbrev aMo:=(A jSk jS3)
abbrev aKM:=(S aJi VW)
abbrev bpI:=(O (Q (A a7e Ol)) (Q (S (S (A a0X (C 8 15)) ahD) VW)))
abbrev bpJ:=(Q (A (S a0J jS6) (C 2 20)))
abbrev bpK:=(Q (S (A bke jS6) (C 2 20)))
abbrev a0Z:=(A (S a0Q jS6) jSS)
abbrev bp6:=(Q (S (A a0K jS6) jSS))
abbrev bp7:=(Q (A (S a67 Ol) jSU))
abbrev aKN:=(L (Q (S (A a0R Ol) jSU)))
abbrev bwu:=(O a0L (Q (S jSM jSU)))
abbrev bwv:=(S (A (A (K 2) (V 9)) jSQ) Ol)
abbrev bp8:=(Q (A (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 2 1)) (C 10 2)) (C 3 3)) (C 6 4)) jSk) (V 6)) (C 34 7)) (C 2 8)) (C 4 9)) (V 11)) jSt))
abbrev bww:=(A (A (S (A (S (A (A (S (S (C 3 0) (V 1)) (C 3 2)) jSc) jS0) (C 3 6)) (C 13 7)) (V 8)) (C 6 9)) (C 3 13))
abbrev bp9:=(A (A (S (A (S (A (A (S (C 13 0) (C 20 2)) (C 6 3)) (C 12 4)) (C 4 6)) (C 52 7)) (C 8 8)) (C 16 9)) (C 8 13))
abbrev aOq:=(L (Q (S (K 2) jSa)))
abbrev bqa:=(A (S (A (V 9) jSQ) Ol) jSa)
abbrev a00:=(Q (S (K 2) (V 24)))
abbrev jSX:=(V 26)
abbrev aMp:=(L (Q (S (K 2) jSX)))
abbrev bqb:=(O (Q (S (D 0) jSc)) (Q (A (A PT (V 0)) jSc)))
abbrev bqc:=(A (S (A PT (V 9)) Ol) jSa)
abbrev bqd:=(Q (S (A (D 9) Ol) jSa))
abbrev bqe:=(O (Q (D 7)) (Q (A IW (V 7))))
abbrev bqf:=(Q (A (S (V 9) Ol) jSa))
abbrev bqg:=(S (A (S PT (V 9)) Ol) jSa)
abbrev aiy:=(N (K 3))
abbrev bqh:=(O (Q (S (K 1) (V 4))) (Q (A Sr (V 4))))
abbrev bqi:=(A (A (S jSY Sl) UQ) (C 2 22))
abbrev bqj:=(S (S (A (K 4) Sl) UQ) (C 2 22))
abbrev a7l:=(Q (S (K 5) (V 4)))
abbrev ahT:=(N (K 6))
abbrev ap3:=(N (K 12))
abbrev aOr:=(S (S (A (V 3) RK) (V 7)) VW)
abbrev bqk:=(S (A (A aKM (V 6)) RK) (V 7))
abbrev bql:=(O (Q aOr) (O asl (O (Q (S bqk (K 2))) (Q (S (K 0) bqk)))))
abbrev aMq:=(S Qx (V 30))
abbrev bqm:=(A (S jSU (V 31)) (M (-2) (S Ol (V 9))))
abbrev bqn:=(A (S jSS (V 29)) (C (-2) 21))
abbrev aTT:=(S (V 30) jSX)
abbrev bqo:=(A (S Qx (C 1 24)) (V 29))
abbrev bqp:=(Q (A (S (A (K 1) jSr) RK) jSO))
abbrev bqq:=(L (O (Q (D 19)) (Q (D 20))))
abbrev bDn:=(O (Q (S jSS jSU)) (Q (A (D 20) jSS)))
abbrev a01:=(A (S (S VW (V 3)) RK) (V 7))
abbrev bwx:=(O (Q aOr) (O asl (O (Q (S (S a01 (K 0)) (K 2))) (Q (S (K 0) (S a01 (K 0)))))))
abbrev bwy:=(L (O apa (O aiq azF)))
abbrev jSFJ:=(A (A (D 18) (C 3 7)) (V 3))
abbrev bwz:=(S (A (A (D 18) (C 4 17)) ahi) RK)
abbrev bwA:=(O (Q jSFJ) (O (Q bwz) (Q (A (A (A (A (D 18) alq) (V 3)) jST) (V 7)))))
abbrev bwB:=(O jSs (O (Q (S (S jSO (C 4 9)) (C 4 2))) (Q bkt)))
abbrev bDo:=(O (Q bwz) (Q (A (S (A (A (A (D 18) alq) jSc) jST) (C 3 5)) jS0)))
abbrev aQo:=(A (S jSQ Ol) (V 9))
abbrev aTU:=(S Qx jS3)
abbrev aMr:=(S Qx jSX)
abbrev alF:=(A (A (S (A jSP jSr) Ol) (V 9)) jSa)
abbrev aQp:=(S (M 2 jSP) (C 3 22))
abbrev aDj:=(S (S Ol (V 9)) jSa)
abbrev aR7:=(S jSP (M 3 aDj))
abbrev apz:=(S ai5 (M 4 (S Ol (V 9))))
abbrev a7m:=(Q (S (K 0) jSa))
abbrev aMs:=(O a7m (Q (S jSa (K 2))))
abbrev aTV:=(O (Q (S (K 0) aGU)) azF)
abbrev aMt:=(S (S apx (C 3 0)) jSd)
abbrev aMu:=(S (K 0) jSX)
abbrev a02:=(L (O (Q (S (K 3) (V 4))) (Q (S (V 4) (K 4)))))
abbrev bwC:=(O (Q (S (K 4) aDj)) (Q (S aDj (K 8))))
abbrev a3W:=(Q (S (V 11) (K 1)))
abbrev azJ:=(O (Q (S (K 0) (V 11))) a3W)
abbrev aqZ:=(L (O (Q (S (K 0) RK)) (Q (S RK (K 1)))))
abbrev ag1:=(L (O (Q (S (K 0) jSQ)) (Q (S jSQ (K 1)))))
abbrev au1:=(S (A Qx jSS) (V 24))
abbrev bwD:=(O (Q (S (K 4) au1)) (Q (S au1 (K 8))))
abbrev jSZ:=(K 16)
abbrev bwE:=(S (A (A jSP Qx) jSS) (V 25))
abbrev bwF:=(O (Q (S (K 1) apd)) (Q (S apd (K 2))))
abbrev a03:=(Q (S Ol (V 7)))
abbrev bDp:=(B 2 (B 1 avy (L a03)) (B 3 agL asj))
abbrev a04:=(B 5 au4 akO)
abbrev aMv:=(S aJi (C 2 28))
abbrev a05:=(Q (A (S (A jSk (K 1)) (V 3)) (V 7)))
abbrev a3X:=(Q (A (S (A jSk jSU) (V 3)) (V 7)))
abbrev a06:=(Q (A (S (S VW (C 4 16)) ahi) Ol))
abbrev a3Y:=(A (A aDn jSr) VW)
abbrev bLJ:=(S (A (S ahi Ol) (C 4 16)) VW)
abbrev a07:=(O (Q (S (A (A (V 3) (C 3 7)) ahD) VW)) (Q bLJ))
abbrev bwG:=(O (Q (S (A (V 3) (C 3 7)) VW)) (O (Q bLJ) (Q (S (S (S (A (A ahD jSc) jST) jSk) jSU) VW))))
abbrev a08:=(Q (S (K 1) jSU))
abbrev a09:=(L (O (Q (S (A (A (V 3) jSl) (V 7)) (V 28))) (Q (A (S (S (A (A (V 3) jSl) (V 7)) (V 5)) ahS) RK))))
abbrev aOs:=(A (V 5) ahS)
abbrev a1a:=(L (O (Q (S (S aOs RK) (V 28))) (Q (S (S (S (S aOs RK) (V 7)) (V 3)) jSl))))
abbrev a1b:=(O jSs (Q (S (A VW (K 1)) (C 4 2))))
abbrev a1c:=(L (O jSs (O (Q (S (S VW (C 4 24)) (C 4 2))) (Q (S (S aCe (C 4 12)) (C 4 2))))))
abbrev a1d:=(L (O jSs (O (Q (S (S (D 24) Sl) (V 2))) (Q (S (S (D 23) UQ) (V 2))))))
abbrev a1e:=(O (Q (A (A (S (S (A (V 4) (C 2 23)) (V 5)) XG) (V 3)) Sl)) (Q (A (A (S (S (A (A (S (A jS0 (C 4 23)) (V 5)) (V 3)) jSl) (V 28)) Ol) (V 7)) (K 1))))
abbrev bbj:=(O (Q (D 14)) (Q (A (S (S (A (A (V 3) jS0) (C 4 23)) RK) (V 7)) Ol)))
abbrev a7n:=(O (Q (S (S (A (A aDn (V 7)) (V 5)) jS0) (K 1))) (O (Q (S (V 3) RK)) (Q (S (S (A jSk jSU) (V 3)) ahD))))
abbrev a3Z:=(L (O aBr (Q (S atQ (K 2)))))
abbrev a7o:=(S (S (K 1) (V 11)) (V 7))
abbrev bwH:=(S (S (A (V 0) (C 4 11)) jSc) jSr)
abbrev a7p:=(P (F ank bwH) (F bwH ank))
abbrev bDq:=(S (S (A aOs UQ) (V 3)) jSl)
abbrev bbk:=(P (F jSM bDq) (F bDq jSM))
abbrev bwI:=(S (S (S aOs (V 1)) jSc) jSr)
abbrev a32:=(P (F alb bwI) (F bwI alb))
abbrev bwJ:=(S (S (A (A (V 5) XG) (V 9)) (V 3)) Sl)
abbrev a33:=(P (F jSS bwJ) (F bwJ jSS))
abbrev a34:=(O (Q (S Qx jSO)) (Q Qx))
abbrev a7q:=(L (O (Q (S jSS jSM)) (Q (S jSS Qx))))
abbrev bps:=(O a0L (Q (S jSM Qx)))
abbrev a7r:=(Q (S jSa (K 1)))
abbrev bpt:=(L (O aiq (O a7r (Q aCe))))
abbrev a36:=(L (O aiq (O (Q (S XG (K 1))) (Q (D 22)))))
abbrev a7s:=(O (Q (S jST (V 1))) (Q (S (A (S (S ahD (V 5)) ahS) jST) (V 1))))
abbrev a37:=(S (A anZ ahi) (C 2 1))
abbrev aBt:=(S (V 25) (V 4))
abbrev amT:=(A (V 25) (V 4))
abbrev a38:=(O (Q (S aBt ahS)) (Q (S aBt (C 2 23))))
abbrev a39:=(O (Q (A (A (S (V 25) XG) (V 7)) Sl)) (Q (A (S (A (A (S (A (S (C 2 25) (V 5)) (V 3)) jSU) (V 7)) jSl) (V 28)) (K 1))))
abbrev bDr:=(P (F jSX (S jSP (V 27))) (F (S jSP (V 27)) jSX))
abbrev a4a:=(A (S (A (S (S (A (A (S (S (C 6 0) (C 4 1)) (C 2 2)) (V 3)) (C 11 4)) (C 4 5)) (V 6)) (C 28 7)) (C 6 8)) (C 3 25))
abbrev a4b:=(A (A (S (A (S (A (S (A (A (S (S (C 12 0) (C 4 1)) (C 10 2)) (V 3)) aix) (V 6)) (C 49 7)) (C 8 8)) (C 4 25)) jSl) UQ) (C 2 29))
abbrev a4c:=(A (A (S (A (A (A (S (S (S (C 7 0) (C 3 1)) (C 6 2)) (V 4)) jSk) (C 24 7)) (C 3 25)) jSl) (C 2 11)) (C 2 29))
abbrev a4d:=(Q (A (V 29) (V 30)))
abbrev a4e:=(Q (S (K 1) (V 30)))
abbrev bwK:=(A (A (S (V 29) jSS) Qx) (K 1))
abbrev a7t:=(O (Q (A (A (V 29) Qx) (K 1))) (Q bwK))
abbrev bfO:=(Q (S (D 10) (K 1)))
abbrev a7f:=(O bfO (Q Sl))
abbrev aR8:=(O (Q (S (K 0) jSO)) (Q (S jSO (K 1))))
abbrev bbh:=(L (O (Q (S IW (V 4))) (Q (S (V 4) (K 0)))))
abbrev a7g:=(L (O (Q (S IW (V 29))) (Q (S (V 29) (K 0)))))
abbrev ahJ:=(S (A jSO jSM) (V 30))
abbrev ala:=(L (O (Q (S (K 0) (V 6))) (Q (S (V 6) (K 1)))))
abbrev bfM:=(Q (S jSP (K 0)))
abbrev bwL:=(O (Q (S Sr jSP)) bfM)
abbrev bDs:=(O (Q (S (K 0) ahJ)) (Q (S ahJ (K 2))))
abbrev aif:=(L (O (Q (S (K 0) XG)) (Q (S XG (K 1)))))
abbrev jSf:=(L (O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 1)))))
abbrev awF:=(S jSk (V 3))
abbrev bwM:=(O (Q (S (K 0) awF)) (Q (S awF (K 1))))
abbrev ayJ:=(O (Q (S (K 0) (V 3))) (Q (S (V 3) (K 1))))
abbrev ahB:=(L (O (Q (S (K 0) Ol)) (Q (S Ol (K 1)))))
abbrev bwN:=(O (Q (S (K 0) (V 25))) (Q (S (V 25) (K 1))))
abbrev bwO:=(O (Q (S (K 0) aMm)) (Q (S aMm (K 1))))
abbrev a7h:=(O (Q (S (K 0) auA)) (Q (S auA (K 1))))
abbrev bwP:=(O (Q (S IW (S (V 0) RK))) (Q (S (S (V 0) RK) (K 0))))
abbrev aMw:=(A jSr (V 3))
abbrev a7i:=(L (O (Q (S (K 0) jSU)) (Q (S jSU (K 1)))))
abbrev jSi:=(L (O (Q (S (K 0) (V 2))) (Q (S (V 2) (K 1)))))
abbrev aok:=(N jSZ)
abbrev bfN:=(O (Q (S Sr (V 0))) (Q (S (V 0) (K 0))))
abbrev ap4:=(S RK (V 2))
abbrev a7j:=(L (O (Q (S IW ap4)) (Q (S ap4 (K 0)))))
abbrev ahU:=(A jSr RK)
abbrev bUH:=(O (Q (S IW ahU)) (Q (S ahU (K 0))))
abbrev bDt:=(O (Q (S (K 2) jSa)) (Q (S jSa (K 4))))
abbrev bwn:=(O (Q (S (K 0) ahU)) (Q (S ahU (K 1))))
abbrev a7k:=(L (O (Q (S (K 0) (V 7))) aHY))
abbrev aQq:=(Q (S (V 5) (K 1)))
abbrev jSm:=(L (O (Q (S (K 0) (V 5))) aQq))
abbrev awG:=(A (V 2) UQ)
abbrev bDl:=(O (Q (S (K 1) ap4)) (Q (S ap4 (K 2))))
abbrev bjS:=(L (O (Q (S (K 1) ahU)) (Q (S ahU (K 2)))))
abbrev bwo:=(O (Q (S IW awG)) (Q (S awG (K 0))))
abbrev aR9:=(O (Q (S (K 3) XG)) (Q (S XG (K 4))))
abbrev bbl:=(L (O (Q (S aiy Sl)) (Q (S Sl Sr))))
abbrev bwp:=(O (Q (S (K 0) (V 0))) (Q (S (V 0) (K 2))))
abbrev bDm:=(B 7 akz (B 8 a3S (L (Q auA))))
abbrev bwq:=(B 11 (B 10 (L (Q aMv)) (L (Q (S (C 2 28) RK)))) (B 12 (L (Q aGU)) atb))
abbrev b7s:=(S (A (A IW (V 0)) jST) RK)
abbrev bwr:=(A (S (A (S (A (S (A (A (S (S (C 34 0) (C 10 1)) (C 36 2)) (C 12 3)) (C 12 4)) (C 12 6)) (C 115 7)) (C 12 8)) (C 12 25)) (C 9 10)) (C 10 29))
abbrev aOt:=(S (C 4 14) anZ)
abbrev b7t:=(O (Q (S IW aOt)) (Q (S aOt (K 0))))
abbrev bwt:=(O (Q (S (K 2) ahU)) (Q (S ahU (K 3))))
abbrev an3:=(N (K 10))
abbrev aQr:=(S (V 2) jS0)
abbrev bwQ:=(O (Q (S PT Sl)) (Q (S Sl aiy)))
abbrev bDu:=(O (Q (S (K 4) XG)) (Q (S XG (K 5))))
abbrev bbm:=(L (O (Q (S (K 2) XG)) (Q (S XG (K 3)))))
abbrev axP:=(O (Q (S (K 1) XG)) (Q (S XG (K 2))))
abbrev bwR:=(O (Q (S (K 5) XG)) (Q (S XG (K 6))))
abbrev bwS:=(O (Q (S (N (K 5)) Sl)) (Q (S Sl PT)))
abbrev bbo:=(Q (S (K 0) Qx))
abbrev aRZ:=(O bbo (Q (S Qx (K 1))))
abbrev aAz:=(N (K 20))
abbrev aOo:=(S a01 jSk)
abbrev asm:=(L (Q (V 0)))
abbrev aq0:=(L (Q (V 1)))
abbrev ahr:=(L (Q (S (S (K 1) (V 0)) (V 2))))
abbrev aHZ:=(B 1 asm (B 2 aq0 ahr))
abbrev jSn:=(L (Q (S (K 1) (V 5))))
abbrev aiK:=(L (Q (V 4)))
abbrev aq1:=(L (Q (A (V 3) (V 0))))
abbrev bDv:=(B 4 jSn (B 5 aiK aq1))
abbrev jS1:=(S jSc (V 6))
abbrev jSj:=(L (Q (S (A (S jS1 (C 4 2)) (C 3 0)) (V 1))))
abbrev bwT:=(A (S (A (V 9) (V 3)) (V 4)) (V 6))
abbrev jSb:=(L (P (F Sl bwT) (F bwT Sl)))
abbrev jS4:=(L (Q (A UQ jSO)))
abbrev jS2:=(L (Q (S (K 1) jSO)))
abbrev akA:=(L (Q (S (K 8) VW)))
abbrev alE:=(L (P (F (V 7) (K 0)) (Q (V 7))))
abbrev bjW:=(Q (S (A (V 4) (V 0)) (V 6)))
abbrev anl:=(L bjW)
abbrev bjX:=(O (Q (V 6)) (Q (A (V 3) (V 6))))
abbrev jSo:=(L (O jSs aJk))
abbrev bLQ:=(O (Q (V 6)) (Q (S (A (V 3) (V 6)) (K 1))))
abbrev akL:=(L (O (Q (A (S (A UQ (V 3)) (V 4)) (V 6))) (Q (S (A (S UQ (V 3)) (V 4)) (V 6)))))
abbrev bwU:=(A (A (S (S (S (A UQ Sl) (V 9)) (V 8)) jST) (V 6)) (V 4))
abbrev avu:=(L (Q (A (A bwU (V 5)) (K 1))))
abbrev ahC:=(S (V 7) VW)
abbrev aOp:=(L (Q (S IW (A (A (S (S (S (A (A (S (C 92000 0) (C 108053 2)) (C 30000 3)) (C 59300 4)) (C 29300 5)) (C 3400 6)) (C 55225 7)) (C 30000 12)) (M 2000 ahC)))))
abbrev OJ:=(S (V 4) (V 5))
abbrev jSp:=(L (O (Q (S Sr OJ)) (Q (S OJ (K 0)))))
abbrev axQ:=(O (Q (S (K 0) VW)) (Q (S VW (K 8))))
abbrev bbp:=(L (O (Q (S aok ahC)) (Q (S ahC (K 0)))))
abbrev jS9:=(L (O (Q (S (K 0) OJ)) (Q (S OJ (K 2)))))
abbrev a7u:=(B 4 jSn jSj)
abbrev a7v:=(B 8 jS4 jS2)
abbrev anB:=(L (Q (S (V 7) (K 8))))
abbrev aoz:=(S (V 4) (V 7))
abbrev akn:=(L (Q aoz))
abbrev bDw:=(Q (S (A (V 4) (V 0)) jST))
abbrev aR0:=(O (Q (S (A (V 6) (V 4)) jST)) bDw)
abbrev a7w:=(L (Q (S (V 0) (V 1))))
abbrev bbq:=(B 1 asm a7w)
abbrev arq:=(B 2 bbq (B 3 aq0 (B 4 ajj ahr)))
abbrev bwV:=(B 8 jSj (B 9 jSV jSh))
abbrev aie:=(L (Q (A jSQ (V 0))))
abbrev aoA:=(L (Q (A XG (V 0))))
abbrev bfQ:=(B 14 akz jS7)
abbrev aiU:=(L (P (F (V 4) (A XG jS6)) (F (A XG jS6) (V 4))))
abbrev ahh:=(L (P (F (A (V 8) jSQ) (A ahS RK)) (F (A ahS RK) (A (V 8) jSQ))))
abbrev jSe:=(L (P (F (V 9) (K 0)) (Q (V 9))))
abbrev aR1:=(S (V 4) (V 6))
abbrev ako:=(L (P (F (V 3) aR1) (F aR1 (V 3))))
abbrev ap0:=(L (P (F Sl (K 0)) (Q Sl)))
abbrev jSu:=(S jSQ (V 6))
abbrev axR:=(O (Q (S Sr jSu)) (Q (S jSu (K 0))))
abbrev aBu:=(O (Q (S PT jSu)) (Q (S jSu Sr)))
abbrev aoB:=(L (O (Q (S (K 0) jSu)) (Q (S jSu (K 2)))))
abbrev agS:=(L (O (Q (S (K 0) jS1)) (Q (S jS1 (K 1)))))
abbrev arR:=(L (O (Q (S IW jSg)) (Q (S jSg (K 0)))))
abbrev auB:=(L (O (Q (S (K 2) OJ)) (Q (S OJ (K 4)))))
abbrev axT:=(B 1 asm (B 2 a7w aq0))
abbrev atc:=(L (Q (V 5)))
abbrev aR2:=(B 6 atc jSn)
abbrev a7x:=(B 8 jSj jSV)
abbrev bbr:=(O (Q (S (K 7) (V 7))) (O (Q (S (V 7) (K 9))) (O a7l (O (Q (S (V 4) (K 7))) (O (Q (S (K 9) (V 6))) (O (Q (S (V 6) (K 11))) (O (Q (S (K 4) (V 3))) (O (Q (S (V 3) (K 6))) (O (Q (S (V 0) (K 1))) (O (Q (S (D 0) (K 1))) (O aKI (O (Q (S (D 8) (K 1))) (O aQq (O (Q (S (D 5) (K 1))) (Q (S jSQ (K 3)))))))))))))))))
abbrev jSv:=(L (O jSs aQq))
abbrev akp:=(L (P (F (V 6) (S (A jST (V 8)) (V 4))) (F (S (A jST (V 8)) (V 4)) (V 6))))
abbrev akM:=(L (Q (S (S (A jS0 (V 0)) (C 4 2)) (V 6))))
abbrev alp:=(L (Q (S (A (A (S (A ahi aix) jSk) (C 5 0)) (K 2)) (C 5 6))))
abbrev ak8:=(L (O jSs aKI))
abbrev bbs:=(L (O (Q (S (K 0) ahC)) (Q (S ahC jSZ))))
abbrev ahg:=(S (V 4) (V 3))
abbrev akN:=(L (O (Q (S (K 0) ahg)) (Q (S ahg (K 1)))))
abbrev ajS:=(L (O (Q (S IW UQ)) (Q (S UQ (K 0)))))
abbrev ak9:=(S Sl jSO)
abbrev aR3:=(O (Q (S (K 8) ak9)) (Q (S ak9 (K 10))))
abbrev bbt:=(L (O (Q (S ahT jSu)) (Q (S jSu PT))))
abbrev aBv:=(O (Q aDn) (Q (S Ol (K 2))))
abbrev bfR:=(L (O (Q (S (K 4) OJ)) (Q (S OJ (K 6)))))
abbrev amq:=(L (O (Q (S IW ahg)) (Q (S ahg (K 0)))))
abbrev ai4:=(L (O (Q (S IW jS1)) (Q (S jS1 (K 0)))))
abbrev jSR:=(S (A UQ Sl) (V 7))
abbrev bbu:=(L (O (Q (S Sr jSR)) (Q (S jSR IW))))
abbrev amr:=(L (O (Q (S IW jSR)) (Q (S jSR (K 0)))))
abbrev axU:=(O (Q (S (K 0) jSR)) (Q (S jSR (K 1))))
abbrev auC:=(L (O (Q (S (K 1) ahg)) (Q (S ahg (K 2)))))
abbrev au3:=(L (O (Q (S (K 1) jSR)) (Q (S jSR (K 2)))))
abbrev aR4:=(O (Q (S Sr aoz)) (Q (S aoz IW)))
abbrev aTS:=(O (Q (S (K 10) OJ)) (Q (S OJ (K 12))))
abbrev bbv:=(L (O (Q (S (K 30) ak9)) (Q (S ak9 (K 32)))))
abbrev bfS:=(L (O (Q (S jSZ ahC)) (Q (S ahC (K 32)))))
abbrev jSBs:=(L (O (Q (S (K 8) OJ)) (Q (S OJ (K 10)))))
abbrev bjY:=(L (O (Q (S (K 14) OJ)) (Q (S OJ jSZ))))
abbrev bjZ:=(L (O (Q (S (K 9) jSR)) (Q (S jSR (K 10)))))
abbrev bfT:=(L (O (Q (S (K 32) ahC)) (Q (S ahC (K 48)))))
abbrev bDx:=(O (Q (S (K 24) OJ)) (Q (S OJ (K 26))))
abbrev bfU:=(L (O (Q (S (K 5) jSR)) (Q (S jSR (K 6)))))
abbrev asH:=(L (O jSs (Q (D 6))))
abbrev anY:=(L (Q (S (K 1) jSM)))
abbrev aYg:=(B 1 asm aq0)
abbrev bUC:=(B 2 aYg (B 3 ahr a7u))
abbrev auz:=(L (Q (S (A jS0 (V 0)) (V 6))))
abbrev axV:=(O (Q (S Sr ahg)) (Q (S ahg IW)))
abbrev bj1:=(L (O (Q (S (K 6) OJ)) (Q (S OJ (K 8)))))
abbrev anz:=(L (Q (S (A (A (V 4) (V 0)) UQ) (V 7))))
abbrev bDy:=(B 6 atc (B 7 jSn jSj))
abbrev a69:=(B 10 jSh aie)
abbrev aoj:=(L (O jSs aR6))
abbrev bj2:=(O (Q (S (K 2) Ol)) (Q (S Ol (K 3))))
abbrev MP:=(S (V 3) (V 7))
abbrev bDz:=(O (Q (S Sr MP)) (Q (S MP IW)))
abbrev aVU:=(O (Q (S IW jSQ)) (Q (S jSQ (K 0))))
abbrev bDA:=(O (Q (S IW MP)) (Q (S MP (K 0))))
abbrev bUD:=(O (Q (S (K 3) Ol)) (Q (S Ol (K 4))))
abbrev aBw:=(O (Q (S (K 1) jS1)) (Q (S jS1 (K 2))))
abbrev bDe:=(O aR6 (Q aQm))
abbrev bj3:=(L (O (Q (S (K 30) OJ)) (Q (S OJ (K 32)))))
abbrev bDB:=(O (Q (S (K 48) ahC)) (Q (S ahC (K 64))))
abbrev a7a:=(O (Q (S (K 2) jS1)) (Q (S jS1 (K 3))))
abbrev bDf:=(O (Q (S (K 5) Ol)) (Q (S Ol (K 6))))
abbrev bj4:=(L (O (Q (S (K 4) jS1)) (Q (S jS1 (K 5)))))
abbrev bLR:=(O (Q (S (N (K 7)) MP)) (Q (S MP ahT)))
abbrev aDk:=(O (Q (S (K 2) jSR)) (Q (S jSR (K 3))))
abbrev bLS:=(O (Q (S (K 8) Ol)) (Q (S Ol (K 9))))
abbrev bj5:=(B 10 jSj jSV)
abbrev ani:=(L (Q (A (A Qx Ol) (K 1))))
abbrev apP:=(L (O (Q (A (A (S bwU jS3) (V 5)) RK)) (Q (S jSR Qx))))
abbrev avx:=(L (O (Q (S (S (S (S (A (S (S (A (A (V 9) (V 8)) jST) (V 6)) (V 4)) jS3) (V 5)) RK) UQ) Sl)) (Q (S (S (S (A (S (S (A (A (V 9) (V 8)) (V 7)) (V 6)) (V 4)) jS3) (V 5)) RK) Qx))))
abbrev awb:=(L (O (Q (S (S (A Qx (V 7)) UQ) Sl)) (Q (A (A (S (A (A (S (S (S Qx (V 7)) (V 9)) (V 8)) (V 6)) (V 4)) jS3) (V 5)) RK))))
abbrev aQs:=(L (Q (S IW (A (S (A (A (S (S (S (A (A (S (C 1485036 0) (C 1406020 2)) (C 374585 3)) (C 846610 4)) (C 353635 5)) (C 334454 6)) (C 374585 7)) (C 374585 12)) (M 55774 ahC)) (C 59195 13)) (C 4766 19)))))
abbrev bDC:=(O (Q (S Sr ak9)) (Q (S ak9 (K 0))))
abbrev aBo:=(L (O (Q (S IW Qx)) aJl))
abbrev axS:=(L (O (Q (S Sr Qx)) aJl))
abbrev bj6:=(L (O (Q (S (K 2) jSu)) (Q (S jSu (K 4)))))
abbrev bpA:=(B 4 ahr jSn)
abbrev bDD:=(B 13 (B 12 aiU ahh) (B 14 jSb jS4))
abbrev bwW:=(B 2 aYg (B 3 ajj ahr))
abbrev aTW:=(B 5 ahr atc)
abbrev aDl:=(B 3 axT (B 4 ajj aTW))
abbrev aTX:=(B 7 jSn a7x)
abbrev bfV:=(B 15 jS7 aiU)
abbrev bDE:=(O (Q (S jSY jSu)) (Q (S jSu ahT)))
abbrev aQt:=(O a03 (Q (S (S (D 19) Ol) (K 1))))
abbrev bLT:=(O (Q (S (K 2) Qx)) (Q (S Qx (K 4))))
abbrev bj7:=(O a0O (Q (S Qx Sr)))
abbrev bDF:=(O (Q (S ahT Qx)) (Q (S Qx PT)))
abbrev bj8:=(O (Q (S (K 6) Ol)) (Q (S Ol (K 7))))
abbrev bDG:=(O (Q (S Ol (K 8))) (O (Q (S (K 6) Ol)) aQt))
abbrev bDH:=(O (Q (S (K 11) Ol)) (Q (S Ol (K 12))))
abbrev bDI:=(O (Q (S (K 7) XG)) (Q (S XG (K 8))))
abbrev bj9:=(L (O (Q (S jSY Qx)) (Q (S Qx ahT))))
abbrev bDJ:=(O (Q (S (K 6) XG)) (Q (S XG (K 7))))
abbrev bDK:=(O (Q (S (K 4) Qx)) (Q (S Qx (K 6))))
abbrev apw:=(L (O (Q (A (S (S (V 3) (V 8)) jST) jSd)) (Q (A (S jSc (V 4)) jSd))))
abbrev aQu:=(L (Q (S IW (A (S (S (A (A (S (C 800 0) (C 1452 2)) (C 400 3)) (C 800 4)) (C 400 5)) (C 775 7)) (C 400 12)))))
abbrev jSw:=(L (Q (S (V 7) jSZ)))
abbrev aTY:=(B 2 bbq (B 3 aq0 ajj))
abbrev bfW:=(B 7 aiK a7x)
abbrev aDm:=(O (Q (S IW (V 3))) (Q (S (V 3) (K 0))))
abbrev aVV:=(Q (S (V 7) (K 32)))
abbrev ap2:=(L (O (Q (S jSZ (V 7))) aVV))
abbrev aH0:=(O aHY (O (Q (S (D 7) (K 1))) (O (Q (D 4)) (O aJk (O (Q (D 6)) (Q (S (V 6) (K 2))))))))
abbrev bDL:=(A (S (S jSc (K 2)) (V 4)) jSd)
abbrev bka:=(L (O jSs (O (Q (A (S (V 3) (K 1)) jSd)) (Q bDL))))
abbrev aCf:=(A (V 5) Sl)
abbrev a0T:=(S aCf (V 9))
abbrev bfX:=(B 3 axT (B 4 ahr (B 5 atc jSn)))
abbrev aYh:=(O (Q (A (A (S (S (V 11) (V 8)) jST) (V 6)) (V 4))) (Q (A (A (S (C 2 11) jST) (V 4)) (V 0))))
abbrev jSq:=(S (M 3 OJ) jST)
abbrev aEt:=(O (Q (S Sr jSq)) (Q (S jSq (K 0))))
abbrev aFL:=(O (Q (S PT jSq)) (Q (S jSq Sr)))
abbrev aGV:=(O (Q (S (K 0) jSq)) (Q (S jSq (K 2))))
abbrev aEu:=(O (Q (S (K 2) jSq)) (Q (S jSq (K 4))))
abbrev bkb:=(B 9 aq1 jSj)
abbrev aYi:=(O (Q (S (K 0) UQ)) (Q (S UQ (K 1))))
abbrev bLU:=(O (Q (S (K 6) jSR)) (Q (S jSR (K 7))))
abbrev azB:=(O (Q (S (K 32) (V 7))) (Q (S (V 7) (K 48))))
abbrev bfY:=(O (Q (S (K 48) (V 7))) (Q (S (V 7) (K 64))))
abbrev bLV:=(O (Q (S (K 40) OJ)) (Q (S OJ (K 42))))
abbrev bfZ:=(O (Q (S (K 64) (V 7))) (Q (S (V 7) (K 80))))
abbrev bLW:=(O (Q (S (K 80) (V 7))) (Q (S (V 7) (K 96))))
abbrev bLX:=(O (Q (S (K 20) OJ)) (Q (S OJ (K 22))))
abbrev bLY:=(O (Q (S (K 4) jSR)) (Q (S jSR (K 5))))
abbrev bLZ:=(O (Q (S (N (K 15)) MP)) (Q (S MP (N (K 14)))))
abbrev bLK:=(O (Q (S (K 13) jSR)) (Q (S jSR (K 14))))
abbrev aGW:=(O (Q (S aiy jS1)) (Q (S jS1 Sr)))
abbrev bLL:=(O (Q (S (K 0) (V 1))) (Q (S (V 1) (K 1))))
abbrev aVW:=(B 4 aTY (B 6 aTW (B 7 jSn aiK)))
abbrev am5:=(L (Q (A UQ jSQ)))
abbrev aj8:=(L (Q (S (K 1) jSQ)))
abbrev bLM:=(B 19 (B 18 agL alE) (B 20 anl jSo))
abbrev bUI:=(S (S (S (V 9) (V 5)) Sl) (K 1))
abbrev cE6:=(S (A (A jSO (V 5)) Sl) (V 9))
abbrev bLN:=(O (Q a0T) (Q (A (A (S (S jSO (V 5)) Sl) (V 9)) (K 2))))
abbrev aSa:=(L (Q (S IW (A (A (S (S (S (A (A (S (C 55100 0) (C 54813 2)) (C 24900 3)) (C 20400 4)) (C 9100 5)) (C 4400 6)) (C 23200 7)) (C 11300 12)) (C 13600 18)))))
abbrev ON:=(S a0T Ol)
abbrev bkc:=(L (O (Q (S PT ON)) (Q (S ON (K 0)))))
abbrev jSy:=(S (S Sl (V 9)) jSQ)
abbrev anj:=(L (O (Q (S (K 0) ON)) (Q (S ON (K 4)))))
abbrev bpB:=(B 2 aYg (B 3 ahr jSn))
abbrev bLO:=(B 6 (B 5 jSj jSV) (B 7 am5 aj8))
abbrev axf:=(L (O (Q (D 7)) (Q (S (V 7) RK))))
abbrev bbw:=(S RK (C 8 19))
abbrev aEv:=(L (Q (A (A jSO Qx) Ol)))
abbrev ckF:=(B 4 bwW (B 6 (B 5 atc jSn) bfW))
abbrev aVX:=(B 10 jSh jSb)
abbrev bLP:=(O bfO (O (Q (D 11)) (Q (A (A (S jSO (V 11)) Qx) jSM))))
abbrev aSb:=(S (S (A (V 5) (V 11)) (V 7)) jSM)
abbrev bUS:=(O (Q (S Sr aSb)) (Q (S aSb (K 0))))
abbrev bL0:=(B 17 jSW (B 18 agL jSw))
abbrev bfP:=(Q (S RK jSZ))
abbrev aVY:=(O (Q (S RK (V 7))) (Q (S (V 7) ahD)))
abbrev azC:=(S (V 7) anZ)
abbrev bL1:=(O (Q (S (S (S (V 7) (V 5)) Sl) jSO)) (Q (S (S (A aCf jSO) (V 7)) alb)))
abbrev bL2:=(O (Q (S (S (S (A (V 7) alb) (V 5)) Sl) jSO)) (Q (S (S (A aCf jSO) (V 7)) (C 4 19))))
abbrev bpu:=(L (O (Q (S (K 6) jSq)) (Q (S jSq (K 8)))))
abbrev bpv:=(L (O (Q (S (K 4) jSq)) (Q (S jSq (K 6)))))
abbrev jSz:=(S (M 3 (S aCf Ol)) ahi)
abbrev aVZ:=(O (Q (S PT jSz)) (Q (S jSz (K 0))))
abbrev aYj:=(O (Q (S (K 0) jSz)) (Q (S jSz (K 4))))
abbrev bjT:=(L (O (Q (S ap3 jSz)) (Q (S jSz jSY))))
abbrev jS5:=(S (S (C 3 10) (C 3 13)) ahi)
abbrev aYk:=(O (Q (S PT jS5)) (Q (S jS5 Sr)))
abbrev a0U:=(O (Q (S (K 0) jS5)) (Q (S jS5 (K 2))))
abbrev bfJ:=(O (Q (S Sr jS5)) (Q (S jS5 (K 0))))
abbrev aYl:=(O (Q (S (K 4) jSz)) (Q (S jSz (K 8))))
abbrev awI:=(S (V 8) XG)
abbrev aEw:=(O (Q (S (K 0) awI)) (Q (S awI (K 2))))
abbrev bL3:=(O (Q (S (K 12) ON)) (Q (S ON jSZ)))
abbrev a0V:=(O (Q (S jSY jSz)) (Q (S jSz PT)))
abbrev aTZ:=(S (C 3 3) jST)
abbrev bjU:=(L (O (Q (S IW aTZ)) (Q (S aTZ (K 0)))))
abbrev aYm:=(O (Q (S ahT jS5)) (Q (S jS5 PT)))
abbrev bUT:=(O (Q (S (K 14) jSy)) (Q (S jSy jSZ)))
abbrev aT0:=(S (C 3 6) ahi)
abbrev bjV:=(L (O (Q (S IW aT0)) (Q (S aT0 (K 0)))))
abbrev aYn:=(O (Q (S (K 0) aT0)) (Q (S aT0 (K 1))))
abbrev bpw:=(L (O (Q (S (K 10) jSq)) (Q (S jSq (K 12)))))
abbrev bpx:=(L (O (Q (S (K 8) jSq)) (Q (S jSq (K 10)))))
abbrev bL4:=(O (Q (S (N (K 36)) jSz)) (Q (S jSz (N (K 32)))))
abbrev bpy:=(L (O (Q (S (K 12) jSq)) (Q (S jSq (K 14)))))
abbrev bDM:=(B 7 aiK (B 8 aq1 jSj))
abbrev bL5:=(B 6 bfX (B 9 bDM (B 11 (B 10 jSV jSb) (B 12 am5 aj8))))
abbrev aT1:=(L (Q (S IW (A (A (S (A (S (S (S (A (A (S (S (C 18302038941 0) (C 9437893904 1)) (C 15299719616 2)) (C 4718946952 3)) (C 8136035797 4)) (C 3417088845 5)) (C 3172846107 6)) (C 4718946952 7)) (C 241933251 8)) (C 241933251 14)) (C 4718946952 12)) (C 569129893 17)))))
abbrev ayK:=(O (Q (S Sr awI)) (Q (S awI (K 0))))
abbrev bpz:=(B 9 jSj jSV)
abbrev bL6:=(B 5 arq (B 7 aR2 bwV))
abbrev aEx:=(B 11 jSb am5)
abbrev bL7:=(B 13 azI (B 14 aj8 aoD))
abbrev bpL:=(L (O (Q (S RK (V 7))) (O (Q azC) (Q (S VW (V 7))))))
abbrev bpM:=(Q (A (S VW (V 7)) RK))
abbrev bL8:=(O (Q (S (K 0) (S (C 3 4) jST))) (Q (S (S (C 3 4) jST) (K 1))))
abbrev axW:=(S (V 3) ahD)
abbrev bUU:=(O (Q (S IW axW)) (Q (S axW (K 0))))
abbrev bL9:=(O (Q (S (K 0) azC)) (Q (S azC jSZ)))
abbrev bDN:=(O (Q (S (K 20) ON)) (Q (S ON (K 24))))
abbrev bwi:=(L (O (Q (S (K 0) aTZ)) (Q (S aTZ (K 1)))))
abbrev bDO:=(O (Q (S aiy MP)) (Q (S MP Sr)))
abbrev aYo:=(L (Q (S IW (A (S (S (S (A (A (S (C 46176 0) (C 48400 2)) (C 7900 3)) (C 32100 4)) (C 14381 5)) (C 6676 6)) (C 17719 7)) (C 17719 12)))))
abbrev jNB:=(B 52 (B 26 (B 13 (B 6 (B 3 (B 1 jSV (B 2 (L (Q (A (D 7) XG))) ajs)) (B 4 aoC (B 5 aEs (L (Q (A (D 11) XG)))))) (B 9 (B 7 asj (B 8 au4 akO)) (B 11 (B 10 jSW (L (Q (S aYp Ol)))) (B 12 (L (Q aQn)) axX)))) (B 19 (B 16 (B 14 atb (B 15 aKD azI)) (B 17 jSh (B 18 azD aoE))) (B 22 (B 20 (L (O (Q azH) (Q (A (S (A (S (D 1) (V 5)) jST) jSt) jS6)))) (B 21 (L (Q (A ayM Ol))) (L (Q (A azE alq))))) (B 24 (B 23 (L (Q (S ayN alq))) (L bkd)) (B 25 (L bpP) aMk))))) (B 39 (B 32 (B 29 (B 27 aR5 (B 28 (L (Q (A bkf (C 3 11)))) (L (O (Q (S (V 9) jSQ)) (Q (A (S PT (V 9)) jSQ)))))) (B 30 (L (Q (A (A (S (A (S (S (A (A (S (C 10 0) (C 6 1)) (C 3 3)) aix) (C 6 5)) (C 11 6)) (C 49 7)) (C 21 8)) jSl) (C 9 11)))) (B 31 (L (O (Q (D 14)) (O (Q aCe) (Q (S jSQ (K 1)))))) (L (Q (A (A (A (S (S (D 3) jSl) Qx) (V 5)) jSt) UQ)))))) (B 35 (B 33 (L (Q (S (S (S (A (A (V 3) Sl) jSM) (V 5)) jSQ) (V 9)))) (B 34 (L (Q aH1)) (L (O (Q (A (S (V 25) jSO) jSY)) (Q (S (S jSO (V 25)) (K 0))))))) (B 37 (B 36 (L (O (Q (S jSY bpQ)) (Q (S bpQ (K 0))))) (L (O (Q (S jSY bkg)) (Q (S bkg (K 0)))))) (B 38 (L (Q (S (K 4) jSa))) (L (Q (S (K 4) (V 24)))))))) (B 45 (B 42 (B 40 (L (Q (S (K 4) (V 25)))) (B 41 (L (O (Q (D 24)) (Q (S (V 24) (K 4))))) (L (Q (A aJq jSa))))) (B 43 (L bUG) (B 44 (L (Q bpR)) (L (O (Q (S (K 0) (A ai5 ahi))) (Q (S (A ai5 ahi) (K 4)))))))) (B 48 (B 46 (L (O (Q (S (K 0) bwj)) (Q (S bwj (K 8))))) (B 47 (L bkh) (L (Q (A aCd RK))))) (B 50 (B 49 (L (Q (A ayL (C 3 15)))) (L bki)) (B 51 (L (O jSs (O (Q a3V) (Q (S (S (D 2) UQ) jSQ))))) (L bpS))))))) (B 78 (B 65 (B 58 (B 55 (B 53 (L bkj) (B 54 (L bkk) (L (O asl (Q (D 18)))))) (B 56 (L bkl) (B 57 ayO (L bpT)))) (B 61 (B 59 (L bko) (B 60 (L aR6) (L (O an2 aHY)))) (B 63 (B 62 (L bkq) (L aAA)) (B 64 a0N (L (O (Q aQm) (O an2 (O aiq (Q (S aQn (K 1))))))))))) (B 71 (B 68 (B 66 (L azG) (B 67 apb akO)) (B 69 aMk (B 70 aR5 (L bpV)))) (B 74 (B 72 (L bkr) (B 73 (L bks) a0Y)) (B 76 (B 75 (L bku) (L (O (Q aYq) bkv))) (B 77 (L (Q (A (S (A (A (S (A (S (A (S (C 2 0) (C 2 1)) (C 1 2)) (C 1 3)) (C 1 4)) (C 1 6)) (C 8 7)) (C 2 9)) (C 1 10)) (C 1 22)))) (L (Q bkw))))))) (B 91 (B 84 (B 81 (B 79 (L (Q (A bkx (C 24 11)))) (B 80 (L (Q bky)) alR)) (B 82 apc (B 83 (L (Q (V 25))) (L (Q (S (K 4) (V 25))))))) (B 87 (B 85 (L (Q (A aJq jSa))) (B 86 (L bUG) (L (Q bpR)))) (B 89 (B 88 (L (T (A (A (A (S (A (S (A (S (C 118 0) (C 74 1)) (C 20 3)) (C 54 5)) (C 1392 7)) (C 1180 8)) (C 1888 9)) (C 1888 11)) (C 19 22)) (K 0))) (L bwk)) (B 90 (L bpW) (L aKH))))) (B 98 (B 94 (B 92 (L bwl) (B 93 (L bwm) aiV)) (B 96 (B 95 (L (O (Q (S (K 4) apy)) (Q (S apy (K 8))))) (L (O (Q (S Sr (S (S (V 1) (V 5)) (V 0)))) (Q (S (S (S (V 1) (V 5)) (V 0)) (K 0)))))) (B 97 (L (O (Q (S Sr (S jSg apx))) (Q (S (S jSg apx) (K 0))))) (L bpX)))) (B 101 (B 99 (L (O (Q (S jSY bpY)) (Q (S bpY (K 0))))) (B 100 (L bpZ) (L (O (Q (S Sr (S (V 0) VW))) (Q (S (S (V 0) VW) (K 0))))))) (B 103 (B 102 (L bp4) (L (O (Q (S PT (S jSP jSM))) (Q (S (S jSP jSM) (K 0)))))) (B 104 (L bp5) (L bpC))))))))
abbrev jNC:=(B 57 (B 28 (B 14 (B 7 (B 3 (B 1 aoC (B 2 asj au4)) (B 5 (B 4 akO jSW) (B 6 (L (Q (S aYp Ol))) (L (Q aQn))))) (B 10 (B 8 atb (B 9 aKD (L (O (Q (D 13)) (Q (D 9)))))) (B 12 (B 11 (L (O jSs bDh)) aoE) (B 13 (L (Q (A ayM Ol))) (L (Q (A azE alq))))))) (B 21 (B 17 (B 15 (L (Q (S ayN alq))) (B 16 (L bkd) aMk)) (B 19 (B 18 aR5 ayO) (B 20 (L (Q (A bkf (C 3 11)))) (L (O (Q (S (A (A PT (V 0)) jSd) VW)) (Q (A (S (D 0) jSd) VW))))))) (B 24 (B 22 (L (O (Q (A (S (K 0) jSQ) (V 9))) (Q (S anA (K 8))))) (B 23 avy (L (Q (A (D 7) XG))))) (B 26 (B 25 ajs axX) (B 27 azI jSh))))) (B 42 (B 35 (B 31 (B 29 azD (B 30 (L bkh) (L (Q (A aCd RK))))) (B 33 (B 32 (L (Q (A ayL (C 3 15)))) (L bki)) (B 34 (L bpS) (L bkj)))) (B 38 (B 36 (L bkk) (B 37 (L (O asl (Q (D 18)))) (L bkl))) (B 40 (B 39 (L aHX) (L bpT)) (B 41 (L bko) (L (O (Q (D 14)) (O (Q (D 13)) azF))))))) (B 49 (B 45 (B 43 (L bkq) (B 44 (L aKC) (L aAA))) (B 47 (B 46 a0N (L azG)) (B 48 apb jSV))) (B 53 (B 51 (B 50 akO (L bpP)) (B 52 aMk aR5)) (B 55 (B 54 (L bpV) (L bkr)) (B 56 (L bks) (L (O (Q azH) (Q (S (S (S (A jS6 jST) (V 5)) jSt) (V 1))))))))))) (B 85 (B 71 (B 64 (B 60 (B 58 (L bku) (B 59 (L (Q (S XG (V 11)))) (L (O (Q aYq) bkv)))) (B 62 (B 61 (L (Q (A (A (S (A (S (A (A (S (C 7 0) (C 9 2)) jSc) (C 3 4)) jSd) (C 24 7)) (C 8 8)) (C 1 10)) (C 2 11)))) (L (Q bkw))) (B 63 (L (Q (A bkx (C 24 11)))) (L (Q bky))))) (B 67 (B 65 (L (T (A (A (S (A (S (A (S (C 9 0) (C 12 2)) jSc) (C 12 4)) (C 8 5)) (C 12 6)) (C 40 7)) (C 144 11)) (K 0))) (B 66 (L (O (Q (S IW apd)) (Q (S apd (K 0))))) (L bpN))) (B 69 (B 68 (L bwk) (L (O (Q (S IW (S (V 2) (V 0)))) (Q (S (S (V 2) (V 0)) (K 0)))))) (B 70 (L (O (Q (S IW auD)) (Q (S auD (K 0))))) (L bp5))))) (B 78 (B 74 (B 72 (L bpW) (B 73 (L bwl) (L (O (Q (S PT (S anA jSM))) (Q (S (S anA jSM) (K 0))))))) (B 76 (B 75 (L aKG) (L bpD)) (B 77 (L (O (Q (S IW aKJ)) (Q (S aKJ (K 0))))) (L (O (Q (S IW bpE)) (Q (S bpE (K 0)))))))) (B 81 (B 79 (L bpZ) (B 80 (L (O (Q (S IW aMm)) (Q (S aMm (K 0))))) (L bpX))) (B 83 (B 82 (L (O (Q (S IW (S (V 4) jSM))) (Q (S (S (V 4) jSM) (K 0))))) (L (O (Q (S (K 0) aMl)) (Q (S aMl (K 4)))))) (B 84 (L bwm) (L (O a0O aJl))))))) (B 99 (B 92 (B 88 (B 86 (L (O (Q (S (K 0) apy)) (Q (S apy (K 4))))) (B 87 (L (O (Q (S jSY anA)) (Q (S anA (K 0))))) (L (O (Q (S (K 0) aMn)) (Q (S aMn (K 4))))))) (B 90 (B 89 (L (O (Q (S PT apy)) (Q (S apy (K 0))))) aYr) (B 91 (L (O (Q aKL) aYs)) (L (O (Q (S PT (S VW apx))) (Q (S (S VW apx) (K 0)))))))) (B 95 (B 93 (L (O (Q (S jSY (S ai5 aix))) (Q (S (S ai5 aix) PT)))) (B 94 (L (O (Q (S (K 0) auD)) (Q (S auD (K 1))))) (L bp4))) (B 97 (B 96 (L (O (Q (S (K 0) (S (C 2 0) (C 3 17)))) (Q (S (S (C 2 0) (C 3 17)) (K 4))))) (L (O (Q (S Sr (S jSk (C 3 0)))) (Q (S (S jSk (C 3 0)) (K 0)))))) (B 98 (L (O (Q (S PT bpF)) (Q (S bpF (K 0))))) (L (O (Q (S (K 0) (S jS0 (C 2 20)))) (Q (S (S jS0 (C 2 20)) (K 2))))))))) (B 106 (B 102 (B 100 (L (O (Q (S IW (A (V 0) jSr))) (Q (S (A (V 0) jSr) (K 0))))) (B 101 (L (O (Q (S PT bpG)) (Q (S bpG (K 0))))) (L (O (Q (S IW aiW)) (Q (S aiW (K 0))))))) (B 104 (B 103 (L (O (Q (S PT aMn)) (Q (S aMn (K 0))))) (L (O (Q (S PT ai5)) (Q (S ai5 (K 0)))))) (B 105 (L (O (Q (S PT (A (M 2 aKK) alq))) (Q (S (A (M 2 aKK) alq) (K 0))))) (L (O (Q (S IW (S (V 0) jSc))) (Q (S (S (V 0) jSc) (K 0)))))))) (B 110 (B 108 (B 107 (L (O (Q (S jSY (A jSP ank))) (Q (S (A jSP ank) (K 0))))) (L (O (Q (S IW (S (C 2 0) (C 3 3)))) (Q (S (S (C 2 0) (C 3 3)) (K 0)))))) (B 109 (L (O (Q (S Sr au0)) (Q (S au0 (K 0))))) (L bpC))) (B 112 (B 111 (L bpH) (L (O (Q (S Sr auD)) (Q (S auD IW))))) (B 113 (L (O (Q (S (K 8) apy)) (Q (S apy (K 12))))) (L (O (Q (S PT (A aKJ jSd))) (Q (S (A aKJ jSd) (K 0))))))))))))
abbrev jND:=(B 80 (B 40 (B 20 (B 10 (B 5 (B 2 (B 1 avy (L (Q (A (D 7) RK)))) (B 3 jS7 (B 4 aoC aEs))) (B 7 (B 6 (L (Q (V 3))) asj) (B 8 au4 (B 9 akO jS8)))) (B 15 (B 12 (B 11 (L (Q (S aMo VW))) (L (Q aKM))) (B 13 axX (B 14 atb aKD))) (B 17 (B 16 jSW ajj) (B 18 jSh (B 19 azD (L (O jSs bDh))))))) (B 30 (B 25 (B 22 (B 21 aoE (L (O (Q azH) (Q (A (S (A (S (D 1) (V 5)) jST) jS6) alq))))) (B 23 (L (Q (A ayL (C 3 17)))) (B 24 (L (Q (A ayM VW))) (L bpI)))) (B 27 (B 26 (L (Q (A azE alb))) (L (Q (S ayN alb)))) (B 28 (L bpJ) (B 29 (L bpK) (L (Q a0Z)))))) (B 35 (B 32 (B 31 (L bp6) (L bp7)) (B 33 aKN (B 34 (L (O aH2 (Q Qx))) (L bwu)))) (B 37 (B 36 (L (Q bwv)) ayO) (B 38 (L bp8) (B 39 (L (Q (A (A (S (A (S (S (A (A (S (S (C 10 0) (C 7 1)) (V 2)) (C 4 3)) (C 9 4)) (C 7 5)) jSd) (C 39 7)) (C 6 8)) (C 10 9)) (C 5 13)))) (L (Q bww)))))))) (B 60 (B 50 (B 45 (B 42 (B 41 (L (Q (A (A (S (A (S (A (A (S (C 11 0) (C 16 2)) (C 4 3)) (C 8 4)) jSd) (C 40 7)) (C 4 8)) (C 8 9)) (C 4 13)))) (L (Q bp9))) (B 43 alR (B 44 aOq (L (Q bqa))))) (B 47 (B 46 apc (L a00)) (B 48 (L (Q jSX)) (B 49 aMp (L (O (Q (S (V 9) Ol)) (Q (A (S Sr (V 9)) Ol)))))))) (B 55 (B 52 (B 51 (L aHX) (L (O jSs (Q (A IW (V 2)))))) (B 53 (L bqb) (B 54 (L (O (Q (D 4)) (Q (A IW (V 4))))) (L (O (Q (S (S PT (V 0)) jSd)) (Q (A (V 0) jSd))))))) (B 57 (B 56 (L (O (Q bqc) bqd)) (L bqe)) (B 58 (L (O bqf (Q bqg))) (B 59 (L (O (Q (S (K 2) (V 4))) (Q (A aiy (V 4))))) (L bqh)))))) (B 70 (B 65 (B 62 (B 61 (L (O (Q (S (A (S (A (S PT Sl) UQ) jSS) (V 24)) jSX)) (Q (A (S (A jSP jSS) (V 24)) jSX)))) (L (O (Q bqi) (Q bqj)))) (B 63 (L (O a7l (Q (A ahT (V 4))))) (B 64 (L (O (Q (A (S (K 8) (V 0)) jSd)) (Q (S (A ap3 (V 0)) jSd)))) (L (O (Q (A (S (K 4) (V 0)) jSc)) (Q (S (A jSY (V 0)) jSc))))))) (B 67 (B 66 (L (O (Q (S (A (S (S (A (A (S (C (-4) 9) Sl) UQ) jS3) jSS) (C 4 23)) (V 24)) jSX)) (Q (A (S (A (A (S (S (A (A PT (C 4 9)) Sl) UQ) jS3) jSS) (C 4 23)) (V 24)) jSX)))) (L bql)) (B 68 (L (O (Q (A (D 2) (K 1))) (Q (S (V 2) (K 2))))) (B 69 (L (O (Q (A (N jSP) (K 4))) aYs)) (L (O (Q (A (N (A aMq (C (-2) 19))) PT)) (Q (S (A aMq (C (-2) 19)) (K 0))))))))) (B 75 (B 72 (B 71 (L (O (Q (A (N (A aMq (C (-2) 22))) PT)) (Q (S (A aMq (C (-2) 22)) (K 0))))) (L (O apa (O (Q aCe) (Q (S Ol (K 1))))))) (B 73 (L (O (Q (A (N bqm) PT)) (Q (S bqm (K 0))))) (B 74 (L (O (Q (A (N bqn) PT)) (Q (S bqn (K 0))))) (L (O (Q (A (N aTT) PT)) (Q (S aTT (K 0)))))))) (B 77 (B 76 (L (O (Q (A (N aTT) (K 0))) (Q (S aTT (K 4))))) (L (Q aH1))) (B 78 (L aR6) (B 79 (L (O (Q aQm) (O an2 (O asl (Q (S aKM (K 1))))))) (L (O (Q (A (S (V 31) jSU) (K 4))) (Q (S (S jSU (V 31)) (K 8)))))))))))) (B 120 (B 100 (B 90 (B 85 (B 82 (B 81 (L (O (Q (S (K 0) bqo)) (Q (S bqo (K 4))))) (L (Q (S (K 2) (V 29))))) (B 83 (L (Q (S (K 2) (V 30)))) (B 84 (L (Q (S (K 2) (V 31)))) (L (O (Q (D 31)) (Q (S (V 31) (K 2)))))))) (B 87 (B 86 (L (Q (V 29))) (L (Q (V 30)))) (B 88 (L (Q (V 31))) (B 89 (L azG) (L (O (Q (S (K 1) (V 3))) (O (Q (S (V 3) (K 3))) (Q (D 6))))))))) (B 95 (B 92 (B 91 (L (O (Q (S aMo (C 3 17))) (P (Q (S (S (S (S (A (V 5) jS6) VW) (V 7)) (V 3)) jSl)) (Q (A (A (A (A (S (D 5) jS6) VW) (V 7)) (V 3)) jSl))))) (L bqp)) (B 93 (L (Q (A aCd jSO))) (B 94 bqq (L bDn)))) (B 97 (B 96 (L bwx) bwy) (B 98 (L bwA) (B 99 (L aKC) (L aAA)))))) (B 110 (B 105 (B 102 (B 101 (L (O aiq (Q (D 9)))) apb) (B 103 jSV (B 104 akO (L (Q a0Z))))) (B 107 (B 106 aKN (L (O a0M (Q jSM)))) (B 108 (L bwB) (B 109 (L (Q (S RK (V 11)))) (L (O aiq (Q (S (A (S (A (A (V 3) jS0) jS3) (V 7)) RK) VW)))))))) (B 115 (B 112 (B 111 (L (O (Q jSFJ) bDo)) (L (Q (A aQo jSa)))) (B 113 alR (B 114 aOq apc))) (B 117 (B 116 (L a00) (L (Q (V 25)))) (B 118 (L (Q (S (K 2) (V 25)))) (B 119 (L (Q jSX)) aMp)))))) (B 140 (B 130 (B 125 (B 122 (B 121 (L (T (A (A (S (A (S (S (A (A (S (C 23 0) (C 17 1)) (C 21 3)) (C 90 4)) (C 51 5)) (C 7 6)) (C 138 7)) (C 72 8)) (C 161 9)) (C 10 13)) (K 0))) (L (O (Q (S Sr (S (V 0) (C 2 22)))) (Q (S (S (V 0) (C 2 22)) (K 0)))))) (B 123 (L (O (Q (S Sr aTU)) (Q (S aTU (K 0))))) (B 124 (L (O (Q (S PT (S aMr jS3))) (Q (S (S aMr jS3) (K 0))))) (L (O (Q (S (K 0) alF)) (Q (S alF (K 4)))))))) (B 127 (B 126 (L (O (Q (S Sr aQp)) (Q (S aQp (K 0))))) (L (O (Q (S (K 0) aR7)) (Q (S aR7 (K 4)))))) (B 128 (L (O (Q (S (K 0) apz)) (Q (S apz (K 4))))) (B 129 (L aMs) (L (O (Q (S Sr (S (V 0) jS3))) (Q (S (S (V 0) jS3) (K 0))))))))) (B 135 (B 132 (B 131 (L (O (Q (S PT alF)) (Q (S alF (K 0))))) (L aTV)) (B 133 (L (O (Q (S PT aQp)) (Q (S aQp Sr)))) (B 134 (L (O (Q (S PT aMt)) (Q (S aMt (K 0))))) (L (O (Q (S PT (A (S jS3 Qx) jSX))) (Q (S (A (S jS3 Qx) jSX) (K 0)))))))) (B 137 (B 136 (L (O (Q (S (K 4) aR7)) (Q (S aR7 (K 8))))) (L (O (Q aMu) (Q (S jSX (K 2)))))) (B 138 (L (O (Q (S PT aTU)) (Q (S aTU Sr)))) (B 139 a02 (L (O (Q (S (K 4) apz)) (Q (S apz (K 8)))))))))) (B 150 (B 145 (B 142 (B 141 (L (O (Q (S (K 0) aMt)) (Q (S aMt (K 4))))) (L (O (Q (S (K 2) (S (V 0) (C 4 13)))) (Q (S (S (V 0) (C 4 13)) (K 4)))))) (B 143 (L (O (Q (S (K 8) apz)) (Q (S apz (K 12))))) (B 144 (L bwC) (L (O (Q (S Sr (S (C 2 22) (V 0)))) (Q (S (S (C 2 22) (V 0)) (K 0)))))))) (B 147 (B 146 (L (O (Q (S PT apz)) (Q (S apz (K 0))))) (L (O (Q (S (K 0) (S apx (M 3 ai5)))) (Q (S (S apx (M 3 ai5)) (K 4)))))) (B 148 (L aMj) (B 149 (L (O (Q (S jSY alF)) (Q (S alF PT)))) (L azJ))))) (B 155 (B 152 (B 151 aqZ (L (O (Q (S (K 0) (M 2 (S (V 0) Qx)))) (Q (S (M 2 (S (V 0) Qx)) (K 4)))))) (B 153 ag1 (B 154 (L bwD) (L (O (Q (S jSZ bwE)) (Q (S bwE (K 20)))))))) (B 157 (B 156 (L (O (Q (S (K 4) alF)) (Q (S alF (K 8))))) (L (O (Q (S (K 8) aDj)) (Q (S aDj (K 12)))))) (B 158 (L bwF) (B 159 (L (O (Q (S (K 8) alF)) (Q (S alF (K 12))))) (L aKG)))))))))
abbrev jNE:=(B 70 (B 35 (B 17 (B 8 (B 4 bDp (B 6 a04 (B 7 akz a3S))) (B 12 (B 10 (B 9 (L (Q auA)) (L (Q aMv))) (B 11 (L (Q (S (C 2 28) RK))) (L (Q (S (A RK (K 1)) (C 2 28)))))) (B 14 (B 13 (L (Q aGU)) atb) (B 15 (L a05) (B 16 (L a3X) (L a06)))))) (B 26 (B 21 (B 19 (B 18 aoD ajj) (B 20 aoE aHV)) (B 23 (B 22 (L (Q a3Y)) (L a07)) (B 24 (L bwG) (B 25 aDi (L a08))))) (B 30 (B 28 (B 27 a09 aJj) (B 29 a1a (L a1b))) (B 32 (B 31 a1c a1d) (B 33 apc (B 34 alR (L a1e))))))) (B 52 (B 43 (B 39 (B 37 (B 36 (L bbj) (L a7n)) (B 38 a3Z aoC)) (B 41 (B 40 (L (Q a7o)) aJo) (B 42 (L a7p) (L bbk)))) (B 47 (B 45 (B 44 (L a32) (L a33)) (B 46 (L aHW) (L a34))) (B 49 (B 48 (L aJn) (L aKF)) (B 50 a7q (B 51 (L bps) bpt))))) (B 61 (B 56 (B 54 (B 53 a36 jSh) (B 55 (L aJm) (L a7s))) (B 58 (B 57 (L (Q a37)) jSV) (B 59 apb (B 60 (L (Q aBt)) (L (Q amT)))))) (B 65 (B 63 (B 62 (L a38) (L a39)) (B 64 (L (Q (S (K 8) (V 27)))) (L (Q (V 27))))) (B 67 (B 66 (L bDr) (L (Q a4a))) (B 68 (L (Q a4b)) (B 69 (L (Q (A (A (A (A (S (A (S (A (S (S (A (A (S (S (C 15 0) (C 8 1)) (C 11 2)) (V 3)) (C 13 4)) (V 5)) (V 6)) (C 66 7)) (C 21 8)) (C 11 25)) (C 6 10)) (C 38 11)) (C 2 12)) (C 7 29)) jSX))) (L (Q a4c))))))))) (B 105 (B 87 (B 78 (B 74 (B 72 (B 71 (L a4d) (L (Q (V 30)))) (B 73 (L a4e) (L a7t))) (B 76 (B 75 (L (O (Q (A (A (V 29) jSO) (K 1))) (Q bwK))) (L (Q (S IW (A (A (A (A (S (A (A (S (A (A (A (S (S (C 98 0) (C 35 1)) (C 113 2)) (C 45 3)) (C 56 4)) (C 25 5)) (C 45 6)) (C 392 7)) (C 106 25)) (C 59 10)) (C 42 11)) (C 28 12)) (C 60 29)) (C 9 26)))))) (B 77 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) (K 8))))) (L (O (Q aKL) aYs))))) (B 82 (B 80 (B 79 (L a7f) (L aMs)) (B 81 (L aR8) (L (O (Q aMu) (Q (S jSX jSZ)))))) (B 84 (B 83 bbh a7g) (B 85 (L (O (Q (S Sr ahJ)) (Q (S ahJ (K 0))))) (B 86 (L (O (Q (S IW jSM)) (Q (S jSM (K 0))))) ala))))) (B 96 (B 91 (B 89 (B 88 (L bpH) (L bwL)) (B 90 (L azJ) (L bDs))) (B 93 (B 92 (L aMj) aif) (B 94 jSf (B 95 (L bwM) (L ayJ))))) (B 100 (B 98 (B 97 (L (O (Q (S (K 0) VW)) (Q (S VW (K 1))))) ahB) (B 99 (L bwN) (L bwO))) (B 102 (B 101 (L a7h) (L (O (Q (S IW (V 0))) (Q (S (V 0) (K 0)))))) (B 103 (L bwP) (B 104 (L (O (Q (S (K 0) aMw)) (Q (S aMw (K 1))))) a7i)))))) (B 122 (B 113 (B 109 (B 107 (B 106 (L (O (Q (S (K 0) (A (C 2 12) ahD))) (Q (S (A (C 2 12) ahD) (K 1))))) (L (O (Q (S (K 0) (A RK UQ))) (Q (S (A RK UQ) (K 1)))))) (B 108 (L (O (Q (S jSY jSP)) bfM)) jSi)) (B 111 (B 110 (L (O (Q (S aok jSX)) (Q (S jSX (K 0))))) (L bfN)) (B 112 a7j (L bUH)))) (B 117 (B 115 (B 114 (L bDt) (L bwn)) (B 116 a7k (L (O (Q (S (K 2) amT)) (Q (S amT (K 4))))))) (B 119 (B 118 (L aKH) jSm) (B 120 (L (O (Q (S PT aiW)) (Q (S aiW Sr)))) (B 121 (L (O (Q (S aiy awG)) (Q (S awG Sr)))) (L (O (Q (S ahT aiW)) (Q (S aiW PT))))))))) (B 131 (B 126 (B 124 (B 123 (L bDl) (L (O (Q (S Sr Sl)) (Q (S Sl IW))))) (B 125 (L aTV) bjS)) (B 128 (B 127 (L aJp) (L bwo)) (B 129 (L (O (Q (S (K 1) awF)) (Q (S awF (K 2))))) (B 130 (L (O (Q (S (K 1) aMw)) (Q (S aMw (K 2))))) (L (O aBr (O apa (O (Q (S (K 2) atQ)) (Q (S atQ (K 4))))))))))) (B 135 (B 133 (B 132 (L aR9) (L (O (Q (S (K 0) aMv)) (Q (S aMv (K 2)))))) (B 134 (L (O (Q (S Sr (A jSg jSl))) (Q (S (A jSg jSl) IW)))) bbl)) (B 137 (B 136 (L (O (Q (S IW awF)) (Q (S awF (K 0))))) (L (O (Q (S (K 2) ahJ)) (Q (S ahJ (K 4)))))) (B 138 (L (O (Q (S (K 4) ahJ)) (Q (S ahJ (K 6))))) (B 139 (L (O (Q (S (K 4) jSg)) (Q (S jSg (K 6))))) (L bwp)))))))))
abbrev jNF:=(B 73 (B 36 (B 18 (B 9 (B 4 bDp (B 6 a04 bDm)) (B 13 bwq (B 15 (B 14 (L a05) (L a3X)) (B 16 (L a06) (B 17 aoD ajj))))) (B 27 (B 22 (B 20 (B 19 aoE aHV) (B 21 (L (Q a3Y)) (L a07))) (B 24 (B 23 aDi (L a08)) (B 25 a09 (B 26 aJj a1a)))) (B 31 (B 29 (B 28 (L a1b) a1c) (B 30 a1d apc)) (B 33 (B 32 alR (L a1e)) (B 34 (L bbj) (B 35 (L a7n) a3Z)))))) (B 54 (B 45 (B 40 (B 38 (B 37 aoC (L (Q a7o))) (B 39 aJo (L a7p))) (B 42 (B 41 (L bbk) (L a32)) (B 43 (L a33) (B 44 (L aHW) (L a34))))) (B 49 (B 47 (B 46 (L aJn) (L aKF)) (B 48 a7q (L bps))) (B 51 (B 50 bpt a36) (B 52 jSh (B 53 (L aJm) (L a7s)))))) (B 63 (B 58 (B 56 (B 55 (L (Q a37)) jSV) (B 57 apb (L (O an2 (O (Q (A IW (V 3))) (Q b7s)))))) (B 60 (B 59 (L (O an2 (O apa (Q b7s)))) (L (Q aBt))) (B 61 (L (Q amT)) (B 62 (L a38) (L a39))))) (B 68 (B 65 (B 64 (L (Q (S jSZ (V 27)))) (L bDr)) (B 66 (L (Q a4a)) (B 67 (L (Q a4b)) (L (O an2 (O (Q (D 3)) (O a0P (O (Q (A (V 0) (K 1))) (O (Q (S (D 0) (K 3))) (Q Sl)))))))))) (B 70 (B 69 (L (Q bwr)) (L (Q a4c))) (B 71 (L a4d) (B 72 (L (Q (V 30))) (L a4e)))))))) (B 109 (B 91 (B 82 (B 77 (B 75 (B 74 (L a7t) (L (Q (S IW (A (A (A (S (A (S (A (S (S (A (A (S (S (C 104 0) (C 25 1)) (C 89 2)) (C 25 3)) (C 49 4)) (C 19 5)) (C 25 6)) (C 351 7)) (C 32 8)) (C 11 25)) jSr) (C 8 12)) (C 6 29)) (C 4 26)))))) (B 76 (L (O (Q (S (K 0) (V 27))) (Q (S (V 27) jSZ)))) (L (O (Q (N jSg)) (Q (S jSg (K 2))))))) (B 79 (B 78 (L a7f) aif) (B 80 (L (O a7m a7r)) (B 81 (L aMs) (L (O (Q aKL) (Q (S jSP jSZ)))))))) (B 86 (B 84 (B 83 (L ayJ) jSm) (B 85 bbh (L aTV))) (B 88 (B 87 (L aJp) a7i) (B 89 (L (O (Q (S (K 0) (V 29))) (Q (S (V 29) (K 1))))) (B 90 (L bwO) a7k))))) (B 100 (B 95 (B 93 (B 92 ahB a7j) (B 94 (L (O (Q (S (K 0) amT)) (Q (S amT (K 2))))) (L bwo))) (B 97 (B 96 (L bwP) (L b7t)) (B 98 (L bfN) (B 99 (L bDs) (L azJ))))) (B 104 (B 102 (B 101 a7g (L bwL)) (B 103 (L (O (Q (S (N (K 32)) jSX)) (Q (S jSX (K 0))))) (L bwt))) (B 106 (B 105 (L (O (Q (S (K 4) jSa)) (Q (S jSa (K 6))))) (L (O (Q aMu) (Q (S jSX (K 1)))))) (B 107 (L (O (Q (S Sr ahU)) (Q (S ahU IW)))) (B 108 (L (O (Q (S an3 aiW)) (Q (S aiW jSY)))) (L (O aBr (O apa (O (Q (S (K 20) atQ)) (Q (S atQ (K 22))))))))))))) (B 127 (B 118 (B 113 (B 111 (B 110 (L (O (Q (S (K 20) ahJ)) (Q (S ahJ (K 22))))) (L (O (Q (S (K 22) ahJ)) (Q (S ahJ (K 24)))))) (B 112 (L bwn) (L (O (Q aMu) (Q (S jSX (K 32))))))) (B 115 (B 114 (L (O (Q (S (K 14) jSa)) (Q (S jSa jSZ)))) (L (O (Q (S (K 32) jSX)) (Q (S jSX (K 64)))))) (B 116 (L bUH) (B 117 (L bDt) (L (O (Q (S (K 2) aQr)) (Q (S aQr (K 3))))))))) (B 122 (B 120 (B 119 (L (O (Q (S ap3 aiW)) (Q (S aiW an3)))) (L (O (Q (S (K 6) (V 4))) (Q (S (V 4) (K 7)))))) (B 121 bjS (L (O (Q (S (K 1) (V 4))) aJk)))) (B 124 (B 123 bbl (L (O (Q (S (N (K 5)) awG)) (Q (S awG PT))))) (B 125 (L bwQ) (B 126 (L bDu) (L (O (Q (S (K 2) (V 4))) (Q (S (V 4) (K 3)))))))))) (B 136 (B 131 (B 129 (B 128 (L aR9) a02) (B 130 bbm (L (O (Q (S (K 4) (V 4))) (Q (S (V 4) (K 5))))))) (B 133 (B 132 (L axP) (L (O a7l (Q (S (V 4) (K 6)))))) (B 134 (L bwR) (B 135 (L (O (Q (S PT ahU)) (Q (S ahU aiy)))) (L (O (Q (S (K 3) aQr)) (Q (S aQr (K 4))))))))) (B 141 (B 138 (B 137 (L (O (Q (S (K 3) ahU)) (Q (S ahU (K 4))))) (L bDl)) (B 139 (L (O (Q (S (K 3) ap4)) (Q (S ap4 (K 4))))) (B 140 (L a7h) ala))) (B 143 (B 142 (L bpO) aYr) (B 144 (L (O (Q (S jSZ ahJ)) (Q (S ahJ (K 18))))) (B 145 (L (O (Q (S (N (K 32)) jSP)) (Q (S jSP aok)))) (L bwS)))))))))
abbrev jNG:=(B 55 (B 27 (B 13 (B 6 (B 3 (B 1 avy (B 2 (L a03) agL)) (B 4 asj a04)) (B 9 bDm bwq)) (B 20 (B 16 (B 14 (L a05) (B 15 (L a3X) (L a06))) (B 18 (B 17 aoD ajj) (B 19 aoE aHV))) (B 23 (B 21 (L (Q a3Y)) (B 22 (L a07) (L bwG))) (B 25 (B 24 aDi (L a08)) (B 26 a09 aJj))))) (B 41 (B 34 (B 30 (B 28 a1a (B 29 (L a1b) a1c)) (B 32 (B 31 a1d apc) (B 33 alR (L a1e)))) (B 37 (B 35 (L bbj) (B 36 (L a7n) a3Z)) (B 39 (B 38 aoC (L (Q a7o))) (B 40 aJo (L a7p))))) (B 48 (B 44 (B 42 (L bbk) (B 43 (L a32) (L a33))) (B 46 (B 45 (L aHW) (L a34)) (B 47 (L aJn) (L aKF)))) (B 51 (B 49 a7q (B 50 (L bps) bpt)) (B 53 (B 52 a36 jSh) (B 54 (L aJm) (L a7s))))))) (B 82 (B 68 (B 61 (B 58 (B 56 (L (Q a37)) (B 57 jSV apb)) (B 59 (L (Q aBt)) (B 60 (L (Q amT)) (L a38)))) (B 64 (B 62 (L a39) (B 63 (L (Q a4a)) (L (Q a4b)))) (B 66 (B 65 (L (Q bwr)) (L (Q a4c))) (B 67 (L a4d) (L a4e))))) (B 75 (B 71 (B 69 (L a7t) (B 70 (L (Q (S IW (A (A (S (A (A (S (A (A (A (S (S (C 14 0) (C 5 1)) (C 19 2)) (C 7 3)) (C 6 4)) (C 3 5)) (C 7 6)) (C 49 7)) (C 12 25)) (C 8 10)) (C 6 11)) (C 8 29))))) (L (O (Q (S (N (K 32)) jSP)) bfM)))) (B 73 (B 72 (L (O (Q aKL) (Q (S jSP (K 32))))) (L a7f)) (B 74 a7g (L aMs)))) (B 78 (B 76 (L (O (Q (S (K 0) (S aHU anZ))) (Q (S (S aHU anZ) (K 1))))) (B 77 (L aTV) ala)) (B 80 (B 79 (L b7t) jSi) (B 81 (L a7h) (L aRZ)))))) (B 96 (B 89 (B 85 (B 83 (L (O (Q (S (K 0) aOt)) (Q (S aOt (K 1))))) (B 84 jSm aYr)) (B 87 (B 86 (L bwN) a7j) (B 88 (L bfN) ahB))) (B 92 (B 90 aqZ (B 91 aif (L (O (Q (S (N (K 22)) aiW)) (Q (S aiW aAz)))))) (B 94 (B 93 bbh (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 64)))))) (B 95 (L (O (Q (S IW (V 5))) (Q (S (V 5) (K 0))))) (L (O (Q (S (K 8) jSa)) (Q (S jSa (K 10))))))))) (B 103 (B 99 (B 97 (L bwt) (B 98 (L (O (Q (S an3 Sl)) (Q (S Sl (N (K 9)))))) (L (O (Q (S (K 9) ap4)) (Q (S ap4 (K 10))))))) (B 101 (B 100 a7i (L (O (Q (S (K 20) amT)) (Q (S amT (K 22)))))) (B 102 (L aKH) (L bwM)))) (B 106 (B 104 (L aKG) (B 105 a7k (L aJp))) (B 108 (B 107 bjS (L (O (Q (S (K 0) Sl)) aBs))) (B 109 (L azJ) (L bwp))))))))
abbrev jNH:=(B 62 (B 31 (B 15 (B 7 (B 3 (B 1 avy (B 2 jSV (L (Q (A (D 7) RK))))) (B 5 (B 4 jS7 aoC) (B 6 aEs (L (Q (V 3)))))) (B 11 (B 9 (B 8 asj au4) (B 10 akO jS8)) (B 13 (B 12 (L (Q (S aMo VW))) (L (Q aKM))) (B 14 axX atb)))) (B 23 (B 19 (B 17 (B 16 aKD jSW) (B 18 jSh azD)) (B 21 (B 20 aoE (L (Q (A ayL (C 3 17))))) (B 22 (L (O (Q (S aMo (C 3 17))) (P (Q (A (S a3T jS6) VW)) (Q (S (A a0W jS6) VW))))) (L (O jSs (O (Q a3V) (Q (S (S (D 2) UQ) Ol)))))))) (B 27 (B 25 (B 24 (L bpI) (L (Q (A azE alb)))) (B 26 (L (Q (S ayN alb))) (L bpJ))) (B 29 (B 28 (L bpK) (L bp7)) (B 30 aKN (L (O a0M (Q jSM)))))))) (B 46 (B 38 (B 34 (B 32 (L (Q bwv)) (B 33 ayO (L bp8))) (B 36 (B 35 (L (Q bww)) (L (Q bp9))) (B 37 aOq (L (Q bqa))))) (B 42 (B 40 (B 39 aMp (L (Q (S (K 2) (V 27))))) (B 41 (L (O (Q (D 20)) (Q (A Sr jSM)))) (L aHX))) (B 44 (B 43 (L (O (Q (A (D 19) jSX)) (Q (S (A PT Qx) jSX)))) (L (O (Q (A (S PT (V 0)) jSd)) (Q ai5)))) (B 45 (L bqb) (L (O (Q (D 23)) (Q (A Sr jSa)))))))) (B 54 (B 50 (B 48 (B 47 (L (O (Q bqc) bqd)) (L bqe)) (B 49 (L (O bqf (Q bqg))) (L bqh))) (B 52 (B 51 (L (O (Q (D 26)) (Q (A Sr jSX)))) (L (O (Q (S jSY jSr)) (Q (A (K 4) jSr))))) (B 53 (L (O (Q (A (A (S PT Sl) UQ) (C 2 22))) (Q (S jSP (C 2 22))))) (L (O (Q bqi) (Q bqj)))))) (B 58 (B 56 (B 55 (L (O (Q (A (S (K 4) (C 5 10)) UQ)) (Q (S (A jSY (C 5 10)) UQ)))) (L (O (Q (S (S (K 8) (V 0)) jSd)) (Q (A (A ap3 (V 0)) jSd))))) (B 57 (L (O (Q (A (S (S (A (S (K 4) (C 4 9)) jS3) Qx) (C 4 23)) jSX)) (Q (S (A (A (S (A jSY (C 4 9)) jS3) Qx) (C 4 23)) jSX)))) (L bql))) (B 60 (B 59 (L (O (Q aOr) (O asl (O (Q (S aOo (K 6))) (Q (S (K 4) aOo)))))) (L (O (Q aOr) (O asl (O (Q (S aOo (K 8))) (Q (S (K 6) aOo))))))) (B 61 bwy (L (O (Q aCe) azF)))))))) (B 93 (B 77 (B 69 (B 65 (B 63 (L (Q aH1)) (B 64 (L (Q (A (S (A aQo jSU) Qx) jSX))) (L (Q (A (S (A aQo jSU) jSM) (V 27)))))) (B 67 (B 66 (L azG) (L (Q (A (A (A (S (A (S (S (A (A (S (C 2 0) (C 3 2)) jSc) (C 6 4)) jSk) jSd) (C 13 7)) (C 4 8)) (C 2 9)) (C 3 11)) jSQ)))) (B 68 ajj (L bqp)))) (B 73 (B 71 (B 70 (L (Q (A aCd jSO))) (L (Q (A ayM VW)))) (B 72 (L bp6) bqq)) (B 75 (B 74 (L bDn) (L bwx)) (B 76 (L bwA) (L aKC))))) (B 85 (B 81 (B 79 (B 78 (L aAA) (L (O aiq (Q (D 9))))) (B 80 apb jSV)) (B 83 (B 82 akO (L (Q a0Z))) (B 84 aKN (L (O aH2 (Q Qx)))))) (B 89 (B 87 (B 86 (L bwu) a0Y) (B 88 (L (O (Q azH) (Q (S (S (S (A alq jST) (V 5)) jS6) (V 1))))) (L bwB))) (B 91 (B 90 (L (Q (S RK (V 11)))) (L (O (Q jSFJ) bDo))) (B 92 (L (Q (A (A (A (S (A (S (A (A (S (S (C 5 0) (C 2 1)) (C 6 2)) (C 4 3)) (C 7 4)) (C 4 6)) (C 21 7)) (C 1 8)) (C 14 9)) (C 6 11)) (C 7 13)))) (L (Q (A (A (S (A (S (S (A (A (S (S (C 59 0) (C 42 1)) (C 15 2)) (C 20 3)) (C 34 4)) (C 17 5)) (C 5 6)) (C 244 7)) (C 42 8)) (C 52 9)) (C 26 13))))))))) (B 109 (B 101 (B 97 (B 95 (B 94 (L (Q (A aQo jSa))) alR) (B 96 aOq apc)) (B 99 (B 98 (L a00) (L (Q jSX))) (B 100 aMp (L (T (A (A (A (S (A (A (A (S (C 25 0) (C 50 2)) (C 23 3)) (C 42 4)) (C 4 5)) (C 23 6)) (C 100 7)) (C 74 9)) (C 37 13)) (K 0)))))) (B 105 (B 103 (B 102 (L (O (Q (S (K 2) apd)) (Q (S apd (K 3))))) (L bwQ)) (B 104 (L bwC) (L (O (Q (S (K 32) jSP)) (Q (S jSP (K 36))))))) (B 107 (B 106 bbl (L (O (Q (S jSZ aMr)) (Q (S aMr (K 20)))))) (B 108 (L (O (Q (S (K 20) au1)) (Q (S au1 (K 24))))) (L (O (Q (S (K 28) jSP)) (Q (S jSP (K 32))))))))) (B 117 (B 113 (B 111 (B 110 (L aKH) (L bpD)) (B 112 ag1 (L (O (Q (S (K 8) au1)) (Q (S au1 (K 12))))))) (B 115 (B 114 (L (O (Q (S (K 0) (V 24))) (Q (S (V 24) (K 2))))) (L bwD)) (B 116 (L (O (Q (S (K 0) au0)) (Q (S au0 (K 1))))) a02))) (B 121 (B 119 (B 118 (L (O (Q (S (K 0) apd)) (Q (S apd (K 1))))) (L azJ)) (B 120 (L aMj) (L (O (Q (S (K 4) jSQ)) (Q (S jSQ (K 5))))))) (B 123 (B 122 (L bwF) (L bwS)) (B 124 (L (O (Q (S (K 24) jSP)) (Q (S jSP (K 28))))) (L (O (Q (S (N (K 7)) Sl)) (Q (S Sl ahT)))))))))))
abbrev jNI:=(B 12 (B 6 (B 3 aHZ bDv) (B 9 (B 7 jSj (B 8 jSV jSb)) (B 10 jS4 (B 11 jS2 akA)))) (B 18 (B 15 (B 13 alE (B 14 anl (L bjX))) (B 16 jSo (B 17 (L (O jSs bLQ)) akL))) (B 21 (B 19 avu (B 20 aOp jSp)) (B 22 (L axQ) (B 23 bbp jS9)))))
abbrev jNJ:=(B 7 (B 3 aHZ (B 5 a7u (B 6 jSV jSb))) (B 11 (B 9 a7v (B 10 akA anB)) (B 13 (B 12 akn (L aR0)) (B 14 avu aOp))))
abbrev jNK:=(B 20 (B 10 (B 5 arq (B 7 (B 6 jSn aiK) bwV)) (B 15 (B 12 (B 11 aie aoA) (B 13 jSW bfQ)) (B 17 (B 16 aiU ahh) (B 18 jSb (B 19 akA anB))))) (B 30 (B 25 (B 22 (B 21 jSe ako) (B 23 ap0 (B 24 jSo avu))) (B 27 (B 26 aOp jS9) (B 28 (L axR) (B 29 ahB (L aBu))))) (B 35 (B 32 (B 31 ag1 jSp) (B 33 aif (B 34 aoB ala))) (B 37 (B 36 jSf agS) (B 38 arR (B 39 jSi auB))))))
abbrev jNL:=(B 31 (B 15 (B 7 (B 3 axT (B 5 (B 4 ajj ahr) aR2)) (B 11 (B 9 a7x (B 10 jSh jSW)) (B 13 (B 12 akz jS7) (B 14 aiU ahh)))) (B 23 (B 19 (B 17 (B 16 jSb jS4) (B 18 jS2 jS8)) (B 21 (B 20 akA (L bbr)) (B 22 anB jSe))) (B 27 (B 25 (B 24 jSv akp) (B 26 akM alp)) (B 29 (B 28 ak8 aOp) (B 30 bbs akN))))) (B 46 (B 38 (B 34 (B 32 ajS (B 33 jSi (L axP))) (B 36 (B 35 (L aR3) bbt) (B 37 (L aBv) (L axR)))) (B 42 (B 40 (B 39 ahB aiV) (B 41 bfR agS)) (B 44 (B 43 jSf jSm) (B 45 amq ai4)))) (B 54 (B 50 (B 48 (B 47 bbu amr) (B 49 (L axU) auC)) (B 52 (B 51 au3 (L aR4)) (B 53 (L aTS) (L axQ)))) (B 58 (B 56 (B 55 bbv bfS) (B 57 jSBs bjY)) (B 60 (B 59 bjZ bfT) (B 61 (L bDx) bfU))))))
abbrev jNQ:=(B 22 (B 11 (B 5 arq (B 8 (B 6 atc (B 7 jSn aiK)) (B 9 aq1 bj5))) (B 16 (B 13 (B 12 jSh aie) (B 14 aoA (B 15 jSW jS7))) (B 19 (B 17 aiU (B 18 ahh jSb)) (B 20 jS4 (B 21 jS2 akA))))) (B 33 (B 27 (B 24 (B 23 alE anl) (B 25 (L bjX) (B 26 jSo asH))) (B 30 (B 28 akL (B 29 ani apP)) (B 31 avx (B 32 awb aQs)))) (B 38 (B 35 (B 34 (L axQ) bbp) (B 36 jSp (B 37 aoB (L bDC)))) (B 41 (B 39 aBo (B 40 jS9 axS)) (B 42 (L (O (Q (S (K 0) (V 9))) (Q (S (V 9) (K 8))))) (B 43 jSm bj6))))))
abbrev jNR:=(B 15 (B 7 (B 3 axT (B 5 bpA (B 6 jSj jSV))) (B 11 (B 9 (B 8 jSh aie) (B 10 jSW jS7)) bDD)) (B 23 (B 19 (B 17 (B 16 jS2 akA) (B 18 anB jSe)) (B 21 (B 20 akn (L (O bjW (Q (S (S (A jST (V 8)) (V 6)) (V 4)))))) (B 22 auz ani))) (B 27 (B 25 (B 24 avx awb) (B 26 aQs ag1)) (B 29 (B 28 axS (L (O (Q (S (K 1) jSQ)) (Q (S jSQ (K 2)))))) (B 30 (L aBv) bj1)))))
abbrev jNS:=(B 16 (B 8 (B 4 bwW (B 6 (B 5 jSn aiK) (B 7 jSj jSV))) (B 12 (B 10 (B 9 jSh aie) (B 11 jSW jS7)) (B 14 (B 13 aiU ahh) (B 15 jSb akA)))) (B 24 (B 20 (B 18 (B 17 anB jSe) (B 19 ako anz)) (B 22 (B 21 ap0 jSo) (B 23 ani apP))) (B 28 (B 26 (B 25 awb aQs) (B 27 jSp aoB)) (B 30 (B 29 aBo axS) (B 31 agS (B 32 jS9 ala))))))
abbrev jNT:=(B 53 (B 26 (B 13 (B 6 aDl (B 9 aTX (B 11 a69 (B 12 aoA jSW)))) (B 19 (B 16 (B 14 akz bfV) (B 17 ahh (B 18 jSb jS4))) (B 22 (B 20 jS2 (B 21 jS8 akA)) (B 24 (B 23 (L bbr) anB) (B 25 jSe jSv))))) (B 39 (B 32 (B 29 (B 27 akp (B 28 akM alp)) (B 30 ak8 (B 31 aoj ani))) (B 35 (B 33 apP (B 34 avx awb)) (B 37 (B 36 aQs bbs) (B 38 ajS (L (O bbo (Q aMi))))))) (B 46 (B 42 (B 40 (L bj2) (B 41 akN jSi)) (B 44 (B 43 (L bDE) (L (O (Q (S Ol (K 4))) (O (Q (S (K 2) Ol)) aQt)))) (B 45 jSf aiV))) (B 49 (B 47 aif (B 48 agS (L bLT))) (B 51 (B 50 (L aRZ) amq) (B 52 (L bDz) ag1)))))) (B 80 (B 66 (B 59 (B 56 (B 54 bfR (B 55 (L axU) (L axP))) (B 57 amr (B 58 (L aR4) aBo))) (B 62 (B 60 axS (B 61 jSm (L aR3))) (B 64 (B 63 (L aBv) bbm) (B 65 auC (L bDe))))) (B 73 (B 69 (B 67 au3 (B 68 ai4 (L axV))) (B 71 (B 70 (L bDA) bbt) (B 72 aqZ (L aBu)))) (B 76 (B 74 (L aVU) (B 75 (L axQ) bjY)) (B 78 (B 77 (L bj7) (L bDf)) (B 79 (L (O (Q (S Ol (K 6))) (O (Q (S (K 4) Ol)) aQt))) (L bDF)))))) (B 93 (B 86 (B 83 (B 81 (L bwR) (B 82 bfS (L bUD))) (B 84 (L bDu) (B 85 (L bLS) (L (O (Q (S (K 10) XG)) (Q (S XG (K 11)))))))) (B 89 (B 87 (L (O (Q (S an3 Qx)) (Q (S Qx jSY)))) (B 88 (L (O (Q (S Ol (K 10))) (O (Q (S (K 8) Ol)) aQt))) bfT)) (B 91 (B 90 bbv (L bj8)) (B 92 (L bDG) (L bDH))))) (B 100 (B 96 (B 94 (L bDB) (B 95 (L (O (Q (S (N (K 14)) Qx)) (Q (S Qx ap3)))) (L bDI))) (B 98 (B 97 (L (O (Q (S (K 8) XG)) (Q (S XG (K 9))))) (L (O (Q (S (K 13) XG)) (Q (S XG (K 14)))))) (B 99 (L (O (Q (S ap3 Qx)) (Q (S Qx an3)))) bj9))) (B 103 (B 101 (L bDJ) (B 102 (L aR9) (L a7a))) (B 105 (B 104 (L aBw) (L bLR)) (B 106 (L bDK) bfU)))))))
abbrev jNU:=(B 10 (B 5 (B 2 aYg (B 3 ahr (B 4 jSn aiK))) (B 7 (B 6 aq1 jSj) (B 8 jSV (B 9 jSb jS4)))) (B 15 (B 12 (B 11 jS2 apw) (B 13 alE (B 14 anl jSo))) (B 17 (B 16 (L (O jSs bLQ)) akL) (B 18 avu (B 19 aQu jSp)))))
abbrev jNV:=(B 6 (B 3 aHZ (B 4 jSn (B 5 jSj jSV))) (B 9 (B 7 jSb a7v) (B 11 (B 10 jSw akn) (B 12 avu aQu))))
abbrev jNW:=(B 19 (B 9 (B 4 aTY (B 6 (B 5 ahr jSn) bfW)) (B 14 (B 11 a69 (B 12 aoA (B 13 jSW akz))) (B 16 bfV (B 17 ahh (B 18 jSb jSw))))) (B 29 (B 24 (B 21 (B 20 ako ap0) (B 22 jSo (B 23 avu aQu))) (B 26 (B 25 jS9 (L axR)) (B 27 ahB (B 28 jSp (L aBu))))) (B 34 (B 31 (B 30 ag1 aif) (B 32 aoB (B 33 (L aDm) jSf))) (B 36 (B 35 ala agS) (B 37 arR (B 38 jSi auB))))))
abbrev jNX:=(B 12 (B 6 (B 3 (B 1 asm (B 2 aq0 ajj)) (B 4 ahr (B 5 jSn jSj))) (B 9 (B 7 jSV a7v) (B 10 jSw (B 11 akp akM)))) (B 18 (B 15 (B 13 alp (B 14 ak8 aQu)) (B 16 auC (B 17 jSm ai4))) (B 21 (B 19 jSf (B 20 jSBs ap2)) (B 22 akN (B 23 agS amq)))))
abbrev jNg:=(B 17 (B 8 aVW (B 12 (B 10 bkb (B 11 jSV jSb)) (B 14 (B 13 am5 aj8) (B 15 apw (B 16 (L aH0) jSW))))) (B 25 (B 21 bLM (B 23 (B 22 asH akL) (B 24 bka (L (O (Q bUI) (Q cE6)))))) (B 29 (B 27 (B 26 (L bLN) aSa) (B 28 bkc auB)) (B 31 (B 30 (L (O (Q (S jSY ON)) (Q (S ON PT)))) (L (O (Q (S ahT jSy)) (Q (S jSy PT))))) (B 32 jSi (B 33 anj jSp))))))
abbrev jNh:=(B 8 (B 4 bpB bLO) (B 12 (B 10 (B 9 apw agL) (B 11 jSw akn)) (B 14 (B 13 (L aR0) axf) (B 15 (L (Q bbw)) (B 16 aEv aSa)))))
abbrev jNi:=(B 19 (B 9 ckF (B 14 (B 11 aVX (B 12 am5 (B 13 aj8 jSW))) (B 16 (B 15 agL jSw) (B 17 jSe (B 18 jSv ako))))) (B 28 (B 23 (B 21 (B 20 anz (L a3W)) (B 22 (L aYh) jSo)) (B 25 (B 24 axf anY) (B 26 (L (Q bbw)) (B 27 (L (O aBs bLP)) aSa)))) (B 33 (B 30 (B 29 jS9 (L bUS)) (B 31 anj (B 32 jSp amr))) (B 35 (B 34 jSm jSf) (B 36 (L ayJ) (B 37 auB (L (O (Q (S PT aSb)) (Q (S aSb Sr))))))))))
abbrev jNj:=(B 45 (B 22 (B 11 (B 5 arq (B 8 bDy (B 9 jSV aVX))) (B 16 (B 13 (B 12 am5 azI) (B 14 aj8 (B 15 aoD ajs))) (B 19 bL0 (B 20 jSe (B 21 jSv akp))))) (B 33 (B 27 (B 24 (B 23 akM alp) (B 25 ak8 (B 26 aoj (L bfP)))) (B 30 (B 28 axf (B 29 (L aVY) (L (O (Q (S ahD (V 7))) (Q azC))))) (B 31 (L (Q (S Qx (K 1)))) (B 32 (L (Q bbw)) (L (O (Q (S (C 8 19) RK)) (Q (S RK (C 16 19))))))))) (B 39 (B 36 (B 34 aEv (B 35 (L bL1) (L bL2))) (B 37 aSa (B 38 bpu ajS))) (B 42 (B 40 ahB (B 41 bpv ai4)) (B 43 (L aEu) (B 44 jSf (L aVZ))))))) (B 68 (B 56 (B 50 (B 47 (B 46 (L aFL) (L aYj)) (B 48 bbu (B 49 jSm bjT))) (B 53 (B 51 (L aYk) (B 52 (L a0U) (L aEt))) (B 54 amq (B 55 (L bfJ) (L aYl))))) (B 62 (B 59 (B 57 (L aEw) (B 58 aiV (L aGV))) (B 60 agS (B 61 ap2 akN))) (B 65 (B 63 (L bL3) (B 64 (L axU) (L a0V))) (B 66 bjU (B 67 (L aYm) (L (O (Q (S aok jSz)) (Q (S jSz ap3))))))))) (B 79 (B 73 (B 70 (B 69 amr (L bUT)) (B 71 (L aDk) (B 72 (L aBw) (L azB)))) (B 76 (B 74 jSi (B 75 au3 (L (O (Q (S (N (K 24)) jSz)) (Q (S jSz aAz)))))) (B 77 bjV (B 78 (L (O (Q (S Sr jSO)) (Q (S jSO IW)))) (L (O (Q (S (K 1) Qx)) (Q aMi))))))) (B 85 (B 82 (B 80 (L aYi) (B 81 ag1 (L aYn))) (B 83 bpw (B 84 bpx (L bLY)))) (B 88 (B 86 (L bL4) (B 87 (L bfY) (L (O (Q (S (K 14) jSq)) (Q (S jSq jSZ)))))) (B 89 (L bLU) (B 90 bpy (L bfZ))))))))
abbrev jNk:=(B 13 bL5 (B 19 (B 16 (B 14 apw (B 15 ajs jSW)) (B 17 agL (B 18 alE anl))) (B 22 (B 20 jSo (B 21 akL jS8)) (B 24 (B 23 aT1 anj) (B 25 jSp (L ayK))))))
abbrev jNl:=(B 7 (B 3 (B 1 asm (B 2 a7w ahr)) (B 5 a7u (B 6 jSV am5))) (B 10 (B 8 aj8 (B 9 ajs jSw)) (B 12 (B 11 akn auz) (B 13 jS8 aT1))))
abbrev jNm:=(B 16 (B 8 aVW (B 12 (B 10 bpz (B 11 jSh jSb)) (B 14 (B 13 ajs jSW) (B 15 agL jSe)))) (B 24 (B 20 (B 18 (B 17 jSv ako) (B 19 anz ap0)) (B 22 (B 21 jSo jS8) (B 23 aT1 anj))) (B 28 (B 26 (B 25 jSp amr) (B 27 jS9 jSm)) (B 30 (B 29 (L aDm) arR) (B 31 jSf (L ayK))))))
abbrev jNn:=(B 40 (B 20 (B 10 bL6 (B 15 (B 12 aEx bL7) (B 17 (B 16 ajs jSW) (B 18 agL (B 19 jSw jSe))))) (B 30 (B 25 (B 22 (B 21 jSv akp) (B 23 akM (B 24 alp ak8))) (B 27 (B 26 aoj (L bfP)) (B 28 (L aVY) (B 29 bpL jS8)))) (B 35 (B 32 (B 31 (L bpM) (L (P (F RK jSZ) (F jSZ RK)))) (B 33 aT1 (B 34 (L aGV) (L a0V)))) (B 37 (B 36 ai4 (L bLL)) (B 38 ahB (B 39 (L aEt) ajS)))))) (B 60 (B 50 (B 45 (B 42 (B 41 jSf bjT) (B 43 jSm (B 44 (L aEw) aiV))) (B 47 (B 46 (L aVZ) (L aYm)) (B 48 (L ayK) (B 49 (L aFL) ag1)))) (B 55 (B 52 (B 51 (L (O (Q (S jSY jS5)) (Q (S jS5 ahT)))) (L bL8)) (B 53 (L aYk) (B 54 bjV (L aYj)))) (B 57 (B 56 akN (L a0U)) (B 58 (L bfJ) (B 59 jSBs (L bUU)))))) (B 70 (B 65 (B 62 (B 61 (L bL9) (L (O (Q (S (K 10) axW)) (Q (S axW (K 11)))))) (B 63 (L (O (Q (S jSZ azC)) (Q (S azC (K 32))))) (B 64 (L aYl) amq))) (B 67 (B 66 (L (O (Q (S (K 4) jS5)) (Q (S jS5 (K 6))))) (L axV)) (B 68 (L (O (Q (S (K 8) jSz)) (Q (S jSz (K 12))))) (B 69 agS (L bDN))))) (B 75 (B 72 (B 71 (L (O (Q (S (K 2) jS5)) (Q (S jS5 (K 4))))) bwi) (B 73 (L (O (Q (S (K 2) awI)) (Q (S awI (K 4))))) (B 74 aif jSi))) (B 78 (B 76 (L aEu) (B 77 au3 (L (O (Q (S jSZ ON)) (Q (S ON (K 20))))))) (B 79 bjU (B 80 (L aYn) (L bDO))))))))
abbrev jN0:=(B 12 (B 6 bfX (B 9 bDM (B 10 jSV aEx))) (B 18 (B 15 (B 13 aj8 (B 14 apw jSW)) (B 16 (L aiq) (B 17 alE anl))) (B 21 (B 19 jSo (B 20 asH akL)) (B 22 aYo (B 23 anj jSp)))))
abbrev jN1:=(B 5 bUC (B 8 (B 6 am5 (B 7 aj8 jSw)) (B 9 akn (B 10 auz aYo))))
abbrev jN2:=(B 7 (B 3 (B 1 asm (B 2 aq0 jSn)) (B 5 (B 4 aiK jSj) (B 6 jSb jSW))) (B 11 (B 9 (B 8 (L aiq) jSe) (B 10 jSv ako)) (B 13 (B 12 anz ap0) (B 14 aYo anj))))
abbrev jN3:=(B 101 (B 50 (B 25 (B 12 (B 6 aDl (B 9 aTX (B 10 jSh aEx))) (B 18 (B 15 (B 13 aj8 (B 14 aoD ajs)) (B 16 jSW (B 17 (L aiq) jSw))) (B 21 (B 19 jSe (B 20 jSv akp)) (B 23 (B 22 akM alp) (B 24 ak8 aoj))))) (B 37 (B 31 (B 28 (B 26 aYo (B 27 akN jSm)) (B 29 ag1 (B 30 ajS (L aBw)))) (B 34 (B 32 (L bDN) (B 33 jSf amq)) (B 35 ap2 (B 36 (L (O (Q (S (K 40) ON)) (Q (S ON (K 44))))) (L azB))))) (B 43 (B 40 (B 38 agS (B 39 (L (O (Q (S (K 62) jSy)) (Q (S jSy (K 64))))) (L bfY))) (B 41 (L (O (Q (S (K 84) ON)) (Q (S ON (K 88))))) (B 42 (L bfZ) (L (O (Q (S (K 104) ON)) (Q (S ON (K 108)))))))) (B 46 (B 44 (L bLW) (B 45 (L (O (Q (S (K 126) jSy)) (Q (S jSy (K 128))))) (L (O (Q (S (K 96) (V 7))) (Q (S (V 7) (K 112))))))) (B 48 (B 47 (L (O (Q (S (K 148) ON)) (Q (S ON (K 152))))) (L (O (Q (S (K 112) (V 7))) (Q (S (V 7) (K 128)))))) (B 49 (L (O (Q (S (K 168) ON)) (Q (S ON (K 172))))) (L (O (Q (S (K 128) (V 7))) (Q (S (V 7) (K 144))))))))))) (B 75 (B 62 (B 56 (B 53 (B 51 (L (O (Q (S (K 190) jSy)) (Q (S jSy (K 192))))) (B 52 (L (O (Q (S (K 144) (V 7))) (Q (S (V 7) (K 160))))) (L (O (Q (S (K 212) ON)) (Q (S ON (K 216))))))) (B 54 (L (O (Q (S (K 160) (V 7))) (Q (S (V 7) (K 176))))) (B 55 (L (O (Q (S (K 232) ON)) (Q (S ON (K 236))))) (L (O (Q (S (K 176) (V 7))) (Q (S (V 7) (K 192)))))))) (B 59 (B 57 (L (O (Q (S (K 254) jSy)) (Q (S jSy (K 256))))) (B 58 (L (O (Q (S (K 192) (V 7))) (Q (S (V 7) (K 208))))) (L (O (Q (S (K 276) ON)) (Q (S ON (K 280))))))) (B 60 (L (O (Q (S (K 208) (V 7))) (Q (S (V 7) (K 224))))) (B 61 (L (O (Q (S (K 296) ON)) (Q (S ON (K 300))))) (L (O (Q (S (K 224) (V 7))) (Q (S (V 7) (K 240))))))))) (B 68 (B 65 (B 63 (L (O (Q (S (K 318) jSy)) (Q (S jSy (K 320))))) (B 64 (L (O (Q (S (K 240) (V 7))) (Q (S (V 7) (K 256))))) (L (O (Q (S (K 340) ON)) (Q (S ON (K 344))))))) (B 66 (L (O (Q (S (K 256) (V 7))) (Q (S (V 7) (K 272))))) (B 67 (L (O (Q (S (K 360) ON)) (Q (S ON (K 364))))) (L (O (Q (S (K 272) (V 7))) (Q (S (V 7) (K 288)))))))) (B 71 (B 69 (L (O (Q (S (K 382) jSy)) (Q (S jSy (K 384))))) (B 70 (L (O (Q (S (K 288) (V 7))) (Q (S (V 7) (K 304))))) (L (O (Q (S (K 404) ON)) (Q (S ON (K 408))))))) (B 73 (B 72 (L (O (Q (S (K 304) (V 7))) (Q (S (V 7) (K 320))))) (L (O (Q (S (K 424) ON)) (Q (S ON (K 428)))))) (B 74 (L (O (Q (S (K 320) (V 7))) (Q (S (V 7) (K 336))))) (L (O (Q (S (K 446) jSy)) (Q (S jSy (K 448)))))))))) (B 88 (B 81 (B 78 (B 76 (L (O (Q (S (K 336) (V 7))) (Q (S (V 7) (K 352))))) (B 77 (L (O (Q (S (K 468) ON)) (Q (S ON (K 472))))) (L (O (Q (S (K 352) (V 7))) (Q (S (V 7) (K 368))))))) (B 79 (L (O (Q (S (K 488) ON)) (Q (S ON (K 492))))) (B 80 (L (O (Q (S (K 368) (V 7))) (Q (S (V 7) (K 384))))) (L a7a)))) (B 84 (B 82 (L aEw) (B 83 aiV (L (O (Q (S (K 64) ON)) (Q (S ON (K 68))))))) (B 86 (B 85 (L (O (Q (S (K 128) ON)) (Q (S ON (K 132))))) (L (O (Q (S (K 192) ON)) (Q (S ON (K 196)))))) (B 87 (L (O (Q (S (K 256) ON)) (Q (S ON (K 260))))) (L axV))))) (B 94 (B 91 (B 89 (L (O (Q (S PT MP)) (Q (S MP aiy)))) (B 90 bj4 (L (O (Q (S (N (K 9)) MP)) (Q (S MP jSY)))))) (B 92 bj3 (B 93 (L (O (Q (S (K 62) OJ)) (Q (S OJ (K 64))))) (L (O (Q (S (K 94) OJ)) (Q (S OJ (K 96)))))))) (B 97 (B 95 (L (O (Q (S (K 126) OJ)) (Q (S OJ (K 128))))) (B 96 (L (O (Q (S (K 158) OJ)) (Q (S OJ (K 160))))) (L (O (Q (S (K 190) OJ)) (Q (S OJ (K 192))))))) (B 99 (B 98 (L (O (Q (S (K 222) OJ)) (Q (S OJ (K 224))))) (L (O (Q (S (K 254) OJ)) (Q (S OJ (K 256)))))) (B 100 (L (O (Q (S (K 384) (V 7))) (Q (S (V 7) (K 400))))) (L (O (Q (S (K 532) ON)) (Q (S ON (K 536)))))))))))) (B 151 (B 126 (B 113 (B 107 (B 104 (B 102 (L (O (Q (S (K 400) (V 7))) (Q (S (V 7) (K 416))))) (B 103 (L (O (Q (S (K 552) ON)) (Q (S ON (K 556))))) (L (O (Q (S (K 416) (V 7))) (Q (S (V 7) (K 432))))))) (B 105 (L (O (Q (S (K 286) OJ)) (Q (S OJ (K 288))))) (B 106 (L (O (Q (S (K 432) (V 7))) (Q (S (V 7) (K 448))))) (L (O (Q (S (K 596) ON)) (Q (S ON (K 600)))))))) (B 110 (B 108 (L (O (Q (S (K 448) (V 7))) (Q (S (V 7) (K 464))))) (B 109 (L (O (Q (S (K 616) ON)) (Q (S ON (K 620))))) (L (O (Q (S (K 464) (V 7))) (Q (S (V 7) (K 480))))))) (B 111 (L (O (Q (S (K 318) OJ)) (Q (S OJ (K 320))))) (B 112 (L (O (Q (S (K 480) (V 7))) (Q (S (V 7) (K 496))))) (L (O (Q (S (K 660) ON)) (Q (S ON (K 664))))))))) (B 119 (B 116 (B 114 (L (O (Q (S (K 496) (V 7))) (Q (S (V 7) (K 512))))) (B 115 (L (O (Q (S (K 680) ON)) (Q (S ON (K 684))))) (L (O (Q (S (K 512) (V 7))) (Q (S (V 7) (K 528))))))) (B 117 (L (O (Q (S (K 350) OJ)) (Q (S OJ (K 352))))) (B 118 (L (O (Q (S (K 528) (V 7))) (Q (S (V 7) (K 544))))) (L (O (Q (S (K 724) ON)) (Q (S ON (K 728)))))))) (B 122 (B 120 (L (O (Q (S (K 544) (V 7))) (Q (S (V 7) (K 560))))) (B 121 (L (O (Q (S (K 744) ON)) (Q (S ON (K 748))))) (L (O (Q (S (K 560) (V 7))) (Q (S (V 7) (K 576))))))) (B 124 (B 123 (L (O (Q (S (K 382) OJ)) (Q (S OJ (K 384))))) (L (O (Q (S (K 576) (V 7))) (Q (S (V 7) (K 592)))))) (B 125 (L (O (Q (S (K 788) ON)) (Q (S ON (K 792))))) (L (O (Q (S (K 592) (V 7))) (Q (S (V 7) (K 608)))))))))) (B 138 (B 132 (B 129 (B 127 (L (O (Q (S (K 808) ON)) (Q (S ON (K 812))))) (B 128 (L (O (Q (S (K 608) (V 7))) (Q (S (V 7) (K 624))))) (L (O (Q (S (K 414) OJ)) (Q (S OJ (K 416))))))) (B 130 (L (O (Q (S (K 624) (V 7))) (Q (S (V 7) (K 640))))) (B 131 (L (O (Q (S (K 852) ON)) (Q (S ON (K 856))))) (L (O (Q (S (K 640) (V 7))) (Q (S (V 7) (K 656)))))))) (B 135 (B 133 (L (O (Q (S (K 872) ON)) (Q (S ON (K 876))))) (B 134 (L (O (Q (S (K 656) (V 7))) (Q (S (V 7) (K 672))))) (L (O (Q (S (K 446) OJ)) (Q (S OJ (K 448))))))) (B 136 (L (O (Q (S (K 672) (V 7))) (Q (S (V 7) (K 688))))) (B 137 (L (O (Q (S (K 916) ON)) (Q (S ON (K 920))))) (L (O (Q (S (K 688) (V 7))) (Q (S (V 7) (K 704))))))))) (B 144 (B 141 (B 139 ai4 (B 140 jSBs (L (O (Q (S an3 MP)) (Q (S MP (N (K 9)))))))) (B 142 (L bLV) (B 143 (L (O (Q (S (N (K 26)) MP)) (Q (S MP (N (K 25)))))) (L (O (Q (S (K 72) OJ)) (Q (S OJ (K 74)))))))) (B 147 (B 145 (L (O (Q (S (N (K 42)) MP)) (Q (S MP (N (K 41)))))) (B 146 (L (O (Q (S (K 104) OJ)) (Q (S OJ (K 106))))) (L (O (Q (S (N (K 58)) MP)) (Q (S MP (N (K 57)))))))) (B 149 (B 148 (L (O (Q (S (K 136) OJ)) (Q (S OJ (K 138))))) (L (O (Q (S (N (K 74)) MP)) (Q (S MP (N (K 73))))))) (B 150 (L (O (Q (S (K 168) OJ)) (Q (S OJ (K 170))))) (L (O (Q (S (N (K 90)) MP)) (Q (S MP (N (K 89)))))))))))) (B 176 (B 163 (B 157 (B 154 (B 152 (L (O (Q (S (K 200) OJ)) (Q (S OJ (K 202))))) (B 153 (L (O (Q (S (N (K 106)) MP)) (Q (S MP (N (K 105)))))) (L (O (Q (S (K 232) OJ)) (Q (S OJ (K 234))))))) (B 155 (L (O (Q (S (N (K 122)) MP)) (Q (S MP (N (K 121)))))) (B 156 (L (O (Q (S (K 264) OJ)) (Q (S OJ (K 266))))) (L (O (Q (S (N (K 138)) MP)) (Q (S MP (N (K 137))))))))) (B 160 (B 158 (L (O (Q (S (K 296) OJ)) (Q (S OJ (K 298))))) (B 159 (L (O (Q (S (N (K 154)) MP)) (Q (S MP (N (K 153)))))) (L (O (Q (S (K 328) OJ)) (Q (S OJ (K 330))))))) (B 161 (L (O (Q (S (N (K 170)) MP)) (Q (S MP (N (K 169)))))) (B 162 (L (O (Q (S aAz MP)) (Q (S MP (N (K 19)))))) (L (O (Q (S (N (K 25)) MP)) (Q (S MP (N (K 24)))))))))) (B 169 (B 166 (B 164 (L (O (Q (S (N (K 36)) MP)) (Q (S MP (N (K 35)))))) (B 165 (L (O (Q (S (N (K 41)) MP)) (Q (S MP (N (K 40)))))) (L (O (Q (S (N (K 52)) MP)) (Q (S MP (N (K 51)))))))) (B 167 (L (O (Q (S (N (K 57)) MP)) (Q (S MP (N (K 56)))))) (B 168 (L (O (Q (S (N (K 68)) MP)) (Q (S MP (N (K 67)))))) (L (O (Q (S (N (K 73)) MP)) (Q (S MP (N (K 72))))))))) (B 172 (B 170 (L (O (Q (S (N (K 84)) MP)) (Q (S MP (N (K 83)))))) (B 171 (L (O (Q (S (N (K 89)) MP)) (Q (S MP (N (K 88)))))) (L (O (Q (S (N (K 100)) MP)) (Q (S MP (N (K 99)))))))) (B 174 (B 173 (L (O (Q (S (N (K 105)) MP)) (Q (S MP (N (K 104)))))) (L (O (Q (S aiy ahg)) (Q (S ahg Sr))))) (B 175 (L (O (Q (S (K 6) jS1)) (Q (S jS1 (K 7))))) (L (O (Q (S (N (K 19)) MP)) (Q (S MP (N (K 18))))))))))) (B 189 (B 182 (B 179 (B 177 (L (O (Q (S (N (K 24)) MP)) (Q (S MP (N (K 23)))))) (B 178 (L (O (Q (S (N (K 35)) MP)) (Q (S MP (N (K 34)))))) (L (O (Q (S (N (K 40)) MP)) (Q (S MP (N (K 39)))))))) (B 180 (L (O (Q (S (N (K 51)) MP)) (Q (S MP (N (K 50)))))) (B 181 (L (O (Q (S (N (K 56)) MP)) (Q (S MP (N (K 55)))))) (L (O (Q (S PT ahg)) (Q (S ahg aiy))))))) (B 185 (B 183 (L (O (Q (S jSY MP)) (Q (S MP (N (K 7)))))) (B 184 (L bDO) (L (O (Q (S (K 3) jS1)) (Q (S jS1 (K 4))))))) (B 187 (B 186 (L bLX) (L (O (Q (S (K 52) OJ)) (Q (S OJ (K 54)))))) (B 188 (L (O (Q (S (K 84) OJ)) (Q (S OJ (K 86))))) jSi)))) (B 195 (B 192 (B 190 (L bLZ) (B 191 (L (O (Q (S (N (K 31)) MP)) (Q (S MP (N (K 30)))))) (L (O (Q (S (N (K 47)) MP)) (Q (S MP (N (K 46)))))))) (B 193 (L (O (Q (S (N (K 63)) MP)) (Q (S MP (N (K 62)))))) (B 194 auC (L aDk)))) (B 198 (B 196 (L bLK) (B 197 (L (O (Q (S (K 18) jSR)) (Q (S jSR (K 19))))) (L (O (Q (S (K 29) jSR)) (Q (S jSR (K 30))))))) (B 200 (B 199 (L (O (Q (S (K 34) jSR)) (Q (S jSR (K 35))))) (L (O (Q (S (K 45) jSR)) (Q (S jSR (K 46)))))) (B 201 (L (O (Q (S (K 50) jSR)) (Q (S jSR (K 51))))) (L aGW)))))))))
end
end ProximityPrize.SubmissionBinaryLower.tW
namespace ProximityPrize.SubmissionBinaryLower.tW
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
abbrev nCp:=jI 2426128
abbrev nCq:=jI 263560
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
abbrev nDO:=jI 2504074
abbrev nDP:=jI 263045
abbrev nDQ:=jI 263183
abbrev nDR:=jI 263563
abbrev nDS:=jI 263818
abbrev nDT:=jI 263946
abbrev nDV:=jI 2884627
abbrev nDW:=jI 3101971
abbrev nDX:=jI 394763
abbrev nDY:=jI 398985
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
abbrev nD7:=jI 2012696
abbrev nD8:=jI 2012697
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
abbrev nE4:=jI 2417934
abbrev nE5:=jI 2417937
abbrev nE6:=jI 2549006
abbrev nE7:=jI 2549264
abbrev nE8:=jI 2622739
abbrev nE9:=jI 263302
abbrev nFA:=jI 263689
abbrev nFC:=jI 3236881
abbrev nFD:=jI 3363858
abbrev nFE:=jI 398855
abbrev nFF:=jI 398986
abbrev nFG:=jI 4596625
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
abbrev nF0:=jI 2098448
abbrev nF2:=jI 2229266
abbrev nF5:=jI 2360337
abbrev nF6:=jI 2413965
abbrev nF8:=jI 2417936
abbrev nF9:=jI 2418200
abbrev nGB:=jI 2561168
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
abbrev nGO:=jI 394255
abbrev nGP:=jI 394380
abbrev nGS:=jI 4728081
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
abbrev nHT:=jI 1881370
abbrev nHW:=jI 1885721
abbrev nHY:=jI 2012180
abbrev nHb:=jI 2151961
abbrev nHc:=jI 2155793
abbrev nHd:=jI 2156055
abbrev nHe:=jI 2229522
abbrev nHf:=jI 2286864
abbrev nHg:=jI 2287122
abbrev nHh:=jI 2287129
abbrev nHl:=jI 2364300
abbrev nHm:=jI 2417681
abbrev nHo:=jI 2422033
abbrev nHq:=jI 2503818
abbrev nHt:=jI 263176
abbrev nHu:=jI 263439
abbrev nHv:=jI 263564
abbrev nHx:=jI 2827537
abbrev nH0:=jI 2966801
abbrev nH1:=jI 3089682
abbrev nH2:=jI 3093776
abbrev nH3:=jI 3232786
abbrev nH4:=jI 3363859
abbrev nH5:=jI 3367954
abbrev nH7:=jI 394128
abbrev nH8:=jI 394252
abbrev nH9:=jI 394381
abbrev nIA:=jI 394760
abbrev nIB:=jI 395018
abbrev nIC:=jI 398475
abbrev nID:=jI 399111
abbrev nIH:=jI 4596879
abbrev nIK:=jI 4736274
abbrev nIM:=jI 526088
abbrev nIN:=jI 533768
abbrev nIO:=jI 534157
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
abbrev nJu:=jI 2155663
abbrev nJv:=jI 2279058
abbrev nJw:=jI 2286608
abbrev nJx:=jI 2287126
abbrev nJz:=jI 2291227
abbrev nJ0:=jI 2360592
abbrev nJ1:=jI 2360593
abbrev nJ2:=jI 2393099
abbrev nJ3:=jI 2417935
abbrev nJ4:=jI 2417938
abbrev nJ5:=jI 2421778
abbrev nJ6:=jI 2426000
abbrev nJ7:=jI 2626575
abbrev nKA:=jI 263304
abbrev nKB:=jI 263434
abbrev nKC:=jI 263562
abbrev nKD:=jI 264072
abbrev nKE:=jI 2688017
abbrev nKF:=jI 2696465
abbrev nKI:=jI 2827282
abbrev nKJ:=jI 2827408
abbrev nKK:=jI 2831635
abbrev nKM:=jI 2962706
abbrev nKO:=jI 2966803
abbrev nKP:=jI 3093523
abbrev nKR:=jI 3101714
abbrev nKS:=jI 3236882
abbrev nKT:=jI 3372050
abbrev nKU:=jI 3503122
abbrev nKV:=jI 3638291
abbrev nKY:=jI 394506
abbrev nKZ:=jI 394508
abbrev nKa:=jI 394638
abbrev nKb:=jI 394889
abbrev nKc:=jI 398473
abbrev nKd:=jI 398604
abbrev nKe:=jI 398731
abbrev nKf:=jI 398859
abbrev nKg:=jI 399114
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
abbrev nL9:=jI 1611031
abbrev nMA:=jI 1611159
abbrev nMB:=jI 1611410
abbrev nMC:=jI 1611412
abbrev nMD:=jI 1615379
abbrev nME:=jI 1734036
abbrev nMF:=jI 1734038
abbrev nMG:=jI 1738135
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
abbrev nMo:=jI 2102668
abbrev nMp:=jI 2143635
abbrev nMq:=jI 2147349
abbrev nMr:=jI 2147861
abbrev nMs:=jI 2151958
abbrev nMt:=jI 2156057
abbrev nMw:=jI 2233739
abbrev nMx:=jI 2278804
abbrev nMy:=jI 2278933
abbrev nMz:=jI 2282646
abbrev nM0:=jI 2282903
abbrev nM1:=jI 2283032
abbrev nM3:=jI 2287120
abbrev nM4:=jI 2287124
abbrev nM5:=jI 2287127
abbrev nM6:=jI 2287130
abbrev nM7:=jI 2291225
abbrev nM8:=jI 2360464
abbrev nM9:=jI 2360465
abbrev nNA:=jI 2360594
abbrev nNE:=jI 2421904
abbrev nNG:=jI 2422295
abbrev nNJ:=jI 2425999
abbrev nNL:=jI 2426127
abbrev nNN:=jI 2491666
abbrev nNQ:=jI 2553105
abbrev nNR:=jI 2557202
abbrev nNS:=jI 2557465
abbrev nNX:=jI 262919
abbrev nNY:=jI 263181
abbrev nNZ:=jI 263303
abbrev nNa:=jI 263306
abbrev nNb:=jI 263307
abbrev nNc:=jI 263557
abbrev nNe:=jI 2692632
abbrev nNf:=jI 2819344
abbrev nNg:=jI 2823442
abbrev nNh:=jI 2827283
abbrev nNi:=jI 2827284
abbrev nNj:=jI 2827538
abbrev nNk:=jI 2831380
abbrev nNl:=jI 2831632
abbrev nNm:=jI 2884628
abbrev nNo:=jI 2888721
abbrev nNp:=jI 2889234
abbrev nNs:=jI 2937875
abbrev nNt:=jI 2958355
abbrev nNu:=jI 2962705
abbrev nNw:=jI 2966802
abbrev nNx:=jI 3097875
abbrev nNy:=jI 3101969
abbrev nNz:=jI 3101970
abbrev nN0:=jI 3359761
abbrev nN1:=jI 3367952
abbrev nN2:=jI 3499026
abbrev nN3:=jI 394122
abbrev nN4:=jI 394509
abbrev nN6:=jI 398217
abbrev nN7:=jI 398348
abbrev nN8:=jI 398606
abbrev nN9:=jI 398733
abbrev nOA:=jI 398862
abbrev nOB:=jI 398984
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
abbrev nQI:=jI 1746072
abbrev nQJ:=jI 1746203
abbrev nQK:=jI 1746578
abbrev nQL:=jI 1750294
abbrev nQM:=jI 1750416
abbrev nQN:=jI 1750424
abbrev nQO:=jI 1750677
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
abbrev nQg:=jI 2000279
abbrev nQh:=jI 2004118
abbrev nQi:=jI 2004499
abbrev nQj:=jI 2008468
abbrev nQk:=jI 2008598
abbrev nQl:=jI 2008719
abbrev nQn:=jI 2012438
abbrev nQo:=jI 2012690
abbrev nQp:=jI 2016273
abbrev nQq:=jI 2016537
abbrev nQs:=jI 2020890
abbrev nQt:=jI 2143254
abbrev nQu:=jI 2151566
abbrev nQv:=jI 2151705
abbrev nQw:=jI 2151954
abbrev nQx:=jI 2151959
abbrev nQy:=jI 2151960
abbrev nQz:=jI 2155661
abbrev nQ0:=jI 2155662
abbrev nQ2:=jI 2155927
abbrev nQ4:=jI 2156054
abbrev nQ5:=jI 2156056
abbrev nQ6:=jI 2156060
abbrev nQ8:=jI 2229265
abbrev nQ9:=jI 2233228
abbrev nRA:=jI 2237709
abbrev nRB:=jI 2270744
abbrev nRC:=jI 2274454
abbrev nRG:=jI 2282902
abbrev nRH:=jI 2283029
abbrev nRI:=jI 2283031
abbrev nRL:=jI 2286996
abbrev nRN:=jI 2291226
abbrev nRP:=jI 2360849
abbrev nRQ:=jI 2364171
abbrev nRR:=jI 2368910
abbrev nRS:=jI 2369039
abbrev nRT:=jI 2409875
abbrev nRV:=jI 2413719
abbrev nRW:=jI 2413973
abbrev nRX:=jI 2417682
abbrev nRY:=jI 2418192
abbrev nRa:=jI 2422036
abbrev nRb:=jI 2422296
abbrev nRc:=jI 2422297
abbrev nRd:=jI 2491930
abbrev nRf:=jI 2507660
abbrev nRi:=jI 2556690
abbrev nRj:=jI 2556945
abbrev nRk:=jI 2556946
abbrev nRl:=jI 2557201
abbrev nRp:=jI 2663179
abbrev nRq:=jI 2688019
abbrev nRr:=jI 2688531
abbrev nRu:=jI 2823704
abbrev nRw:=jI 2827409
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
abbrev nSE:=jI 3085328
abbrev nSF:=jI 3094034
abbrev nSG:=jI 3097617
abbrev nSH:=jI 3097618
abbrev nSJ:=jI 3097872
abbrev nSK:=jI 3159314
abbrev nSL:=jI 3228691
abbrev nSM:=jI 3237139
abbrev nSN:=jI 3363857
abbrev nSO:=jI 3368210
abbrev nSP:=jI 3372306
abbrev nSQ:=jI 3499282
abbrev nSd:=jI 4727826
