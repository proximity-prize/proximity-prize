import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uACv
variable {E:Type*} [Field E] [CharP E 2]
lemma cleared(K D G b f c d W a yd zd:E)(h:D=d*W)(j:W=G*zd+b*yd)(i:K=a*b^2*c^2+(d^2*f)*G*W*c):
  D^2*c*f+zd*K=zd*a*b^2*c^2+b*D*c*f*yd*d:=by
 have g:D^2+zd*d^2*G*W=b*D*yd*d:=by
  rw[h]
  calc
   _=d^2*W*(W+G*zd):=by ring
   _=_:=by
    have e:W+G*zd=b*yd:=by
     rw[j,add_comm (G*zd) (b*yd),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw[e]
    ring
 linear_combination zd*i+c*f*g
lemma identity(K k S D V Z G b d c f e W a yd zd:E)(r:K≠0)(q:D≠0)(l:k=K^2)(m:S=k*c)(i:D=e*W)(n:V=K/D^2)(p:Z=b/D^3)(j:f=e^2*d)(o:W=G*zd+b*yd)(g:K=a*b^2*c^2+f*G*W*c):
  V*S*d+zd*(D*V)^4 =
   zd*a*Z^2*S^2/V+(b/D)*S*d*yd*e*V:=by
 rw[j] at g
 have h:=cleared K D G b d c e W a yd zd i o g
 rw[n,p,m,l]
 calc
  _=(K^3/D^4)*(D^2*c*d+zd*K):=by field_simp<;>ring
  _=(K^3/D^4)*(zd*a*b^2*c^2+b*D*c*d*yd*e):=by rw[h]
  _=_:=by field_simp<;>ring
end ProximityPrize.SubmissionBinaryLower.uACv
namespace ProximityPrize.SubmissionBinaryLower.CutSumF
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec:=ℕ -> ℤ
abbrev LinearForm:=Vec -> ℤ
def tailS(x:Vec):Vec:=fun i=>x (i + 1)
inductive Fits (base:ℤ) : ℤ -> ℤ -> LinearForm->Prop
 | done {r:ℤ}(h:0<=r):Fits base 0 r (fun _=>0)
 | put {p r:ℤ}{f:LinearForm}(a:ℤ)(ha : |a| <= r)(h:Fits base p r f) :
  Fits base (a + base * p) r (fun x=>a * x 0 + f (tailS x))
lemma Fits.weaken{base p r s f}(u:Fits base p r f)(h:r<=s):Fits base p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
lemma Fits.total{base p q r t f g}(u:Fits base p r f)(v:Fits base q t g) :
  Fits base (p + q) (r + t) (fun x=>f x + g x):=by
 induction u generalizing q g t with
 | done h =>
  simp only[zero_add];exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih =>
  cases v with
  | done ht =>
   simp only[add_zero];exact (Fits.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v =>
   have h:=Fits.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v);rw [show a + base * p + (b + base * q)=a + b + base * (p + q) by ring]
   convert h using 1
   funext x;ring
lemma Fits.scale{base p r f}(k:ℤ)(u:Fits base p r f) :
  Fits base (k * p) (|k| * r) (fun x=>k * f x):=by
 induction u with
 | done h =>
  simp only[mul_zero];exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih =>
  have h:=Fits.put (k * a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw [show k * (a + base * p)=k * a + base * (k * p) by ring]
  convert h using 1
  funext x;ring
lemma Fits.zero{base p r f}(e:0 < base)(u:Fits base p r f)(bound:r < base)(b:p=0)(x:Vec):f x=0:=by
  induction u generalizing x with
  | done=>rfl
  | @put p r f a ha _ ih =>
    have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
    have c:p=0:=by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have:p <=-1:=by omega
        nlinarith
      · have:1<=p:=by omega
        nlinarith
    have d:a=0:=by rw [c,mul_zero,add_zero] at b;exact b
    simp only[d,zero_mul,zero_add]
    exact ih bound c _
structure Code where
 val:ℤ
 rad:ℤ
def coeff(base:ℤ)(i:ℕ):Code:=⟨base ^ i,1⟩
def inc(u v:Code):Code:=⟨u.val + v.val,u.rad + v.rad⟩
def mul(a:ℤ)(u:Code):Code:=⟨a * u.val,|a| * u.rad⟩
def atom(n:ℤ):Code:=⟨n,|n|⟩
def diff(u v:Code):Code:=⟨u.val - v.val,u.rad + v.rad⟩
abbrev HasCode(base:ℤ)(q:Code)(f:LinearForm):=Fits base q.val q.rad f
lemma coeff_ok(base:ℤ)(i:ℕ):HasCode base (coeff base i) (fun x=>x i):=by
 induction i with
 | zero =>
  have a:=Fits.put (base:=base) 1 (show |(1:ℤ)| <= 1 by decide) (.done (by decide))
  simpa [HasCode,coeff] using a
 | succ i ih =>
  have a:=Fits.put (base:=base) 0 (show |(0:ℤ)| <= (coeff base i).rad by simp [coeff]) ih
  simpa [HasCode,coeff,tailS,pow_succ'] using a
lemma atom_ok(base:ℤ)(n:ℤ):HasCode base (atom n) (fun x=>n * x 0):=by
 have a:=Fits.put (base:=base) n (le_refl |n|) (.done (abs_nonneg n))
 simpa [HasCode,atom] using a
lemma inc_ok{base u v f g}(a:HasCode base u f)(b:HasCode base v g) :
 HasCode base (inc u v) (fun x=>f x + g x):=a.total b
lemma mul_ok{base u f}(k:ℤ)(a:HasCode base u f) :
 HasCode base (mul k u) (fun x=>k * f x):=a.scale k
lemma diff_ok{base u v f g}(a:HasCode base u f)(b:HasCode base v g) :
  HasCode base (diff u v) (fun x=>f x - g x):=by
 have c:=a.total (b.scale (-1));simpa [HasCode,diff,sub_eq_add_neg] using c
def form(e:Expr):LinearForm
 | x=>match e with
  | .num k=>k * x 0
  | .var i=>x (i + 1)
  | .add a b=>form a x + form b x
  | .sub a b=>form a x - form b x
  | .neg a=>-form a x
  | .mulL k a=>k * form a x
  | .mulR a k=>k * form a x
def encode(base:ℤ):Expr->Code
 | .num k=>atom k
 | .var i=>coeff base (i + 1)
 | .add a b=>inc (encode base a) (encode base b)
 | .sub a b=>diff (encode base a) (encode base b)
 | .neg a=>mul (-1) (encode base a)
 | .mulL k a=>mul k (encode base a)
 | .mulR a k=>mul k (encode base a)
lemma encode_ok(base:ℤ)(e:Expr):HasCode base (encode base e) (form e):=by
 induction e with
 | num k=>exact atom_ok base k
 | var i=>exact coeff_ok base (i + 1)
 | add a b p q=>exact inc_ok p q
 | sub a b p q=>exact diff_ok p q
 | neg a p=>simpa [encode,form] using mul_ok (-1) p
 | mulL k a p=>exact mul_ok k p
 | mulR a k p=>exact mul_ok k p
def point(c:Context):Vec
 | 0=>1
 | i + 1=>c.get i
lemma denote_eq(c:Context)(e:Expr):form e (point c)=e.denote c:=by
 induction e with
 | num k=>simp [form,point,Expr.denote]
 | var i=>rfl
 | add a b p q=>simp [form,Expr.denote,p,q]
 | sub a b p q=>simp [form,Expr.denote,p,q]
 | neg a p=>simp [form,Expr.denote,p]
 | mulL k a p=>simp [form,Expr.denote,p]
 | mulR a k p=>simp [form,Expr.denote,p,mul_comm]
inductive Formula where
 | le:Expr->Expr->Formula
 | lt:Expr->Expr->Formula
 | alt:Formula->Formula->Formula
 | both:Formula->Formula->Formula
def seen(c:Context):Formula->Prop
 | .le a b=>a.denote c<=b.denote c
 | .lt a b=>a.denote c < b.denote c
 | .alt a b=>seen c a\/seen c b
 | .both a b=>seen c a/\seen c b
def present(c:Context):RArray Formula->Prop
 | .leaf f=>seen c f
 | .branch _ a b=>present c a/\present c b
def Can(base:ℤ)(c:Context)(q:Code):Prop :=
 ∃ f:LinearForm,HasCode base q f/\f (point c)<=0
lemma zero_ok(base:ℤ)(c:Context):Can base c ⟨0,0⟩ :=
 ⟨fun _=>0,.done (le_refl 0),le_refl 0⟩
lemma combine{base:ℤ}{c:Context}{u v:Code}(m:ℕ)(p:Can base c u)(q:Can base c v) :
  Can base c (inc (mul (m:ℤ) u) v):=by
 obtain ⟨f,a,s⟩:=p;obtain ⟨g,b,t⟩:=q
 exact ⟨_,(a.scale (m:ℤ)).total b,
  add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
lemma excess{base:ℤ}{c:Context}{x:Code}(g:0 < base)(p:Can base c x)(h1:0 < x.val)(h2:x.rad + x.val < base):False:=by
 obtain ⟨f,a,u⟩:=p;have d:=diff_ok a (atom_ok base x.val)
 have b:(diff x (atom x.val)).rad < base:=by
  simpa [diff,atom,abs_of_pos h1] using h2
 have e:(diff x (atom x.val)).val=0:=by simp [diff,atom]
 have z:=d.zero g b e (point c)
 have m:f (point c)=x.val:=by
  have:f (point c) - x.val * 1=0:=by simpa [point] using z
  omega
 omega
structure N3 where
 p:Nat
 n:Nat
 r:Nat
structure NCode where
 neg:Bool
 mag:Nat
 rad:Nat
inductive EncF where
 | atom:NCode->EncF
 | alt:EncF->EncF->EncF
 | both:EncF->EncF->EncF
inductive UProof where
 | vsum:Nat->Nat->UProof
 | wsum:Nat->UProof
 | sum2:Nat->Nat->UProof
 | stepU:Nat->UProof->UProof->UProof
 | unpU:Nat->UProof->UProof
 | cutVU:Nat->Int->UProof->UProof->UProof
 | cutEU:Expr->Int->UProof->UProof->UProof
noncomputable def encExpr (b:Nat)(e:Expr):N3 :=
  @Expr.rec (fun _=>N3)
    (fun k=>@Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let a:=Nat.succ m;⟨0,a,a⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul b (Nat.succ i)),0,1⟩)
    (fun _ _ x y=>@N3.casesOn (fun _=>N3) x fun xp xn xr =>
      @N3.casesOn (fun _=>N3) y fun yp yn yr =>
        ⟨Nat.add xp yp,Nat.add xn yn,Nat.add xr yr⟩)
    (fun _ _ x y=>@N3.casesOn (fun _=>N3) x fun xp xn xr =>
      @N3.casesOn (fun _=>N3) y fun yp yn yr =>
        ⟨Nat.add xp yn,Nat.add xn yp,Nat.add xr yr⟩)
    (fun _ x=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>⟨xn,xp,xr⟩)
    (fun k _ x=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr =>
        ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
      (fun m=>let a:=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr =>
        ⟨Nat.mul a xn,Nat.mul a xp,Nat.mul a xr⟩))
    (fun _ k x=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr =>
        ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
      (fun m=>let a:=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr =>
        ⟨Nat.mul a xn,Nat.mul a xp,Nat.mul a xr⟩))
    e
noncomputable def normN3 (p n r:Nat):NCode :=
 @Bool.casesOn (fun _=>NCode) (Nat.ble n p)
  ⟨true,Nat.sub n p,r⟩
  ⟨false,Nat.sub p n,r⟩
noncomputable def scaleN3 (k:Int)(x:N3):N3 :=
  @Int.casesOn (fun _=>N3) k
    (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr =>
      ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
    (fun m=>let a:=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr =>
      ⟨Nat.mul a xn,Nat.mul a xp,Nat.mul a xr⟩)
noncomputable def subN3Code (a b:N3):NCode :=
 @N3.casesOn (fun _=>NCode) a fun ap an ar =>
  @N3.casesOn (fun _=>NCode) b fun bp bn br =>
   normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)
noncomputable def encInt (k:Int):N3 :=
 @Int.casesOn (fun _=>N3) k
  (fun m=>⟨m,0,m⟩)
  (fun m=>let a:=Nat.succ m;⟨0,a,a⟩)
noncomputable def encFormula (c:Nat)(f:Formula):EncF :=
  @Formula.rec (fun _=>EncF)
    (fun a b=>.atom (subN3Code (encExpr c a) (encExpr c b)))
    (fun a b=>@N3.casesOn (fun _=>EncF) (encExpr c a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr c b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ il ir=>.alt il ir)
    (fun _ _ il ir=>.both il ir)
    f
noncomputable def encTree (a:Nat)(t:RArray Formula):RArray EncF :=
 @RArray.rec Formula (fun _=>RArray EncF)
  (fun f=>.leaf (encFormula a f))
  (fun k _ _ il ir=>.branch k il ir)
  t
noncomputable def rget {α:Type}(t:RArray α)(i:Nat) : α :=
 @RArray.rec α (fun _=>α)
  (fun x=>x)
  (fun k _ _ il ir=>@Bool.casesOn (fun _=>α) (Nat.blt i k) ir il)
  t
noncomputable def rgetC {α:Type}(t:RArray α)(i:Nat) : α :=
 @Nat.casesOn (fun _=>α) i (rget t 0) (fun j=>rget t (Nat.succ j))
noncomputable def rset {α:Type}(t:RArray α)(i:Nat)(v : α):RArray α :=
 @RArray.rec α (fun _=>RArray α)
  (fun _=>.leaf v)
  (fun k a b il ir=>@Bool.casesOn (fun _=>RArray α) (Nat.blt i k) (.branch k a ir) (.branch k il b))
  t
noncomputable def pickEnc (s:Bool)(a:EncF):EncF :=
 @EncF.casesOn (fun _=>EncF) a
  (fun v=>.atom v)
  (fun l r=>@Bool.casesOn (fun _=>EncF) s l r)
  (fun l r=>.both l r)
noncomputable def projAtom (a:EncF):NCode :=
 @EncF.casesOn (fun _=>NCode) a
  (fun v=>v)
  (fun _ _=>⟨false,0,0⟩)
  (fun _ _=>⟨false,0,0⟩)
noncomputable def overNat (b p a r:Nat):Bool :=
 Nat.ble (Nat.succ a) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add a b)
noncomputable def insertUnp (a:EncF):RArray EncF->Nat->Nat->RArray EncF × Nat :=
  @EncF.rec (fun _=>RArray EncF->Nat->Nat->RArray EncF × Nat)
    (fun v cur slot nf=>(rset cur slot (.atom v),nf))
    (fun l r _ _ cur slot nf=>(rset cur slot (.alt l r),nf))
    (fun _ _ ihl ihr cur slot nf =>
      @Prod.casesOn (RArray EncF) Nat (fun _=>RArray EncF × Nat)
        (ihl cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        ihr cur1 nf nf1)
    a
noncomputable def check2 (a:Nat)(b:RArray EncF)(i j:Nat):Bool :=
  @NCode.casesOn (fun _=>Bool) (projAtom (rgetC b i)) fun n1 m1 r1 =>
    @NCode.casesOn (fun _=>Bool) (projAtom (rgetC b j)) fun n2 m2 r2 =>
      @Bool.casesOn (fun _=>Bool) n1
        (@Bool.casesOn (fun _=>Bool) n2
          (overNat a (Nat.add m1 m2) 0 (Nat.add r1 r2))
          (overNat a m1 m2 (Nat.add r1 r2)))
        (@Bool.casesOn (fun _=>Bool) n2
          (overNat a m2 m1 (Nat.add r1 r2))
          false)
noncomputable def payLoopV (f:Nat)(c:RArray EncF)(n:Nat) :
    Nat->Nat->Nat->Nat->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Bool)
    (fun _ p neg r=>overNat f p neg r)
    (fun _ ih rem p neg r =>
      let d:=Nat.land rem 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land rem 128) 0)
        (let g:=Nat.land (Nat.shiftRight rem 8) 63
         let sh:=Nat.mul g 8;let e:=Nat.shiftRight rem 14;let a:=Nat.land e (Nat.sub (Nat.shiftLeft 1 sh) 1);let b:=Nat.shiftRight e sh
         @NCode.casesOn (fun _=>Bool) (projAtom (rgetC c d)) fun vn vm vr =>
           @Bool.casesOn (fun _=>Bool) vn
             (ih b (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih b p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a:=Nat.land (Nat.shiftRight rem 8) 255
         let b:=Nat.shiftRight rem 16
         @NCode.casesOn (fun _=>Bool) (projAtom (rgetC c d)) fun vn vm vr =>
           @Bool.casesOn (fun _=>Bool) vn
             (ih b (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih b p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))))
    n
noncomputable def payLoopW (d:Nat)(m:RArray EncF)(l:Nat) :
    Nat->Nat->Nat->Nat->Nat->Bool :=
  @Nat.rec (fun _=>Nat->Nat->Nat->Nat->Nat->Bool)
    (fun _ _ p neg r=>overNat d p neg r)
    (fun _ ih pos rem p neg r =>
      @Bool.casesOn (fun _=>Bool) (Nat.ble rem 1)
        (let h:=Nat.land rem 7
         let e:=Nat.beq h 7;let n:=@Bool.casesOn (fun _=>Nat) e h (Nat.land (Nat.shiftRight rem 3) 127)
         let j:=@Bool.casesOn (fun _=>Nat) e (Nat.shiftRight rem 3) (Nat.shiftRight rem 10)
         let g:=Nat.add pos n;let f:=Nat.add g 1;let c:=Nat.land j 3;let b:=Nat.shiftRight j 2
         let o:Nat × Nat :=
           @Bool.casesOn (fun _=>Nat × Nat) (Nat.beq c 0)
             (@Bool.casesOn (fun _=>Nat × Nat) (Nat.beq c 1)
               (@Bool.casesOn (fun _=>Nat × Nat) (Nat.beq c 2)
                 (let i:=Nat.land b 15
                  let sh:=@Bool.casesOn (fun _=>Nat) (Nat.beq i 15) (Nat.mul (Nat.add i 1) 4) 128
                  let k:=Nat.shiftRight b 4
                  (Nat.add (Nat.land k (Nat.sub (Nat.shiftLeft 1 sh) 1)) 1,Nat.shiftRight k sh))
                 (Nat.add (Nat.land b 63) 10,Nat.shiftRight b 6))
               (Nat.add (Nat.land b 7) 2,Nat.shiftRight b 3))
             (1,b)
         @Prod.casesOn Nat Nat (fun _=>Bool) o fun a rem' =>
           @NCode.casesOn (fun _=>Bool) (projAtom (rgetC m g)) fun vn vm vr =>
             @Bool.casesOn (fun _=>Bool) vn
               (ih f rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
               (ih f rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (overNat d p neg r))
    l
noncomputable def validU (f d:Nat)(p:UProof) :
    RArray EncF->Nat->Bool :=
  @UProof.rec (fun _=>RArray EncF->Nat->Bool)
    (fun n k cur _=>payLoopV d cur n k 0 0 0)
    (fun k cur _=>payLoopW d cur 64 0 k 0 0 0)
    (fun i j cur _=>check2 d cur i j)
    (fun i _ _ ihl ihr cur nf =>
      let c:=rgetC cur i
      (@Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp (pickEnc false c) cur i nf) fun cL nL=>ihl cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp (pickEnc true c) cur i nf) fun cR nR=>ihr cR nR))
    (fun i _ ih cur nf =>
      let c:=rgetC cur i
      @Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp c cur i nf) fun c1 n1=>ih c1 n1)
    (fun v k _ _ ihl ihr cur nf =>
      let b:N3:=⟨Nat.shiftLeft 1 (Nat.mul f (Nat.succ v)),0,1⟩;let a:=Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code b (encInt k)))) a &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) b))) a)
    (fun e k _ _ ihl ihr cur nf =>
      let b:=encExpr f e;let a:=Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code b (encInt k)))) a &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) b))) a)
    p
def ncodeToCode(v:NCode):Code :=
 ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
def n3ToCode(x:N3):Code :=
 ⟨(x.p:Int) - (x.n:Int),(x.r:Int)⟩
def seenEnc(base:ℤ)(c:Context):EncF->Prop
 | .atom v=>Can base c (ncodeToCode v)
 | .alt l r=>seenEnc base c l\/seenEnc base c r
 | .both l r=>seenEnc base c l/\seenEnc base c r
def presentEnc(base:ℤ)(c:Context):RArray EncF->Prop
 | .leaf v=>seenEnc base c v
 | .branch _ a b=>presentEnc base c a/\presentEnc base c b
lemma normN3_spec(p n r:Nat):ncodeToCode (normN3 p n r)=⟨(p:Int) - (n:Int),(r:Int)⟩:=by
  unfold normN3 ncodeToCode
  by_cases h:n<=p
  · have a:Nat.ble n p=true:=Nat.ble_eq.mpr h
    rw [a];simp;omega
  · have a:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw [a];simp;omega
lemma subN3Code_spec(a b:N3) :
  ncodeToCode (subN3Code a b)=diff (n3ToCode a) (n3ToCode b):=by
 cases a with
 | mk ap an ar =>
  cases b with
  | mk bp bn br =>
   change ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))=_;rw [normN3_spec];simp only[diff,n3ToCode,Nat.add_eq,Nat.cast_add];congr 1 <;> ring
lemma encInt_spec(k:Int):n3ToCode (encInt k)=atom k:=by
 cases k with
 | ofNat m=>simp [encInt,n3ToCode,atom]
 | negSucc m =>
  simp only[encInt,n3ToCode,atom,Nat.cast_zero,zero_sub];rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];congr 1 <;> (push_cast;ring)
lemma scaleN3_spec(k:Int)(x:N3):n3ToCode (scaleN3 k x)=mul k (n3ToCode x):=by
 cases x with
 | mk xp xn xr =>
  cases k with
  | ofNat m =>
   simp only[scaleN3,n3ToCode,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,
    abs_of_nonneg (Int.natCast_nonneg m)]
   congr 1 <;> ring
  | negSucc m =>
   simp only[scaleN3,n3ToCode,mul,Nat.mul_eq,Nat.cast_mul];rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];congr 1 <;> (push_cast;ring)
lemma shiftLeft_one_eq_pow(k:Nat):((Nat.shiftLeft 1 k:Nat):Int)=(2:Int) ^ k:=by
 change (((1 <<< k:Nat):Int))=(2:Int) ^ k;rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow];rfl
lemma encExpr_spec(c:Nat) : ∀ (e:Expr),n3ToCode (encExpr c e)=encode ((2:Int) ^ c) e
  | .num k=>encInt_spec k
  | .var i=>by
    change n3ToCode ⟨Nat.shiftLeft 1 (Nat.mul c (Nat.succ i)),0,1⟩ = _;simp only[n3ToCode,encode,coeff,Nat.cast_zero,sub_zero];congr 1;rw [shiftLeft_one_eq_pow,<- pow_mul];rfl
  | .add a b=>by
    have ha:=encExpr_spec c a;have d:=encExpr_spec c b
    change n3ToCode (@N3.casesOn (fun _=>N3) (encExpr c a) fun ap an ar =>
      @N3.casesOn (fun _=>N3) (encExpr c b) fun bp bn br =>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)=_
    cases h1:encExpr c a;cases h2:encExpr c b
    rw [h1] at ha;rw [h2] at d
    simp only[encode,inc,n3ToCode,Nat.add_eq,Nat.cast_add] at ha d ⊢;rw [<- ha,<- d];congr 1 <;> ring
  | .sub a b=>by
    have ha:=encExpr_spec c a;have d:=encExpr_spec c b
    change n3ToCode (@N3.casesOn (fun _=>N3) (encExpr c a) fun ap an ar =>
      @N3.casesOn (fun _=>N3) (encExpr c b) fun bp bn br =>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)=_
    cases h1:encExpr c a;cases h2:encExpr c b
    rw [h1] at ha;rw [h2] at d
    simp only[encode,diff,n3ToCode,Nat.add_eq,Nat.cast_add] at ha d ⊢;rw [<- ha,<- d];congr 1 <;> ring
  | .neg a=>by
    have ha:=encExpr_spec c a;change n3ToCode (@N3.casesOn (fun _=>N3) (encExpr c a) fun ap an ar=>⟨an,ap,ar⟩)=_
    cases h1:encExpr c a;rw [h1] at ha
    simp only[encode,mul,n3ToCode,abs_neg,abs_one,one_mul,neg_one_mul] at ha ⊢;rw [<- ha];congr 1 <;> ring
  | .mulL k a=>by
    change n3ToCode (scaleN3 k (encExpr c a))=_;rw [scaleN3_spec,encExpr_spec c a];rfl
  | .mulR a k=>by
    change n3ToCode (scaleN3 k (encExpr c a))=_;rw [scaleN3_spec,encExpr_spec c a];rfl
lemma encFormula_sound(d:Nat){c:Context} :
    ∀ {f:Formula},seen c f->seenEnc ((2:Int) ^ d) c (encFormula d f)
  | .le a b,h=>by
    change Can ((2:Int) ^ d) c (ncodeToCode (subN3Code (encExpr d a) (encExpr d b)))
    rw [subN3Code_spec,encExpr_spec,encExpr_spec]
    refine ⟨_,diff_ok (encode_ok _ a) (encode_ok _ b),?_⟩
    rw [denote_eq,denote_eq];exact sub_nonpos.mpr h
  | .lt a b,h=>by
    have ha:=encExpr_spec d a;have e:=encExpr_spec d b
    show seenEnc ((2:Int) ^ d) c (@N3.casesOn (fun _=>EncF) (encExpr d a) fun ap an ar =>
      @N3.casesOn (fun _=>EncF) (encExpr d b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1:encExpr d a with
    | mk ap an ar =>
      cases h2:encExpr d b with
      | mk bp bn br =>
        rw [h1] at ha;rw [h2] at e
        change Can ((2:Int) ^ d) c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [normN3_spec]
        have i:HasCode ((2:Int) ^ d) (inc (diff (encode ((2:Int) ^ d) a) (encode ((2:Int) ^ d) b)) (atom 1))
            (fun x=>(form a x - form b x) + 1 * x 0) :=
          inc_ok (diff_ok (encode_ok _ a) (encode_ok _ b)) (atom_ok _ 1)
        refine ⟨fun x=>(form a x - form b x) + 1 * x 0,?_,?_⟩
        · convert i using 1
          rw [<- ha,<- e]
          simp only[inc,diff,atom,n3ToCode,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
          have g : |(1:Int)| = 1:=by decide
          congr 1 <;> linarith [g]
        · simp only[point,mul_one,denote_eq]
          have:a.denote c < b.denote c:=h
          omega
  | .alt l r,h=>h.imp (encFormula_sound d) (encFormula_sound d)
  | .both l r,h=>⟨encFormula_sound d h.1,encFormula_sound d h.2⟩
lemma encTree_present(d:Nat){c:Context} :
  ∀ {t:RArray Formula},present c t->presentEnc ((2:Int) ^ d) c (encTree d t)
 | .leaf f,h=>encFormula_sound d h
 | .branch _ a b,h=>⟨encTree_present d h.1,encTree_present d h.2⟩
lemma rget_present{base:ℤ}{c:Context} : ∀ {t:RArray EncF},presentEnc base c t -> ∀ i,seenEnc base c (rget t i)
 | .leaf _,h,_=>h
 | .branch _ _ _,h,i=>by
  show seenEnc base c (@Bool.casesOn (fun _=>EncF) (Nat.blt i _) (rget _ i) (rget _ i))
  cases Nat.blt i _
  ·exact rget_present h.2 i
  ·exact rget_present h.1 i
lemma rgetC_present{base:ℤ}{c:Context}{t:RArray EncF}(h:presentEnc base c t)(i:Nat) :
  seenEnc base c (rgetC t i):=by
 cases i <;> exact rget_present h _
lemma rset_present{base:ℤ}{c:Context} : ∀ {t:RArray EncF},presentEnc base c t ->
  ∀ (i:Nat){v:EncF},seenEnc base c v->presentEnc base c (rset t i v)
 | .leaf _,_,_,_,hv=>hv
 | .branch k a b,h,i,v,hv=>by
  show presentEnc base c (@Bool.casesOn (fun _=>RArray EncF) (Nat.blt i k) (.branch k a (rset b i v)) (.branch k (rset a i v) b))
  cases Nat.blt i k
  ·exact ⟨h.1,rset_present h.2 i hv⟩
  ·exact ⟨rset_present h.1 i hv,h.2⟩
lemma pickEnc_sound{base:ℤ}{c:Context}{a:EncF}(h:seenEnc base c a) :
  seenEnc base c (pickEnc false a)\/seenEnc base c (pickEnc true a):=by
 cases a with
 | atom _=>exact Or.inl h
 | alt _ _=>exact h
 | both _ _=>exact Or.inl h
lemma projAtom_sound{base:ℤ}{c:Context}{a:EncF}(h:seenEnc base c a) :
  Can base c (ncodeToCode (projAtom a)):=by
 cases a with
 | atom _=>exact h
 | alt _ _=>exact zero_ok base c
 | both _ _=>exact zero_ok base c
lemma cut_sound{base:ℤ}(c:Context)(a:N3)(b:LinearForm)(d:HasCode base (n3ToCode a) b)(k:Int) :
    Can base c (ncodeToCode (subN3Code a (encInt k))) \/
    Can base c (ncodeToCode (subN3Code (encInt (Int.add k 1)) a)):=by
  rw [subN3Code_spec,subN3Code_spec,encInt_spec,encInt_spec]
  rcases le_or_gt (b (point c)) k with h | h
  · left
    refine ⟨_,diff_ok d (atom_ok base k),?_⟩
    simp only[point,mul_one];omega
  · right
    refine ⟨_,diff_ok (atom_ok base (Int.add k 1)) d,?_⟩
    simp only[point,mul_one];change (k + 1) - b (point c)<=0;omega
lemma overNat_sound{a:Nat}{c:Context}{p b r:Nat}(e:0 < (a:ℤ))(f:Can (a:ℤ) c ⟨(p:Int) - b,r⟩)(d:overNat a p b r=true):False:=by
 unfold overNat at d
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at d
 apply excess e f
 ·dsimp only;omega
 ·dsimp only;omega
lemma combine_ncode{base:ℤ}{c:Context}{p neg r a:Nat}{v:NCode}(d:Can base c ⟨(p:Int) - neg,r⟩)(g:Can base c (ncodeToCode v)) :
    (v.neg=false->Can base c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) - neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩) /\
    (v.neg=true->Can base c ⟨(p:Int) - (Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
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
lemma insertUnp_present{base:ℤ}{c:Context} :
    ∀ (ef:EncF)(cur:RArray EncF)(slot nf:Nat),
      presentEnc base c cur->seenEnc base c ef->presentEnc base c (insertUnp ef cur slot nf).1
  | .atom _,cur,slot,_,h1,h=>rset_present h1 slot h
  | .alt _ _,cur,slot,_,h1,h=>rset_present h1 slot h
  | .both a b,cur,slot,nf,h1,h=>by
    change presentEnc base c
      (@Prod.casesOn (RArray EncF) Nat (fun _=>RArray EncF × Nat)
        (insertUnp a cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        insertUnp b cur1 nf nf1).1
    have ha:=insertUnp_present a cur slot (Nat.add nf 1) h1 h.1
    cases heq:insertUnp a cur slot (Nat.add nf 1) with
    | mk cur1 nf1 =>
      rw [heq] at ha;exact insertUnp_present b cur1 nf nf1 ha h.2
lemma check2_sound{a:Nat}{c:Context}{b:RArray EncF}(e:0 < (a:ℤ))(h1:presentEnc (a:ℤ) c b)(i j:Nat)(h:check2 a b i j=true):False:=by
 have f:=projAtom_sound (rgetC_present h1 i);have g:=projAtom_sound (rgetC_present h1 j);unfold check2 at h
 cases hvi:projAtom (rgetC b i) with
 | mk n1 m1 r1 =>
  cases hvj:projAtom (rgetC b j) with
  | mk n2 m2 r2 =>
   rw [hvi] at f h;rw [hvj] at g h;have d:=combine 1 g (combine 1 f (zero_ok (a:ℤ) c))
   cases n1 with
   | false =>
    cases n2 with
    | false =>
     have hc:Can (a:ℤ) c ⟨((Nat.add m1 m2:Nat):Int) - (0:Nat),(Nat.add r1 r2:Nat)⟩:=by
      convert d using 1
      simp only[inc,mul,ncodeToCode,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
       Nat.cast_add,Nat.cast_zero,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1 <;> ring
     exact overNat_sound e hc h
    | true =>
     have hc:Can (a:ℤ) c ⟨(m1:Int) - (m2:Nat),(Nat.add r1 r2:Nat)⟩:=by
      convert d using 1
      simp only[inc,mul,ncodeToCode,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
       Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1 <;> ring
     exact overNat_sound e hc h
   | true =>
    cases n2 with
    | false =>
     have hc:Can (a:ℤ) c ⟨(m2:Int) - (m1:Nat),(Nat.add r1 r2:Nat)⟩:=by
      convert d using 1
      simp only[inc,mul,ncodeToCode,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
       Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
      congr 1 <;> ring
     exact overNat_sound e hc h
    | true=>cases h
lemma payStepV_sound{b:Nat}{c:Context}{g:RArray EncF}(n i p d r a:Nat)(e:EncF)(k:seenEnc (b:ℤ) c e)(l:Can (b:ℤ) c ⟨(p:Int) - d,r⟩)(j : ∀ (rem0 p0 neg0 r0:Nat),Can (b:ℤ) c ⟨(p0:Int) - neg0,r0⟩ ->
      payLoopV b g n rem0 p0 neg0 r0=true->False)(h:(@NCode.casesOn (fun _=>Bool) (projAtom e) fun vn vm vr =>
      @Bool.casesOn (fun _=>Bool) vn
        (payLoopV b g n i (Nat.add p (Nat.mul a vm)) d (Nat.add r (Nat.mul a vr)))
        (payLoopV b g n i p (Nat.add d (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true) :
    False:=by
  have m:=projAtom_sound k;have f:=@combine_ncode (b:ℤ) c p d r a (projAtom e) l m
  cases hv:projAtom e with
  | mk vn vm vr =>
    rw [hv] at h f
    cases vn with
    | false=>exact j _ _ _ _ (f.1 rfl) h
    | true=>exact j _ _ _ _ (f.2 rfl) h
lemma payLoopV_succ(d:Nat)(b:RArray EncF)(n c p f r:Nat) :
    payLoopV d b (n + 1) c p f r =
      let g:=Nat.land c 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land c 128) 0)
        (let i:=Nat.land (Nat.shiftRight c 8) 63
         let sh:=Nat.mul i 8;let h:=Nat.shiftRight c 14;let a:=Nat.land h (Nat.sub (Nat.shiftLeft 1 sh) 1);let e:=Nat.shiftRight h sh
         @NCode.casesOn (fun _=>Bool) (projAtom (rgetC b g)) fun vn vm vr =>
           @Bool.casesOn (fun _=>Bool) vn
             (payLoopV d b n e (Nat.add p (Nat.mul a vm)) f (Nat.add r (Nat.mul a vr)))
             (payLoopV d b n e p (Nat.add f (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a:=Nat.land (Nat.shiftRight c 8) 255
         let e:=Nat.shiftRight c 16
         @NCode.casesOn (fun _=>Bool) (projAtom (rgetC b g)) fun vn vm vr =>
           @Bool.casesOn (fun _=>Bool) vn
             (payLoopV d b n e (Nat.add p (Nat.mul a vm)) f (Nat.add r (Nat.mul a vr)))
             (payLoopV d b n e p (Nat.add f (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))):=rfl
lemma payLoopV_sound{a:Nat}{c:Context}{b:RArray EncF}(d:0 < (a:ℤ))(h1:presentEnc (a:ℤ) c b) :
  ∀ (n rem p neg r:Nat),Can (a:ℤ) c ⟨(p:Int) - neg,r⟩ ->
   payLoopV a b n rem p neg r=true->False
 | 0,_,p,neg,r,hc,h=>overNat_sound d hc h
 | n + 1,rem,p,neg,r,hc,h=>by
  rw [payLoopV_succ] at h
  cases hflg:Nat.beq (Nat.land rem 128) 0 with
  | false =>
   rw [hflg] at h
   exact payStepV_sound n _ p neg r _ (rgetC b (Nat.land rem 127))
    (rgetC_present h1 _) hc (payLoopV_sound d h1 n) h
  | true =>
   rw [hflg] at h
   exact payStepV_sound n _ p neg r _ (rgetC b (Nat.land rem 127))
    (rgetC_present h1 _) hc (payLoopV_sound d h1 n) h
lemma payStepW_sound{b:Nat}{c:Context}{i:RArray EncF}(g j k p d r a:Nat)(e:EncF)(m:seenEnc (b:ℤ) c e)(n:Can (b:ℤ) c ⟨(p:Int) - d,r⟩)(l : ∀ (pos0 rem0 p0 neg0 r0:Nat),Can (b:ℤ) c ⟨(p0:Int) - neg0,r0⟩ ->
      payLoopW b i g pos0 rem0 p0 neg0 r0=true->False)(h:(@NCode.casesOn (fun _=>Bool) (projAtom e) fun vn vm vr =>
      @Bool.casesOn (fun _=>Bool) vn
        (payLoopW b i g j k (Nat.add p (Nat.mul a vm)) d (Nat.add r (Nat.mul a vr)))
        (payLoopW b i g j k p (Nat.add d (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true) :
    False:=by
  have o:=projAtom_sound m;have f:=@combine_ncode (b:ℤ) c p d r a (projAtom e) n o
  cases hv:projAtom e with
  | mk vn vm vr =>
    rw [hv] at h f
    cases vn with
    | false=>exact l _ _ _ _ _ (f.1 rfl) h
    | true=>exact l _ _ _ _ _ (f.2 rfl) h
lemma payLoopW_sound{a:Nat}{c:Context}{b:RArray EncF}(d:0 < (a:ℤ))(h1:presentEnc (a:ℤ) c b) :
  ∀ (fuel pos rem p neg r:Nat),Can (a:ℤ) c ⟨(p:Int) - neg,r⟩ ->
   payLoopW a b fuel pos rem p neg r=true->False
 | 0,_,_,p,neg,r,hc,h=>overNat_sound d hc h
 | fuel + 1,pos,rem,p,neg,r,hc,h=>by
  unfold payLoopW at h;dsimp only at h
  cases hdone:Nat.ble rem 1 with
  | true =>
   rw [hdone] at h;dsimp only at h
   exact overNat_sound d hc h
  | false =>
   rw [hdone] at h;dsimp only at h
   exact payStepW_sound fuel _ _ p neg r _ (rgetC b _)
    (rgetC_present h1 _) hc (payLoopW_sound d h1 fuel) h
lemma validU_sound(a b:Nat)(d:(b:ℤ)=(2:Int) ^ a)
    {c:Context} :
    ∀ (p:UProof)(cur:RArray EncF)(nf:Nat),
      presentEnc (b:ℤ) c cur->validU a b p cur nf=true->False
  | .vsum n k,cur,_,h1,h=>by
    have g:0 < (b:ℤ):=by rw [d];positivity
    exact payLoopV_sound g h1 n k 0 0 0 (zero_ok _ c) h
  | .wsum k,cur,_,h1,h=>by
    have g:0 < (b:ℤ):=by rw [d];positivity
    exact payLoopW_sound g h1 64 0 k 0 0 0 (zero_ok _ c) h
  | .sum2 i j,cur,_,h1,h=>by
    have g:0 < (b:ℤ):=by rw [d];positivity
    exact check2_sound g h1 i j h
  | .stepU i l r,cur,nf,h1,h=>by
    change ((@Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL=>validU a b l cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR=>validU a b r cR nR))=true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · have f:=insertUnp_present (pickEnc false (rgetC cur i)) cur i nf h1 hl
      cases hq:insertUnp (pickEnc false (rgetC cur i)) cur i nf with
      | mk cL nL =>
        rw [hq] at f h
        exact validU_sound a b d l cL nL f h.1
    · have f:=insertUnp_present (pickEnc true (rgetC cur i)) cur i nf h1 hr
      cases hq:insertUnp (pickEnc true (rgetC cur i)) cur i nf with
      | mk cR nR =>
        rw [hq] at f h
        exact validU_sound a b d r cR nR f h.2
  | .unpU i p,cur,nf,h1,h=>by
    change (@Prod.casesOn (RArray EncF) Nat (fun _=>Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1=>validU a b p c1 n1)=true at h
    have f:=insertUnp_present (rgetC cur i) cur i nf h1 (rgetC_present h1 i)
    cases hq:insertUnp (rgetC cur i) cur i nf with
    | mk c1 n1 =>
      rw [hq] at f h
      exact validU_sound a b d p c1 n1 f h
  | .cutVU v k l r,cur,nf,h1,h=>by
    let m:N3:=⟨Nat.shiftLeft 1 (Nat.mul a (Nat.succ v)),0,1⟩
    have o:HasCode (b:ℤ) (n3ToCode m) (form (.var v)):=by
      rw [d]
      change HasCode ((2:Int) ^ a) (n3ToCode (encExpr a (.var v))) (form (.var v))
      rw [encExpr_spec];exact encode_ok _ (.var v)
    change (validU a b l (rset cur nf (.atom (subN3Code m (encInt k)))) (Nat.add nf 1) &&
      validU a b r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) m))) (Nat.add nf 1))=true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c m (form (.var v)) o k with hl | hr
    ·exact validU_sound a b d l _ _ (rset_present h1 nf (v:=.atom _) hl) h.1
    ·exact validU_sound a b d r _ _ (rset_present h1 nf (v:=.atom _) hr) h.2
  | .cutEU e k l r,cur,nf,h1,h=>by
    have o:HasCode (b:ℤ) (n3ToCode (encExpr a e)) (form e):=by
      rw [d,encExpr_spec];exact encode_ok _ e
    change (validU a b l (rset cur nf (.atom (subN3Code (encExpr a e) (encInt k)))) (Nat.add nf 1) &&
      validU a b r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) (encExpr a e)))) (Nat.add nf 1))=true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr a e) (form e) o k with hl | hr
    ·exact validU_sound a b d l _ _ (rset_present h1 nf (v:=.atom _) hl) h.1
    ·exact validU_sound a b d r _ _ (rset_present h1 nf (v:=.atom _) hr) h.2
lemma _go(a:Nat)(c:Context)(t:RArray Formula)(p:UProof)(d:Nat)(h:present c t)(e:validU a (Nat.shiftLeft 1 a) p (encTree a t) d=true):False:=by
 have b:((Nat.shiftLeft 1 a:Nat) : ℤ)=(2:Int) ^ a:=shiftLeft_one_eq_pow a
 exact validU_sound a (Nat.shiftLeft 1 a) b p (encTree a t) d
  (by rw [b];exact encTree_present a h) e
noncomputable def emptyBal (d a:Nat):RArray EncF :=
  @Nat.rec (fun _=>Nat->RArray EncF)
    (fun _=>.leaf (.atom ⟨false,0,0⟩))
    (fun k ih a =>
      let b:=Nat.add a (Nat.shiftLeft 1 k)
      .branch b (ih a) (ih b))
    d a
lemma emptyBal_present(base:ℤ)(c:Context) : ∀ (d lo:Nat),presentEnc base c (emptyBal d lo)
 | 0,_=>by simpa [emptyBal,presentEnc,seenEnc,ncodeToCode] using zero_ok base c
 | d + 1,lo=>⟨emptyBal_present base c d lo,emptyBal_present base c d _⟩
noncomputable def fillList (b:Nat)(c:List Formula)(i:Nat)(a:RArray EncF):RArray EncF :=
 @List.rec Formula (fun _=>Nat->RArray EncF->RArray EncF)
  (fun _ a=>a)
  (fun f _ ih i a=>ih (Nat.add i 1) (rset a i (encFormula b f)))
  c i a
def allSeen(c:Context):List Formula->Prop
 | []=>True
 | [f]=>seen c f
 | f :: fs=>seen c f/\allSeen c fs
lemma fillList_present(a:Nat){c:Context} :
  ∀ (fs:List Formula)(i:Nat)(cur:RArray EncF),
   allSeen c fs->presentEnc ((2:Int) ^ a) c cur ->
   presentEnc ((2:Int) ^ a) c (fillList a fs i cur)
 | [],_,_,_,hcur=>hcur
 | [f],i,cur,hf,hcur=>rset_present hcur i (encFormula_sound a hf)
 | f :: g :: fs,i,cur,⟨hf,hrest⟩,hcur =>
   fillList_present a (g :: fs) (Nat.add i 1) _ hrest (rset_present hcur i (encFormula_sound a hf))
def ctxOf:Nat->List Int->Context
 | _,[]=>.leaf 0
 | _,[x]=>.leaf x
 | i,x :: xs=>.branch (Nat.add i 1) (.leaf x) (ctxOf (Nat.add i 1) xs)
lemma _goL(a d:Nat)(g:List Int)(b:List Formula)(p:UProof)(e:Nat)(h:allSeen (ctxOf 0 g) b)(f:validU a (Nat.shiftLeft 1 a) p (fillList a b 0 (emptyBal d 0)) e=true):False:=by
 have c:((Nat.shiftLeft 1 a:Nat) : ℤ)=(2:Int) ^ a:=shiftLeft_one_eq_pow a
 exact validU_sound a (Nat.shiftLeft 1 a) c p _ e
  (by rw [c];exact fillList_present a b 0 _ h (emptyBal_present _ _ d 0)) f
noncomputable section
abbrev _L{α:Type}:=@RArray.leaf α
abbrev _B{α:Type}:=@RArray.branch α
abbrev _n:=Expr.num
abbrev _v:=Expr.var
abbrev _a:=Expr.add
abbrev _s:=Expr.sub
abbrev _m:=Expr.mulL
abbrev _r:=Expr.mulR
abbrev _g:=Expr.neg
abbrev _le:=Formula.le
abbrev _lt:=Formula.lt
abbrev _p(e:Expr):Formula:=.le (.num 0) e
abbrev _al:=Formula.alt
abbrev _bo:=Formula.both
abbrev _V:=UProof.vsum
abbrev _W:=UProof.wsum
abbrev _Z:=UProof.sum2
abbrev _J:=UProof.stepU
abbrev _U:=UProof.unpU
abbrev _C:=UProof.cutVU
abbrev _E:=UProof.cutEU
abbrev _F:=Formula
abbrev _0:Formula:=.le (.num 0) (.num 0)
lemma _r0{c:Context} : seen c _0:=le_refl 0
abbrev _v0:=Expr.var 0
abbrev _v1:=Expr.var 1
abbrev _v2:=Expr.var 2
abbrev _v3:=Expr.var 3
abbrev _v4:=Expr.var 4
abbrev _v5:=Expr.var 5
abbrev _v6:=Expr.var 6
abbrev _v7:=Expr.var 7
abbrev _v8:=Expr.var 8
abbrev _v9:=Expr.var 9
abbrev _v10:=Expr.var 10
abbrev _v11:=Expr.var 11
abbrev _v12:=Expr.var 12
abbrev _v13:=Expr.var 13
abbrev _v14:=Expr.var 14
abbrev _v15:=Expr.var 15
abbrev _v16:=Expr.var 16
abbrev _v17:=Expr.var 17
abbrev _v18:=Expr.var 18
abbrev _v19:=Expr.var 19
abbrev _v20:=Expr.var 20
abbrev _v21:=Expr.var 21
abbrev _v22:=Expr.var 22
abbrev _v23:=Expr.var 23
abbrev _v24:=Expr.var 24
abbrev _v25:=Expr.var 25
abbrev _v26:=Expr.var 26
abbrev _v27:=Expr.var 27
abbrev _v28:=Expr.var 28
abbrev _v29:=Expr.var 29
abbrev _v30:=Expr.var 30
abbrev _v31:=Expr.var 31
end
end ProximityPrize.SubmissionBinaryLower.CutSumF
