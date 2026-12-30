import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uACv
variable {E:Type*} [Field E] [CharP E 2]
theorem Eqy (K D G BbK ARw At8 f₂ W a yd zd:E)
  (hd:D=f₂*W) (hw:W=G*zd+BbK*yd)
  (hk:K=a*BbK^2*At8^2+(f₂^2*ARw)*G*W*At8):
  D^2*At8*ARw+zd*K=zd*a*BbK^2*At8^2+BbK*D*At8*ARw*yd*f₂:=by
 have AFX:D^2+zd*f₂^2*G*W=BbK*D*yd*f₂:=by
  rw[hd]
  calc
   _=f₂^2*W*(W+G*zd):=by ring
   _=_:=by
    have e:W+G*zd=BbK*yd:=by
     rw[hw,add_comm (G*zd) (BbK*yd),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw[e]
    ring
 linear_combination zd*hk+At8*ARw*AFX
theorem identity (K k S D V Z G BbK ARw At8 f₁ f₂ W a yd zd:E)
  (kn:K≠0) (dn:D≠0)
  (hk:k=K^2) (hs:S=k*At8) (hd:D=f₂*W)
  (hv:V=K/D^2) (hz:Z=BbK/D^3) (hf:f₁=f₂^2*ARw)
  (hw:W=G*zd+BbK*yd)
  (he:K=a*BbK^2*At8^2+f₁*G*W*At8):
  V*S*ARw+zd*(D*V)^4=
   zd*a*Z^2*S^2/V+(BbK/D)*S*ARw*yd*f₂*V:=by
 rw[hf] at he
 have h:=Eqy K D G BbK ARw At8 f₂ W a yd zd hd hw he
 rw[hv,hz,hs,hk]
 calc
  _=(K^3/D^4)*(D^2*At8*ARw+zd*K):=by field_simp<;>ring
  _=(K^3/D^4)*(zd*a*BbK^2*At8^2+BbK*D*At8*ARw*yd*f₂):=by rw[h]
  _=_:=by field_simp<;>ring
end ProximityPrize.SubmissionBinaryLower.uACv
--CUTSUMF_ENGINE_V1_BEGIN
namespace ProximityPrize.SubmissionBinaryLower.CutSumF
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec:=ℕ→ℤ
abbrev BmJ:=Vec→ℤ
def Geg (x:Vec):Vec:=fun i=>x (i+1)
inductive ALE (base:ℤ):ℤ→ℤ→BmJ→Prop
  | done {r:ℤ} (h:0≤r):ALE base 0 r (fun _=>0)
  | put {p r:ℤ} {f:BmJ} (a:ℤ) (ha: |a| ≤r) (h:ALE base p r f):
      ALE base (a+base*p) r (fun x=>a*x 0+f (Geg x))
theorem ALE.weaken {base p r s f} (u:ALE base p r f) (h:r≤s):ALE base p s f:=by
  induction u with
  | done hn=>exact .done (hn.trans h)
  | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
theorem ALE.total {base p q r t f g} (u:ALE base p r f) (v:ALE base q t g):
    ALE base (p+q) (r+t) (fun x=>f x+g x):=by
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
      rw [show a+base*p+(b+base*q)=a+b+base*(p+q) by ring]
      convert h using 1
      funext x
      ring
theorem ALE.scale {base p r f} (k:ℤ) (u:ALE base p r f):
    ALE base (k*p) (|k| *r) (fun x=>k*f x):=by
  induction u with
  | done h=>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih=>
    have h:=ALE.put (k*a) (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k*(a+base*p)=k*a+base*(k*p) by ring]
    convert h using 1
    funext x
    ring
theorem ALE.zero {base p r f} (hb:0<base) (u:ALE base p r f)
    (bound:r<base) (balance:p=0) (x:Vec):f x=0:=by
  induction u generalizing x with
  | done=>rfl
  | @put p r f a ha _ ih=>
    have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
    have hp:p=0:=by
      by_contra UA
      rcases lt_or_gt_of_ne UA with hlt | hgt
      · have:p≤ -1:=by omega
        nlinarith
      · have:1≤p:=by omega
        nlinarith
    have ha0:a=0:=by rw [hp,mul_zero,add_zero] at balance;exact balance
    simp only [ha0,zero_mul,zero_add]
    exact ih bound hp _
structure Code where
  val:ℤ
  rad:ℤ
def coeff (base:ℤ) (i:ℕ):Code:=⟨base ^ i,1⟩
def inc (u v:Code):Code:=⟨u.val+v.val,u.rad+v.rad⟩
def mul (a:ℤ) (u:Code):Code:=⟨a*u.val, |a| *u.rad⟩
def atom (n:ℤ):Code:=⟨n, |n|⟩
def diff (u v:Code):Code:=⟨u.val -v.val,u.rad+v.rad⟩
abbrev Agv (base:ℤ) (q:Code) (f:BmJ):=ALE base q.val q.rad f
theorem Dz2 (base:ℤ) (i:ℕ):Agv base (coeff base i) (fun x=>x i):=by
  induction i with
  | zero=>
    have a:=ALE.put (base:=base) 1 (show |(1:ℤ)| ≤1 by decide) (.done (by decide))
    simpa [Agv,coeff] using a
  | succ i ih=>
    have a:=ALE.put (base:=base) 0 (show |(0:ℤ)| ≤(coeff base i).rad by simp [coeff]) ih
    simpa [Agv,coeff,Geg,pow_succ'] using a
theorem Bo3 (base:ℤ) (n:ℤ):Agv base (atom n) (fun x=>n*x 0):=by
  have a:=ALE.put (base:=base) n (le_refl |n|) (.done (abs_nonneg n))
  simpa [Agv,atom] using a
theorem GYp {base u v f g} (a:Agv base u f) (b:Agv base v g):
    Agv base (inc u v) (fun x=>f x+g x):=a.total b
theorem FH5 {base u f} (k:ℤ) (a:Agv base u f):
    Agv base (mul k u) (fun x=>k*f x):=a.scale k
theorem BmQ {base u v f g} (a:Agv base u f) (b:Agv base v g):
    Agv base (diff u v) (fun x=>f x -g x):=by
  have c:=a.total (b.scale (-1))
  simpa [Agv,diff,sub_eq_add_neg] using c
def form (e:Expr):BmJ
  | x=>match e with
    | .num k=>k*x 0
    | .var i=>x (i+1)
    | .add a b=>form a x+form b x
    | .sub a b=>form a x -form b x
    | .neg a=> -form a x
    | .mulL k a=>k*form a x
    | .mulR a k=>k*form a x
def encode (base:ℤ):Expr→Code
  | .num k=>atom k
  | .var i=>coeff base (i+1)
  | .add a b=>inc (encode base a) (encode base b)
  | .sub a b=>diff (encode base a) (encode base b)
  | .neg a=>mul (-1) (encode base a)
  | .mulL k a=>mul k (encode base a)
  | .mulR a k=>mul k (encode base a)
theorem DZg (base:ℤ) (e:Expr):Agv base (encode base e) (form e):=by
  induction e with
  | num k=>exact Bo3 base k
  | var i=>exact Dz2 base (i+1)
  | add a b p q=>exact GYp p q
  | sub a b p q=>exact BmQ p q
  | neg a p=>simpa [encode,form] using FH5 (-1) p
  | mulL k a p=>exact FH5 k p
  | mulR a k p=>exact FH5 k p
def jJ (c:Context):Vec
  | 0=>1
  | i+1=>c.get i
theorem denote_eq (c:Context) (e:Expr):form e (jJ c)=e.denote c:=by
  induction e with
  | num k=>simp [form,jJ,Expr.denote]
  | var i=>rfl
  | add a b p q=>simp [form,Expr.denote,p,q]
  | sub a b p q=>simp [form,Expr.denote,p,q]
  | neg a p=>simp [form,Expr.denote,p]
  | mulL k a p=>simp [form,Expr.denote,p]
  | mulR a k p=>simp [form,Expr.denote,p,mul_comm]
inductive Lh where
  | le:Expr→Expr→Lh
  | lt:Expr→Expr→Lh
  | alt:Lh→Lh→Lh
  | both:Lh→Lh→Lh
def seen (c:Context):Lh→Prop
  | .le a b=>a.denote c≤b.denote c
  | .lt a b=>a.denote c<b.denote c
  | .alt a b=>seen c a∨seen c b
  | .both a b=>seen c a∧seen c b
def present (c:Context):RArray Lh→Prop
  | .leaf f=>seen c f
  | .branch _ a b=>present c a∧present c b
def Can (base:ℤ) (c:Context) (q:Code):Prop:=
  ∃ f:BmJ,Agv base q f∧f (jJ c)≤0
theorem BDq (base:ℤ) (c:Context):Can base c ⟨0,0⟩:=
  ⟨fun _=>0, .done (le_refl 0),le_refl 0⟩
theorem combine {base:ℤ} {c:Context} {u v:Code} (m:ℕ) (p:Can base c u) (q:Can base c v):
    Can base c (inc (mul (m:ℤ) u) v):=by
  obtain ⟨f,a,s⟩:=p
  obtain ⟨g,b,t⟩:=q
  exact ⟨_,(a.scale (m:ℤ)).total b,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
theorem AKg {base:ℤ} {c:Context} {x:Code} (hb:0<base) (p:Can base c x)
    (h1:0<x.val) (h2:x.rad+x.val<base):False:=by
  obtain ⟨f,a,u⟩:=p
  have d:=BmQ a (Bo3 base x.val)
  have small:(diff x (atom x.val)).rad<base:=by
    simpa [diff,atom,abs_of_pos h1] using h2
  have eq:(diff x (atom x.val)).val=0:=by simp [diff,atom]
  have z:=d.zero hb small eq (jJ c)
  have m:f (jJ c)=x.val:=by
    have:f (jJ c) -x.val*1=0:=by simpa [jJ] using z
    omega
  omega
structure N3 where
  p:Nat
  n:Nat
  r:Nat
structure AKO where
  neg:Bool
  mag:Nat
  rad:Nat
inductive AA2 where
  | atom:AKO→AA2
  | alt:AA2→AA2→AA2
  | both:AA2→AA2→AA2
inductive BIg where
  | vsum:Nat→Nat→BIg
  | wsum:Nat→BIg
  | EOZ:Nat→Nat→BIg
  | stepU:Nat→BIg→BIg→BIg
  | unpU:Nat→BIg→BIg
  | cutVU:Nat→Int→BIg→BIg→BIg
  | cutEU:Expr→Int→BIg→BIg→BIg
noncomputable def APR (shift:Nat) (e:Expr):N3:=
  @Expr.rec (fun _=>N3)
    (fun k=>@Int.casesOn (fun _=>N3) k
      (fun m=>⟨m,0,m⟩)
      (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩))
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)),0,1⟩)
    (fun _ _ x y=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>
      @N3.casesOn (fun _=>N3) y fun yp yn yr=>
        ⟨Nat.add xp yp,Nat.add xn yn,Nat.add xr yr⟩)
    (fun _ _ x y=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>
      @N3.casesOn (fun _=>N3) y fun yp yn yr=>
        ⟨Nat.add xp yn,Nat.add xn yp,Nat.add xr yr⟩)
    (fun _ x=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>⟨xn,xp,xr⟩)
    (fun k _ x=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>
        ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
      (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr=>
        ⟨Nat.mul m' xn,Nat.mul m' xp,Nat.mul m' xr⟩))
    (fun _ k x=>@Int.casesOn (fun _=>N3) k
      (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>
        ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
      (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr=>
        ⟨Nat.mul m' xn,Nat.mul m' xp,Nat.mul m' xr⟩))
    e
noncomputable def BTp (p n r:Nat):AKO:=
  @Bool.casesOn (fun _=>AKO) (Nat.ble n p)
    ⟨true,Nat.sub n p,r⟩
    ⟨false,Nat.sub p n,r⟩
noncomputable def D1Y (k:Int) (x:N3):N3:=
  @Int.casesOn (fun _=>N3) k
    (fun m=>@N3.casesOn (fun _=>N3) x fun xp xn xr=>
      ⟨Nat.mul m xp,Nat.mul m xn,Nat.mul m xr⟩)
    (fun m=>let m':=Nat.succ m;@N3.casesOn (fun _=>N3) x fun xp xn xr=>
      ⟨Nat.mul m' xn,Nat.mul m' xp,Nat.mul m' xr⟩)
noncomputable def B4w (a b:N3):AKO:=
  @N3.casesOn (fun _=>AKO) a fun ap an ar=>
    @N3.casesOn (fun _=>AKO) b fun bp bn br=>
      BTp (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)
noncomputable def B5B (k:Int):N3:=
  @Int.casesOn (fun _=>N3) k
    (fun m=>⟨m,0,m⟩)
    (fun m=>let m':=Nat.succ m;⟨0,m',m'⟩)
noncomputable def DD3 (shift:Nat) (f:Lh):AA2:=
  @Lh.rec (fun _=>AA2)
    (fun a b=> .atom (B4w (APR shift a) (APR shift b)))
    (fun a b=>@N3.casesOn (fun _=>AA2) (APR shift a) fun ap an ar=>
      @N3.casesOn (fun _=>AA2) (APR shift b) fun bp bn br=>
        .atom (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ il ir=> .alt il ir)
    (fun _ _ il ir=> .both il ir)
    f
noncomputable def CCx (shift:Nat) (t:RArray Lh):RArray AA2:=
  @RArray.rec Lh (fun _=>RArray AA2)
    (fun f=> .leaf (DD3 shift f))
    (fun k _ _ il ir=> .branch k il ir)
    t
noncomputable def Biw {α:Type} (t:RArray α) (i:Nat):α:=
  @RArray.rec α (fun _=>α)
    (fun x=>x)
    (fun k _ _ il ir=>@Bool.casesOn (fun _=>α) (Nat.blt i k) ir il)
    t
noncomputable def AcZ {α:Type} (t:RArray α) (i:Nat):α:=
  @Nat.casesOn (fun _=>α) i (Biw t 0) (fun j=>Biw t (Nat.succ j))
noncomputable def A1I {α:Type} (t:RArray α) (i:Nat) (v:α):RArray α:=
  @RArray.rec α (fun _=>RArray α)
    (fun _=> .leaf v)
    (fun k a b il ir=>@Bool.casesOn (fun _=>RArray α) (Nat.blt i k) (.branch k a ir) (.branch k il b))
    t
noncomputable def A4v (s:Bool) (ef:AA2):AA2:=
  @AA2.casesOn (fun _=>AA2) ef
    (fun v=> .atom v)
    (fun l r=>@Bool.casesOn (fun _=>AA2) s l r)
    (fun l r=> .both l r)
noncomputable def Bxz (ef:AA2):AKO:=
  @AA2.casesOn (fun _=>AKO) ef
    (fun v=>v)
    (fun _ _=>⟨false,0,0⟩)
    (fun _ _=>⟨false,0,0⟩)
noncomputable def Bjq (AUT p neg r:Nat):Bool:=
  Nat.ble (Nat.succ neg) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add neg AUT)
noncomputable def B4u (ef:AA2):RArray AA2→Nat→Nat→RArray AA2 × Nat:=
  @AA2.rec (fun _=>RArray AA2→Nat→Nat→RArray AA2 × Nat)
    (fun v cur AsB nf=>(A1I cur AsB (.atom v),nf))
    (fun l r _ _ cur AsB nf=>(A1I cur AsB (.alt l r),nf))
    (fun _ _ ihl ihr cur AsB nf=>
      @Prod.casesOn (RArray AA2) Nat (fun _=>RArray AA2 × Nat)
        (ihl cur AsB (Nat.add nf 1)) fun cur1 nf1=>
        ihr cur1 nf nf1)
    ef
noncomputable def Dav (AUT:Nat) (cur:RArray AA2) (i j:Nat):Bool:=
  @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur i)) fun n1 m1 r1=>
    @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur j)) fun n2 m2 r2=>
      @Bool.casesOn (fun _=>Bool) n1
        (@Bool.casesOn (fun _=>Bool) n2
          (Bjq AUT (Nat.add m1 m2) 0 (Nat.add r1 r2))
          (Bjq AUT m1 m2 (Nat.add r1 r2)))
        (@Bool.casesOn (fun _=>Bool) n2
          (Bjq AUT m2 m1 (Nat.add r1 r2))
          false)
noncomputable def CWe (AUT:Nat) (cur:RArray AA2) (n:Nat):
    Nat→Nat→Nat→Nat→Bool:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Bool)
    (fun _ p neg r=>Bjq AUT p neg r)
    (fun _ ih rem p neg r=>
      let idx:=Nat.land rem 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb:=Nat.land (Nat.shiftRight rem 8) 63
         let sh:=Nat.mul nb 8
         let r1:=Nat.shiftRight rem 14
         let a:=Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let BMy:=Nat.shiftRight r1 sh
         @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur idx)) fun vn vm vr=>
           @Bool.casesOn (fun _=>Bool) vn
             (ih BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a:=Nat.land (Nat.shiftRight rem 8) 255
         let BMy:=Nat.shiftRight rem 16
         @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur idx)) fun vn vm vr=>
           @Bool.casesOn (fun _=>Bool) vn
             (ih BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))))
    n
--AG_BIN5_CUTSUM_V2_77
noncomputable def Fl8 (AUT:Nat) (cur:RArray AA2) (fuel:Nat):
    Nat→Nat→Nat→Nat→Nat→Bool:=
  @Nat.rec (fun _=>Nat→Nat→Nat→Nat→Nat→Bool)
    (fun _ _ p neg r=>Bjq AUT p neg r)
    (fun _ ih pos rem p neg r=>
      @Bool.casesOn (fun _=>Bool) (Nat.ble rem 1)
        (let g0:=Nat.land rem 7
         let CHO:=Nat.beq g0 7
         let O1:=@Bool.casesOn (fun _=>Nat) CHO g0 (Nat.land (Nat.shiftRight rem 3) 127)
         let r1:=@Bool.casesOn (fun _=>Nat) CHO (Nat.shiftRight rem 3) (Nat.shiftRight rem 10)
         let idx:=Nat.add pos O1
         let pos':=Nat.add idx 1
         let tag:=Nat.land r1 3
         let r2:=Nat.shiftRight r1 2
         let aw:Nat × Nat:=
           @Bool.casesOn (fun _=>Nat × Nat) (Nat.beq tag 0)
             (@Bool.casesOn (fun _=>Nat × Nat) (Nat.beq tag 1)
               (@Bool.casesOn (fun _=>Nat × Nat) (Nat.beq tag 2)
                 (let nb:=Nat.land r2 15
                  let sh:=@Bool.casesOn (fun _=>Nat) (Nat.beq nb 15) (Nat.mul (Nat.add nb 1) 4) 128
                  let r3:=Nat.shiftRight r2 4
                  (Nat.add (Nat.land r3 (Nat.sub (Nat.shiftLeft 1 sh) 1)) 1,Nat.shiftRight r3 sh))
                 (Nat.add (Nat.land r2 63) 10,Nat.shiftRight r2 6))
               (Nat.add (Nat.land r2 7) 2,Nat.shiftRight r2 3))
             (1,r2)
         @Prod.casesOn Nat Nat (fun _=>Bool) aw fun a BMy=>
           @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur idx)) fun vn vm vr=>
             @Bool.casesOn (fun _=>Bool) vn
               (ih pos' BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
               (ih pos' BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (Bjq AUT p neg r))
    fuel
noncomputable def Ccz (shift AUT:Nat) (p:BIg):
    RArray AA2→Nat→Bool:=
  @BIg.rec (fun _=>RArray AA2→Nat→Bool)
    (fun n k cur _=>CWe AUT cur n k 0 0 0)
    (fun k cur _=>Fl8 AUT cur 64 0 k 0 0 0)
    (fun i j cur _=>Dav AUT cur i j)
    (fun i _ _ ihl ihr cur nf=>
      let yL:=AcZ cur i
      (@Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u (A4v false yL) cur i nf) fun cL nL=>ihl cL nL) &&
      (@Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u (A4v true yL) cur i nf) fun cR nR=>ihr cR nR))
    (fun i _ ih cur nf=>
      let yL:=AcZ cur i
      @Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u yL cur i nf) fun c1 n1=>ih c1 n1)
    (fun v k _ _ ihl ihr cur nf=>
      let ev:N3:=⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)),0,1⟩
      let nf1:=Nat.add nf 1
      ihl (A1I cur nf (.atom (B4w ev (B5B k)))) nf1 &&
      ihr (A1I cur nf (.atom (B4w (B5B (Int.add k 1)) ev))) nf1)
    (fun e k _ _ ihl ihr cur nf=>
      let ev:=APR shift e
      let nf1:=Nat.add nf 1
      ihl (A1I cur nf (.atom (B4w ev (B5B k)))) nf1 &&
      ihr (A1I cur nf (.atom (B4w (B5B (Int.add k 1)) ev))) nf1)
    p
def A4C (v:AKO):Code:=
  ⟨if v.neg then -(v.mag:Int) else (v.mag:Int),(v.rad:Int)⟩
def BEp (x:N3):Code:=
  ⟨(x.p:Int) -(x.n:Int),(x.r:Int)⟩
def Ae3 (base:ℤ) (c:Context):AA2→Prop
  | .atom v=>Can base c (A4C v)
  | .alt l r=>Ae3 base c l∨Ae3 base c r
  | .both l r=>Ae3 base c l∧Ae3 base c r
def Ad5 (base:ℤ) (c:Context):RArray AA2→Prop
  | .leaf v=>Ae3 base c v
  | .branch _ a b=>Ad5 base c a∧Ad5 base c b
theorem DPC (p n r:Nat):A4C (BTp p n r)=⟨(p:Int) -(n:Int),(r:Int)⟩:=by
  unfold BTp A4C
  by_cases h:n≤p
  · have hb:Nat.ble n p=true:=Nat.ble_eq.mpr h
    rw [hb];simp;omega
  · have hb:Nat.ble n p=false:=by
      cases hc:Nat.ble n p with
      | false=>rfl
      | true=>exact absurd (Nat.ble_eq.mp hc) h
    rw [hb];simp;omega
theorem FDE (a b:N3):
    A4C (B4w a b)=diff (BEp a) (BEp b):=by
  cases a with
  | mk ap an ar=>
    cases b with
    | mk bp bn br=>
      change A4C (BTp (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br))=_
      rw [DPC]
      simp only [diff,BEp,Nat.add_eq,Nat.cast_add]
      congr 1<;>ring
theorem FDf (k:Int):BEp (B5B k)=atom k:=by
  cases k with
  | ofNat m=>simp [B5B,BEp,atom]
  | negSucc m=>
    simp only [B5B,BEp,atom,Nat.cast_zero,zero_sub]
    rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
    congr 1<;>(push_cast;ring)
theorem GSF (k:Int) (x:N3):BEp (D1Y k x)=mul k (BEp x):=by
  cases x with
  | mk xp xn xr=>
    cases k with
    | ofNat m=>
      simp only [D1Y,BEp,mul,Nat.mul_eq,Nat.cast_mul,Int.ofNat_eq_coe,
        abs_of_nonneg (Int.natCast_nonneg m)]
      congr 1<;>ring
    | negSucc m=>
      simp only [D1Y,BEp,mul,Nat.mul_eq,Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq]
      congr 1<;>(push_cast;ring)
theorem Fj3 (k:Nat):((Nat.shiftLeft 1 k:Nat):Int)=(2:Int) ^ k:=by
  change (((1<<<k:Nat):Int))=(2:Int) ^ k
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow];rfl
theorem A5Y (shift:Nat):∀ (e:Expr),BEp (APR shift e)=encode ((2:Int) ^ shift) e
  | .num k=>FDf k
  | .var i=>by
    change BEp ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)),0,1⟩=_
    simp only [BEp,encode,coeff,Nat.cast_zero,sub_zero]
    congr 1
    rw [Fj3,← pow_mul];rfl
  | .add a b=>by
    have ha:=A5Y shift a;have hb:=A5Y shift b
    change BEp (@N3.casesOn (fun _=>N3) (APR shift a) fun ap an ar=>
      @N3.casesOn (fun _=>N3) (APR shift b) fun bp bn br=>
        ⟨Nat.add ap bp,Nat.add an bn,Nat.add ar br⟩)=_
    cases h1:APR shift a;cases h2:APR shift b
    rw [h1] at ha;rw [h2] at hb
    simp only [encode,inc,BEp,Nat.add_eq,Nat.cast_add] at ha hb ⊢
    rw [← ha,← hb];congr 1<;>ring
  | .sub a b=>by
    have ha:=A5Y shift a;have hb:=A5Y shift b
    change BEp (@N3.casesOn (fun _=>N3) (APR shift a) fun ap an ar=>
      @N3.casesOn (fun _=>N3) (APR shift b) fun bp bn br=>
        ⟨Nat.add ap bn,Nat.add an bp,Nat.add ar br⟩)=_
    cases h1:APR shift a;cases h2:APR shift b
    rw [h1] at ha;rw [h2] at hb
    simp only [encode,diff,BEp,Nat.add_eq,Nat.cast_add] at ha hb ⊢
    rw [← ha,← hb];congr 1<;>ring
  | .neg a=>by
    have ha:=A5Y shift a
    change BEp (@N3.casesOn (fun _=>N3) (APR shift a) fun ap an ar=>⟨an,ap,ar⟩)=_
    cases h1:APR shift a;rw [h1] at ha
    simp only [encode,mul,BEp,abs_neg,abs_one,one_mul,neg_one_mul] at ha ⊢
    rw [← ha];congr 1<;>ring
  | .mulL k a=>by
    change BEp (D1Y k (APR shift a))=_
    rw [GSF,A5Y shift a];rfl
  | .mulR a k=>by
    change BEp (D1Y k (APR shift a))=_
    rw [GSF,A5Y shift a];rfl
theorem BrW (shift:Nat) {c:Context}:
    ∀ {f:Lh},seen c f→Ae3 ((2:Int) ^ shift) c (DD3 shift f)
  | .le a b,h=>by
    change Can ((2:Int) ^ shift) c (A4C (B4w (APR shift a) (APR shift b)))
    rw [FDE,A5Y,A5Y]
    refine ⟨_,BmQ (DZg _ a) (DZg _ b),?_⟩
    rw [denote_eq,denote_eq];exact sub_nonpos.mpr h
  | .lt a b,h=>by
    have ha:=A5Y shift a;have hb:=A5Y shift b
    show Ae3 ((2:Int) ^ shift) c (@N3.casesOn (fun _=>AA2) (APR shift a) fun ap an ar=>
      @N3.casesOn (fun _=>AA2) (APR shift b) fun bp bn br=>
        .atom (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1:APR shift a with
    | mk ap an ar=>
      cases h2:APR shift b with
      | mk bp bn br=>
        rw [h1] at ha;rw [h2] at hb
        change Can ((2:Int) ^ shift) c (A4C (BTp (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [DPC]
        have hd:Agv ((2:Int) ^ shift) (inc (diff (encode ((2:Int) ^ shift) a) (encode ((2:Int) ^ shift) b)) (atom 1))
            (fun x=>(form a x -form b x)+1*x 0):=
          GYp (BmQ (DZg _ a) (DZg _ b)) (Bo3 _ 1)
        refine ⟨fun x=>(form a x -form b x)+1*x 0,?_,?_⟩
        · convert hd using 1
          rw [← ha,← hb]
          simp only [inc,diff,atom,BEp,Nat.add_eq,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
          have h1': |(1:Int)| =1:=by decide
          congr 1<;>linarith [h1']
        · simp only [jJ,mul_one,denote_eq]
          have:a.denote c<b.denote c:=h
          omega
  | .alt l r,h=>h.imp (BrW shift) (BrW shift)
  | .both l r,h=>⟨BrW shift h.1,BrW shift h.2⟩
theorem CCe (shift:Nat) {c:Context}:
    ∀ {t:RArray Lh},present c t→Ad5 ((2:Int) ^ shift) c (CCx shift t)
  | .leaf f,h=>BrW shift h
  | .branch _ a b,h=>⟨CCe shift h.1,CCe shift h.2⟩
theorem CWN {base:ℤ} {c:Context}:∀ {t:RArray AA2},Ad5 base c t→∀ i,Ae3 base c (Biw t i)
  | .leaf _,h,_=>h
  | .branch _ _ _,h,i=>by
    show Ae3 base c (@Bool.casesOn (fun _=>AA2) (Nat.blt i _) (Biw _ i) (Biw _ i))
    cases Nat.blt i _
    · exact CWN h.2 i
    · exact CWN h.1 i
theorem BmE {base:ℤ} {c:Context} {t:RArray AA2} (h:Ad5 base c t) (i:Nat):
    Ae3 base c (AcZ t i):=by
  cases i<;>exact CWN h _
theorem BTf {base:ℤ} {c:Context}:∀ {t:RArray AA2},Ad5 base c t→
    ∀ (i:Nat) {v:AA2},Ae3 base c v→Ad5 base c (A1I t i v)
  | .leaf _,_,_,_,hv=>hv
  | .branch k a b,h,i,v,hv=>by
    show Ad5 base c (@Bool.casesOn (fun _=>RArray AA2) (Nat.blt i k) (.branch k a (A1I b i v)) (.branch k (A1I a i v) b))
    cases Nat.blt i k
    · exact ⟨h.1,BTf h.2 i hv⟩
    · exact ⟨BTf h.1 i hv,h.2⟩
theorem DO7 {base:ℤ} {c:Context} {ef:AA2} (h:Ae3 base c ef):
    Ae3 base c (A4v false ef)∨Ae3 base c (A4v true ef):=by
  cases ef with
  | atom _=>exact Or.inl h
  | alt _ _=>exact h
  | both _ _=>exact Or.inl h
theorem EpY {base:ℤ} {c:Context} {ef:AA2} (h:Ae3 base c ef):
    Can base c (A4C (Bxz ef)):=by
  cases ef with
  | atom _=>exact h
  | alt _ _=>exact BDq base c
  | both _ _=>exact BDq base c
theorem GTV {base:ℤ} (c:Context) (ev:N3) (fe:BmJ) (hfe:Agv base (BEp ev) fe) (k:Int):
    Can base c (A4C (B4w ev (B5B k)))∨
    Can base c (A4C (B4w (B5B (Int.add k 1)) ev)):=by
  rw [FDE,FDE,FDf,FDf]
  rcases le_or_gt (fe (jJ c)) k with h | h
  · left
    refine ⟨_,BmQ hfe (Bo3 base k),?_⟩
    simp only [jJ,mul_one];omega
  · right
    refine ⟨_,BmQ (Bo3 base (Int.add k 1)) hfe,?_⟩
    simp only [jJ,mul_one];change (k+1) -fe (jJ c)≤0;omega
theorem CcW {AUT:Nat} {c:Context} {p neg r:Nat}
    (hb:0<(AUT:ℤ)) (hc:Can (AUT:ℤ) c ⟨(p:Int) -neg,r⟩)
    (ho:Bjq AUT p neg r=true):False:=by
  unfold Bjq at ho
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at ho
  apply AKg hb hc
  · dsimp only;omega
  · dsimp only;omega
theorem Cwp {base:ℤ} {c:Context} {p neg r a:Nat} {v:AKO}
    (hc:Can base c ⟨(p:Int) -neg,r⟩) (hv:Can base c (A4C v)):
    (v.neg=false→Can base c ⟨((Nat.add p (Nat.mul a v.mag):Nat):Int) -neg,(Nat.add r (Nat.mul a v.rad):Nat)⟩)∧
    (v.neg=true→Can base c ⟨(p:Int) -(Nat.add neg (Nat.mul a v.mag):Nat),(Nat.add r (Nat.mul a v.rad):Nat)⟩):=by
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
theorem Dyu {base:ℤ} {c:Context}:
    ∀ (ef:AA2) (cur:RArray AA2) (AsB nf:Nat),
      Ad5 base c cur→Ae3 base c ef→Ad5 base c (B4u ef cur AsB nf).1
  | .atom _,cur,AsB,_,h1,h=>BTf h1 AsB h
  | .alt _ _,cur,AsB,_,h1,h=>BTf h1 AsB h
  | .both a b,cur,AsB,nf,h1,h=>by
    change Ad5 base c
      (@Prod.casesOn (RArray AA2) Nat (fun _=>RArray AA2 × Nat)
        (B4u a cur AsB (Nat.add nf 1)) fun cur1 nf1=>
        B4u b cur1 nf nf1).1
    have ha:=Dyu a cur AsB (Nat.add nf 1) h1 h.1
    cases heq:B4u a cur AsB (Nat.add nf 1) with
    | mk cur1 nf1=>
      rw [heq] at ha
      exact Dyu b cur1 nf nf1 ha h.2
theorem Ial {AUT:Nat} {c:Context} {cur:RArray AA2}
    (hb:0<(AUT:ℤ)) (h1:Ad5 (AUT:ℤ) c cur) (i j:Nat)
    (h:Dav AUT cur i j=true):False:=by
  have hi:=EpY (BmE h1 i)
  have hj:=EpY (BmE h1 j)
  unfold Dav at h
  cases hvi:Bxz (AcZ cur i) with
  | mk n1 m1 r1=>
    cases hvj:Bxz (AcZ cur j) with
    | mk n2 m2 r2=>
      rw [hvi] at hi h
      rw [hvj] at hj h
      have AZ0:=combine 1 hj (combine 1 hi (BDq (AUT:ℤ) c))
      cases n1 with
      | false=>
        cases n2 with
        | false=>
          have hc:Can (AUT:ℤ) c ⟨((Nat.add m1 m2:Nat):Int) -(0:Nat),(Nat.add r1 r2:Nat)⟩:=by
            convert AZ0 using 1
            simp only [inc,mul,A4C,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
              Nat.cast_add,Nat.cast_zero,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1<;>ring
          exact CcW hb hc h
        | true=>
          have hc:Can (AUT:ℤ) c ⟨(m1:Int) -(m2:Nat),(Nat.add r1 r2:Nat)⟩:=by
            convert AZ0 using 1
            simp only [inc,mul,A4C,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
              Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1<;>ring
          exact CcW hb hc h
      | true=>
        cases n2 with
        | false=>
          have hc:Can (AUT:ℤ) c ⟨(m2:Int) -(m1:Nat),(Nat.add r1 r2:Nat)⟩:=by
            convert AZ0 using 1
            simp only [inc,mul,A4C,Bool.false_eq_true,↓reduceIte,Nat.add_eq,
              Nat.cast_add,abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1<;>ring
          exact CcW hb hc h
        | true=>cases h
theorem GRq {AUT:Nat} {c:Context} {cur:RArray AA2}
    (n BMy p neg r a:Nat) (ef:AA2)
    (hef:Ae3 (AUT:ℤ) c ef) (hc:Can (AUT:ℤ) c ⟨(p:Int) -neg,r⟩)
    (ih:∀ (D82 p0 neg0 r0:Nat),Can (AUT:ℤ) c ⟨(p0:Int) -neg0,r0⟩→
      CWe AUT cur n D82 p0 neg0 r0=true→False)
    (h:(@AKO.casesOn (fun _=>Bool) (Bxz ef) fun vn vm vr=>
      @Bool.casesOn (fun _=>Bool) vn
        (CWe AUT cur n BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (CWe AUT cur n BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true):
    False:=by
  have hp:=EpY hef
  have AZ0:=@Cwp (AUT:ℤ) c p neg r a (Bxz ef) hc hp
  cases hv:Bxz ef with
  | mk vn vm vr=>
    rw [hv] at h AZ0
    cases vn with
    | false=>exact ih _ _ _ _ (AZ0.1 rfl) h
    | true=>exact ih _ _ _ _ (AZ0.2 rfl) h
theorem Iah (AUT:Nat) (cur:RArray AA2) (n rem p neg r:Nat):
    CWe AUT cur (n+1) rem p neg r=
      let idx:=Nat.land rem 127
      @Bool.casesOn (fun _=>Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb:=Nat.land (Nat.shiftRight rem 8) 63
         let sh:=Nat.mul nb 8
         let r1:=Nat.shiftRight rem 14
         let a:=Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let BMy:=Nat.shiftRight r1 sh
         @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur idx)) fun vn vm vr=>
           @Bool.casesOn (fun _=>Bool) vn
             (CWe AUT cur n BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (CWe AUT cur n BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a:=Nat.land (Nat.shiftRight rem 8) 255
         let BMy:=Nat.shiftRight rem 16
         @AKO.casesOn (fun _=>Bool) (Bxz (AcZ cur idx)) fun vn vm vr=>
           @Bool.casesOn (fun _=>Bool) vn
             (CWe AUT cur n BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (CWe AUT cur n BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))):=rfl
theorem FDC {AUT:Nat} {c:Context} {cur:RArray AA2}
    (hb:0<(AUT:ℤ)) (h1:Ad5 (AUT:ℤ) c cur):
    ∀ (n rem p neg r:Nat),Can (AUT:ℤ) c ⟨(p:Int) -neg,r⟩→
      CWe AUT cur n rem p neg r=true→False
  | 0,_,p,neg,r,hc,h=>CcW hb hc h
  | n+1,rem,p,neg,r,hc,h=>by
    rw [Iah] at h
    cases hflg:Nat.beq (Nat.land rem 128) 0 with
    | false=>
      rw [hflg] at h
      exact GRq n _ p neg r _ (AcZ cur (Nat.land rem 127))
        (BmE h1 _) hc (FDC hb h1 n) h
    | true=>
      rw [hflg] at h
      exact GRq n _ p neg r _ (AcZ cur (Nat.land rem 127))
        (BmE h1 _) hc (FDC hb h1 n) h
theorem ONY {AUT:Nat} {c:Context} {cur:RArray AA2}
    (fuel pos' BMy p neg r a:Nat) (ef:AA2)
    (hef:Ae3 (AUT:ℤ) c ef) (hc:Can (AUT:ℤ) c ⟨(p:Int) -neg,r⟩)
    (ih:∀ (pos0 D82 p0 neg0 r0:Nat),Can (AUT:ℤ) c ⟨(p0:Int) -neg0,r0⟩→
      Fl8 AUT cur fuel pos0 D82 p0 neg0 r0=true→False)
    (h:(@AKO.casesOn (fun _=>Bool) (Bxz ef) fun vn vm vr=>
      @Bool.casesOn (fun _=>Bool) vn
        (Fl8 AUT cur fuel pos' BMy (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (Fl8 AUT cur fuel pos' BMy p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))=true):
    False:=by
  have hp:=EpY hef
  have AZ0:=@Cwp (AUT:ℤ) c p neg r a (Bxz ef) hc hp
  cases hv:Bxz ef with
  | mk vn vm vr=>
    rw [hv] at h AZ0
    cases vn with
    | false=>exact ih _ _ _ _ _ (AZ0.1 rfl) h
    | true=>exact ih _ _ _ _ _ (AZ0.2 rfl) h
theorem LEs {AUT:Nat} {c:Context} {cur:RArray AA2}
    (hb:0<(AUT:ℤ)) (h1:Ad5 (AUT:ℤ) c cur):
    ∀ (fuel pos rem p neg r:Nat),Can (AUT:ℤ) c ⟨(p:Int) -neg,r⟩→
      Fl8 AUT cur fuel pos rem p neg r=true→False
  | 0,_,_,p,neg,r,hc,h=>CcW hb hc h
  | fuel+1,pos,rem,p,neg,r,hc,h=>by
    unfold Fl8 at h
    dsimp only at h
    cases hdone:Nat.ble rem 1 with
    | true=>
      rw [hdone] at h;dsimp only at h
      exact CcW hb hc h
    | false=>
      rw [hdone] at h;dsimp only at h
      exact ONY fuel _ _ p neg r _ (AcZ cur _)
        (BmE h1 _) hc (LEs hb h1 fuel) h
theorem Cpr (shift AUT:Nat) (heq:(AUT:ℤ)=(2:Int) ^ shift)
    {c:Context}:
    ∀ (p:BIg) (cur:RArray AA2) (nf:Nat),
      Ad5 (AUT:ℤ) c cur→Ccz shift AUT p cur nf=true→False
  | .vsum n k,cur,_,h1,h=>by
    have hb:0<(AUT:ℤ):=by rw [heq];positivity
    exact FDC hb h1 n k 0 0 0 (BDq _ c) h
  | .wsum k,cur,_,h1,h=>by
    have hb:0<(AUT:ℤ):=by rw [heq];positivity
    exact LEs hb h1 64 0 k 0 0 0 (BDq _ c) h
  | .EOZ i j,cur,_,h1,h=>by
    have hb:0<(AUT:ℤ):=by rw [heq];positivity
    exact Ial hb h1 i j h
  | .stepU i l r,cur,nf,h1,h=>by
    change ((@Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u (A4v false (AcZ cur i)) cur i nf) fun cL nL=>Ccz shift AUT l cL nL) &&
      (@Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u (A4v true (AcZ cur i)) cur i nf) fun cR nR=>Ccz shift AUT r cR nR))=true at h
    rw [Bool.and_eq_true] at h
    rcases DO7 (BmE h1 i) with hl | hr
    · have hp:=Dyu (A4v false (AcZ cur i)) cur i nf h1 hl
      cases hq:B4u (A4v false (AcZ cur i)) cur i nf with
      | mk cL nL=>
        rw [hq] at hp h
        exact Cpr shift AUT heq l cL nL hp h.1
    · have hp:=Dyu (A4v true (AcZ cur i)) cur i nf h1 hr
      cases hq:B4u (A4v true (AcZ cur i)) cur i nf with
      | mk cR nR=>
        rw [hq] at hp h
        exact Cpr shift AUT heq r cR nR hp h.2
  | .unpU i p,cur,nf,h1,h=>by
    change (@Prod.casesOn (RArray AA2) Nat (fun _=>Bool)
        (B4u (AcZ cur i) cur i nf) fun c1 n1=>Ccz shift AUT p c1 n1)=true at h
    have hp:=Dyu (AcZ cur i) cur i nf h1 (BmE h1 i)
    cases hq:B4u (AcZ cur i) cur i nf with
    | mk c1 n1=>
      rw [hq] at hp h
      exact Cpr shift AUT heq p c1 n1 hp h
  | .cutVU v k l r,cur,nf,h1,h=>by
    let ev:N3:=⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)),0,1⟩
    have hfe:Agv (AUT:ℤ) (BEp ev) (form (.var v)):=by
      rw [heq]
      change Agv ((2:Int) ^ shift) (BEp (APR shift (.var v))) (form (.var v))
      rw [A5Y];exact DZg _ (.var v)
    change (Ccz shift AUT l (A1I cur nf (.atom (B4w ev (B5B k)))) (Nat.add nf 1) &&
      Ccz shift AUT r (A1I cur nf (.atom (B4w (B5B (Int.add k 1)) ev))) (Nat.add nf 1))=true at h
    rw [Bool.and_eq_true] at h
    rcases GTV c ev (form (.var v)) hfe k with hl | hr
    · exact Cpr shift AUT heq l _ _ (BTf h1 nf (v:= .atom _) hl) h.1
    · exact Cpr shift AUT heq r _ _ (BTf h1 nf (v:= .atom _) hr) h.2
  | .cutEU e k l r,cur,nf,h1,h=>by
    have hfe:Agv (AUT:ℤ) (BEp (APR shift e)) (form e):=by
      rw [heq,A5Y];exact DZg _ e
    change (Ccz shift AUT l (A1I cur nf (.atom (B4w (APR shift e) (B5B k)))) (Nat.add nf 1) &&
      Ccz shift AUT r (A1I cur nf (.atom (B4w (B5B (Int.add k 1)) (APR shift e)))) (Nat.add nf 1))=true at h
    rw [Bool.and_eq_true] at h
    rcases GTV c (APR shift e) (form e) hfe k with hl | hr
    · exact Cpr shift AUT heq l _ _ (BTf h1 nf (v:= .atom _) hl) h.1
    · exact Cpr shift AUT heq r _ _ (BTf h1 nf (v:= .atom _) hr) h.2
theorem _go (shift:Nat) (c:Context) (t:RArray Lh)
    (p:BIg) (nf:Nat) (h:present c t)
    (cert:Ccz shift (Nat.shiftLeft 1 shift) p (CCx shift t) nf=true):False:=by
  have heq:((Nat.shiftLeft 1 shift:Nat):ℤ)=(2:Int) ^ shift:=Fj3 shift
  exact Cpr shift (Nat.shiftLeft 1 shift) heq p (CCx shift t) nf
    (by rw [heq];exact CCe shift h) cert
noncomputable def IeU (d lo:Nat):RArray AA2:=
  @Nat.rec (fun _=>Nat→RArray AA2)
    (fun _=> .leaf (.atom ⟨false,0,0⟩))
    (fun k ih lo=>
      let mid:=Nat.add lo (Nat.shiftLeft 1 k)
      .branch mid (ih lo) (ih mid))
    d lo
theorem IZb (base:ℤ) (c:Context):∀ (d lo:Nat),Ad5 base c (IeU d lo)
  | 0,_=>by simpa [IeU,Ad5,Ae3,A4C] using BDq base c
  | d+1,lo=>⟨IZb base c d lo,IZb base c d _⟩
noncomputable def LJ4 (shift:Nat) (fs:List Lh) (i:Nat) (cur:RArray AA2):RArray AA2:=
  @List.rec Lh (fun _=>Nat→RArray AA2→RArray AA2)
    (fun _ cur=>cur)
    (fun f _ ih i cur=>ih (Nat.add i 1) (A1I cur i (DD3 shift f)))
    fs i cur
def Ihw (c:Context):List Lh→Prop
  | []=>True
  | [f]=>seen c f
  | f::fs=>seen c f∧Ihw c fs
theorem LEK (shift:Nat) {c:Context}:
    ∀ (fs:List Lh) (i:Nat) (cur:RArray AA2),
      Ihw c fs→Ad5 ((2:Int) ^ shift) c cur→
      Ad5 ((2:Int) ^ shift) c (LJ4 shift fs i cur)
  | [],_,_,_,A9R=>A9R
  | [f],i,cur,hf,A9R=>BTf A9R i (BrW shift hf)
  | f::g::fs,i,cur,⟨hf,CMk⟩,A9R=>
      LEK shift (g::fs) (Nat.add i 1) _ CMk (BTf A9R i (BrW shift hf))
def Lc8:Nat→List Int→Context
  | _,[]=> .leaf 0
  | _,[x]=> .leaf x
  | i,x::xs=> .branch (Nat.add i 1) (.leaf x) (Lc8 (Nat.add i 1) xs)
theorem AMY (shift d:Nat) (cs:List Int) (fs:List Lh)
    (p:BIg) (nf:Nat) (h:Ihw (Lc8 0 cs) fs)
    (cert:Ccz shift (Nat.shiftLeft 1 shift) p (LJ4 shift fs 0 (IeU d 0)) nf=true):False:=by
  have heq:((Nat.shiftLeft 1 shift:Nat):ℤ)=(2:Int) ^ shift:=Fj3 shift
  exact Cpr shift (Nat.shiftLeft 1 shift) heq p _ nf
    (by rw [heq];exact LEK shift fs 0 _ h (IZb _ _ d 0)) cert
noncomputable section
abbrev _L {α:Type}:=@RArray.leaf α
abbrev _B {α:Type}:=@RArray.branch α
abbrev _n:=Expr.num
abbrev _v:=Expr.var
abbrev _a:=Expr.add
abbrev _s:=Expr.sub
abbrev _m:=Expr.mulL
abbrev _r:=Expr.mulR
abbrev _g:=Expr.neg
abbrev LF:=Lh.le
abbrev _lt:=Lh.lt
abbrev _p (e:Expr):Lh:= .le (.num 0) e
abbrev OM:=Lh.alt
abbrev oG:=Lh.both
abbrev _V:=BIg.vsum
abbrev _W:=BIg.wsum
abbrev _Z:=BIg.EOZ
abbrev _J:=BIg.stepU
abbrev _U:=BIg.unpU
abbrev _C:=BIg.cutVU
abbrev _E:=BIg.cutEU
abbrev _F:=Lh
abbrev _0:Lh:= .le (.num 0) (.num 0)
theorem QH {c:Context}:seen c _0:=le_refl 0
abbrev OX:=Expr.var 0
abbrev OB:=Expr.var 1
abbrev Os:=Expr.var 2
abbrev OK:=Expr.var 3
abbrev QN:=Expr.var 4
abbrev Qh:=Expr.var 5
abbrev QX:=Expr.var 6
abbrev SQ:=Expr.var 7
abbrev Rw:=Expr.var 8
abbrev UC:=Expr.var 9
abbrev Xr:=Expr.var 10
abbrev Xw:=Expr.var 11
abbrev lA:=Expr.var 12
abbrev ADV:=Expr.var 13
abbrev AKP:=Expr.var 14
abbrev AHv:=Expr.var 15
abbrev AIy:=Expr.var 16
abbrev AMz:=Expr.var 17
abbrev ANp:=Expr.var 18
abbrev AW1:=Expr.var 19
abbrev ANL:=Expr.var 20
abbrev ATe:=Expr.var 21
abbrev Aqy:=Expr.var 22
abbrev AhZ:=Expr.var 23
abbrev A2W:=Expr.var 24
abbrev AZ3:=Expr.var 25
abbrev Aqg:=Expr.var 26
abbrev Fx6:=Expr.var 27
abbrev Fx7:=Expr.var 28
abbrev Fx8:=Expr.var 29
abbrev Fx9:=Expr.var 30
abbrev EcZ:=Expr.var 31
end
end ProximityPrize.SubmissionBinaryLower.CutSumF
