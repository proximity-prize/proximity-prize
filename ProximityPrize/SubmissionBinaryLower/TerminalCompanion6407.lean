import Mathlib.Tactic
import Mathlib.Algebra.CharP.Two
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uACv
variable {E:Type*} [Field E] [CharP E 2]
theorem cleared (K D G G₁ Y₁ T₁ f₂ W a yd zd:E)
  (hd:D=f₂*W) (hw:W=G*zd+G₁*yd)
  (hk:K=a*G₁^2*T₁^2+(f₂^2*Y₁)*G*W*T₁):
  D^2*T₁*Y₁+zd*K=zd*a*G₁^2*T₁^2+G₁*D*T₁*Y₁*yd*f₂:=by
 have cross:D^2+zd*f₂^2*G*W=G₁*D*yd*f₂:=by
  rw[hd]
  calc
   _=f₂^2*W*(W+G*zd):=by ring
   _=_:=by
    have e:W+G*zd=G₁*yd:=by
     rw[hw,add_comm (G*zd) (G₁*yd),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw[e]
    ring
 linear_combination zd*hk+T₁*Y₁*cross
theorem identity (K k S D V Z G G₁ Y₁ T₁ f₁ f₂ W a yd zd:E)
  (kn:K≠0) (dn:D≠0)
  (hk:k=K^2) (hs:S=k*T₁) (hd:D=f₂*W)
  (hv:V=K/D^2) (hz:Z=G₁/D^3) (hf:f₁=f₂^2*Y₁)
  (hw:W=G*zd+G₁*yd)
  (he:K=a*G₁^2*T₁^2+f₁*G*W*T₁):
  V*S*Y₁+zd*(D*V)^4 =
   zd*a*Z^2*S^2/V+(G₁/D)*S*Y₁*yd*f₂*V:=by
 rw[hf] at he
 have h:=cleared K D G G₁ Y₁ T₁ f₂ W a yd zd hd hw he
 rw[hv,hz,hs,hk]
 calc
  _=(K^3/D^4)*(D^2*T₁*Y₁+zd*K):=by field_simp<;>ring
  _=(K^3/D^4)*(zd*a*G₁^2*T₁^2+G₁*D*T₁*Y₁*yd*f₂):=by rw[h]
  _=_:=by field_simp<;>ring
end ProximityPrize.SubmissionBinaryLower.uACv
-- CUTSUMF_ENGINE_V1_BEGIN
namespace ProximityPrize.SubmissionBinaryLower.CutSumF
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec := ℕ → ℤ
abbrev LinearForm := Vec → ℤ
def tailS (x : Vec) : Vec := fun i => x (i + 1)
inductive Fits (base : ℤ) : ℤ → ℤ → LinearForm → Prop
  | done {r : ℤ} (h : 0 ≤ r) : Fits base 0 r (fun _ => 0)
  | put {p r : ℤ} {f : LinearForm} (a : ℤ) (ha : |a| ≤ r) (h : Fits base p r f) :
      Fits base (a + base * p) r (fun x => a * x 0 + f (tailS x))
theorem Fits.weaken {base p r s f} (u : Fits base p r f) (h : r ≤ s) : Fits base p s f := by
  induction u with
  | done hn => exact .done (hn.trans h)
  | put a ha _ ih => exact .put a (ha.trans h) (ih h)
theorem Fits.total {base p q r t f g} (u : Fits base p r f) (v : Fits base q t g) :
    Fits base (p + q) (r + t) (fun x => f x + g x) := by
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
      have h := Fits.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw [show a + base * p + (b + base * q) = a + b + base * (p + q) by ring]
      convert h using 1
      funext x
      ring
theorem Fits.scale {base p r f} (k : ℤ) (u : Fits base p r f) :
    Fits base (k * p) (|k| * r) (fun x => k * f x) := by
  induction u with
  | done h =>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih =>
    have h := Fits.put (k * a) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k * (a + base * p) = k * a + base * (k * p) by ring]
    convert h using 1
    funext x
    ring
theorem Fits.zero {base p r f} (hb : 0 < base) (u : Fits base p r f)
    (bound : r < base) (balance : p = 0) (x : Vec) : f x = 0 := by
  induction u generalizing x with
  | done => rfl
  | @put p r f a ha _ ih =>
    have t := abs_lt.mp (lt_of_le_of_lt ha bound)
    have hp : p = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ p := by omega
        nlinarith
    have ha0 : a = 0 := by rw [hp, mul_zero, add_zero] at balance; exact balance
    simp only [ha0, zero_mul, zero_add]
    exact ih bound hp _
structure Code where
  val : ℤ
  rad : ℤ
def coeff (base : ℤ) (i : ℕ) : Code := ⟨base ^ i, 1⟩
def inc (u v : Code) : Code := ⟨u.val + v.val, u.rad + v.rad⟩
def mul (a : ℤ) (u : Code) : Code := ⟨a * u.val, |a| * u.rad⟩
def atom (n : ℤ) : Code := ⟨n, |n|⟩
def diff (u v : Code) : Code := ⟨u.val - v.val, u.rad + v.rad⟩
abbrev HasCode (base : ℤ) (q : Code) (f : LinearForm) := Fits base q.val q.rad f
theorem coeff_ok (base : ℤ) (i : ℕ) : HasCode base (coeff base i) (fun x => x i) := by
  induction i with
  | zero =>
    have a := Fits.put (base := base) 1 (show |(1 : ℤ)| ≤ 1 by decide) (.done (by decide))
    simpa [HasCode, coeff] using a
  | succ i ih =>
    have a := Fits.put (base := base) 0 (show |(0 : ℤ)| ≤ (coeff base i).rad by simp [coeff]) ih
    simpa [HasCode, coeff, tailS, pow_succ'] using a
theorem atom_ok (base : ℤ) (n : ℤ) : HasCode base (atom n) (fun x => n * x 0) := by
  have a := Fits.put (base := base) n (le_refl |n|) (.done (abs_nonneg n))
  simpa [HasCode, atom] using a
theorem inc_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (inc u v) (fun x => f x + g x) := a.total b
theorem mul_ok {base u f} (k : ℤ) (a : HasCode base u f) :
    HasCode base (mul k u) (fun x => k * f x) := a.scale k
theorem diff_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (diff u v) (fun x => f x - g x) := by
  have c := a.total (b.scale (-1))
  simpa [HasCode, diff, sub_eq_add_neg] using c
def form (e : Expr) : LinearForm
  | x => match e with
    | .num k => k * x 0
    | .var i => x (i + 1)
    | .add a b => form a x + form b x
    | .sub a b => form a x - form b x
    | .neg a => -form a x
    | .mulL k a => k * form a x
    | .mulR a k => k * form a x
def encode (base : ℤ) : Expr → Code
  | .num k => atom k
  | .var i => coeff base (i + 1)
  | .add a b => inc (encode base a) (encode base b)
  | .sub a b => diff (encode base a) (encode base b)
  | .neg a => mul (-1) (encode base a)
  | .mulL k a => mul k (encode base a)
  | .mulR a k => mul k (encode base a)
theorem encode_ok (base : ℤ) (e : Expr) : HasCode base (encode base e) (form e) := by
  induction e with
  | num k => exact atom_ok base k
  | var i => exact coeff_ok base (i + 1)
  | add a b p q => exact inc_ok p q
  | sub a b p q => exact diff_ok p q
  | neg a p => simpa [encode, form] using mul_ok (-1) p
  | mulL k a p => exact mul_ok k p
  | mulR a k p => exact mul_ok k p
def point (c : Context) : Vec
  | 0 => 1
  | i + 1 => c.get i
theorem denote_eq (c : Context) (e : Expr) : form e (point c) = e.denote c := by
  induction e with
  | num k => simp [form, point, Expr.denote]
  | var i => rfl
  | add a b p q => simp [form, Expr.denote, p, q]
  | sub a b p q => simp [form, Expr.denote, p, q]
  | neg a p => simp [form, Expr.denote, p]
  | mulL k a p => simp [form, Expr.denote, p]
  | mulR a k p => simp [form, Expr.denote, p, mul_comm]
inductive Formula where
  | le : Expr → Expr → Formula
  | lt : Expr → Expr → Formula
  | alt : Formula → Formula → Formula
  | both : Formula → Formula → Formula
def seen (c : Context) : Formula → Prop
  | .le a b => a.denote c ≤ b.denote c
  | .lt a b => a.denote c < b.denote c
  | .alt a b => seen c a ∨ seen c b
  | .both a b => seen c a ∧ seen c b
def present (c : Context) : RArray Formula → Prop
  | .leaf f => seen c f
  | .branch _ a b => present c a ∧ present c b
def Can (base : ℤ) (c : Context) (q : Code) : Prop :=
  ∃ f : LinearForm, HasCode base q f ∧ f (point c) ≤ 0
theorem zero_ok (base : ℤ) (c : Context) : Can base c ⟨0, 0⟩ :=
  ⟨fun _ => 0, .done (le_refl 0), le_refl 0⟩
theorem combine {base : ℤ} {c : Context} {u v : Code} (m : ℕ) (p : Can base c u) (q : Can base c v) :
    Can base c (inc (mul (m : ℤ) u) v) := by
  obtain ⟨f, a, s⟩ := p
  obtain ⟨g, b, t⟩ := q
  exact ⟨_, (a.scale (m : ℤ)).total b,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
theorem excess {base : ℤ} {c : Context} {x : Code} (hb : 0 < base) (p : Can base c x)
    (h1 : 0 < x.val) (h2 : x.rad + x.val < base) : False := by
  obtain ⟨f, a, u⟩ := p
  have d := diff_ok a (atom_ok base x.val)
  have small : (diff x (atom x.val)).rad < base := by
    simpa [diff, atom, abs_of_pos h1] using h2
  have eq : (diff x (atom x.val)).val = 0 := by simp [diff, atom]
  have z := d.zero hb small eq (point c)
  have m : f (point c) = x.val := by
    have : f (point c) - x.val * 1 = 0 := by simpa [point] using z
    omega
  omega
structure N3 where
  p : Nat
  n : Nat
  r : Nat
structure NCode where
  neg : Bool
  mag : Nat
  rad : Nat
inductive EncF where
  | atom : NCode → EncF
  | alt  : EncF → EncF → EncF
  | both : EncF → EncF → EncF
inductive UProof where
  | vsum  : Nat → Nat → UProof
  | wsum  : Nat → UProof
  | sum2  : Nat → Nat → UProof
  | stepU : Nat → UProof → UProof → UProof
  | unpU  : Nat → UProof → UProof
  | cutVU : Nat → Int → UProof → UProof → UProof
  | cutEU : Expr → Int → UProof → UProof → UProof
noncomputable def encExpr (shift : Nat) (e : Expr) : N3 :=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yp, Nat.add xn yn, Nat.add xr yr⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yn, Nat.add xn yp, Nat.add xr yr⟩)
    (fun _ x => @N3.casesOn (fun _ => N3) x fun xp xn xr => ⟨xn, xp, xr⟩)
    (fun k _ x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    (fun _ k x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    e
noncomputable def normN3 (p n r : Nat) : NCode :=
  @Bool.casesOn (fun _ => NCode) (Nat.ble n p)
    ⟨true, Nat.sub n p, r⟩
    ⟨false, Nat.sub p n, r⟩
noncomputable def scaleN3 (k : Int) (x : N3) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
    (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩)
noncomputable def subN3Code (a b : N3) : NCode :=
  @N3.casesOn (fun _ => NCode) a fun ap an ar =>
    @N3.casesOn (fun _ => NCode) b fun bp bn br =>
      normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)
noncomputable def encInt (k : Int) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => ⟨m, 0, m⟩)
    (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩)
noncomputable def encFormula (shift : Nat) (f : Formula) : EncF :=
  @Formula.rec (fun _ => EncF)
    (fun a b => .atom (subN3Code (encExpr shift a) (encExpr shift b)))
    (fun a b => @N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ il ir => .alt il ir)
    (fun _ _ il ir => .both il ir)
    f
noncomputable def encTree (shift : Nat) (t : RArray Formula) : RArray EncF :=
  @RArray.rec Formula (fun _ => RArray EncF)
    (fun f => .leaf (encFormula shift f))
    (fun k _ _ il ir => .branch k il ir)
    t
noncomputable def rget {α : Type} (t : RArray α) (i : Nat) : α :=
  @RArray.rec α (fun _ => α)
    (fun x => x)
    (fun k _ _ il ir => @Bool.casesOn (fun _ => α) (Nat.blt i k) ir il)
    t
noncomputable def rgetC {α : Type} (t : RArray α) (i : Nat) : α :=
  @Nat.casesOn (fun _ => α) i (rget t 0) (fun j => rget t (Nat.succ j))
noncomputable def rset {α : Type} (t : RArray α) (i : Nat) (v : α) : RArray α :=
  @RArray.rec α (fun _ => RArray α)
    (fun _ => .leaf v)
    (fun k a b il ir => @Bool.casesOn (fun _ => RArray α) (Nat.blt i k) (.branch k a ir) (.branch k il b))
    t
noncomputable def pickEnc (s : Bool) (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => EncF) s l r)
    (fun l r => .both l r)
noncomputable def projAtom (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef
    (fun v => v)
    (fun _ _ => ⟨false, 0, 0⟩)
    (fun _ _ => ⟨false, 0, 0⟩)
noncomputable def overNat (baseN p neg r : Nat) : Bool :=
  Nat.ble (Nat.succ neg) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add neg baseN)
noncomputable def insertUnp (ef : EncF) : RArray EncF → Nat → Nat → RArray EncF × Nat :=
  @EncF.rec (fun _ => RArray EncF → Nat → Nat → RArray EncF × Nat)
    (fun v cur slot nf => (rset cur slot (.atom v), nf))
    (fun l r _ _ cur slot nf => (rset cur slot (.alt l r), nf))
    (fun _ _ ihl ihr cur slot nf =>
      @Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (ihl cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        ihr cur1 nf nf1)
    ef
noncomputable def check2 (baseN : Nat) (cur : RArray EncF) (i j : Nat) : Bool :=
  @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur i)) fun n1 m1 r1 =>
    @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur j)) fun n2 m2 r2 =>
      @Bool.casesOn (fun _ => Bool) n1
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN (Nat.add m1 m2) 0 (Nat.add r1 r2))
          (overNat baseN m1 m2 (Nat.add r1 r2)))
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN m2 m1 (Nat.add r1 r2))
          false)
noncomputable def payLoopV (baseN : Nat) (cur : RArray EncF) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ p neg r => overNat baseN p neg r)
    (fun _ ih rem p neg r =>
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))))
    n
-- AG_BIN5_CUTSUM_V2_77
noncomputable def payLoopW (baseN : Nat) (cur : RArray EncF) (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ p neg r => overNat baseN p neg r)
    (fun _ ih pos rem p neg r =>
      @Bool.casesOn (fun _ => Bool) (Nat.ble rem 1)
        (let g0 := Nat.land rem 7
         let isEsc := Nat.beq g0 7
         let gap := @Bool.casesOn (fun _ => Nat) isEsc g0 (Nat.land (Nat.shiftRight rem 3) 127)
         let r1 := @Bool.casesOn (fun _ => Nat) isEsc (Nat.shiftRight rem 3) (Nat.shiftRight rem 10)
         let idx := Nat.add pos gap
         let pos' := Nat.add idx 1
         let tag := Nat.land r1 3
         let r2 := Nat.shiftRight r1 2
         let aw : Nat × Nat :=
           @Bool.casesOn (fun _ => Nat × Nat) (Nat.beq tag 0)
             (@Bool.casesOn (fun _ => Nat × Nat) (Nat.beq tag 1)
               (@Bool.casesOn (fun _ => Nat × Nat) (Nat.beq tag 2)
                 (let nb := Nat.land r2 15
                  let sh := @Bool.casesOn (fun _ => Nat) (Nat.beq nb 15) (Nat.mul (Nat.add nb 1) 4) 128
                  let r3 := Nat.shiftRight r2 4
                  (Nat.add (Nat.land r3 (Nat.sub (Nat.shiftLeft 1 sh) 1)) 1, Nat.shiftRight r3 sh))
                 (Nat.add (Nat.land r2 63) 10, Nat.shiftRight r2 6))
               (Nat.add (Nat.land r2 7) 2, Nat.shiftRight r2 3))
             (1, r2)
         @Prod.casesOn Nat Nat (fun _ => Bool) aw fun a rem' =>
           @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
             @Bool.casesOn (fun _ => Bool) vn
               (ih pos' rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
               (ih pos' rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (overNat baseN p neg r))
    fuel
noncomputable def validU (shift baseN : Nat) (p : UProof) :
    RArray EncF → Nat → Bool :=
  @UProof.rec (fun _ => RArray EncF → Nat → Bool)
    (fun n k cur _ => payLoopV baseN cur n k 0 0 0)
    (fun k cur _ => payLoopW baseN cur 64 0 k 0 0 0)
    (fun i j cur _ => check2 baseN cur i j)
    (fun i _ _ ihl ihr cur nf =>
      let old := rgetC cur i
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false old) cur i nf) fun cL nL => ihl cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true old) cur i nf) fun cR nR => ihr cR nR))
    (fun i _ ih cur nf =>
      let old := rgetC cur i
      @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp old cur i nf) fun c1 n1 => ih c1 n1)
    (fun v k _ _ ihl ihr cur nf =>
      let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    (fun e k _ _ ihl ihr cur nf =>
      let ev := encExpr shift e
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    p
def ncodeToCode (v : NCode) : Code :=
  ⟨if v.neg then -(v.mag : Int) else (v.mag : Int), (v.rad : Int)⟩
def n3ToCode (x : N3) : Code :=
  ⟨(x.p : Int) - (x.n : Int), (x.r : Int)⟩
def seenEnc (base : ℤ) (c : Context) : EncF → Prop
  | .atom v => Can base c (ncodeToCode v)
  | .alt l r => seenEnc base c l ∨ seenEnc base c r
  | .both l r => seenEnc base c l ∧ seenEnc base c r
def presentEnc (base : ℤ) (c : Context) : RArray EncF → Prop
  | .leaf v => seenEnc base c v
  | .branch _ a b => presentEnc base c a ∧ presentEnc base c b
theorem normN3_spec (p n r : Nat) : ncodeToCode (normN3 p n r) = ⟨(p : Int) - (n : Int), (r : Int)⟩ := by
  unfold normN3 ncodeToCode
  by_cases h : n ≤ p
  · have hb : Nat.ble n p = true := Nat.ble_eq.mpr h
    rw [hb]; simp; omega
  · have hb : Nat.ble n p = false := by
      cases hc : Nat.ble n p with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hc) h
    rw [hb]; simp; omega
theorem subN3Code_spec (a b : N3) :
    ncodeToCode (subN3Code a b) = diff (n3ToCode a) (n3ToCode b) := by
  cases a with
  | mk ap an ar =>
    cases b with
    | mk bp bn br =>
      change ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)) = _
      rw [normN3_spec]
      simp only [diff, n3ToCode, Nat.add_eq, Nat.cast_add]
      congr 1 <;> ring
theorem encInt_spec (k : Int) : n3ToCode (encInt k) = atom k := by
  cases k with
  | ofNat m => simp [encInt, n3ToCode, atom]
  | negSucc m =>
    simp only [encInt, n3ToCode, atom, Nat.cast_zero, zero_sub]
    rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
    congr 1 <;> (push_cast; ring)
theorem scaleN3_spec (k : Int) (x : N3) : n3ToCode (scaleN3 k x) = mul k (n3ToCode x) := by
  cases x with
  | mk xp xn xr =>
    cases k with
    | ofNat m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe,
        abs_of_nonneg (Int.natCast_nonneg m)]
      congr 1 <;> ring
    | negSucc m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      congr 1 <;> (push_cast; ring)
theorem shiftLeft_one_eq_pow (k : Nat) : ((Nat.shiftLeft 1 k : Nat) : Int) = (2 : Int) ^ k := by
  change (((1 <<< k : Nat) : Int)) = (2 : Int) ^ k
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow]; rfl
theorem encExpr_spec (shift : Nat) : ∀ (e : Expr), n3ToCode (encExpr shift e) = encode ((2 : Int) ^ shift) e
  | .num k => encInt_spec k
  | .var i => by
    change n3ToCode ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩ = _
    simp only [n3ToCode, encode, coeff, Nat.cast_zero, sub_zero]
    congr 1
    rw [shiftLeft_one_eq_pow, ← pow_mul]; rfl
  | .add a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) = _
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, inc, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .sub a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) = _
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, diff, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .neg a => by
    have ha := encExpr_spec shift a
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar => ⟨an, ap, ar⟩) = _
    cases h1 : encExpr shift a; rw [h1] at ha
    simp only [encode, mul, n3ToCode, abs_neg, abs_one, one_mul, neg_one_mul] at ha ⊢
    rw [← ha]; congr 1 <;> ring
  | .mulL k a => by
    change n3ToCode (scaleN3 k (encExpr shift a)) = _
    rw [scaleN3_spec, encExpr_spec shift a]; rfl
  | .mulR a k => by
    change n3ToCode (scaleN3 k (encExpr shift a)) = _
    rw [scaleN3_spec, encExpr_spec shift a]; rfl
theorem encFormula_sound (shift : Nat) {c : Context} :
    ∀ {f : Formula}, seen c f → seenEnc ((2 : Int) ^ shift) c (encFormula shift f)
  | .le a b, h => by
    change Can ((2 : Int) ^ shift) c (ncodeToCode (subN3Code (encExpr shift a) (encExpr shift b)))
    rw [subN3Code_spec, encExpr_spec, encExpr_spec]
    refine ⟨_, diff_ok (encode_ok _ a) (encode_ok _ b), ?_⟩
    rw [denote_eq, denote_eq]; exact sub_nonpos.mpr h
  | .lt a b, h => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    show seenEnc ((2 : Int) ^ shift) c (@N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1 : encExpr shift a with
    | mk ap an ar =>
      cases h2 : encExpr shift b with
      | mk bp bn br =>
        rw [h1] at ha; rw [h2] at hb
        change Can ((2 : Int) ^ shift) c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [normN3_spec]
        have hd : HasCode ((2 : Int) ^ shift) (inc (diff (encode ((2 : Int) ^ shift) a) (encode ((2 : Int) ^ shift) b)) (atom 1))
            (fun x => (form a x - form b x) + 1 * x 0) :=
          inc_ok (diff_ok (encode_ok _ a) (encode_ok _ b)) (atom_ok _ 1)
        refine ⟨fun x => (form a x - form b x) + 1 * x 0, ?_, ?_⟩
        · convert hd using 1
          rw [← ha, ← hb]
          simp only [inc, diff, atom, n3ToCode, Nat.add_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
          have h1' : |(1 : Int)| = 1 := by decide
          congr 1 <;> linarith [h1']
        · simp only [point, mul_one, denote_eq]
          have : a.denote c < b.denote c := h
          omega
  | .alt l r, h => h.imp (encFormula_sound shift) (encFormula_sound shift)
  | .both l r, h => ⟨encFormula_sound shift h.1, encFormula_sound shift h.2⟩
theorem encTree_present (shift : Nat) {c : Context} :
    ∀ {t : RArray Formula}, present c t → presentEnc ((2 : Int) ^ shift) c (encTree shift t)
  | .leaf f, h => encFormula_sound shift h
  | .branch _ a b, h => ⟨encTree_present shift h.1, encTree_present shift h.2⟩
theorem rget_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t → ∀ i, seenEnc base c (rget t i)
  | .leaf _, h, _ => h
  | .branch _ _ _, h, i => by
    show seenEnc base c (@Bool.casesOn (fun _ => EncF) (Nat.blt i _) (rget _ i) (rget _ i))
    cases Nat.blt i _
    · exact rget_present h.2 i
    · exact rget_present h.1 i
theorem rgetC_present {base : ℤ} {c : Context} {t : RArray EncF} (h : presentEnc base c t) (i : Nat) :
    seenEnc base c (rgetC t i) := by
  cases i <;> exact rget_present h _
theorem rset_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t →
    ∀ (i : Nat) {v : EncF}, seenEnc base c v → presentEnc base c (rset t i v)
  | .leaf _, _, _, _, hv => hv
  | .branch k a b, h, i, v, hv => by
    show presentEnc base c (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i k) (.branch k a (rset b i v)) (.branch k (rset a i v) b))
    cases Nat.blt i k
    · exact ⟨h.1, rset_present h.2 i hv⟩
    · exact ⟨rset_present h.1 i hv, h.2⟩
theorem pickEnc_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    seenEnc base c (pickEnc false ef) ∨ seenEnc base c (pickEnc true ef) := by
  cases ef with
  | atom _ => exact Or.inl h
  | alt _ _ => exact h
  | both _ _ => exact Or.inl h
theorem projAtom_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    Can base c (ncodeToCode (projAtom ef)) := by
  cases ef with
  | atom _ => exact h
  | alt _ _ => exact zero_ok base c
  | both _ _ => exact zero_ok base c
theorem cut_sound {base : ℤ} (c : Context) (ev : N3) (fe : LinearForm) (hfe : HasCode base (n3ToCode ev) fe) (k : Int) :
    Can base c (ncodeToCode (subN3Code ev (encInt k))) ∨
    Can base c (ncodeToCode (subN3Code (encInt (Int.add k 1)) ev)) := by
  rw [subN3Code_spec, subN3Code_spec, encInt_spec, encInt_spec]
  rcases le_or_gt (fe (point c)) k with h | h
  · left
    refine ⟨_, diff_ok hfe (atom_ok base k), ?_⟩
    simp only [point, mul_one]; omega
  · right
    refine ⟨_, diff_ok (atom_ok base (Int.add k 1)) hfe, ?_⟩
    simp only [point, mul_one]; change (k + 1) - fe (point c) ≤ 0; omega
theorem overNat_sound {baseN : Nat} {c : Context} {p neg r : Nat}
    (hb : 0 < (baseN : ℤ)) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ho : overNat baseN p neg r = true) : False := by
  unfold overNat at ho
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at ho
  apply excess hb hc
  · dsimp only; omega
  · dsimp only; omega
theorem combine_ncode {base : ℤ} {c : Context} {p neg r a : Nat} {v : NCode}
    (hc : Can base c ⟨(p : Int) - neg, r⟩) (hv : Can base c (ncodeToCode v)) :
    (v.neg = false → Can base c ⟨((Nat.add p (Nat.mul a v.mag) : Nat) : Int) - neg, (Nat.add r (Nat.mul a v.rad) : Nat)⟩) ∧
    (v.neg = true → Can base c ⟨(p : Int) - (Nat.add neg (Nat.mul a v.mag) : Nat), (Nat.add r (Nat.mul a v.rad) : Nat)⟩) := by
  have hcomb := combine a hv hc
  constructor
  · intro hf
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro ht
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, ht, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
theorem insertUnp_present {base : ℤ} {c : Context} :
    ∀ (ef : EncF) (cur : RArray EncF) (slot nf : Nat),
      presentEnc base c cur → seenEnc base c ef → presentEnc base c (insertUnp ef cur slot nf).1
  | .atom _, cur, slot, _, h1, h => rset_present h1 slot h
  | .alt _ _, cur, slot, _, h1, h => rset_present h1 slot h
  | .both a b, cur, slot, nf, h1, h => by
    change presentEnc base c
      (@Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (insertUnp a cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        insertUnp b cur1 nf nf1).1
    have ha := insertUnp_present a cur slot (Nat.add nf 1) h1 h.1
    cases heq : insertUnp a cur slot (Nat.add nf 1) with
    | mk cur1 nf1 =>
      rw [heq] at ha
      exact insertUnp_present b cur1 nf nf1 ha h.2
theorem check2_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) (i j : Nat)
    (h : check2 baseN cur i j = true) : False := by
  have hi := projAtom_sound (rgetC_present h1 i)
  have hj := projAtom_sound (rgetC_present h1 j)
  unfold check2 at h
  cases hvi : projAtom (rgetC cur i) with
  | mk n1 m1 r1 =>
    cases hvj : projAtom (rgetC cur j) with
    | mk n2 m2 r2 =>
      rw [hvi] at hi h
      rw [hvj] at hj h
      have hcomb := combine 1 hj (combine 1 hi (zero_ok (baseN : ℤ) c))
      cases n1 with
      | false =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨((Nat.add m1 m2 : Nat) : Int) - (0 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, Nat.cast_zero, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true =>
          have hc : Can (baseN : ℤ) c ⟨(m1 : Int) - (m2 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
      | true =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨(m2 : Int) - (m1 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true => cases h
theorem payStepV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (n rem' p neg r a : Nat) (ef : EncF)
    (hef : seenEnc (baseN : ℤ) c ef) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (rem0 p0 neg0 r0 : Nat), Can (baseN : ℤ) c ⟨(p0 : Int) - neg0, r0⟩ →
      payLoopV baseN cur n rem0 p0 neg0 r0 = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projAtom ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projAtom_sound hef
  have hcomb := @combine_ncode (baseN : ℤ) c p neg r a (projAtom ef) hc hp
  cases hv : projAtom ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ (hcomb.2 rfl) h
theorem payLoopV_succ (baseN : Nat) (cur : RArray EncF) (n rem p neg r : Nat) :
    payLoopV baseN cur (n + 1) rem p neg r =
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl
theorem payLoopV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) :
    ∀ (n rem p neg r : Nat), Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩ →
      payLoopV baseN cur n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hb hc h
  | n + 1, rem, p, neg, r, hc, h => by
    rw [payLoopV_succ] at h
    cases hflg : Nat.beq (Nat.land rem 128) 0 with
    | false =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h
    | true =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h
theorem payStepW_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (fuel pos' rem' p neg r a : Nat) (ef : EncF)
    (hef : seenEnc (baseN : ℤ) c ef) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (pos0 rem0 p0 neg0 r0 : Nat), Can (baseN : ℤ) c ⟨(p0 : Int) - neg0, r0⟩ →
      payLoopW baseN cur fuel pos0 rem0 p0 neg0 r0 = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projAtom ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoopW baseN cur fuel pos' rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoopW baseN cur fuel pos' rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projAtom_sound hef
  have hcomb := @combine_ncode (baseN : ℤ) c p neg r a (projAtom ef) hc hp
  cases hv : projAtom ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ _ (hcomb.2 rfl) h
theorem payLoopW_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) :
    ∀ (fuel pos rem p neg r : Nat), Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩ →
      payLoopW baseN cur fuel pos rem p neg r = true → False
  | 0, _, _, p, neg, r, hc, h => overNat_sound hb hc h
  | fuel + 1, pos, rem, p, neg, r, hc, h => by
    unfold payLoopW at h
    dsimp only at h
    cases hdone : Nat.ble rem 1 with
    | true =>
      rw [hdone] at h; dsimp only at h
      exact overNat_sound hb hc h
    | false =>
      rw [hdone] at h; dsimp only at h
      exact payStepW_sound fuel _ _ p neg r _ (rgetC cur _)
        (rgetC_present h1 _) hc (payLoopW_sound hb h1 fuel) h
theorem validU_sound (shift baseN : Nat) (heq : (baseN : ℤ) = (2 : Int) ^ shift)
    {c : Context} :
    ∀ (p : UProof) (cur : RArray EncF) (nf : Nat),
      presentEnc (baseN : ℤ) c cur → validU shift baseN p cur nf = true → False
  | .vsum n k, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoopV_sound hb h1 n k 0 0 0 (zero_ok _ c) h
  | .wsum k, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoopW_sound hb h1 64 0 k 0 0 0 (zero_ok _ c) h
  | .sum2 i j, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact check2_sound hb h1 i j h
  | .stepU i l r, cur, nf, h1, h => by
    change ((@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL => validU shift baseN l cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR => validU shift baseN r cR nR)) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · have hp := insertUnp_present (pickEnc false (rgetC cur i)) cur i nf h1 hl
      cases hq : insertUnp (pickEnc false (rgetC cur i)) cur i nf with
      | mk cL nL =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq l cL nL hp h.1
    · have hp := insertUnp_present (pickEnc true (rgetC cur i)) cur i nf h1 hr
      cases hq : insertUnp (pickEnc true (rgetC cur i)) cur i nf with
      | mk cR nR =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq r cR nR hp h.2
  | .unpU i p, cur, nf, h1, h => by
    change (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1 => validU shift baseN p c1 n1) = true at h
    have hp := insertUnp_present (rgetC cur i) cur i nf h1 (rgetC_present h1 i)
    cases hq : insertUnp (rgetC cur i) cur i nf with
    | mk c1 n1 =>
      rw [hq] at hp h
      exact validU_sound shift baseN heq p c1 n1 hp h
  | .cutVU v k l r, cur, nf, h1, h => by
    let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
    have hfe : HasCode (baseN : ℤ) (n3ToCode ev) (form (.var v)) := by
      rw [heq]
      change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift (.var v))) (form (.var v))
      rw [encExpr_spec]; exact encode_ok _ (.var v)
    change (validU shift baseN l (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c ev (form (.var v)) hfe k with hl | hr
    · exact validU_sound shift baseN heq l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
  | .cutEU e k l r, cur, nf, h1, h => by
    have hfe : HasCode (baseN : ℤ) (n3ToCode (encExpr shift e)) (form e) := by
      rw [heq, encExpr_spec]; exact encode_ok _ e
    change (validU shift baseN l (rset cur nf (.atom (subN3Code (encExpr shift e) (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) (encExpr shift e)))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr shift e) (form e) hfe k with hl | hr
    · exact validU_sound shift baseN heq l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
theorem _go (shift : Nat) (c : Context) (t : RArray Formula)
    (p : UProof) (nf : Nat) (h : present c t)
    (cert : validU shift (Nat.shiftLeft 1 shift) p (encTree shift t) nf = true) : False := by
  have heq : ((Nat.shiftLeft 1 shift : Nat) : ℤ) = (2 : Int) ^ shift := shiftLeft_one_eq_pow shift
  exact validU_sound shift (Nat.shiftLeft 1 shift) heq p (encTree shift t) nf
    (by rw [heq]; exact encTree_present shift h) cert
noncomputable def emptyBal (d lo : Nat) : RArray EncF :=
  @Nat.rec (fun _ => Nat → RArray EncF)
    (fun _ => .leaf (.atom ⟨false, 0, 0⟩))
    (fun k ih lo =>
      let mid := Nat.add lo (Nat.shiftLeft 1 k)
      .branch mid (ih lo) (ih mid))
    d lo
theorem emptyBal_present (base : ℤ) (c : Context) : ∀ (d lo : Nat), presentEnc base c (emptyBal d lo)
  | 0, _ => by simpa [emptyBal, presentEnc, seenEnc, ncodeToCode] using zero_ok base c
  | d + 1, lo => ⟨emptyBal_present base c d lo, emptyBal_present base c d _⟩
noncomputable def fillList (shift : Nat) (fs : List Formula) (i : Nat) (cur : RArray EncF) : RArray EncF :=
  @List.rec Formula (fun _ => Nat → RArray EncF → RArray EncF)
    (fun _ cur => cur)
    (fun f _ ih i cur => ih (Nat.add i 1) (rset cur i (encFormula shift f)))
    fs i cur
def allSeen (c : Context) : List Formula → Prop
  | [] => True
  | [f] => seen c f
  | f :: fs => seen c f ∧ allSeen c fs
theorem fillList_present (shift : Nat) {c : Context} :
    ∀ (fs : List Formula) (i : Nat) (cur : RArray EncF),
      allSeen c fs → presentEnc ((2 : Int) ^ shift) c cur →
      presentEnc ((2 : Int) ^ shift) c (fillList shift fs i cur)
  | [], _, _, _, hcur => hcur
  | [f], i, cur, hf, hcur => rset_present hcur i (encFormula_sound shift hf)
  | f :: g :: fs, i, cur, ⟨hf, hrest⟩, hcur =>
      fillList_present shift (g :: fs) (Nat.add i 1) _ hrest (rset_present hcur i (encFormula_sound shift hf))
def ctxOf : Nat → List Int → Context
  | _, [] => .leaf 0
  | _, [x] => .leaf x
  | i, x :: xs => .branch (Nat.add i 1) (.leaf x) (ctxOf (Nat.add i 1) xs)
theorem _goL (shift d : Nat) (cs : List Int) (fs : List Formula)
    (p : UProof) (nf : Nat) (h : allSeen (ctxOf 0 cs) fs)
    (cert : validU shift (Nat.shiftLeft 1 shift) p (fillList shift fs 0 (emptyBal d 0)) nf = true) : False := by
  have heq : ((Nat.shiftLeft 1 shift : Nat) : ℤ) = (2 : Int) ^ shift := shiftLeft_one_eq_pow shift
  exact validU_sound shift (Nat.shiftLeft 1 shift) heq p _ nf
    (by rw [heq]; exact fillList_present shift fs 0 _ h (emptyBal_present _ _ d 0)) cert
noncomputable section
abbrev _L {α : Type} := @RArray.leaf α
abbrev _B {α : Type} := @RArray.branch α
abbrev _n := Expr.num
abbrev _v := Expr.var
abbrev _a := Expr.add
abbrev _s := Expr.sub
abbrev _m := Expr.mulL
abbrev _r := Expr.mulR
abbrev _g := Expr.neg
abbrev _le := Formula.le
abbrev _lt := Formula.lt
abbrev _p (e : Expr) : Formula := .le (.num 0) e
abbrev _al := Formula.alt
abbrev _bo := Formula.both
abbrev _V := UProof.vsum
abbrev _W := UProof.wsum
abbrev _Z := UProof.sum2
abbrev _J := UProof.stepU
abbrev _U := UProof.unpU
abbrev _C := UProof.cutVU
abbrev _E := UProof.cutEU
abbrev _F := Formula
abbrev _0 : Formula := .le (.num 0) (.num 0)
theorem _r0 {c : Context} : seen c _0 := le_refl 0
abbrev _v0 := Expr.var 0
abbrev _v1 := Expr.var 1
abbrev _v2 := Expr.var 2
abbrev _v3 := Expr.var 3
abbrev _v4 := Expr.var 4
abbrev _v5 := Expr.var 5
abbrev _v6 := Expr.var 6
abbrev _v7 := Expr.var 7
abbrev _v8 := Expr.var 8
abbrev _v9 := Expr.var 9
abbrev _v10 := Expr.var 10
abbrev _v11 := Expr.var 11
abbrev _v12 := Expr.var 12
abbrev _v13 := Expr.var 13
abbrev _v14 := Expr.var 14
abbrev _v15 := Expr.var 15
abbrev _v16 := Expr.var 16
abbrev _v17 := Expr.var 17
abbrev _v18 := Expr.var 18
abbrev _v19 := Expr.var 19
abbrev _v20 := Expr.var 20
abbrev _v21 := Expr.var 21
abbrev _v22 := Expr.var 22
abbrev _v23 := Expr.var 23
abbrev _v24 := Expr.var 24
abbrev _v25 := Expr.var 25
abbrev _v26 := Expr.var 26
abbrev _v27 := Expr.var 27
abbrev _v28 := Expr.var 28
abbrev _v29 := Expr.var 29
abbrev _v30 := Expr.var 30
abbrev _v31 := Expr.var 31
end
end ProximityPrize.SubmissionBinaryLower.CutSumF
