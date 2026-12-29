import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.JointU73
import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.TCommon73
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.ZhPaySd73
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.HPayNon73
import ProximityPrize.SubmissionBinaryLower.OuterH73
import ProximityPrize.SubmissionBinaryLower.HPayNo73
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogSum72
import ProximityPrize.SubmissionBinaryLower.FlatSum72
import ProximityPrize.SubmissionBinaryLower.FlatNilSum72
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.CutSum76G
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
noncomputable def validU (shift baseN : Nat) (p : UProof) :
    RArray EncF → Nat → Bool :=
  @UProof.rec (fun _ => RArray EncF → Nat → Bool)
    (fun n k cur _ => payLoopV baseN cur n k 0 0 0)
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
theorem validU_sound (shift baseN : Nat) (heq : (baseN : ℤ) = (2 : Int) ^ shift)
    {c : Context} :
    ∀ (p : UProof) (cur : RArray EncF) (nf : Nat),
      presentEnc (baseN : ℤ) c cur → validU shift baseN p cur nf = true → False
  | .vsum n k, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoopV_sound hb h1 n k 0 0 0 (zero_ok _ c) h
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
end ProximityPrize.SubmissionBinaryLower.CutSum76G
open ProximityPrize.SubmissionBinaryLower.CutSum76G
section
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
section
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000

set_option maxHeartbeats 35000000
set_option maxRecDepth 8000

set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x167
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (tl:-2 ≤ tw)
 (tc:-((e-u)%4) ≤ tw)
 (tn:u=0 → 0<n → 4*((e+n)/4)-e ≤ tw)  (src:g=0 → e=1 → i+v=0) (vm:v=1 → a=1) :
 0 ≤ (1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(g-g%16)+(204005)*(if 0<g then e else 0)+(192951)*ht+(41946)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:2*(u-z/2) ≤ k-r+w ∧ k-r+w ≤ 2*(u-z/2) := by clear * - ord zd;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 2*D ∨ k-r+w ≤ 2*D := by clear * - zl;omega
  have rr27:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - mz;omega
  have rr28:2*w ≤ r+2*i ∨ w+e ≤ r+g+i := by clear * - sp;omega
  have rr29:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr30:4*((e-(u-z/2))/4) ≤ e-(u-z/2) ∧ e-(u-z/2) ≤ 4*((e-(u-z/2))/4)+3 ∧ 4*((e-(u-z/2))/4)-e+(u-z/2) ≤ tw := by clear * - tc zd;omega
  have rr31:-2 ≤ tw := by clear * - tl;omega
  have rr32:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - vm ii iv;omega
  have rr33:-2 ≤ ht := by clear * - hl;omega
  have rr34:4*((u-z/2)/4) ≤ (u-z/2) ∧ (u-z/2) ≤ 4*((u-z/2)/4)+3 := by clear * - ii zd;omega
  have rr35:1+4*((u-z/2)/4) ≤ (u-z/2) ∨ -1 ≤ ht := by clear * - h1 zd;omega
  have rr37:e ≤ 0 ∨ i+v ≤ 0 := by clear * - src g0 eu;omega
  have rr38:1+4*((u-z/2)/4) ≤ (u-z/2) ∨ 0 ≤ ht := by clear * - h0 g0 zd;omega
  have rr39:(u-z/2) ≤ 4*((u-z/2)/4)+2 ∨ -1 ≤ ht := by clear * - hh3 g0 zd;omega
  have rr40:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*0+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 13 (_B 11 (_B 10 (_L (u)) (_L (z/2))) (_B 12 (_L (D)) (_L (g)))) (_B 15 (_B 14 (_L (g/16)) (_L ((e-(u-z/2))/4))) (_B 16 (_L (tw)) (_B 17 (_L (ht)) (_L ((u-z/2)/4))))))) (_B 22 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_v 1) (_v 0)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 8 (_B 6 (_L (_le (_v 3) (_n 1))) (_B 7 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0)))))) (_B 9 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 10 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))))) (_B 16 (_B 13 (_B 12 (_L (_le (_n 0) (_v 8))) (_L (_le (_m 2 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6))))) (_B 14 (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 2 (_s (_v 9) (_v 10))))) (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 12))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5)))))))) (_B 19 (_B 17 (_L (_le (_n 0) (_v 12))) (_B 18 (_L (_le (_v 12) (_n 0))) (_L (_le (_v 6) (_a (_v 4) (_v 0)))))) (_B 20 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0))))) (_B 21 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 2 (_v 11))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 2 (_v 11))))) (_L (_al (_le (_v 4) (_n 0)) (_al (_le (_n 2) (_v 4)) (_al (_le (_v 6) (_n 0)) (_le (_n 2) (_v 6))))))))))) (_B 33 (_B 27 (_B 24 (_B 23 (_L (_al (_le (_m 2 (_v 6)) (_a (_v 4) (_m 2 (_v 0)))) (_le (_a (_v 6) (_v 3)) (_a (_a (_v 4) (_v 12)) (_v 0))))) (_L (_le (_m 16 (_v 13)) (_v 12)))) (_B 25 (_L (_le (_v 12) (_a (_m 16 (_v 13)) (_n 8)))) (_B 26 (_L (_le (_m 4 (_v 14)) (_s (_v 3) (_s (_v 9) (_v 10))))) (_L (_le (_s (_v 3) (_s (_v 9) (_v 10))) (_a (_m 4 (_v 14)) (_n 3))))))) (_B 30 (_B 28 (_L (_le (_a (_s (_m 4 (_v 14)) (_v 3)) (_s (_v 9) (_v 10))) (_v 15))) (_B 29 (_L (_le (_g (_n 2)) (_v 15))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))))) (_B 31 (_L (_le (_g (_n 2)) (_v 16))) (_B 32 (_L (_le (_m 4 (_v 17)) (_s (_v 9) (_v 10)))) (_L (_le (_s (_v 9) (_v 10)) (_a (_m 4 (_v 17)) (_n 3)))))))) (_B 39 (_B 36 (_B 34 (_L (_al (_le (_a (_n 1) (_m 4 (_v 17))) (_s (_v 9) (_v 10))) (_le (_g (_n 1)) (_v 16)))) (_B 35 (_L (_al (_le (_v 3) (_n 0)) (_le (_a (_v 0) (_v 2)) (_n 0)))) (_L (_al (_le (_a (_n 1) (_m 4 (_v 17))) (_s (_v 9) (_v 10))) (_le (_n 0) (_v 16)))))) (_B 37 (_L (_al (_le (_s (_v 9) (_v 10)) (_a (_m 4 (_v 17)) (_n 2))) (_le (_g (_n 1)) (_v 16)))) (_B 38 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-240617) (_v 1))) (_m (-711393) (_v 2))) (_m 341864 (_v 5))) (_m 257976 (_v 4))) (_m (-176328) (_v 3))) (_m (-169881) (_v 6))) (_m (-200290) (_v 12))) (_m 106962 (_m 2 (_v 11)))) (_m 54635 (_m 16 (_v 13)))) (_m 204005 (_n 0))) (_m 192951 (_v 16))) (_m 41946 (_v 15))) (_n 0))) (_L _0)))) (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))))))) (_J 15 (_J 33 (_J 36 (_E (_v 13) (-1) (_V 3 0x11801101026) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_J 20 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e7a8f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3801cacb00ea0355ac03a6) (_J 22 (_J 21 (_E (_v 0) 0 (_E (_v 17) (-1) (_V 9 0x107042402150210010f020d010b102a0129) (_V 7 0x12101190115010a04280227042a)) (_V 16 0x1f3c04388032508d5250e7807ae3839b07cef20e6417d5e839504e5760e5005527c393092b260e440cd2e838104dd400e3447336038a26ea000ea08e66c03a72804100e984c94783a9)) (_J 21 (_E (_v 7) 0 (_V 4 0x105011501090229) (_V 16 0x4dd01c38809251a7f6f0e78170aa839b0788e60e6417d5e83960eb0620e504f87343931b81720e44365ca838106a5c80e34960a6038a35765e0e00d4b9003a8780c300e992c14c03a9)) (_J 21 (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 0) 0 (_E (_v 17) (-1) (_V 11 0x10704240210010f020d010b0209102c012b042a0229) (_V 5 0x12101190428042c0129)) (_V 16 0x14fe74386012502f1b70e7a8f6829b0bb6840e540687483940adae10e4c13029039003abe90e040f9e0c38f51ed0a340f9e0c38b028f680ea0355ac03a60b96600eac0d52883a9)) (_V 16 0xf9e0c38803d5f60e100894178db839e0147b40e6c0f9de43950343a40e50185ed8393061cc40e440dc13c381a3da0a3429fce838a0f5dba0e00147b403a81aad600e9853f9d03aa)) (_E (_v 17) (-1) (_V 16 0x56d7083880d921f0e1c56190038508255918a00e905e36e039e051ed00e70343a403940803aa0e401ea618381103b5d0e3cb2314038d103b5d0e2c8ed5743806ab5800e9805918a004aa) (_V 17 0x12507cf060e840bc6dc39ea3da0a6c1f3c0439501a1d20e502b6b84393030e620e440eafa43810395960e30249c8038a0b96600e000a3da03a8124e400e9c355ac03a61f3c180ea81749f83a9))) (_V 15 0x3e7830e201aa510385022505a0ba0e0c178db839e0147b40e6c29fce83961116fb0e540d0e9039476fc0a4c18731039103704f0e068f6828d051ed00ea06ab5803a6)))) (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 0) 0 (_E (_v 17) (-1) (_V 11 0x10704240210010f020d010b0209102c012b042a0229) (_V 5 0x12101190428042c0129)) (_V 15 0x7cf010e202f5d78386032508d5250e7807ae3839b07cef20e641395d839401549f0e4c24ac983910334ba0e0413750038d26ea000ea0a010403a613251e0eac4733603a9)) (_V 16 0x1f3c04388032508d5250e7807ae3839b07cef20e641395d839401549f0e4c24ac983910334ba0e0413750038d0bd75e0e284c947838026ea000ea0a010403a617aebc0ea817d5e83a9)) (_E (_v 17) (-1) (_V 16 0x56d7083880d921f0e1c56190038508255918a00e905e36e039e051ed00e70343a403940803aa0e401ea618381103b5d0e3cb2314038d103b5d0e2c8ed5743806ab5800e9805918a004aa) (_V 17 0x12507cf060e840bc6dc39ea3da0a6c1f3c0439601a1d20e502b6b843930add630e440eafa43810395960e3005607c38a03c75f0e000a3da03a802b03e0e9c355ac03a61f3c180ea81749f83a9))))) (_J 29 (_V 13 0x1cacb0e200ac320385012502f1b70e780ebed439da3da0a70068748394026ea00ea0164628393030e620e440784783810800ca0e00355ac03a6) (_J 34 (_V 13 0x1cacb0e2004940ebed438302b0c80e880bc6dc39ea3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6) (_V 14 0xac32038501250adae10e880bc6dc39e0395960ea68f6829c01a1d20e502d925c3a805918a0e4c10732839003abe90e040e565838f1671410e00355ac03a6)))) (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e7a8f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e7a8f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 17) (-1) (_V 16 0x56d7083880d921f0e1c56190038508253efb800e905e36e039e051ed00e70200ea839007a9860e0440ed7438f1a1d200e387df70038d103b5d0e2c8ed574380fbee000ea5aad6003a6) (_J 22 (_J 19 (_V 17 0x2252082970e84178db839e0147b40e6c0f57ec39907cf010e580d0e9039415b5c20e4c1873103910757d20e0436c9d038c0a7f3f0e281e3af8380820a5c0ea451daf03a814fe7e0e9c6ab5803a6) (_V 16 0xd528838501250adae10e0c3959383a102f1b70e7a8f6829b01a1d20e501f3c043aa0927200e4c0c398839103abe90e041b64e838c1671410e00e564e03a9028f680ea0355ac03a6)) (_V 17 0x1250adae10e0c50a3303a102f1b70e7a8f6829b05d27e0e641f3c0439601a1d20e502b758c39103abe90e041b64e838c01581f0e283a890038050a3300ea46765803a802b03e0e9c355ac03a6))))))) (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e928f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_E (_v 7) 0 (_E (_v 17) (-1) (_V 11 0x107022204200210010f020d010b02090127102a0429) (_V 5 0x12201210119042a0428)) (_V 16 0x1f3c04388032508d5250e9017d5e83a201eb8e0e6c1f3bc839904e5760e5005527c393092b260e440cd2e838104dd400e342f5d7838a13251e0e00a010403a617aebc0ea49ba8003a8))) (_V 13 0x1cacb0e2004940ebed438302f1b70e900ac3203a2a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0bc6dc3a402b0c80e8a8f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e902b6b843a2a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003801cacb00ea0355ac03a6) (_J 22 (_J 21 (_E (_v 17) (-1) (_V 10 0x10701220420010202150210010f020d010b1029) (_V 7 0x12101190115010a042802270429)) (_J 21 (_V 15 0x7cf060e20354a2038504250bc6dc0e9030bdb03a2028f680e6c0f9de43961116fb0e541a1d203940c39880e441b82783810147b40e348c6fb83800a3da00ea0d56b003a6) (_J 21 (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 12 0x1070122042001020210010f020d010b0209102b042a0229) (_V 5 0x12101190428042b0129)) (_V 16 0xf9e0c38803d5f60e100894178db83a40617b60e88051ed039b03e7790e540d0e90394061cc40e440dc13c381a3da0a3429fce838a1575700e00147b403a81aad600e9853f9d03aa)) (_E (_v 17) (-1) (_V 17 0x15b5c20e2036487c3871aa5100e1420945e36e03a453f9d00e80147b4039b0d0e900e50200ea839007a9860e0440ed7438f2c8c500e3440ed7438b23b55d0e0051ed003a86ab5800e98053f9d004aa) (_V 17 0x12502f1b70e902b6b843a207cf060e868f6829b07cf010e54068748394030e620e440eafa43810395960e30249c8038a1671410e000a3da03a8124e400e9c355ac03a61f3c180ea81749f83a9))) (_V 13 0x1cacb0e200ac320385012502f1b70e900ebed43a2a3da0a7016462839608b4740e54068748394030e620e440784783818d6b0a00355ac03a6)))) (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 12 0x1070122042001020210010f020d010b0209102b042a0229) (_V 5 0x12101190428042b0129)) (_V 16 0x1f3c04388032508d5250e9005527c3a201eb8e0e6c1f3bc839904e5760e5024ac983910334ba0e0413750038d0bd75e0e2851e6f438026ea000ea0a010403a617aebc0ea817d5e83a9)) (_E (_v 17) (-1) (_V 17 0x15b5c20e2036487c3871aa5100e1420945e36e03a453f9d00e80147b4039b0d0e900e50200ea839007a9860e0440ed7438f2c8c500e3440ed7438b23b55d0e0051ed003a86ab5800e98053f9d004aa) (_V 17 0x12502f1b70e902b6b843a207cf060e868f6829b07cf010e580687483940add630e440eafa43810395960e3005607c38a0ea2400e000a3da03a802b03e0e9c355ac03a61f3c180ea81749f83a9))))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e928f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e928f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 7) 0 (_E (_v 17) (-1) (_V 11 0x107022204200210010f020d010b02090127102a0429) (_V 5 0x122012101190428042a)) (_V 17 0x15b5c20e201688ec3870825178db80e902b15203a2051ed00e6c343a4039407dc1e0e441ea618381084b790e3c0a3da038d084b790e2c3f7f2038a2ba5410e0051ed003a86ab5800e987efe403a9))) (_V 14 0x3aa0ec3880b857e0e1814943ae24c3a40d73e80e880ccd0839c045a870e0820a468394056c920e440ecd4838104edac0e3c13b6b038b1c9f6a0e9d0ac5c03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b0384012502f1b70e902b6b843a2a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a890038036c9d00ea0355ac03a6) (_E (_v 17) (-1) (_E (_v 7) 0 (_V 12 0x10702050122042001020210010f020d010b0209042a1029) (_V 17 0x15b5c20e20fe5c2870825178db80e90147b4039b0249480e504a859839107a9860e040ba35438f158a900e380a3da038d02e8d50e2c6a944038a3107e50e0051ed003a86ab5800e98d528803aa)) (_V 17 0x1fc830e1404940bc6dc3a40adae10e883959383a1a3da0a6c06874839407cf010e480c398839103abe90e041b64e838c01581f0e283a8900380028f680ea00ac0f83a70d56b00e98e564e03a9)))))))) (_J 35 (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e868f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_E (_v 7) 0 (_E (_v 17) (-1) (_V 11 0x107022204200210010f020d010b02090127102a0429) (_V 5 0x12301220119042a0428)) (_V 16 0x1f3c04388032505f57a0e882354943a101eb8e0e6c1f3bc839904e5760e5005527c393092b260e440cd2e838104dd400e342f5d7838a13251e0e00a010403a617aebc0ea49ba8003a8))) (_V 13 0x1cacb0e2004940ebed438302b0c80e880bc6dc3a1a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0ac3203a202f1b70e868f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e99038401250adae10e880bc6dc3a1a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003801cacb00ea0355ac03a6) (_J 22 (_J 21 (_E (_v 17) (-1) (_V 10 0x10701220420010202150210010f020d010b1029) (_V 7 0x12301190115010a042802270429)) (_J 21 (_V 15 0x7cf060e20354a2038504250c2f6c0e882f1b703a1028f680e6c0f9de43961116fb0e541a1d203940c39880e441b82783810147b40e348c6fb83800a3da00ea0d56b003a6) (_J 21 (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 12 0x1070122042001020210010f020d010b0209102b042a0229) (_V 5 0x12301190428042b0129)) (_V 16 0xf9e0c38803d5f60e100894185ed83a205e36e0e84051ed039b03e7790e540d0e90394061cc40e440dc13c381a3da0a3429fce838a1575700e00147b403a81aad600e9853f9d03aa)) (_E (_v 17) (-1) (_V 17 0x15b5c20e2036487c3871aa5100e1420945e36e03a153f9d00e80147b4039b0d0e900e50200ea839007a9860e0440ed7438f2c8c500e3440ed7438b23b55d0e0051ed003a86ab5800e98053f9d004aa) (_V 17 0x12507cf060e8c2b6b843a202f1b70e868f6829b07cf010e54068748394030e620e440eafa43810395960e30249c8038a1671410e000a3da03a8124e400e9c355ac03a61f3c180ea81749f83a9))) (_V 13 0x1cacb0e200ac320385012503afb50e880bc6dc3a1a3da0a7016462839608b4740e54068748394030e620e440784783818d6b0a00355ac03a6)))) (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 12 0x1070122042001020210010f020d010b0209102b042a0229) (_V 5 0x12301190428042b0129)) (_V 16 0x1f3c04388032501549f0e882354943a101eb8e0e6c1f3bc839904e5760e5024ac983910334ba0e0413750038d0bd75e0e2851e6f438026ea000ea0a010403a617aebc0ea817d5e83a9)) (_E (_v 17) (-1) (_V 17 0x15b5c20e2036487c3871aa5100e1420945e36e03a153f9d00e80147b4039b0d0e900e50200ea839007a9860e0440ed7438f2c8c500e3440ed7438b23b55d0e0051ed003a86ab5800e98053f9d004aa) (_V 17 0x12507cf060e8c2b6b843a202f1b70e868f6829b07cf010e580687483940add630e440eafa43810395960e3005607c38a0ea2400e000a3da03a802b03e0e9c355ac03a61f3c180ea81749f83a9))))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e868f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e868f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 7) 0 (_E (_v 17) (-1) (_V 11 0x107022204200210010f020d010b02090127102a0429) (_V 5 0x123012201190428042a)) (_V 17 0x15b5c20e201688ec38708250ac5480e885e36e03a1051ed00e6c343a4039407dc1e0e441ea618381084b790e3c0a3da038d084b790e2c3f7f2038a2ba5410e0051ed003a86ab5800e987efe403a9))) (_V 14 0x3aa0ec3880b857e0e18149435cfa03a20eb8930e840ccd0839c045a870e0820a468394056c920e440ecd4838104edac0e3c13b6b038b1c9f6a0e9d0ac5c03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b038401250adae10e880bc6dc3a1a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a890038036c9d00ea0355ac03a6) (_E (_v 17) (-1) (_E (_v 7) 0 (_V 12 0x10702050122042001020210010f020d010b0209042a1029) (_V 17 0x15b5c20e20fe5c2870825178db80e84147b4039b0249480e504a859839107a9860e040ba35438f158a900e380a3da038d02e8d50e2c6a944038a3107e50e0051ed003a86ab5800e98d528803aa)) (_V 17 0x1fc830e1404943959383a30adae10e880bc6dc3a1a3da0a6c06874839407cf010e480c398839103abe90e041b64e838c01581f0e283a8900380028f680ea00ac0f83a70d56b00e98e564e03a9))))))) (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e8e8f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_V 16 0x52bec388012502f1b70e8c0d52883a2a3da0a6c06874839405aef50e4c14fe743926b480a440983b838101518d0e3d47b428d01518d0e2c0f03343800d56b00e980a3da03a8)) (_V 13 0x1cacb0e2004940ebed438302f1b70e8c0ac3203a2a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0bc6dc3a302b0c80e8a8f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e8c2b6b843a2a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003801cacb00ea0355ac03a6) (_J 22 (_V 16 0xf9e0c388022505e36e0e8c185ed83a20147b40e6c460c2960343a40e500f11cc392061cc40e440dc13c381a3da0a341aa51038a118df70e00147b403a80d52880e9c6ab5803a6) (_V 16 0x1ef8e438805250eb8930e8c5d36043a20333420e6c199268399170bc40e5820a46839417dcda0e442a7550381073b6a0e3c132fb838d073b6a0e2caad4ac380265f700ea10ac5c03a6))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_V 15 0x7cf010e202f5d7838601c9000e100c9405527c38308d5250e8c07ae3839c09db580e681395d8394092b260e440cd2e838104edac0e3051e6f4380276d600ea0a010403a6) (_V 16 0x2b6b84388da160a1c10075438604250bc6dc0e8c354a203a2028f680e6c1a1d2039403ee0f0e480f530c381061cc40e3c051ed038d061cc40e2c4f6e643800a3da00ea0d56b003a6)) (_V 14 0x3aa0ec3880b857e0e1814943ae24c3a30d73e80e880ccd0839c045a870e0820a468394056c920e440ecd4838104edac0e3c13b6b038b1c9f6a0e9d0ac5c03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b0384012502f1b70e8c2b6b843a2a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a890038036c9d00ea0355ac03a6) (_E (_v 17) (-1) (_V 17 0x15b5c20e2036487c3871aa5100e1420945e36e03a31fbf900e80147b4039b0d0e900e50200ea839007a9860e0440ed7438f126f300e3440ed7438b23b55d0e0051ed003a86ab5800e99fbf9003a9) (_V 18 0x56d7083883f970a1c20945e36e03a3158a900e7c147b4039b0d0e900e504a859839107a9860e040ba35438f0835e00e300ba35438b1aa5100e28c41f94380147b400ea0d528803a76ab5800e9958a9003a9))))))))) (_J 33 (_J 36 (_E (_v 13) (-1) (_V 3 0x11801101026) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_J 20 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e7a8f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3801cacb00ea0355ac03a6) (_E (_v 17) (-1) (_V 15 0x7cf010e2020496038503253917f80e9023549439e01eb8e0e701395d839401549f0e4c24ac983910334ba0e042f5d7838f1c8bfc0e344c94783802804100e9b917f803a9) (_J 22 (_V 17 0x2251374070e84178db839e0147b40e6c0f57ec39907cf010e580d0e9039415b5c20e4c1873103910757d20e041cacb038c0a7f3f0e281e3af83801476bc0ea053f9f83a71aad600e993740703a9) (_V 17 0x1250da1840e840bc6dc39ea3da0a6c1749f839907cf010e580687483940adae10e4c2b758c39103abe90e040e565838c01581f0e280f1d7c38019d9600ea00ac0f83a70d56b00e98da18403a9)))) (_J 29 (_V 13 0x2b0c80e1404940bc6dc39e0adae10e768f6829c01a1d20e501f3c043a8075c550e4c0c398839103abe90e04072b2c38f0b96600e00355ac03a6) (_J 34 (_V 13 0x1cacb0e2004940ebed438302b0c80e880bc6dc39ea3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6) (_V 13 0x2b0c80e1404942b6b843a202f1b70e7a8f6829c01a1d20e501f3c043a8075c550e4c0c398839103abe90e04072b2c38f1671410e00355ac03a6)))) (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e7a8f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e7a8f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 17) (-1) (_V 15 0x7cf010e20204960385032501549f0e0cbd34303a408d5250e7807ae3839c092b260e440cd2e83810bd75e0e3c272bb038e17a6860e3451e6f4380bd34300ea4a010403a6) (_J 22 (_J 19 (_V 17 0x2252082970e84178db839e0147b40e6c0f57ec39907cf010e580d0e9039415b5c20e4c1873103910757d20e0436c9d038c0a7f3f0e281e3af8380820a5c0ea451daf03a814fe7e0e9c6ab5803a6) (_V 16 0xd528838501250adae10e0c3959383a102f1b70e7a8f6829b01a1d20e501f3c043aa0927200e4c0c398839103abe90e041b64e838c1671410e00e564e03a9028f680ea0355ac03a6)) (_V 17 0x1250adae10e0c50a3303a102f1b70e7a8f6829b05d27e0e641f3c0439601a1d20e502b758c39103abe90e041b64e838c01581f0e283a890038050a3300ea46765803a802b03e0e9c355ac03a6))))))) (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e928f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_E (_v 17) (-1) (_V 16 0x1f3c04388032508d5250e9027f7983a2372c6a0e8007ae3839b04e5760e5005527c393092b260e440cd2e83810bd75e0e3c722ff038d13251e0e00a010403a6dcb1a80ea41eb8e03a8) (_V 5 0x1220121011904290428))) (_V 13 0x1cacb0e2004940ebed438302f1b70e900ac3203a2a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0bc6dc3a402b0c80e8a8f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e902b6b843a2a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003801cacb00ea0355ac03a6) (_J 21 (_E (_v 17) (-1) (_V 5 0x4200115010f020d1029) (_V 7 0x12101190115010a042802270429)) (_J 21 (_V 15 0x3e7830e201aa510385022505e36e0e90185ed83a20147b40e6c1a5f043950343a40e500f9de4392061cc40e440dc13c381a3da0a344637dc380051ed00ea06ab5803a6) (_J 21 (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 7 0x420010f020d0109102b022a0129) (_V 5 0x12101190428042b0129)) (_V 16 0x1ef5e4384022505e36e0e9056d7083a20147b40e6c3e78083950343a40e501873103910757d20e040f9e0c38fa3da0a34399af438a2ce2820e00147b403a81aad600e987335e83aa)) (_V 16 0x894178db83a415b5c20e88051ed039b0f9e020e540d0e90394061cc40e441d5f4838103e7830e3e8f6828d0e66bd0e28b38a08380051ed00ea07335e83a71aad600e981ef5e43a9)) (_V 15 0x3e7830e201aa510385022505e36e0e90185ed83a20147b40e6c1a5f043950343a40e5029fce8392061cc40e440dc13c381a3da0a342bd8d8380051ed00ea06ab5803a6))))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e928f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e928f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 17) (-1) (_V 16 0x1f3c04388032501549f0e0c2354943a409fde60e888e5a483a001eb8e0e6c1395d8394092b260e440cd2e83810bd75e0e3c4b044038d1479bd0e001eb8e03a82804100e9a3969203a9) (_V 5 0x1220121011904280429))) (_V 13 0x7cf010e20258220386032501549f0e0c2354943a40812580e8807ae3839c04e5760e5024ac983910334ba0e0409db5838f1479bd0e9ca010403a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b0384012502f1b70e902b6b843a2a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a890038036c9d00ea0355ac03a6) (_E (_v 17) (-1) (_V 15 0x7cf010e20204960385032508d5250e9005527c3a22582200e8007ae3839c04e5760e5024ac983910334ba0e042f5d7838f12c1100e3451e6f43802804100e9a5822003a9) (_V 17 0x1fc830e1404940bc6dc3a40adae10e883959383a1a3da0a6c06874839407cf010e480c398839103abe90e041b64e838c01581f0e283a8900380028f680ea00ac0f83a70d56b00e98e564e03a9)))))))) (_J 35 (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e868f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_E (_v 17) (-1) (_V 16 0x1f3c04388032509fde60e882354943a1372c6a0e8007ae3839b04e5760e5005527c393092b260e440cd2e83810bd75e0e3c722ff038d13251e0e00a010403a6dcb1a80ea41eb8e03a8) (_V 5 0x1230122011904290428))) (_V 13 0x1cacb0e2004940ebed438302b0c80e880bc6dc3a1a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0ac3203a202f1b70e868f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e99038401250adae10e880bc6dc3a1a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003801cacb00ea0355ac03a6) (_J 21 (_E (_v 17) (-1) (_V 5 0x4200115010f020d1029) (_V 7 0x12301190115010a042802270429)) (_J 21 (_V 15 0x3e7830e201aa51038502250617b60e88178db83a10147b40e6c1a5f043950343a40e500f9de4392061cc40e440dc13c381a3da0a344637dc380051ed00ea06ab5803a6) (_J 21 (_E (_v 3) 0 (_E (_v 7) 0 (_E (_v 17) (-1) (_V 7 0x420010f020d0109102b022a0129) (_V 5 0x12301190428042b0129)) (_V 16 0x1ef5e4384022515b5c20e88178db83a10147b40e6c3e78083950343a40e501873103910757d20e040f9e0c38fa3da0a34399af438a2ce2820e00147b403a81aad600e987335e83aa)) (_V 16 0x89456d7083a205e36e0e84051ed039b0f9e020e540d0e90394061cc40e441d5f4838103e7830e3e8f6828d0e66bd0e28b38a08380051ed00ea07335e83a71aad600e981ef5e43a9)) (_V 15 0x3e7830e201aa51038502250617b60e88178db83a10147b40e6c1a5f043950343a40e5029fce8392061cc40e440dc13c381a3da0a342bd8d8380051ed00ea06ab5803a6))))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_J 19 (_V 15 0x1581f0e182c06b0384012502f1b70e868f6829c0db2740e680687483940adae10e4c1f3c04392030e620e440eafa438106d93a0e300f1d7c38036c9d00ea0355ac03a6) (_V 15 0xb01ac0e1004942b6b8438302f1b70e868f6829c0db2740e6806874839407cf010ea4249c80393030e620e440eafa438106d93a0e3059c50438036c9d00ea0355ac03a6)) (_E (_v 17) (-1) (_V 16 0x1f3c04388032501549f0e0c27f7983a208d5250e848e5a483a001eb8e0e6c1395d8394092b260e440cd2e83810bd75e0e3c4b044038d1479bd0e001eb8e03a82804100e9a3969203a9) (_V 5 0x1230122011904280429))) (_V 13 0x7cf010e20258220386032501549f0e0c2049603a208d5250e8407ae3839c04e5760e5024ac983910334ba0e0409db5838f1479bd0e9ca010403a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b038401250adae10e880bc6dc3a1a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a890038036c9d00ea0355ac03a6) (_E (_v 17) (-1) (_V 15 0x7cf010e20204960385032501549f0e882354943a12582200e8007ae3839c04e5760e5024ac983910334ba0e042f5d7838f12c1100e3451e6f43802804100e9a5822003a9) (_V 17 0x1fc830e1404943959383a30adae10e880bc6dc3a1a3da0a6c06874839407cf010e480c398839103abe90e041b64e838c01581f0e283a8900380028f680ea00ac0f83a70d56b00e98e564e03a9))))))) (_E (_v 13) (-1) (_V 3 0x11801101026) (_J 20 (_J 34 (_E (_v 0) 0 (_J 19 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e8e8f6829c072b2c0e680687483940adae10e4c1f3c04392030e620e440eafa43810395960e300f1d7c3800d56b00e9872b2c03a8) (_V 15 0x3e7830e201a5f04386022505e36e0e8c1aa5103a20147b40e6c0d0e903940617b60e4c0f9de4392061cc40e440dc13c381a3da0a342dd9043801aad600e98147b403a8)) (_V 13 0x1cacb0e2004940ebed438302f1b70e8c0ac3203a2a3da0a70068748394026ea00ea0164628393030e620e440784783810bb07f0e00355ac03a6)) (_V 13 0x1cacb0e200c8ba8386012503afb50e0c0bc6dc3a302b0c80e8a8f6829c01a1d20e5009ba80392030e620e440784783810941df0e9c355ac03a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_J 22 (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e8c2b6b843a2a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003800d56b00e9872b2c03a8) (_V 16 0xf9e0c388022505e36e0e8c185ed83a20147b40e6c460c2960343a40e500f11cc392061cc40e440dc13c381a3da0a341aa51038a118df70e00354a203a71aad600e98147b403a8)) (_E (_v 14) (-1) (_V 15 0x1581f0e1811e990384012502f1b70e8c2b6b843a2a3da0a701cacb039a01a1d20e501f3c04392030e620e440eafa43810395960e303a89003800d56b00e9872b2c03a8) (_V 16 0xf9e0c38803d5f60e180894178db83a30617b60e88051ed039b03e7790e580d0e903940a043d0e440dc13c381a3da0a340b072c38a118df70e00160e583a71aad600e98147b403a8))))) (_J 34 (_E (_v 0) 0 (_E (_v 14) (-1) (_V 15 0x7cf010e202f5d7838601c9000e100c9405527c38308d5250e8c07ae3839c09db580e681395d8394092b260e440cd2e838104edac0e3051e6f4380276d600ea0a010403a6) (_J 19 (_V 15 0xf9e020e20472d24386062511aa4a0e8c4fef303a203d71c0e6c272bb039402a93e0e4c4959303910669740e04178dcc38f01eb8e0e349928f03800f5c700ea14020803a6) (_V 15 0xf9e020e2018940aa4f838311aa4a0e8c4fef303a203d71c0e6c272bb039411cb490e4c4959303910669740e04178dcc38f01eb8e0e34a3cde83800f5c700ea14020803a6))) (_V 13 0x7cf010e20258220386032501549f0e0c2354943a30812580e8807ae3839c04e5760e5024ac983910334ba0e0409db5838f1479bd0e9ca010403a6)) (_E (_v 7) (-1) (_V 4 0x106010501090227) (_J 21 (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b0384012502f1b70e8c2b6b843a2a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a89003800d56b00e98db27403a8) (_V 16 0x3e7808388062511aa4a0e8c0aa4f83a203d71c0e6c08c20c39509caec0e504959303910669740e04178dcc38f01eb8e0e344fef3038a28f37a0e009fde603a75008200e983d71c03a8)) (_J 21 (_V 13 0x7cf010e20204960385032508d5250e8c05527c3a201eb8e0e7025822039504e5760e5024ac983910334ba0e0409db5838f1479bd0e00a010403a6) (_J 21 (_E (_v 14) (-1) (_V 15 0x1581f0e182c06b0384012502f1b70e8c2b6b843a2a3da0a7036c9d039a01a1d20e501f3c04392030e620e440eafa438106d93a0e303a89003800d56b00e98db27403a8) (_V 16 0x14943ae24c3a33646650e880ccd0839b08f3aa0e649c2c1439508291a0e503d1fa8391125b8d0e0450a33038f0613760e34666b5038a7036450e00ccd6a03a742b1700e98c26ec03a8)) (_V 13 0x36c9d0e200ac320385012502f1b70e8e8f6829c02d7930e081312f039501a1d20e50093798392030e620e44fd30281026f400e00355ac03a6))))))))))) 38 ⟨⟨⟨⟨⟨rr0,rr2⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,⟨rr7,rr8⟩⟩,⟨rr9,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨rr11,rr14.1⟩,⟨rr14.2,⟨rr15,rr18⟩⟩⟩,⟨⟨rr20.1,⟨rr20.2,rr21⟩⟩,⟨rr23,⟨rr25,rr27⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr28,rr29.1⟩,⟨rr29.2,⟨rr30.1,rr30.2.1⟩⟩⟩,⟨⟨rr30.2.2,⟨rr31,rr32⟩⟩,⟨rr33,⟨rr34.1,rr34.2⟩⟩⟩⟩,⟨⟨⟨rr35,⟨rr37,rr38⟩⟩,⟨rr39,⟨rr40,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:2*u ≤ z+k-r+w ∧ z+k-r+w ≤ 2*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:4*((e-u)/4) ≤ e-u ∧ e-u ≤ 4*((e-u)/4)+3 ∧ 4*((e-u)/4)-e+u ≤ tw := by clear * - tc;omega
  have rr32:-2 ≤ tw := by clear * - tl;omega
  have rr33:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - vm ii iv;omega
  have rr34:-2 ≤ ht := by clear * - hl;omega
  have rr35:4*(u/4) ≤ u ∧ u ≤ 4*(u/4)+3 := by clear * - ii;omega
  have rr36:1+4*(u/4) ≤ u ∨ -1 ≤ ht := by clear * - h1;omega
  have rr37:g ≤ 7 ∨ 9 ≤ g ∨ u ≤ 0 ∨ u ≤ 4*(u/4) ∨ 2+4*(u/4) ≤ u ∨ 0 ≤ ht := by clear * - hs;omega
  have rr38:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L (r))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (z)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (D))) (_B 13 (_L (u/2)) (_B 14 (_L (g)) (_L (g/8))))) (_B 17 (_B 16 (_L (g/16)) (_L ((e-u)/4))) (_B 18 (_L (tw)) (_B 19 (_L (ht)) (_L (u/4))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 4 (_L (_le (_n 0) (_v 2))) (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 9 (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))) (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 2 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_B 14 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 2 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11))))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1))))))) (_B 21 (_B 19 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 13))) (_m 2 (_v 5))) (_v 4)) (_le (_s (_v 6) (_m 2 (_v 5))) (_m 2 (_v 4))))) (_B 20 (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 6) (_m 2 (_v 13))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 6)) (_m 8 (_v 13))) (_m 10 (_v 0))) (_n 4)))))) (_L (_le (_n 8) (_v 13))))) (_B 23 (_B 22 (_L (_le (_m 8 (_v 14)) (_v 13))) (_L (_le (_v 13) (_m 8 (_v 14))))) (_B 24 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 9) (_n 0)))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_le (_v 2) (_v 3))) (_B 27 (_L (_le (_v 13) (_v 6))) (_L (_al (_le (_m 2 (_v 13)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 13)) (_v 0)) (_v 6)))))) (_B 29 (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))) (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))))) (_B 30 (_L (_le (_m 16 (_v 15)) (_v 13))) (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8))))))) (_B 34 (_B 32 (_L (_le (_m 4 (_v 16)) (_s (_v 3) (_v 10)))) (_B 33 (_L (_le (_s (_v 3) (_v 10)) (_a (_m 4 (_v 16)) (_n 3)))) (_L (_le (_a (_s (_m 4 (_v 16)) (_v 3)) (_v 10)) (_v 17))))) (_B 35 (_L (_le (_g (_n 2)) (_v 17))) (_B 36 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))) (_L (_le (_g (_n 2)) (_v 18))))))) (_B 43 (_B 40 (_B 38 (_L (_le (_m 4 (_v 19)) (_v 10))) (_B 39 (_L (_le (_v 10) (_a (_m 4 (_v 19)) (_n 3)))) (_L (_al (_le (_a (_n 1) (_m 4 (_v 19))) (_v 10)) (_le (_g (_n 1)) (_v 18)))))) (_B 41 (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 10) (_n 0)) (_al (_le (_v 10) (_m 4 (_v 19))) (_al (_le (_a (_n 2) (_m 4 (_v 19))) (_v 10)) (_le (_n 0) (_v 18)))))))) (_B 42 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-240617) (_v 1))) (_m (-711393) (_v 2))) (_m 341864 (_v 4))) (_m 257976 (_v 6))) (_m (-176328) (_v 3))) (_m (-169881) (_v 5))) (_m (-200290) (_v 13))) (_m 106962 (_m 2 (_v 11)))) (_m 54635 (_m 16 (_v 15)))) (_m 204005 (_v 3))) (_m 192951 (_v 18))) (_m 41946 (_v 17))) (_n 0))) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_J 18 (_J 39 (_J 27 (_E (_v 16) (-2) (_J 28 (_V 16 0xe0d80a1c301404a40bc6dc3a4a3da0a881badc03a0d56b0a7814b1e439c0238f70e681d5e043990375b80e600b2c443820343a40e380dd6e038c04a8370e006eb7003aa) (_E (_v 19) 0 (_V 5 0x10501260120042c042a) (_J 40 (_Z 20 40) (_J 40 (_E (_v 14) 1 (_V 3 0x1280116082d) (_V 18 0x1f3c043870329242708d5250e9007ae383a101fbd60e800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c94783802963c80eb640b104802aa)) (_J 40 (_V 3 0x1280127042c) (_J 40 (_Z 39 40) (_J 40 (_J 19 (_V 17 0x1c1b00e1c08a460a0178db83a40147b40e843c79f03a001aad60e7808e3dc39b0eaf020e641badc03980596220e083247a43930687480e381badc038c0717770e0180b0dd6c803aa) (_J 19 (_E (_v 14) 1 (_V 18 0x8a41f3c643a805e36e0e90051ed03a20d0e870e8006ab5839e0a7f3f0e6856d7083990a6ed00e602642c43960757d20e081f3c043930687480e3829bb4038c078ebe0e007cf1903ac343a1c0ea93216203ad) (_V 18 0x1f3c043870329242808d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)) (_E (_v 14) 1 (_J 35 (_E (_v 16) (-3) (_V 17 0x63f4c0e1408a4178db83a40147b40e885376803a001aad60e78173f6039a15b5c20e6429bb403980b207e0e581d5f48382018fcd0e4c1a1d2038e0a6ed00e301e3af83805376800eb9640fc03ad) (_E (_v 12) 2 (_V 4 0x1280111042c022f) (_V 17 0x22905e36e0e903a79503a30147b40e8806ab5839e05cfd80e681c5db83990a6ed00e602c81f83960757d20e08063f343930e56580e401a1d2038f0a6ed00e301e3af838029bb400ebd640fc03ad))) (_V 19 0x1290c2802f1b70e901f3c043a3a3da0a842c4a783a0d56b0a781f3c0439c10f6210e682b6b843990537680e63836029603abe90e080d0e9038e0537680e302e5980380302c29bb100ea81c1b003ad)) (_V 18 0x1f3c043870329242808d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)))) (_V 17 0x7cf010e1c0ca42354943a8242701eb8e0e8407ef583a00280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e0240b104802aa)))))))) (_E (_v 7) 4 (_E (_v 3) 0 (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca476f2d03a608d5250e9007ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e05dbcb403ad1824b30eb0cb48503ab) (_J 28 (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a401eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eacede5a03ae) (_V 16 0x72b2c387012902f1b70e928f682a2d56b0a7810005439c0191750e6c0ebed439901a1d20e63a7cc29401e11e0e080d0e9038f01a1d20e301002d43800343980eb01a1d203ae)) (_E (_v 4) 4 (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a401eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eacede5a03b0) (_V 17 0x806b90e1c08a4178db83a46f7a0a8b60e82a101aad60e782994883830ab6f70e680b5e1c3980645090e501a1d2038f02d7870e32bb9c2810670670e000d83a03aa0d0e900ec021d8a43af)) (_E (_v 19) 0 (_V 18 0x4a4122d603a602f1b70e928f682a1d56b0a7808e3dc39a0adae10e640eafa43820343a40e380a5e6438d0297990e2f83602880b96600e002fcdd83ac01c1b00eac0a3da03aa122d600ec01f3c043af) (_V 5 0x127011f012c042a0430))))) (_E (_v 7) 3 (_V 5 0x106011a01140108022d) (_E (_v 14) 1 (_V 15 0x29bb40e1c04a40bc6dc3a4a3da0a8b55ac29e041b0a6db0442990230c10e580440d43820343a40e380fae74389065ef80e004618203ae07d73a0eb40faea43ac) (_V 6 0x106011a01150108082e022b)))) (_V 17 0xadae10e1c1d5ec438504290bc6dc0e900a3da03a1df240a800d56b039e01549f0e6c18ea7839a03d4c30e08343a4038ed8220a37608828b0757810e24628ef83800eaf020eac1b04403aa))) (_V 14 0x3419a438710300a1014a43ae24c3a40333420e8810ac5c39e13ae980e6c0872443991c50c90e5015549038208360a484148d038e08360a28311298380)) (_J 27 (_E (_v 16) (-2) (_J 28 (_V 16 0xe0d80a1c301404a40bc6dc3a7a3da0a881badc03a0d56b0a7814b1e439c0238f70e681d5e043990375b80e600b2c443820343a40e380dd6e038c04a8370e006eb7003aa) (_E (_v 19) 1 (_J 40 (_Z 20 40) (_J 40 (_V 16 0x7cf010e1c90140ca414b1e43a808d5250e9c07ae383a2106c0a800a010439e0bd75e0e6805527c39908360a600cd2e838209caec0e3820d828c13251e0e0106c02aa) (_J 40 (_V 4 0x10501280120042a) (_J 40 (_V 5 0x10501280120042c042a) (_J 40 (_E (_v 19) 0 (_V 5 0x10501260120042d042a) (_J 19 (_V 17 0x1c1b00e1c08a460a0178db83a70147b40e843c79f03a001aad60e7808e3dc39b0eaf020e641badc03980596220e083247a43930687480e381badc038c0717770e0180b4dd6c803aa) (_J 19 (_V 17 0x1e9bd0e1c04a40423c43a802f1b70e9e8f682a10262c50e8355ac29e044ac10e680ccfb43990163ee0e600708b03820108e50e4c0d0e9038e0163ee0e3016c4703800423c40eb41beeb03aa) (_J 35 (_V 16 0xde89d83871c294594e80ea149c0103a730e1b40e8c47af603a21757b40e799e7b3039a2085100e648b29d03982f2b060e0814b1e43935b65f00e388b29d038ca170da0e0004594e804ad) (_V 18 0x3836028701290c2802f1b70e9c14b1e43a3a3da0a881bad903a0d56b0a7814b1e439c0c91e90e681d5e043990375b80e600b2c443820343a40e380dd6e038c09d4b00e00c0b46eb6403aa))))) (_V 16 0x7cf010e1c90140ca42354943a801eb8e0e8407efe83a00280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e0106c02aa)))))) (_J 19 (_V 16 0x3836028706eb640e1004a40bc6dc3a706eb700e968f682a2d56b0a7808e3dc39a6c1d0a640dd6e039802cb110e0814b1e43930343a40e380dd6e038c0b939b0e006eb7003ac) (_J 19 (_V 16 0x7a6f438701beeb0e1004a40bc6dc3a702c7dc0e968f682a2d56b0a78112b0439a0175020e64058fb839801c22c0e080423943930343a40e38058fb838c0770070e002c7dc03ac) (_V 16 0xde89d838730e1b40e1070a549c0103a74594e80e9447af603a21757b40e799e7b3039a2085100e648b29d03982f2b060e0814b1e43935b65f00e388b29d038cd2528e0e0004594e804ac))))) (_E (_v 7) 4 (_E (_v 3) 0 (_E (_v 19) 0 (_J 28 (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca42354943a71dbcb40e9807ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eaddbcb403ae) (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a701eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eacede5a03af) (_V 16 0x72b2c387012902f1b70e9e8f682a2d56b0a7810005439c0191750e6c0ebed439901a1d20e63a7cc29401e11e0e080d0e9038f01a1d20e301002d43800343980eb01a1d203af))) (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca42354943a71dbcb40e9807ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eaddbcb403af) (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a701eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ac32d2140eacede5a03b0) (_V 17 0x7cf010e1c0ca42354943a701eb8e0e840a010439e0bd75e0e6805527c39908360a6014b1e43940334ba0e0807efe838f07cef20e3820d828c13251e0e0007ef583ac07ae380ea80fdfd03b0)))) (_V 17 0x7cf010e1c0ca42354943a701fbfa0e9407ae383a10280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e001fbfa03ad01fbd60eb01eb8e03aa)) (_J 35 (_V 13 0x29bb40e1c04a40bc6dc3a76c110a8e8f682a2d56b0a78106c29b03eb9d0e6806eb703940110350e080d0e9038e065ef80e01b0742ac) (_E (_v 7) 3 (_V 5 0x106011a01140108022e) (_V 17 0xadae10e1c10a42f1b703a7028f680e877c902a00355ac0e7805527c39b063a9e0e680f530c3820d0e900e3b608828dd8220a2c1d5e0438918a3be0e003abc083ae0757b10eb01b04403aa)))) (_V 17 0x5f2530e1c0874c4385022905e36e0e9c051ed03a101a3f80e7c06ab5839e02138a0e0c08e3dc39b01657f0e081a1d2038e0175d60e3405d75838b0430a30e242d20683800861460eac2ebac03aa))) (_V 14 0x3419a438710300a1014a43ae24c3a70333420e8810ac5c39e13ae980e6c0872443991c50c90e5015549038208360a484148d038e08360a28311298380))) (_J 27 (_J 39 (_E (_v 16) (-2) (_J 28 (_V 16 0xe0d80a1c301404a40bc6dc3a4a3da0a881badc03a0d56b0a7814b1e439c0238f70e681d5e043990375b80e600b2c443820343a40e380dd6e038c04a8370e006eb7003aa) (_E (_v 19) 0 (_V 5 0x10501260120042c042a) (_J 19 (_V 17 0xe0d80a1c04a4309c0bc6dc3a4a3da0a841e3cf83a0d56b0a7808e3dc39a0757810e640dd6e039802cb110e0814b1e43930343a40e380dd6e038c04a8370e00c0b06eb6403aa) (_J 19 (_J 40 (_Z 20 40) (_J 40 (_E (_v 14) 1 (_V 3 0x1280116082d) (_V 18 0x1f3c043870329242708d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)) (_J 40 (_V 3 0x1280127042c) (_J 40 (_Z 39 40) (_J 40 (_E (_v 14) 1 (_V 18 0x8a41f3c643a805e36e0e90051ed03a20d0e870e8006ab5839e0a7f3f0e6856d7083990a6ed00e602642c43960757d20e081f3c043930687480e3829bb4038c078ebe0e007cf1903ac343a1c0ea93216203ad) (_V 18 0x1f3c043870329242808d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)) (_V 17 0x7cf010e1c0ca42354943a8242701eb8e0e8407ef583a00280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e0240b104802aa)))))) (_J 40 (_Z 20 40) (_J 40 (_E (_v 14) 1 (_V 3 0x1280116082d) (_V 18 0x1f3c043870329242708d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)) (_J 40 (_V 3 0x1280127042c) (_J 40 (_Z 39 40) (_J 40 (_E (_v 14) 1 (_J 35 (_E (_v 7) 3 (_V 5 0x106011a01140108022e) (_E (_v 16) (-3) (_V 17 0x63f4c0e1408a4178db83a40147b40e885376803a001aad60e78173f6039a15b5c20e6429bb403980b207e0e581d5f48382018fcd0e4c1a1d2038e0a6ed00e301e3af83805376800ebd640fc03ad) (_E (_v 12) 2 (_V 4 0x1280111042c0230) (_V 17 0x22905e36e0e903a79503a30147b40e8806ab5839e05cfd80e681c5db83990a6ed00e602c81f83960757d20e08063f343930e56580e401a1d2038f0a6ed00e301e3af838029bb400ec1640fc03ad)))) (_V 19 0x1290c2802f1b70e901f3c043a3a3da0a842c4a783a0d56b0a781f3c0439c10f6210e682b6b843990537680e63836029603abe90e080d0e9038e0537680e302e5980380302c29bb100ea81c1b003ad)) (_V 18 0x1f3c043870329242808d5250e9007ae383a210480a800a010439e0bd75e0e6805527c39908360a6014b1e43950334ba0e08272bb038e08360a304c9478380902c41200aa8a58f203ad)) (_V 17 0x7cf010e1c0ca42354943a8242701eb8e0e8407ef583a00280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e0240b104802aa)))))))))) (_E (_v 7) 4 (_E (_v 14) 1 (_E (_v 3) 0 (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca476f2d03a608d5250e9007ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e05dbcb403ae1824b30eb4cb48503ab) (_J 28 (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a401eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eacede5a03af) (_V 16 0x72b2c387012902f1b70e928f682a2d56b0a7809ba8039c0322ea0e680ebed439901a1d20e63a7cc29401e11e0e080d0e9038f01a1d20e301648a83800343980eb41a1d203af)) (_E (_v 4) 4 (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a401eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eacede5a03b1) (_V 17 0x806b90e1c08a4178db83a46f7a0a8b60e82a101aad60e782994883830ab6f70e680b5e1c3980645090e501a1d2038f02d7870e32bb9c2810670670e000d83a03aa0d0e900ec421d8a43b0)) (_E (_v 19) 0 (_V 18 0x4a4122d603a602f1b70e928f682a1d56b0a7808e3dc39a0adae10e640eafa43820343a40e380a5e6438d0297990e2f83602880b96600e002fcdd83ad01c1b00eac0a3da03aa122d600ec41f3c043b0) (_V 5 0x127011f012d042a0431))))) (_E (_v 7) 3 (_V 5 0x106011a01140108022e) (_V 15 0x29bb40e1c04a40bc6dc3a4a3da0a8b55ac29e041b0a6db0442990230c10e580440d43820343a40e380fae74389065ef80e001f5ce83ae03eba90eb44618203ac))) (_V 6 0x106011a01150108082c022b)) (_V 17 0xadae10e1c1d5ec438504290bc6dc0e900a3da03a1df240a800d56b039e01549f0e6c18ea7839a03d4c30e08343a4038ed8220a37608828b0757810e24628ef83800eaf020eac1b04403aa))) (_E (_v 16) (-2) (_J 28 (_V 16 0xe0d80a1c301404a40bc6dc3a7a3da0a881badc03a0d56b0a7814b1e439c0238f70e681d5e043990375b80e600b2c443820343a40e380dd6e038c04a8370e006eb7003aa) (_E (_v 19) 1 (_J 35 (_J 40 (_Z 20 40) (_J 40 (_V 16 0x7cf010e1c90140ca414b1e43a808d5250e9c07ae383a2106c0a800a010439e0bd75e0e6805527c39908360a600cd2e838209caec0e3820d828c13251e0e0106c02aa) (_J 40 (_V 4 0x10501280120042a) (_J 40 (_V 5 0x10501280120042c042a) (_J 40 (_E (_v 19) 0 (_V 5 0x10501260120042a042d) (_J 19 (_V 16 0x706c038702290dd6e00ea0178db83a70dd6c80e8c051ed03a201aad60e7808e3dc39bd83a0a641badc03980596220e083247a43930687480e381badc038c0717770e00dd6e003ad) (_J 19 (_V 16 0x7a6f4387012902c7dc0ea00bc6dc3a701beeb0e8e8f682a2d56b0a78112b0439a0175020e64058fb839801c22c0e080423943930343a40e38058fb838c05b11c0e002c7dc03ad) (_V 16 0xde89d83871c294594e80ea149c0103a730e1b40e8c47af603a21757b40e799e7b3039a2085100e648b29d03982f2b060e0814b1e43935b65f00e388b29d038ca170da0e0004594e804ad)))) (_V 16 0x7cf010e1c90140ca42354943a801eb8e0e8407efe83a00280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e0106c02aa)))))) (_V 17 0x383602870c05012902f1b70e9c14b1e43a3a3da0a881badc03a0d56b0a7814b1e439c0c91e90e681d5e043990375b80e600b2c443820343a40e380dd6e038c09d4b00e006eb7003aa)) (_J 19 (_V 16 0x3836028706eb640e1004a40bc6dc3a706eb700e968f682a2d56b0a7808e3dc39a6c1d0a640dd6e039802cb110e0814b1e43930343a40e380dd6e038c0b939b0e006eb7003ac) (_J 19 (_V 16 0x7a6f438701beeb0e1004a40bc6dc3a702c7dc0e968f682a2d56b0a78112b0439a0175020e64058fb839801c22c0e080423943930343a40e38058fb838c0770070e002c7dc03ac) (_V 16 0xde89d838730e1b40e1070a549c0103a74594e80e9447af603a21757b40e799e7b3039a2085100e648b29d03982f2b060e0814b1e43935b65f00e388b29d038cd2528e0e0004594e804ac))))) (_E (_v 7) 4 (_E (_v 14) 1 (_E (_v 3) 0 (_E (_v 19) 0 (_J 28 (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca42354943a71dbcb40e9807ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eaddbcb403af) (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a701eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eacede5a03b0) (_V 16 0x72b2c387012902f1b70e9e8f682a2d56b0a7809ba8039c0322ea0e680ebed439901a1d20e63a7cc29401e11e0e080d0e9038f01a1d20e301648a83800343980eb41a1d203b0))) (_E (_v 19) (-1) (_V 17 0xf42490e1c0ca42354943a71dbcb40e9807ae383a20280410e7871e2043831659d80e6c98232c39409caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eaddbcb403b0) (_E (_v 12) 0 (_V 17 0xf42490e1c0ca42354943a701eb8e0e880a010439e1c78810e0c59676039b2608cb0e5076f2d039109caec0e383b796838d0ede5a0e2c65a428388043e8e0e046092cc3ad32d2140eacede5a03b1) (_V 17 0x7cf010e1c0ca42354943a701eb8e0e840a010439e0bd75e0e6805527c39908360a6014b1e43940334ba0e0807efe838f07cef20e3820d828c13251e0e0007ef583ad07ae380ea80fdfd03b1)))) (_V 17 0x7cf010e1c0ca42354943a701fbfa0e9407ae383a10280410e782f5d7839a01549f0e6420d8298052c790e500cd2e838209caec0e3820d828c13251e0e001fbfa03ae01fbd60eb41eb8e03aa)) (_J 35 (_V 13 0x29bb40e1c04a40bc6dc3a76c110a8e8f682a2d56b0a78106c29b03eb9d0e6806eb703940110350e080d0e9038e065ef80e01b0742ad) (_E (_v 7) 3 (_V 5 0x106011a01140108022f) (_V 15 0x29bb40e1c04a40bc6dc3a7a3da0a8b55ac29e041b0a6db0442990230c10e580440d43820343a40e380fae74389065ef80e000faea43ad1186080eb01f5ce83af)))) (_V 6 0x106011a01150108082c022b)) (_V 17 0x5f2530e1c0874c4385022905e36e0e9c051ed03a101a3f80e7c06ab5839e02138a0e0c08e3dc39b01657f0e081a1d2038e0175d60e3405d75838b0430a30e242d20683800861460eac2ebac03aa)))) (_V 13 0x7cf010e1c4120284032908d5250e9007ae383a20280410e782f4d0c39b0144570e6443ee843940334ba0e08106c29209caec0e381d888c380))) 42 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,⟨rr9,rr10.1⟩⟩,⟨rr10.2,⟨rr11,rr12⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,rr15⟩⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩,⟨⟨rr18,⟨rr19,rr20⟩⟩,⟨⟨rr21.1,rr21.2⟩,⟨rr22.1,rr22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr23,⟨rr24,rr25⟩⟩,⟨rr27,⟨rr30.1,rr30.2⟩⟩⟩,⟨⟨rr31.1,⟨rr31.2.1,rr31.2.2⟩⟩,⟨rr32,⟨rr33,rr34⟩⟩⟩⟩,⟨⟨⟨rr35.1,⟨rr35.2,rr36⟩⟩,⟨rr37,⟨rr38,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-2*D ≤ r+i := by clear * - near;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 2*n ∨ 2*g-r-i ≤ 4*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:4*((e-u)/4) ≤ e-u ∧ e-u ≤ 4*((e-u)/4)+3 ∧ 4*((e-u)/4)-e+u ≤ tw := by clear * - tc;omega
  have rr32:-2 ≤ tw := by clear * - tl;omega
  have rr38:4*((e+n)/4) ≤ e+n ∧ e+n ≤ 4*((e+n)/4)+3 ∧ 4*((e+n)/4)-e ≤ tw := by clear * - tn near;omega
  have rr39:n-2 ≤ ht := by clear * - hn near;omega
  have rr40:n ≤ 3 ∨ 3 ≤ ht := by clear * - hn near;omega
  have rr41:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (r))))) (_B 7 (_B 6 (_L (k)) (_L (w))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (u/2)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (g))) (_B 13 (_L (g/8)) (_B 14 (_L (D)) (_L (n))))) (_B 17 (_B 16 (_L (g/16)) (_L ((e-u)/4))) (_B 18 (_L (tw)) (_B 19 (_L ((e+n)/4)) (_L (ht))))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_v 1) (_v 0)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 7 (_B 6 (_L (_le (_v 3) (_n 1))) (_L (_le (_n 0) (_v 4)))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 9 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_m 2 (_v 9)) (_v 10)))) (_B 13 (_L (_le (_v 10) (_a (_m 2 (_v 9)) (_n 1)))) (_B 14 (_L (_le (_n 8) (_v 11))) (_L (_le (_m 8 (_v 12)) (_v 11)))))) (_B 17 (_B 16 (_L (_le (_v 11) (_m 8 (_v 12)))) (_L (_le (_v 2) (_v 3)))) (_B 18 (_L (_le (_v 5) (_s (_v 4) (_v 6)))) (_B 19 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_s (_v 11) (_m 2 (_v 13))) (_a (_v 4) (_v 0))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_le (_v 10) (_n 0))) (_L (_le (_n 0) (_v 10)))) (_B 23 (_L (_le (_n 1) (_v 14))) (_B 24 (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 11))) (_v 6)) (_v 4)) (_m 2 (_v 14))) (_le (_s (_s (_m 2 (_v 11)) (_v 4)) (_v 0)) (_m 4 (_v 14))))) (_L (_le (_m 16 (_v 15)) (_v 11)))))) (_B 27 (_B 26 (_L (_le (_v 11) (_a (_m 16 (_v 15)) (_n 8)))) (_L (_le (_m 4 (_v 16)) (_s (_v 3) (_v 10))))) (_B 28 (_L (_le (_s (_v 3) (_v 10)) (_a (_m 4 (_v 16)) (_n 3)))) (_B 29 (_L (_le (_a (_s (_m 4 (_v 16)) (_v 3)) (_v 10)) (_v 17))) (_L (_le (_g (_n 2)) (_v 17))))))) (_B 35 (_B 32 (_B 31 (_L (_le (_m 4 (_v 18)) (_a (_v 3) (_v 14)))) (_L (_le (_a (_v 3) (_v 14)) (_a (_m 4 (_v 18)) (_n 3))))) (_B 33 (_L (_le (_s (_m 4 (_v 18)) (_v 3)) (_v 17))) (_B 34 (_L (_le (_s (_v 14) (_n 2)) (_v 19))) (_L (_al (_le (_v 14) (_n 3)) (_le (_n 3) (_v 19))))))) (_B 38 (_B 36 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-240617) (_v 1))) (_m (-711393) (_v 2))) (_m 341864 (_v 5))) (_m 257976 (_v 4))) (_m (-176328) (_v 3))) (_m (-169881) (_v 6))) (_m (-200290) (_v 11))) (_m 106962 (_m 2 (_v 13)))) (_m 54635 (_m 16 (_v 15)))) (_m 204005 (_v 3))) (_m 192951 (_v 19))) (_m 41946 (_v 17))) (_n 0))) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_J 23 (_V 15 0xf544f0e1c08724438405230eb8930e840ccd0839d042b170e641c2b5c38206f1e80e5f530c29608291a0e4c124e583910af0170e340c1cf838106f1e80e284c78a0380) (_J 34 (_V 15 0x7cf010e1c0c8c441bb43a210480a0c2354943a101eb8e0e8007ae3839f0280410e641bc7a039704e5760e4c20d82920144570e4030798438d0334ba0e041d7820380) (_E (_v 16) (-1) (_V 4 0x104011b01140424) (_E (_v 9) (-1) (_V 3 0x115010c0225) (_E (_v 18) 0 (_V 15 0x7cf010e1c672f28384032308d5250e8807ae383a01bc7a00e7c0a010439906f1e80e5c1395d839308360a4805527c3900c1e610e340cd2e8381074dc00e019dc1203a6) (_E (_v 7) (-1) (_V 4 0x106010501080227) (_E (_v 12) 1 (_V 16 0x1f3c0438704f6120e180c8c2354943a201eb8e0e800a010439904e5760e4c20d829201549f0e400715bc38f0334ba0e0407ef583890e3fa80e0038ade03a803f7ac0e9c1eb8e03a6) (_V 17 0x1f3c040e1c4317343860c232354940e841eb8e03a007ae380e7c2804103990ac0b30e5c4e576039320d80a481549f03900e6baa0e38334ba038141200a24b8f7b4380735d500ea209002a7)))))))) 36 ⟨⟨⟨⟨⟨rr0,rr2⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,rr7⟩,⟨rr9,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨rr11,rr17.1⟩,⟨rr17.2,⟨rr20,rr21.1⟩⟩⟩,⟨⟨rr21.2,rr23⟩,⟨rr24.1,⟨rr24.2,rr25⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr27.1,rr27.2.1⟩,⟨rr27.2.2,⟨rr28,rr30.1⟩⟩⟩,⟨⟨rr30.2,rr31.1⟩,⟨rr31.2.1,⟨rr31.2.2,rr32⟩⟩⟩⟩,⟨⟨⟨rr38.1,rr38.2.1⟩,⟨rr38.2.2,⟨rr39,rr40⟩⟩⟩,⟨⟨rr41,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:2*u ≤ z+k-r+w ∧ z+k-r+w ≤ 2*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr29:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr30:4*((e-u)/4) ≤ e-u ∧ e-u ≤ 4*((e-u)/4)+3 ∧ 4*((e-u)/4)-e+u ≤ tw := by clear * - tc;omega
  have rr31:-2 ≤ tw := by clear * - tl;omega
  have rr33:-2 ≤ ht := by clear * - hl;omega
  have rr34:4*(u/4) ≤ u ∧ u ≤ 4*(u/4)+3 := by clear * - ii;omega
  have rr35:1+4*(u/4) ≤ u ∨ -1 ≤ ht := by clear * - h1;omega
  have rr36:g ≤ 7 ∨ 9 ≤ g ∨ u ≤ 0 ∨ u ≤ 4*(u/4) ∨ 2+4*(u/4) ≤ u ∨ 0 ≤ ht := by clear * - hs;omega
  have rr37:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 10 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 7 (_B 6 (_L (w)) (_L (r))) (_B 8 (_L ((r-e)/2)) (_B 9 (_L (a)) (_L (z)))))) (_B 15 (_B 12 (_B 11 (_L (u)) (_L (D))) (_B 13 (_L (u/2)) (_B 14 (_L (g)) (_L (g/8))))) (_B 17 (_B 16 (_L (g/16)) (_L ((e-u)/4))) (_B 18 (_L (tw)) (_B 19 (_L (ht)) (_L (u/4))))))) (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 5 (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_a (_v 0) (_v 2)) (_n 1)))) (_B 6 (_L (_le (_n 0) (_v 3))) (_L (_le (_v 3) (_n 1)))))) (_B 10 (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_B 9 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))))) (_B 12 (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9)))) (_B 13 (_L (_le (_m 2 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 2 (_v 10)))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_L (_le (_m 2 (_v 12)) (_v 10))))) (_B 19 (_B 18 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_le (_n 8) (_v 13)))) (_B 20 (_L (_le (_m 8 (_v 14)) (_v 13))) (_L (_le (_v 13) (_m 8 (_v 14))))))) (_B 25 (_B 23 (_B 22 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 9) (_n 0)))) (_B 24 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))))) (_B 27 (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2)))))) (_B 28 (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8)))))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (_le (_m 16 (_v 15)) (_v 13))) (_B 31 (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))) (_L (_le (_m 4 (_v 16)) (_s (_v 3) (_v 10)))))) (_B 34 (_B 33 (_L (_le (_s (_v 3) (_v 10)) (_a (_m 4 (_v 16)) (_n 3)))) (_L (_le (_a (_s (_m 4 (_v 16)) (_v 3)) (_v 10)) (_v 17)))) (_B 35 (_L (_le (_g (_n 2)) (_v 17))) (_L (_le (_g (_n 2)) (_v 18)))))) (_B 40 (_B 38 (_B 37 (_L (_le (_m 4 (_v 19)) (_v 10))) (_L (_le (_v 10) (_a (_m 4 (_v 19)) (_n 3))))) (_B 39 (_L (_al (_le (_a (_n 1) (_m 4 (_v 19))) (_v 10)) (_le (_g (_n 1)) (_v 18)))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 10) (_n 0)) (_al (_le (_v 10) (_m 4 (_v 19))) (_al (_le (_a (_n 2) (_m 4 (_v 19))) (_v 10)) (_le (_n 0) (_v 18)))))))))) (_B 42 (_B 41 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 (_v 0))) (_m (-240617) (_v 1))) (_m (-711393) (_v 2))) (_m 341864 (_v 4))) (_m 257976 (_v 6))) (_m (-176328) (_v 3))) (_m (-169881) (_v 5))) (_m (-200290) (_v 13))) (_m 106962 (_m 2 (_v 11)))) (_m 54635 (_m 16 (_v 15)))) (_m 204005 (_v 3))) (_m 192951 (_v 18))) (_m 41946 (_v 17))) (_n 0))) (_L _0)) (_B 43 (_L _0) (_L _0))))) (_B 51 (_B 47 (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0)))) (_B 55 (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))) (_B 57 (_B 56 (_L _0) (_L _0)) (_B 58 (_L _0) (_L _0))))))) (_J 38 (_E (_v 7) 2 (_E (_v 16) (-2) (_E (_v 1) 0 (_V 18 0x47d734386012802f1b70e8e8f682a20a6ed00e80c8b90c383d56b0a783d092439a0773480e6414dda03960cad990e480d0e9038e0537680e301dcd2038a1cd0ba0e200eafa43ab29bb400ea8e685d03a9) (_E (_v 16) (-3) (_V 18 0x874c4385022805e36e0e8c051ed03a214dda00e80c6988838301aad60e78475be439a0238f70e6429bb403960cad990e081a1d2038e0a6ed00e3008e3dc38a1398a90e214dda003ac0555c70eac9cc5483a9) (_E (_v 19) 0 (_V 15 0x107030409250520070303190612020d020b030a0508242d012b142a0a29) (_E (_v 12) 2 (_V 12 0x10403200503011a011902120311010a0308062e0c2a0629) (_V 18 0x4b01bc386022805e36e0e8c051ed03a231a6220e0c06ab5839e11d6f90e6808e3dc3990a6ed00e5832b6643820e56580e401a1d2038f0a6ed00e3008e3dc38a1398a90e20a6ed003ae0555c70eac9cc5483a9))))) (_E (_v 19) 0 (_V 14 0x107050603040425070303190612020d020b030a05080101102b0a29) (_J 39 (_Z 18 39) (_J 39 (_V 9 0x306010402270503011a0119010a03080629) (_J 39 (_V 3 0x1270126042b) (_J 39 (_Z 38 39) (_J 39 (_V 5 0x1060127011f042b042a) (_V 18 0xeafa438711f5cd0e1804a00bc6dc3a7a3da0a840e73e839f14cefb0e0f55ac29e043e8e0e681dcd203990cad990e480d0e9038e02206a0e340881a838b0773480e283884583881103500ea87108b03a9)))))))) (_E (_v 16) (-3) (_E (_v 14) 1 (_V 17 0x23863e0e140ca02354943a301eb8e0e887d31c03a00280410e780cedc439b0743ce0e680e05ac3970fa6380e584e62a43940b03bb0e08272bb038e0fa6380e302d58743809cc5480eadf4c7003aa) (_E (_v 15) 0 (_V 4 0x11e0113102c082b) (_E (_v 7) 4 (_V 10 0x30601040503011a01190213010a0308062d102b) (_E (_v 0) 0 (_E (_v 7) 5 (_E (_v 16) (-4) (_V 18 0x4a00bc6dc3a3a3da0a842c4aa83a01954b70e0c631029b090be60e6806e2e43990537680e580eafa43820343a40e3814dda038c01b8b90e282c31d4388020ea60e005863a83af0d56b00eb0a6ed003b0) (_E (_v 3) 0 (_V 10 0x403011a01190213010a0308062f012e102b0331) (_E (_v 19) 1 (_V 5 0x1250120042a04320131) (_E (_v 12) 4 (_V 5 0x1200111042a02330131) (_J 28 (_E (_v 14) 2 (_E (_v 11) (-1) (_V 18 0x4a00bc6dc3a3a3da0a882b6b8439c018fcd0e6c14dda0396094d960e500eafa43820a6ed00e3c14dda038c02e7ec0e240f1d7c38005cfd80eb4355ac03ac072b2c0ed529b2c03b414dda00ecc19ce8c3b1) (_V 16 0xa6ed0387012802f1b70e8e8f682a26c110a70106c29903062c0e500440d4382041b0a280fae74389065ef80e001f5ce83ad0d56b00eb00d0e903b51831600ed0115ee83b1)) (_V 9 0x706011b05190613050a0908122f052e3034)) (_V 9 0x7060534011b051906130908122f052e302b)))))) (_E (_v 14) 2 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a3a3da0a88106c2996c110a5c0c18b03940110350e080d0e9038e041b0a280fae74389065ef80e001f5ce83af0d56b00eb060c5803b0) (_E (_v 7) 8 (_E (_v 16) (-5) (_V 18 0x874c4385022805e36e0e8c051ed03a214dda00e80c6988838301aad60e78475be439a0238f70e6429bb403960757d20e081a1d2038e0a6ed00e3008e3dc38a1398a90e2015571c3805376800ec89cc5483b1) (_E (_v 7) 7 (_V 9 0x706011b05190613050a0908052e12333030) (_E (_v 16) (-4) (_E (_v 19) 3 (_E (_v 3) 0 (_V 15 0x1070425040303190613020d020b030a05080101032e053610350a313030) (_E (_v 12) 6 (_V 5 0x1200111023701360434) (_E (_v 11) (-1) (_E (_v 4) 15 (_V 13 0x10704030116020f010c01090101032e03390238043701360233) (_J 28 (_V 18 0x3a5d828602280ed0520e94178db83a30147b40e8806ab5839e15b5c20e7008e3dc3990757d20e081a1d2038e0768290e341da0a438b0238f70e280706c0388172cc00e00475be43b93b41480ed40e0d803b1) (_V 12 0x2060225013a01190213010d010b02080139083504311030))) (_V 19 0x5f2530e1c08a0068fe03a505e36e0e8c051ed03a102138a0e0c06ab5839e0238f70e640595fc3820175d60e3405d75838b0238f70e2810c28c3890b481a0e001a1d203b803c1290ed81a3f803b50861460ecc147b403b2)))) (_E (_v 14) 3 (_V 19 0x1428fad9f40e98eb89303a30ccd080e847592b039f10ac5c0e7851848c39b3646650e69a150803967df7d80e5125b8d03824148d00e39a1508038c0702d60e212e4db038003efbec012d80fad9f404b5a8c6d00ec83816b03b1) (_V 9 0x706011b05190613050a0908052e30361231))) (_V 15 0x1070906041f040303190613020d020b030a05080101032e10340a313030)))) (_E (_v 14) 3 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a3a3da0a8b55ac29e041b0a65b0442970230c10e500440d43820343a40e38106c28a03eb9d0e24197be03801186080ec81f5ce83b1) (_E (_v 15) 1 (_V 4 0x11e011310330832) (_E (_v 7) 13 (_V 15 0x7d31c0e1c0ca02354943a301eb8e0e88406ad438363100a78115ee839a04640b0e640cc27c38209caec0e3811902c38a0144570e203b14b83800288ae0ed0874c403b3) (_V 15 0x537680e1c0874c4385022805e36e0e8c051ed03a207eae20e0c06ab5839e0230c10e6808e3dc39902206a0e081a1d2038e0238f70e280513dc3890a8d2f0e000a27b83b4))))))) (_E (_v 14) 2 (_V 15 0x7d31c0e1c05115c385032808d5250e8c07ae383a20e6a410e0c0fae7439a03f7ee0e6404ed2839403309f0e08272bb038e03f7ee0e282769403af0f314b0eb8a010403ac) (_E (_v 7) 8 (_E (_v 14) 3 (_E (_v 7) 7 (_V 10 0x30601040503011a01190213010a0308102f0632) (_E (_v 1) 0 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a3a3da0a8b55ac29e041b0a65b0442970230c10e500d0e9038e041b0a280fae74389076f2d0eb80440d43b307d73a0ec84618203b1) (_E (_v 16) (-5) (_V 18 0x11902c385012802f1b70e8e8f682a20a6ed00e8051848c383d56b0a781f3c0439a0537680e5808e3dc39403abe90e080d0e9038e0537680e3019db8838803c75f0eb8a6ed003b411c7b80ec433b7103b0) (_V 19 0x589550e1c17387c385022805e36e0e8c051ed03a16f920a0c06ab5839efdfd0a6409d7d039401ce7d0e081a1d2038ea3da0a368f6828bfdfd0a2818f6643890c1a160eb8147b403b40c7b320ec84ebe803b1)))) (_V 10 0x70605040503011b05190613050a090830311230)) (_E (_v 14) 3 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a3a3da0a8b55ac29e041b0a65b0442970230c10e500440d43820343a40e38106c28a03eb9d0e24197be03ae1186080ec41f5ce83b0) (_V 15 0x7d31c0e1c05115c385032808d5250e8c07ae383a20e6a410e0c0a010439e03eb9d0e680fdfb83990144f70e4c0cc27c38209caec0e380fdfb838a0f314b0eb8289ee03b1)))))))) (_E (_v 3) 0 (_E (_v 19) 0 (_E (_v 7) 3 (_V 14 0x10703040425070303190612020d020b030a050801010a2d102c052b) (_E (_v 16) (-2) (_V 5 0x10501250120042e042c) (_E (_v 4) 4 (_E (_v 19) (-1) (_V 17 0x3646d0e1db07428501280322e40e940bc6dc3a3a3da0a880adb4c383d56b0a780979183990283950e491df02820343a40e380645c838d0191720e2c09791838a04cd860e00322e403b0) (_E (_v 12) 0 (_J 39 (_Z 18 39) (_J 39 (_V 17 0x3646d0e1db07428501280283950e9c0bc6dc3a3a3da0a880adb4c383d56b0a78097918399477c0a080c8b903910343a40e380645c838d0191720e2c09791838a04cd860e001917203b1) (_J 39 (_V 3 0x12701260430) (_J 39 (_Z 38 39) (_J 39 (_V 4 0x127011102310430) (_V 17 0x3646d0e1db074285012802f1b70e9e8f682a202b6d30e0f55ac29e025e460e640a0e54392477c0a080c8b903910343a40e380645c838d0191720e2c09791838a04cd860e001917203b1)))))) (_V 19 0xa07f30e1c1f5b24385022805e36e0e8c051ed03a1126a0a0e0c06ab5839e0238f70e640a7f283960687480e3c0a7f2838c0238f70e2821190c38902b0210e05b2e42800c40e00ebc147b403ae108c860eb4343a403b1))) (_E (_v 14) 1 (_V 19 0x128048b580e940bc6dc3a3a3da0a8755ac29e0adae10e5c08e3dc39403abe90e080d0e9038e0297990e340a5e6438b01581f0e242e598038007cf010ebc0a3da03ae02b03e0eb448b5803ac09ba7f0eac471ee03b0) (_V 18 0xd91b4387012802f1b70e8e8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e00322e403ae02b6c70eac5072a03b0))))) (_E (_v 12) 2 (_J 39 (_Z 18 39) (_J 39 (_E (_v 14) 1 (_V 3 0x1270114082e) (_V 18 0xd91b43876c1d0a1404a00bc6dc3a3a3da0a880adb4c383d56b0a780979183990283950e4d1df02820322e40e440d0e9038e0191720e340645c838b025e460e28133618380141ca80eb81917203ad)) (_J 39 (_V 3 0x1270126042c) (_J 39 (_Z 38 39) (_J 39 (_V 4 0x1270111022d042c) (_E (_v 0) 0 (_E (_v 14) 1 (_E (_v 4) 5 (_V 12 0x1070105022604030116010c01090101032e082c02290330) (_V 18 0x8a0178db83a70147b40e8806ab5839e01581f0e6456d70839701c1b00e501d5f483820d0ea20e441a1d2038e0687510e341a1d4438b01581f0e285cb3003801a1d440eb45376203ab10f6210ec03836003af)) (_V 18 0xd91b43876c1d0a1404a00bc6dc3a7a3da0a880adb4c383d56b0a780979183990283950e4d1df02820322e40e440d0e9038e0191720e340645c838b025e460e281336183800645c80eb45072a03af)) (_E (_v 14) 1 (_V 18 0x1f3c043870bc7160e140ca02354943a7106c0a9807ae383a20280410e7805527c39708360a581aab943940334ba0e08272bb038e08360a302f5d7838913251e0eb906c02ac17aebc0ea4d55ca03af) (_V 18 0xd91b43876c1d0a1404a00bc6dc3a7a3da0a880adb4c383d56b0a780979183990283950e4d1df02820322e40e440d0e9038e0191720e340645c838b025e460e281336183ae0645c80eb45072a03af)))))))) (_E (_v 14) 1 (_E (_v 11) (-1) (_V 19 0x12802f1b70e8e8f682a1d56b0a78063f3439b0adae10e5c14dda039608782b0e500eafa43820b12aa0e3c14dda038c02e7ec0e240f1d7c38007cf060ebd0f05603ae1625540eb4142c603ab028f680ea8173f603a9) (_E (_v 4) 7 (_E (_v 4) 6 (_E (_v 0) 0 (_V 12 0x305011b051604140a10050c0109202e142d022905320531) (_E (_v 1) 0 (_V 18 0x119cf8384012802f1b70e8e8f682a2d56b0a78063f3439b0673a30e5c14dda039608782b0e501cacb03900343a40e3c14dda038c02e7ec0e250f05603ae14dda00eb4173f603a903abe90ecc2f6a183b2) (_E (_v 4) 5 (_V 12 0x10701050304070301160210010c0109042d022903340133) (_V 16 0x96a9b838405280eb8930e8c0ccd083a10333420e8010ac5c39e0297990e6c426fdc397157b370e50496e343820950340e244148d03afabd9b80eb84a81a03a91a15080ed14a91443b2)))) (_E (_v 5) 11 (_V 15 0x12802f1b70e8e8f682a2d56b0a782b6b843970238f70e500eafa438203efb80e242e59803800343a40ebc471ee03ae067f0c0eac1f7dc03a90297990ec814dda03b1) (_E (_v 7) 3 (_V 16 0x14a03ae24c3a30333420e840ccd083a0042b170e782e598039b3646650e5ce5d94c394125b8d0e086aaba03881052340ebc072eca604ae37a7fc0eacd557403b32cf9e30ec86854203b1) (_V 16 0x14a03ae24c3a30333420e840ccd083a0042b170e780a5e6439b3646650e5c55ecdc394125b8d0e082540d03892cf9e30e004148d03afabd9b80eb896a9b83ab12a0680ecc6854203b1)))) (_V 15 0x12802f1b70e8e8f682a1a3da0a8355ac29e353f0a6c06357839a04a5690e5c0c37cc39403abe90e0823fb1c3800343a40ebc61be603ae03cece0eac14dda03b0))) (_E (_v 15) 0 (_V 4 0x11e0113102f082e) (_V 18 0xd91b4387012802f1b70e8e8f682a1027f0a0e7c0adb4c383025e460e6406b8a8393477c0a080d0e9038e0191720e340645c838b025e460e281336183800d56b00ebc35c5403ae02b6c70eac322e403aa))))) (_E (_v 19) 0 (_E (_v 0) 0 (_E (_v 7) 3 (_V 14 0x10705060425040303190612020d020b030a050801010a2e032d102c) (_E (_v 14) 1 (_V 16 0xa6ed0387012802f1b70e8e8f682a2d56b0a78106c2996c110a5c08c3043940110350e080d0e9038e041b0a280fae74389065ef80e004618203af07d73a0eb80faea43ab) (_V 18 0xd91b438701280322e40e940bc6dc3a3a3da0a880adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e005072a03af0c8b900eb1b0742ab))) (_E (_v 14) 1 (_E (_v 1) 0 (_V 16 0xa6ed03876c110a1004a00bc6dc3a3a3da0a8b55ac29e041b0a6408c3043940343a40e38106c28a03eb9d0e240440d43af1186080eb81f6cf83ad0457ba0eac1f5ce83a9) (_E (_v 16) (-2) (_V 5 0x1250120042c012b0430) (_E (_v 4) 3 (_V 14 0x1a1d443870453aa0e1004a00bc6dc3a3a3da0a884e5834383d56b0a780fbee039905a6790e480d0e9038e03efb80e280b6da03af6c1d0aac1f5ce83b1) (_V 19 0x6f7a0a1856d70838402280bc6ee0e94178db83a30147b40e8406ab5839e01581f0e640706c03940757d20e081a1d2038e0687510e341a1d4438b01581f0e283836003ae2ce2820eb4bc6ee03ac10f6210ec4147b403b0)))) (_V 18 0xd91b438701280322e40e940bc6dc3a3a3da0a880adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a141ca80eb81336183ad0c8b900eb1b0742ab))) (_J 39 (_Z 18 39) (_J 39 (_E (_v 14) 1 (_V 3 0x1270114082d) (_J 28 (_E (_v 15) 0 (_V 4 0x11e0113082d102e) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a3a3da0a8409fc2839f02b6d30e0c09791839901ae2a0e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e0035c5403ad0c8b900ea8355ac03ae)) (_E (_v 15) 0 (_V 4 0x11e0113082d102f) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a3a3da0a8409fc2839f02b6d30e0c0979183ae025e460e6406b8a8393477c0a080d0e9038e0191720e340645c838b04cd860e0035c5403ad0c8b900ea8355ac03af)))) (_J 39 (_V 3 0x1270126042c) (_J 39 (_Z 38 39) (_J 39 (_E (_v 12) 2 (_V 4 0x1270111022d042c) (_J 28 (_E (_v 14) 1 (_V 18 0x4a00bc6dc3a3a3da0a8b55ac29e0adae10e70063f3439b0537680e5821e0ac39403abe90e081cacb03900343a40e3c14dda038c02e7ec0e240f1d7c38014dda00eb419ce8c3ab05cfd80ea50f05603ae) (_E (_v 15) 0 (_V 4 0x11e0113102f082e) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a3a3da0a8409fc2839f02b6d30e0c09791839901ae2a0e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e00322e403aa0d56b00ebc35c5403ae))) (_E (_v 14) 1 (_V 19 0x4280bc6dc0e8c0a3da03a20355ac0e7851848c39c0adae10e6851848c39814dda00e58c698883940eafa40e0872b2c03900d0e900e3c53768038c2347e10e248dfa7c3805376800eb493e1543ab468fc20ea40634c4404af) (_E (_v 15) 0 (_V 4 0x11e01131030082f) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a3a3da0a8409fc2839f02b6d30e0c0979183ae025e460e6406b8a8393477c0a080d0e9038e0191720e340645c838b04cd860e00322e403aa0d56b00ec035c5403af))))) (_E (_v 16) (-2) (_J 28 (_E (_v 14) 1 (_V 18 0x4a00bc6dc3a7a3da0a842c4aa83a0d56b0a782b6b8439c018fcd0e6c14dda039608782b0e500eafa43820343a40e3814dda038c02e7ec0e240f1d7c38029bb400eb44389cc3ab05cfd80ea50f05603ae) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a7a3da0a8409fc2839f02b6d30e0f55ac29e025e460e640a0e54393477c0a080d0e9038e0191720e340645c838b025e460e281336183800c8b900ea85072a03ae)) (_E (_v 14) 1 (_V 19 0x4280bc6dc0e9c0a3da03a229bb400e800d56b039e1461230e702b6b8439a1461230e6053768039631a6220e503abe903820d0e900e3853768038c2347e10e248dfa7c380a6ed000eb53ace543ab468fc20ea40634c4404af) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a7a3da0a8409fc2839f02b6d30e0f55ac29e025e460eb80979183990283950e4d1df02820343a40e380645c838d0191720e2c1336183800c8b900ea85072a03af))) (_E (_v 14) 1 (_V 19 0x7cf010e1c0ca02354943a70bd7820e9807ae383a109db880e7c0a010439e01549f0e5c20d829606aae50e500cd2e838209caec0e3820d828c0bd75e0e244c94783803557280eb8bc71603ad2f5e080eb05ebaf03a9) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a7a3da0a8409fc2839f02b6d30e0f55ac29e025e460e640a0e54393477c0a080d0e9038e0191720e340645c838b025e460e28133618380141ca80eb8322e403ad)))))))))))) (_E (_v 7) 2 (_E (_v 16) (-2) (_V 18 0x1bc848386012802f1b70e9a8f682a20a6ed00e808dfa7c383d56b0a782e598039a03c75f0e6414dda03960555c70e480eafa43820343a40e3814dda038c03c75f0e284733fc38829bb400ea88e67f83a9) (_E (_v 19) 1 (_E (_v 19) 0 (_V 14 0x107050603040425070303190612020d020b030a05080101102c0a29) (_J 39 (_Z 18 39) (_J 39 (_V 9 0x306010402270503011a0119010a03080629) (_J 39 (_V 3 0x1270124042c) (_J 39 (_V 14 0x107050603040427070303190612020d020b030a05080101102b0a29) (_J 39 (_V 5 0x1060127011f042c042a) (_V 18 0xeafa438711f5cd0e1804a00bc6dc3a7a3da0a840e73e839f14cefb0e0f55ac29e043e8e0e681dcd203990cad990e480d0e9038e02206a0e340881a838b0773480e283884583881103500ea87108b03a9))))))) (_V 5 0x1060124011f042b042a))) (_E (_v 16) (-3) (_E (_v 14) 1 (_V 17 0x23863e0e140ca02354943a601eb8e0e887d31c03a00280410e780cedc439b0743ce0e680e05ac3970fa6380e584e62a43940b03bb0e08272bb038e0fa6380e302d58743809cc5480eadf4c7003aa) (_E (_v 15) 0 (_V 4 0x11e0113102c082b) (_E (_v 7) 4 (_V 16 0xa6ed03870ec52e0e1804a00bc6dc3a6a3da0a88643f3c383065ef80e68198c4c39909b7c40e4c0440d43820343a40e38198c4c38a0f314b0e20798a583ad0d56b00eb136f8803ab) (_E (_v 3) 0 (_E (_v 7) 5 (_V 16 0xa6ed0387012802f1b70e9a8f682a2190fcf0e0c197be039a0663130e6426df103930110350e080d0e9038e0663130e283cc52c3881e62960ebc3b14b83ae0d56b00eb136f8803ab) (_E (_v 14) 2 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a6a3da0a88106c2996c110a5c0c18b03940110350e080d0e9038e041b0a280fae74389065ef80e001f5ce83af0d56b00eb060c5803b0) (_E (_v 7) 8 (_E (_v 16) (-5) (_V 18 0x874c4385022805e36e0e98051ed03a214dda00e80c6988838301aad60e78475be439a0238f70e6429bb403960757d20e081a1d2038e0a6ed00e3008e3dc38a1398a90e2015571c3805376800ec89cc5483b1) (_E (_v 15) 1 (_E (_v 0) 0 (_E (_v 12) 7 (_V 15 0x1070403031906130411020d020b030a05080101052e083503340a313030) (_V 18 0x4e62a43870828178db80e98147b403a10fea740e7ca74d0038306ab580e783247a439a08e3dc0e640a27b839609c69f0e0868748038f0289ee0e30238f7038a28efc50e0046a1703ae343a400ed55094403b2)) (_V 18 0xd91b4387012802f1b70e9a8f682a1027f0a0e7c0adb4c383025e460e6406b8a8393477c0a080d0e9038e0191720e340645c838b025e460e280adb1c3ae0d56b00eb01336183b40c8b900ec835c5403b0)) (_V 18 0xd9199438714283ae24c0e983334203a1045bb40e8190140839d18a3be0e6e0767443991327cf0e0905234038e0438aa0e3410e2a838b81d9d10e2a679c4c388689ea70eb81d2c57804b321c5500ec804cf38984b1))) (_E (_v 14) 3 (_V 16 0xa6ed038703eba90e1404a00bc6dc3a6a3da0a8b55ac29e041b0a65b0442970230c10e500440d43820343a40e38106c28a03eb9d0e24197be03801186080ec81f5ce83b1) (_E (_v 15) 1 (_V 4 0x11e011310330832) (_V 14 0x1f4c703870144570e140ca02354943a601eb8e0e8839a904383013b4a0e780fae7439a03f7ee0e640cc27c38209caec0e380fdfb838a0f314b0e00513dc03b3)))))) (_E (_v 14) 2 (_V 16 0x29bb4038704280bc6dc0e980a3da03a26c110a69f1f42990b408e0e501103503820d0e900e39f1f428a0e6a410e24643f3c3805a04700ebc406ad43ae1cd4820eb4d56b003ac) (_E (_v 7) 7 (_V 16 0xa6ed03870ec52e0e1804a00bc6dc3a6a3da0a88643f3c383065ef80e68198c4c39909b7c40e4c0440d43820343a40e38198c4c38a0f314b0e2136f8803af0d56b00eb0798a583b0) (_E (_v 14) 3 (_V 16 0x29bb4038704280bc6dc0e980a3da03a20355ac0e79b04429a7c7d0a641fab883940440d40e08343a4038e7c7d0a2839a904389190fcf0e00406ad43ae3f57100ec47352083b0) (_E (_v 15) 1 (_V 4 0x11e011310320831) (_V 14 0x1779540387242869fdbc0e985c2aa03a20ec7780e7839a90439b03cc990e6931cea83992647740e09d60c4038e4c73aa0e2a65ec083802c08960ebbcee5003b2))))))))) (_E (_v 3) 0 (_E (_v 19) 1 (_E (_v 19) 0 (_E (_v 7) 3 (_V 14 0x10703040425070303190612020d020b030a050801010a2e102d052b) (_E (_v 16) (-2) (_V 5 0x10501250120042f042d) (_E (_v 19) (-1) (_V 17 0x3646d0e1db074285012802f1b70e980c8b903a5a3da0a880adb4c383d56b0a780979183990283950e491df02820343a40e380645c838d0191720e2c09791838a04cd860e00322e403b0) (_E (_v 12) 0 (_V 17 0x3646d0e1db074285012802f1b70e9a8f682a202b6d30e0f55ac29e025e460e640a0e54392477c0a080c8b903910343a40e380645c838d0191720e2c09791838a04cd860e001917203b1) (_E (_v 14) 1 (_V 19 0x7cf010e1c276e20385032808d5250e9807ae383a10280410e7805527c39708360a581aab943940334ba0e0807efe838f07cef20e3820d828c0bd75e0e244c947838007ae380ebc5ebaf03ae3557280ec80fdfd03b1) (_V 18 0xd91b4387012802f1b70e9a8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e00322e403af02b6c70eac5072a03b2)))))) (_J 39 (_Z 18 39) (_J 39 (_E (_v 14) 1 (_V 3 0x1270114082e) (_V 18 0xd91b4387012802f1b70e9a8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e005072a03ae02b6c70eac322e403aa)) (_J 39 (_V 3 0x1270124042d) (_J 39 (_E (_v 16) (-2) (_V 5 0x10501270120042e042c) (_E (_v 0) 0 (_E (_v 7) 3 (_V 14 0x1070427040303190612020d020b030a05080101102c052b0a30032f) (_E (_v 14) 1 (_V 19 0x7cf010e1c276e20385032808d5250e9807efe83a401eb8e0e840a010439e01549f0e5c20d829606aae50e500cd2e838209caec0e3820d828c0bd75e0e244c947838007ae380eb81fbfa03ad3557280ec45ebaf03b0) (_V 19 0x3646d0e1c04a00adb1c3a702f1b70e9a8f682a137bd0a800adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e0006c1d03ae0adb1c0eb05072a03b1))) (_E (_v 14) 1 (_E (_v 1) 0 (_V 19 0x7cf010e1c0ca02354943a60bd7820e9007ae383a109db880e7c0a010439e01549f0e5c20d829606aae50e50272bb038e08360a302f5d783892f1c580eb8bd78203ad17aebc0ea40cd2e83b13557280ec05967603af) (_E (_v 12) 1 (_V 4 0x1240111042d0232) (_V 20 0x17c94c3870228046a170e9c178db83a60147b40e840f04a439f02138a0e0c06ab5839e0238f70e640595fc3820687480e3c05d75838d0175d60e2c08e3dc38a0430a30e24508dd03ae11a85c0eb02185183a90d0e900ec82d20683af))) (_V 19 0x3646d0e1c04a00adb1c3a702f1b70e9a8f682a137bd0a800adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a01b0740eb82b6c703ac141ca80ec01336183af)))) (_J 39 (_E (_v 14) 1 (_E (_v 12) 2 (_V 4 0x1270111042d022f) (_E (_v 1) 0 (_E (_v 0) 0 (_E (_v 4) 6 (_V 12 0x305011b051604140a10050c0109202e022905320531142f) (_V 19 0x12802f1b70e9a8f682a1d56b0a7b1f9829b0adae10e5c053f9439605588f0e500eafa43820343a40e3c053f9438c0220050e241ebb883802ac4780eb81d8b343ab028f680ea81100283a903e7830ec81a1d203af)) (_V 18 0x23d7dc38706a87a0e1414a03ae24c3a60333420e8810ac5c39e026ea00e6c49ba2439708291a0e58535d4c3941052340e3c20a46838c121d320e269aea603ae243a640ea49501a03b10965960ec08291a03af)) (_V 18 0x23d7dc38706a87a0e1414a03ae24c3a60333420e8810ac5c39e026ea00e6c49ba2439708291a0e58535d4c3942540680e084148d038f08291a0e304874c8389a6ba980eb890e9903a91bdad20ec08291a03af))) (_V 18 0xd91b4387012802f1b70e9a8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e005072a03ae02b6c70eac322e403aa)) (_E (_v 4) 5 (_E (_v 16) (-2) (_E (_v 14) 1 (_E (_v 0) 0 (_V 12 0x1070305022004030116010c01090101032e02290331082f) (_V 18 0x1f3c043870bd7820e140ca02354943a701eb8e0e8841b02a00280410e7805527c39708360a581aab943940334ba0e08272bb038e08360a302f5d7838917aebc0ea44c94783b13557280ec106c02af)) (_V 15 0x687510e1db0742850453aa0e1004a00bc6dc3a7a3da0a884e5834383d56b0a780fbee039905a6790e4c0d0e9038e03efb80e280b6da038107d73a0eb8b4cf203b0)) (_E (_v 7) 3 (_V 18 0x3d0924387032808d5250e9c07ae383a11bd1260e7c71e2043830280410e785967603992608cb0e48272bb038e0ede5a0e343b796838b1659d80e2865a428388043e8e0e04d7859c3ab32d2140ec1dbcb403af) (_V 19 0x1e84920e1c5fc450385062811aa4a0e9c51bd283a403d71c0e84e3c4083830500820e781aab94399084c170e584e576038e084c170e301aab9438a193f820e2421f4703812608cb0eb946f4a03ad327f040ec03d71c03af))) (_E (_v 14) 1 (_E (_v 12) 2 (_V 18 0x8a0178db83a70147b40e8806ab5839e01581f0e6456d70839701c1b00e501d5f483820d0ea20e441a1d2038e0687510e341a1d4438b01581f0e285cb30038010f6210eb85376203ab1a1d440ec03836003af) (_V 18 0x4a00bc6dc3a7a3da0a8b55ac29e018fcd0e6c2b6b843970537680e5821e0ac39403abe90e081cacb03900343a40e3c14dda038c02e7ec0e240f1d7c38004673e0eac173f603a914dda00ec10f05603af)) (_V 18 0xd91b4387012802f1b70e9e8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e000adb1c3ab0c8b900ea85072a03af))))))))) (_E (_v 14) 1 (_V 18 0x93900385032808d5250e9884dff83a401eb8e0e840a010439e033b710e6c1d0f3839a03816b0e5c3e98e03961398a90e502c0eec38209caec0e383e98e038c0b561d0e027315203ad84dff80eb01eb8e03aa) (_V 18 0xd91b4387012802f1b70e9a8f682a1027f0a0e7c0adb4c383d56b0a780979183990283950e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e005072a03ad02b6c70eac322e403aa))) (_E (_v 16) (-2) (_J 28 (_E (_v 14) 1 (_V 18 0x4a00bc6dc3a6a3da0a842c4aa83a0d56b0a782b6b8439c018fcd0e6c14dda039608782b0e500eafa43820343a40e3814dda038c02e7ec0e240f1d7c38043c1580eb4a6ed003ac10e2730eac173f603a9) (_E (_v 15) 0 (_V 4 0x11e0113102e082d) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a6a3da0a8409fc2839f02b6d30e0c09791839901ae2a0e4d1df02820343a40e380645c838d0191720e2c09791838a04cd860e00355ac03ae0d71500eb4322e403aa))) (_E (_v 14) 1 (_V 19 0x4280bc6dc0e980a3da03a229bb400e800d56b039e1461230e702b6b8439a1461230e6053768039631a6220e503abe903820d0e900e3853768038c2347e10e248dfa7c380018d311012ba9bb4003ac4eb3950ead1a3f083a9) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a6a3da0a8409fc2839f02b6d30e0f55ac29e025e460eb40979183990283950e4d1df02820343a40e380645c838d0191720e2c133618380141ca80eb8322e403aa))) (_E (_v 19) 0 (_E (_v 7) 3 (_E (_v 0) 0 (_V 14 0x10705060425040303190612020d020b030a05080101032f0a2e102d) (_V 18 0x17c94c387022805e36e0e98051ed03a101a3f80e7c084e2838301aad60e7808e3dc39901657f0e081a1d2038e0175d60e3405d75838b0238f70e2810c28c3890b481a0ebc2ebac03ac021d310eac2185183a9)) (_V 19 0x5f2530e1c08a0178db83a601a3f80e94051ed03a102138a0e0c06ab5839e0238f70e640595fc3820687480e3805d75838d0175d60e2c08e3dc38a0430a30e242d20683800861460eb81a3f803ad051ed00eb00f04a43ab)) (_E (_v 12) 1 (_V 4 0x1240111022e042d) (_E (_v 14) 1 (_J 28 (_J 39 (_Z 18 39) (_J 39 (_V 3 0x1270114082f) (_J 39 (_V 3 0x1270110022e) (_J 39 (_E (_v 19) 1 (_V 20 0x1f3c04387032807cef20e9c2354943a601eb8e0e840a010439e01549f0e7020d829606aae50e500cd2e838209caec0e3c20d828c0bd75e0e244c94783803557280ebc4e57603ae07ae380eb02cc09c3ab17aebc0ea47cef203b0) (_V 5 0x1060124011f042c0430)) (_J 39 (_V 5 0x1060127011f042d042c) (_V 19 0x7cf010e1c0ca02354943a701eb8e0e841f3bc839f0280410e7805527c39c08360a581aab943940334ba0e08272bb038f08360a302f5d7838913251e0e00d55ca03af1395d80eb89ba8003ac0361350eac5ebaf03a9)))))) (_J 39 (_Z 18 39) (_J 39 (_V 3 0x1270114082f) (_J 39 (_V 3 0x1270110022e) (_J 39 (_E (_v 2) 0 (_V 20 0xf9e0c387022805e36e0e98051ed03a101aad60e780f9de439c03e7790e600a7f283960c40e00e500dc13c3820687480e3c0a7f2838c0e66b30e243d76e83806207000ebc343a403ae051ed00eb037dce43ab1ccd660ea4185ed83b1) (_E (_v 7) 3 (_E (_v 19) 1 (_V 14 0x107050603040427033003190612020d020b0508010110330a320731) (_V 5 0x1060124011f042c0433)) (_V 20 0xf9e0c387022805e36e0e98051ed03a101aad60e780f9de439c03e7790e60185ed8397029fca0e5831038039403704f0e081a1d2038f029fca0e30399acc3890f5dba0e01881c003af0d0e900eb8147b403ac07df830eac7335983b2))) (_J 39 (_V 5 0x1060127011f042d042c) (_V 20 0x2b6b8438704280bc6dc0e9c0a3da03a10355ac0e7805527c3b001549f0e6418ea7839403d4c30e0b7c9028f0c2f6c0e3b608828dd8220a2c36487c38918a3be0e00c753c03af01be480eb828f6803ac0cb32b0eac6c90f83a9))))))) (_V 18 0xd91b438702b6c70e1804a00bc6dc3a6a3da0a8409fc2839f02b6d30e0f55ac29e025e460e640a0e54393477c0a080d0e9038e0191720e340645c838b025e460e28133618380141ca80ebc322e403ac))))))))) 41 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr3,rr4⟩,⟨rr5,rr6⟩⟩⟩,⟨⟨rr9,⟨rr10.1,rr10.2⟩⟩,⟨⟨rr11,rr12⟩,⟨rr14.1,rr14.2⟩⟩⟩⟩,⟨⟨⟨rr15,⟨rr16,rr17.1⟩⟩,⟨⟨rr17.2,rr20⟩,⟨rr21.1,rr21.2⟩⟩⟩,⟨⟨⟨rr22.1,rr22.2⟩,⟨rr23,rr24.1⟩⟩,⟨⟨rr24.2,rr25⟩,⟨rr26,rr27⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr29.1,⟨rr29.2,rr30.1⟩⟩,⟨⟨rr30.2.1,rr30.2.2⟩,⟨rr31,rr33⟩⟩⟩,⟨⟨⟨rr34.1,rr34.2⟩,⟨rr35,rr36⟩⟩,⟨⟨rr37,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x131 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4 ≤ j) (mid:Middle69 i v k r e w g a)
 (ml: -i ≤ m) (tl: -i ≤ t) (rt:t+2*xx0=r) (xx:0 ≤ xx0)
 (yn₀:0 ≤ yn) (yn₁:yn ≤ 1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2 ≤ m)
 (floor:m-(m-w)%2 ≤ H)
 (fee:0<u → r+i<2*g → min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a) ≤ H)  (mm:Mid72 i k r e w g a m) (vm:v=1 → a=1 ∧ 2 ≤ m) :
 0 ≤ (10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml2⟩ := mid
 have gd:16∣g := dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z := dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 have mo := mm.odd
 have mt3 := mm.third
 norm_num at cs ord

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr13:z ≤ 16*(z/16) ∧ 16*(z/16) ≤ z := by clear * - zd;omega
  have rr14:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D := by clear * - zl;omega
  have rr27:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - mz;omega
  have rr28:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ m := by clear * - vm iv ii vn;omega
  have rr29:0 ≤ m+i := by clear * - ml;omega
  have rr30:0 ≤ t+i := by clear * - tl;omega
  have rr31:t+2*xx0 ≤ r ∧ r ≤ t+2*xx0 := by clear * - rt;omega
  have rr33:0 ≤ yn := by clear * - yn₀;omega
  have rr34:yn ≤ 1 := by clear * - yn₁;omega
  have rr35:a+m ≤ 2*t+yn ∧ 2*t+yn ≤ a+m := by clear * - factor;omega
  have rr36:2*((m-w)/2) ≤ m-w ∧ m-w ≤ 2*((m-w)/2)+1 ∧ w+2*((m-w)/2) ≤ H := by clear * - floor;omega
  have rr37:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr39:2*((r-k)/2) ≤ r-k ∧ r-k ≤ 2*((r-k)/2)+1 := by clear * - special;omega
  have rr40:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _go 120 (_B 11 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (r))))) (_B 8 (_B 6 (_L (k)) (_B 7 (_L (w)) (_L ((r-e)/2)))) (_B 9 (_L (a)) (_B 10 (_L (z)) (_L (z/16)))))) (_B 17 (_B 14 (_B 12 (_L (u)) (_B 13 (_L (D)) (_L (u/2)))) (_B 15 (_L (g)) (_B 16 (_L (m)) (_L (t))))) (_B 20 (_B 18 (_L (xx0)) (_B 19 (_L (yn)) (_L ((m-w)/2)))) (_B 21 (_L (H)) (_B 22 (_L ((r+i)/2)) (_L ((r-k)/2))))))) (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 5 (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_a (_v 0) (_v 2)) (_n 1)))) (_B 6 (_L (_le (_n 0) (_v 3))) (_L (_le (_v 3) (_n 1)))))) (_B 10 (_B 8 (_L (_le (_n 0) (_v 4))) (_B 9 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))))) (_B 12 (_B 11 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3))))) (_B 13 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_v 9) (_m 16 (_v 10)))) (_B 16 (_L (_le (_m 16 (_v 10)) (_v 9))) (_L (_le (_m 1 (_v 11)) (_a (_s (_a (_v 9) (_v 5)) (_v 4)) (_v 6)))))) (_B 19 (_B 18 (_L (_le (_a (_s (_a (_v 9) (_v 5)) (_v 4)) (_v 6)) (_m 1 (_v 11)))) (_L (_le (_g (_n 1)) (_v 12)))) (_B 20 (_L (_le (_s (_m 2 (_v 13)) (_v 11)) (_v 12))) (_L (_le (_m 2 (_v 13)) (_v 11)))))) (_B 25 (_B 23 (_B 22 (_L (_le (_v 11) (_a (_m 2 (_v 13)) (_n 1)))) (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 14))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5)))))) (_B 24 (_L (_le (_n 0) (_v 14))) (_L (_le (_v 14) (_n 0))))) (_B 27 (_B 26 (_L (_le (_v 6) (_a (_v 4) (_v 0)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0)))))) (_B 28 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 1 (_v 12))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 1 (_v 12))))) (_L (_al (_le (_v 4) (_n 0)) (_al (_le (_n 2) (_v 4)) (_al (_le (_v 6) (_n 0)) (_le (_n 2) (_v 6))))))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_bo (_le (_n 1) (_v 8)) (_le (_n 2) (_v 15)))))) (_B 31 (_L (_le (_n 0) (_a (_v 15) (_v 0)))) (_L (_le (_n 0) (_a (_v 16) (_v 0)))))) (_B 34 (_B 33 (_L (_le (_a (_v 16) (_m 2 (_v 17))) (_v 4))) (_L (_le (_v 4) (_a (_v 16) (_m 2 (_v 17)))))) (_B 35 (_L (_le (_n 0) (_v 18))) (_L (_le (_v 18) (_n 1)))))) (_B 40 (_B 38 (_B 37 (_L (_le (_a (_v 8) (_v 15)) (_a (_m 2 (_v 16)) (_v 18)))) (_L (_le (_a (_m 2 (_v 16)) (_v 18)) (_a (_v 8) (_v 15))))) (_B 39 (_L (_le (_m 2 (_v 19)) (_s (_v 15) (_v 6)))) (_L (_le (_s (_v 15) (_v 6)) (_a (_m 2 (_v 19)) (_n 1)))))) (_B 42 (_B 41 (_L (_le (_a (_v 6) (_m 2 (_v 19))) (_v 20))) (_L (_le (_m 2 (_v 21)) (_a (_v 4) (_v 0))))) (_B 43 (_L (_le (_a (_v 4) (_v 0)) (_a (_m 2 (_v 21)) (_n 1)))) (_L (_le (_m 2 (_v 22)) (_s (_v 4) (_v 5)))))))) (_B 51 (_B 47 (_B 45 (_L (_le (_s (_v 4) (_v 5)) (_a (_m 2 (_v 22)) (_n 1)))) (_B 46 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-1408) (_v 1))) (_m (-8131) (_v 2))) (_m 3162 (_v 5))) (_m 2835 (_v 4))) (_m (-1142) (_v 3))) (_m (-1083) (_v 6))) (_m (-3021) (_v 14))) (_m 3158 (_v 12))) (_m 737 (_v 20))) (_n 0))) (_L _0))) (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0)))) (_B 55 (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))) (_B 57 (_B 56 (_L _0) (_L _0)) (_B 58 (_L _0) (_L _0))))))) (_J 22 (_J 27 (_J 26 (_E (_v 7) (-1) (_V 4 0x1070106010a022e) (_E (_v 11) 1 (_E (_v 5) 1 (_E (_v 12) (-1) (_E (_v 19) (-1) (_J 28 (_V 14 0x22d05c20aa04f942a713e50a78257c29c18b40a6cfe1829a2f4d0a645e682980b000a0823b028b1c460ac820c447602ae) (_J 28 (_V 13 0x161c28904760a1804b40b842a802e10a9c0b8429e0c5f0a70053029b09a70a682f342980b0a0a481c044e8c280) (_J 28 (_V 14 0x12f70a1c04b40b842a821990a9c866429e2f4d0a70316829b1fc30a682f3429805800a0811d828b3d700ac810c423b02ae) (_V 13 0x18b428904760a1804b40b842a802e10a9c0b8429e0d050a701c3c29a0b130a642f342980c560a4ab4041a78280)))) (_V 13 0x150c287012d02e10aa0316829b1fc30a6836d02990bcd0a60160028204760a2c4f9428005c20ac810c423b02ae)) (_E (_v 11) 0 (_E (_v 7) 0 (_E (_v 3) 0 (_E (_v 0) 0 (_E (_v 12) 0 (_E (_v 19) (-1) (_V 8 0x127011e0119010a0237023501340233) (_V 13 0x14d82890b130a1c04b40b842a80aeb0a681fc42984a0201ee0a5807b828c172d0a0031582b105c20adc11d82b4)) (_V 14 0x160028909a40a1c04b40b842a802e10a9c0b8429e09c30a6805bc29909190a600568296015a0a3049242800c560ad811d82b4)) (_V 13 0x161c2890c5f0a1c04b40b842a802e10a9c0b8429e014c0a6c269c29a0bcd0a601c042c282b113a30ad411d82b4)) (_V 14 0x5870a2404b40b842a802e10a9c0b8429e014c0a6c269c29a0bcd0a60317c28b070113a30a002c282b118be0ab81fa42b4)) (_V 14 0x5870a241fa4285012d02e10aa00b842a702e10a78053029b09a70a682f342980c5f0a2c1c044e8c2800b0a0ac462f82b3)) (_E (_v 5) 0 (_E (_v 0) 0 (_E (_v 12) 0 (_E (_v 19) (-1) (_V 8 0x10901270403011e0101023604340233) (_V 14 0x5800a241a74287012d02e10aa0270c29a07a70a60084c29602130a3011d828b16990a0031582b108ec0ab817082b6b933)) (_V 15 0x5800a2414b8287012d02e10aa00b842a702e10a78270c29a016f0a642464298015a0a58056828c04760a2c492428008ec0ab831582b5)) (_V 14 0x5870a241fa4287012d02e10aa00b842a702e10a78053029b09a70a682f3429804760a2c1c042c282b108ec0ab84e8c2b4)) (_V 14 0x988287012d02e10aa00b842a702e10a787f0c29a043b0a642f3429805800a0811d828b1a7d0a0031582b108ec0ab831682b3)))) (_V 16 0x988287012d02e10aa00b842a702e10a787f0c29a0bcd0a6016002820c560a4810ec291043b0a3411d828b1eb80a0042542b0043b0abc23b02ae)) (_E (_v 5) 1 (_E (_v 0) 0 (_E (_v 12) (-1) (_E (_v 19) (-1) (_J 28 (_V 6 0x127011e011c011902310233) (_J 28 (_V 13 0x161c28904760a1804b40b842a802e10a9c0b8429e0c5f0a70053029b09a70a682f342980b0a0a481c044e8c280) (_J 28 (_V 5 0x127011e011c01310233) (_V 13 0x18b428904760a1804b40b842a802e10a9c0b8429e0d050a701c3c29a0b130a642f342980c560a4ab4041a78280)))) (_V 13 0x150c287012d02e10aa0316829b1fc30a6836d02990bcd0a60160028204760a2c4f94280043208ec0ab817082b3)) (_E (_v 5) 0 (_E (_v 12) 0 (_E (_v 19) (-1) (_V 8 0x10901270403011e0101043102350233) (_V 14 0x5360a241a74287012d02e10aa02bac29a07f10a61280807b829601ee0a3011d828b172d0a0031582b208ec0ab817082b5)) (_V 15 0x5800a2414b8287012d02e10aa00b842a702e10a78270c29a016f0a642464298015a0a58056828c04760a2c492428008ec0ab831582b4)) (_V 14 0x988287012d02e10aa00b842a702e10a787f0c29a043b0a642f3429805800a0811d828b1a7d0a0031582b208ec0ab831682b3))) (_V 14 0x20902640a1c04b40b842a802e10a9c0b8429e0c560a6c7eec29a108f0a642f34298057e0a0811d828b0e250ac423b02ae)) (_V 14 0x988287012d02e10aa00b842a702e10a787f0c29a043b0a642f3429805800a08315829204760a2c69f42800c5a0ac023b02ae)))) (_V 13 0x82411d8286012d1fbb0a100b842a802e10a9c0b8429e0c560a6c423c2ae17690a682f34298057e0a08f9bc280)) (_J 28 (_E (_v 7) (-1) (_V 4 0x1070106010a022e) (_E (_v 0) 0 (_E (_v 11) 0 (_E (_v 12) 0 (_E (_v 19) (-1) (_V 6 0x127011e011c01190232022f) (_V 14 0x7f0c289042d0b840aa0708c29c36970a6c86f829728790a58a1e428c11d80a2c270c2813d1b0a005c202b2053f0ac48ec02ae)) (_V 17 0x1fc30a2410b42e102a80b840a9c2e1029e109f0a702ad82971cf50a58ac4c2912b130a3473d428c11d80a2c270c28131970a00c5602b12b130ac08ec02ae)) (_E (_v 12) 0 (_E (_v 19) (-1) (_V 6 0x127011e011c01190232022f) (_V 14 0x7f0c289042d0b840aa0708c29c36970a6c86f829728790a58a1e428c11d80a2c270c2813d1b0a005c202b2053f0ac48ec02ae)) (_V 15 0x1cef0a248444287052d2b130a1039942a80e650a9c399429e33390a600f9029603e40a30593828b016f0a0625782803dae0ac4b2702ae))) (_V 15 0xb000a243714288022d13860a1017082a805c20a9c170829e0b720a7062b029b039c0a5c366c2960d9b0a3023b028b2d310abc47602ae))) (_J 28 (_J 29 (_V 14 0x73bc289164e0a1814b439942a80e650a9c399429e2b130a74dd7c29c33390a600f902963dae0a480f9028c016f0a05792c280) (_V 14 0x7f0c28911d80a1810b42e102a80b840a9c2e102af1cf50ab804e429c2b130a6c2ad82971cf50a58191429209c30a04f46c280)) (_J 28 (_E (_v 7) (-1) (_V 4 0x1070106010a022e) (_E (_v 0) 0 (_E (_v 7) 0 (_E (_v 11) (-1) (_E (_v 12) (-1) (_E (_v 21) 0 (_E (_v 19) 0 (_E (_v 22) 0 (_E (_v 19) (-1) (_V 5 0x127011e011c012f0236) (_E (_v 17) 0 (_V 13 0x1080127012501220221011c021b021701160232012f04370234) (_V 5 0x12a0120011f02370233))) (_V 5 0x108012b012a02350233)) (_V 14 0x7f0c28911d80a1810b4292c2aa0b840aa0da5c29b21be0a5ca1e429628790a30270c28147660a0014fc2b217080ad052582b3)) (_V 6 0x1060129010a0230012f0233)) (_V 17 0x1fc30a24427c286042d0b840aa02e102a70b840a782ad82971cf50a58ac4c2912b130a3473d428c01390a2c270c28131970a00c5602b22b130ac409c82ae)) (_E (_v 12) (-1) (_E (_v 21) 0 (_E (_v 19) (-1) (_V 5 0x127011e011c012f0234) (_E (_v 22) 0 (_E (_v 13) (-1) (_V 3 0x11501310236) (_E (_v 16) 0 (_E (_v 19) 0 (_E (_v 10) 0 (_V 7 0x11b01130110010e023210390236) (_E (_v 17) 0 (_V 10 0x1080221021b02170116010c0232012f043a0237) (_V 5 0x12a0120011f023a0233))) (_V 13 0x12a012601240123011b02170116020c01000132023802370233)) (_E (_v 19) 0 (_V 13 0x106012701250122021c011b02170116010a0132023002380237) (_V 14 0x7f0c2891c230a1810b42e102a836970a6c86f829728790a58a1e428c0a4b0a28270c2813d1b0a0014fc2b214960ac05c202b8)))) (_V 5 0x108012b012a02350233))) (_V 6 0x1060129010a0230012f0233)) (_E (_v 3) 0 (_E (_v 11) 0 (_E (_v 12) 0 (_E (_v 19) (-1) (_V 5 0x127011e011c012f0236) (_V 14 0x7f0c289042d0b840aa0da5c29b21be0a5ca1e429628790a30292c28a09c30a04f46c28014960ac05c202b6053f0ad4708c2b3)) (_V 16 0x7f0c28901390a1c10b42e102a80b840a9c2e1029e0ab60a5c73d42962b130a44ac4c28d1cf50a30270c28131970a00c5602b52b130ad047602b3)) (_E (_v 12) 0 (_E (_v 19) (-1) (_V 5 0x127011e011c012f0236) (_V 14 0x7f0c289042d0b840aa0da5c29b21be0a5ca1e429628790a30292c28a09c30a04f46c28014960ac05c202b6053f0ad4708c2b3)) (_V 14 0x73bc289375f0a1c14b4ac4c2840e650aa039942a70e650a78cce429803e40a580f9028c016f0a0625782803dae0ad459382b3))) (_J 26 (_V 15 0x1cef0a2414b439942a80e650a9c399429e2b130a68cce429803e40a580f9028c375f0a2c05bc2815e4b0a00f6b82b26ebe0ab884442b3) (_V 4 0x106011a010a0230))))) (_J 29 (_V 15 0x1cef0a248444285052d0e650aa039942a70e650a78ac4c29d33390a600f902963dae0a480f9028c375f0a2c05bc2815e4b0a01baf82b0) (_V 15 0x71c0a2404b40d4c28402e10aa00b842a702e10ac812fc2b1069d0a6c093c29804bf0a5816e429204760a2c067028115180a0023b02b0))) (_V 15 0x12d1fc30a100b842a802e10a9c0b8429e238c0a701a7429b1a210a5c160028212f70a5816e429212f70a3011d828b3e7b0abc23b02ae))) (_V 13 0x176d0a2423b0286022d05c20aa017082a71e2e0a0c170829e251d0a70589829b179a0a600a182920c6d0a0408a4280))))) (_E (_v 7) (-1) (_V 4 0x1070106010a022e) (_E (_v 11) 1 (_E (_v 5) 1 (_E (_v 19) (-1) (_J 28 (_J 27 (_J 26 (_V 14 0x409022d05c20aa04f9c2a713e70a78257429c18ac0a6cfdd829a2f430a645e682980afc0a0823b028b1c4a0ac447602ae) (_Z 26 28)) (_V 14 0xfe1828914a20a2020b45c202a865940a9d965029e14df0a718ac029b5e680a6063a429623b00a2c4e182819d180ac51d802ae)) (_J 28 (_V 13 0x1fc30a244760286042d0b840aa0696c2a71a5b0a78b13029c2f340a60c56029209c30a048b002801dae0ac438782b0) (_J 28 (_V 14 0x3328287012d1fc30a100b842a8415c0a9d057029e4f100a702f3429805800a0818b42960c560a4811d828b7cf60ac423b02ae) (_V 13 0x1fc30a244760286042d0b840aa02e102a70b840a78ec8c29c2c4c0a64bcd029831580a48270c281054b0a0038782b0)))) (_J 27 (_J 26 (_V 13 0x8241514287012d02e10aa0315829b1fbb0a6836b82990bcd0a6015f828204760a2c4f9c28005c20ac423b02ae) (_V 12 0x7f0c28911d80a1810b42e102a831580a6c5bf42b25da40a68bcd029809c30a04f46c28017080ac4fdd82b0)) (_J 26 (_V 13 0xdb40a2418a4287032d08a30aa0940829b28790a688d9c29802cc0a085d502960d620a2d258c28011460ac46b102ae) (_V 12 0xfe1828923b00a1820b45c202a872f30a6979a02981a5b0a598ac029213860a05e8d82802e100ac543c82b0)))) (_J 26 (_V 16 0x988287012d02e10aa00b842a702e10a787f0c29a0bcd0a6016002820c560a4810ec291043b0a3411d828b1eb80a0042542b0043b0abc23b02ae) (_J 29 (_V 13 0x4760a1804b40b842a802e10a9c0b8429e1fc30a7410ec2b10b130a682f3429805800a0831582921eb80a0031682b0) (_V 13 0x4760a1804b47f0c28402e10aa00b842a702e10acc10ec2b10b130a682f3429805800a083158292415c0a0031682b0)))) (_E (_v 5) 1 (_E (_v 1) 0 (_J 26 (_J 27 (_E (_v 19) (-1) (_J 28 (_V 14 0x409022d05c20aa065942a719650a783b6c29c18ac0a6cfdd829a34c10a645e6829808ec0a2c9d182b20afc0ac447602ae) (_J 28 (_V 13 0x161c28904760a1804b40b842a802e10a9c0b8429e0c5f0a70053029b09a70a682f342980b0a0a481c044e8c280) (_J 28 (_V 14 0x12f50a1c04b40b842a827190a9c9c6429e34cd0a70315829b1fc30a682f34298021604760a2d21c02b205800ac423b02ae) (_V 13 0x18b428904760a1804b40b842a802e10a9c0b8429e0d050a701c3c29a0b130a642f342980c560a4ab4041a78280)))) (_V 13 0x8241514287012d02e10aa0315829b1fbb0a6836b82990bcd0a6015f828204760a2c4f9c28005c20ac823b02ae)) (_E (_v 19) (-1) (_V 14 0xd3342890d130a1818b445182a84c2f0a9c52882834c2f0a79281029b46ce0a60550c2960db10a2c4f3428175d20ac86d882ae) (_V 13 0xdb40a2418a4287032d08a30aa0940829b28790a688d9c29802cc0a085d502960d620a2d258c28011460ac86b102ae))) (_J 29 (_V 13 0x4760a1804b40b842a802e10a9c0b8429e1fc30a7442542b211400a682f3429805800a0818b42960c560a487ae0280) (_V 13 0x3f860a248ec0286082d17080aa05c202a717080ad19dbc29a5e680a603b5c29662b00a484e182817a360a00e7a82b0))) (_V 14 0x5870a241d0c287012d09a70a100b842a802e10a9c0b8429e0bcd0a607528282a6160c560a4811d828b1d510ac423b02ae)) (_J 26 (_V 14 0x988287012d02e10aa00b842a702e10a787f0c29a043b0a642f3429805800a08315829204760a2c69f42800c5a0ac023b02ae) (_J 27 (_V 13 0x82411d8286012d1fbb0a100b842a802e10a9c0b8429e0c560a6c423c2b117690a682f34298057e0a08f9bc280) (_J 29 (_V 13 0x4760a1804b40b842a802e10a9c0b8429e1fc30a7410ec29b06d80a682f3429805800a08206c2921eb80a0042542b0) (_V 13 0x4760a1804b47f0c28402e10aa00b842a702e10acc10ec29b06d80a682f3429805800a08206c292415c0a0042542b0)))))))) 46 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨⟨rr3,rr4⟩,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,⟨rr8,rr9⟩⟩,⟨⟨rr10.1,rr10.2⟩,⟨rr11,rr12⟩⟩⟩⟩,⟨⟨⟨rr13.1,⟨rr13.2,rr14.1⟩⟩,⟨⟨rr14.2,rr15⟩,⟨rr16,rr17.1⟩⟩⟩,⟨⟨⟨rr17.2,rr18⟩,⟨rr20.1,rr20.2⟩⟩,⟨⟨rr21,rr23⟩,⟨rr25,rr27⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr28,⟨rr29,rr30⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨rr33,rr34⟩⟩⟩,⟨⟨⟨rr35.1,rr35.2⟩,⟨rr36.1,rr36.2.1⟩⟩,⟨⟨rr36.2.2,rr37.1⟩,⟨rr37.2,rr39.1⟩⟩⟩⟩,⟨⟨⟨rr39.2,⟨rr40,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:16 ≤ g := by clear * - ge gd;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr29:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ m := by clear * - vm iv ii vn;omega
  have rr30:0 ≤ m+i := by clear * - ml;omega
  have rr37:2*((m-w)/2) ≤ m-w ∧ m-w ≤ 2*((m-w)/2)+1 ∧ w+2*((m-w)/2) ≤ H := by clear * - floor;omega
  have rr38:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr39:u ≤ 0 ∨ 2*g ≤ r+i ∨ m+u-1 ≤ H ∨ m+g-((r+i)/2)-1 ≤ H ∨ 2*r-e-a ≤ H := by clear * - fee;omega
  have rr44:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (k)) (_L (w))) (_B 7 (_L (r)) (_L ((r-e)/2))))) (_B 12 (_B 10 (_B 9 (_L (a)) (_L (z))) (_B 11 (_L (u)) (_L (D)))) (_B 14 (_B 13 (_L (g)) (_L (m))) (_B 15 (_L ((m-w)/2)) (_B 16 (_L (H)) (_L ((r+i)/2))))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 2))))) (_B 5 (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_v 3) (_n 1)))) (_B 6 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 10 (_L (_le (_n 0) (_v 9))) (_L (_le (_m 1 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))))) (_B 13 (_B 12 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 1 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11)))) (_B 14 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 12))) (_m 2 (_v 5))) (_v 4)) (_le (_s (_v 6) (_m 2 (_v 5))) (_m 2 (_v 4))))) (_L (_le (_n 16) (_v 12))))))) (_B 22 (_B 18 (_B 16 (_L (_le (_v 2) (_v 3))) (_B 17 (_L (_le (_v 12) (_v 6))) (_L (_al (_le (_m 2 (_v 12)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 12)) (_v 0)) (_v 6)))))) (_B 20 (_B 19 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_bo (_le (_n 1) (_v 8)) (_le (_n 2) (_v 13)))))) (_L (_le (_n 0) (_a (_v 13) (_v 0))))) (_B 21 (_L (_le (_m 2 (_v 14)) (_s (_v 13) (_v 5)))) (_L (_le (_s (_v 13) (_v 5)) (_a (_m 2 (_v 14)) (_n 1))))))) (_B 26 (_B 24 (_B 23 (_L (_le (_a (_v 5) (_m 2 (_v 14))) (_v 15))) (_L (_le (_m 2 (_v 16)) (_a (_v 6) (_v 0))))) (_B 25 (_L (_le (_a (_v 6) (_v 0)) (_a (_m 2 (_v 16)) (_n 1)))) (_L (_al (_le (_v 10) (_n 0)) (_al (_le (_m 2 (_v 12)) (_a (_v 6) (_v 0))) (_al (_le (_s (_a (_v 13) (_v 10)) (_n 1)) (_v 15)) (_al (_le (_s (_s (_a (_v 13) (_v 12)) (_v 16)) (_n 1)) (_v 15)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 15))))))))) (_B 28 (_B 27 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-1408) (_v 1))) (_m (-8131) (_v 2))) (_m 3162 (_v 4))) (_m 2835 (_v 6))) (_m (-1142) (_v 3))) (_m (-1083) (_v 5))) (_m (-3021) (_v 12))) (_m 3158 (_v 11))) (_m 737 (_v 15))) (_n 0))) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 13 (_J 17 (_J 25 (_V 15 0x28020a145938284051a12420a6439942960e650a54399429301390a0894742910f390a38f6b828c12420a2c49082890c820a04f448280) (_J 25 (_V 14 0x73bc28541610a101468dd7c2990e650a5839942950e650a4cac4c28f3b850a380f9028d3dae0a300f90288016f0a049bb0280) (_J 25 (_V 14 0x3cec2850b860a100868170829905c20a4c321c29103dd0a400a6828f05510a3862b028c05c20a2c1708289043b0a046afc280) (_J 25 (_V 13 0xc5a0a145c28284021a05c20a640b8429705c20a4c0f902910f610a40387828f05510a3862b028c015a0a048204280) (_V 14 0x73bc28545450a1014680f902990a810a582a042950a810a4cfc9c2902b130a3c2fb828e03e40a34f6b828c016f0a0588bc280))))) (_V 14 0x73bc28541610a10146839942960e650a543994293375f0a44ac4c28f3b850a380f9028d3dae0a300f90288016f0a049bb0280)) (_J 17 (_E (_v 7) 7 (_V 5 0x1040110010e0106021b) (_J 18 (_V 14 0x62d0a140cf8284011a02e10a580b8429502e10a4c1c3c29201f20a441fa42900c560a3004e0287ad0111b10a0009c029b) (_J 25 (_V 15 0x28020a145938284051a12420a6439942960e650a5404e42820e650a7494742910f390a38f6b828c12420a2c49082890c820a052ddc280) (_J 25 (_V 13 0x5870a1411d8284011a09a70a0c2ee429902e10a580b8429502e10a742e9428ea60d0c560a301c0451c8280) (_J 25 (_V 15 0xf3b0a14143c284021a029a0a0c170829905c20a74321c29101740a3862b028c05c20a2c170828903dd0a1c10ec281231b0a001ee829b) (_J 25 (_V 14 0x3168285039b0a100868387828305c20a640b8429705c20a740f902910a100a4062b028c05510a1c056828134610a002a8829b) (_V 13 0x62d0a15741004681c3c28302e10a640b8429201f20a441fa42900c560a301be8287ad011ba10a0037d029b))))))) (_V 13 0x5870a143874284011a02e10a580b8429502e10a4c2ee429109a70a3c2e9428ea60d0c560a301c041fa8280))) 27 ⟨⟨⟨⟨rr0,⟨rr1,rr3⟩⟩,⟨⟨rr4,rr6⟩,⟨rr9,rr10.1⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr12,rr14.1⟩⟩,⟨⟨rr14.2,rr15⟩,⟨rr18,rr20⟩⟩⟩⟩,⟨⟨⟨rr23,⟨rr24,rr25⟩⟩,⟨⟨rr29,rr30⟩,⟨rr37.1,rr37.2.1⟩⟩⟩,⟨⟨⟨rr37.2.2,rr38.1⟩,⟨rr38.2,rr39⟩⟩,⟨⟨rr44,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr20:16 ≤ g := by clear * - ge gd;omega
  have rr21:16*(g/16) ≤ g ∧ g ≤ 16*(g/16) := by clear * - gd;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-1*D ≤ r+i := by clear * - near;omega
  have rr26:v ≤ 0 ∨ 2 ≤ r := by clear * - near ii iv;omega
  have rr28:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n := by clear * - near;omega
  have rr29:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a ∧ 2 ≤ m := by clear * - vm iv ii vn;omega
  have rr30:0 ≤ m+i := by clear * - ml;omega
  have rr37:2*((m-w)/2) ≤ m-w ∧ m-w ≤ 2*((m-w)/2)+1 ∧ w+2*((m-w)/2) ≤ H := by clear * - floor;omega
  have rr44:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_L ((r-e)/2))))) (_B 12 (_B 10 (_B 9 (_L (D)) (_L (g))) (_B 11 (_L (g/16)) (_L (a)))) (_B 14 (_B 13 (_L (n)) (_L (m))) (_B 15 (_L ((m-w)/2)) (_L (H)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_v 3) (_n 1)))))) (_B 7 (_B 6 (_L (_le (_n 0) (_v 4))) (_L (_le (_n 0) (_a (_v 5) (_v 0))))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_B 9 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_g (_n 1)) (_v 8))) (_L (_le (_n 16) (_v 9)))) (_B 13 (_L (_le (_m 16 (_v 10)) (_v 9))) (_B 14 (_L (_le (_v 9) (_m 16 (_v 10)))) (_L (_le (_v 2) (_v 3)))))) (_B 18 (_B 16 (_L (_le (_v 5) (_s (_v 4) (_v 6)))) (_B 17 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_s (_v 9) (_m 1 (_v 8))) (_a (_v 4) (_v 0)))))) (_B 19 (_L (_al (_le (_v 2) (_n 0)) (_le (_n 2) (_v 4)))) (_B 20 (_L (_al (_le (_s (_s (_a (_v 11) (_m 2 (_v 9))) (_v 6)) (_v 4)) (_m 1 (_v 12))) (_le (_s (_s (_m 2 (_v 9)) (_v 4)) (_v 0)) (_m 2 (_v 12))))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 11) (_n 1)) (_bo (_le (_n 1) (_v 11)) (_le (_n 2) (_v 13))))))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_le (_n 0) (_a (_v 13) (_v 0)))) (_L (_le (_m 2 (_v 14)) (_s (_v 13) (_v 6))))) (_B 24 (_L (_le (_s (_v 13) (_v 6)) (_a (_m 2 (_v 14)) (_n 1)))) (_B 25 (_L (_le (_a (_v 6) (_m 2 (_v 14))) (_v 15))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-1408) (_v 1))) (_m (-8131) (_v 2))) (_m 3162 (_v 5))) (_m 2835 (_v 4))) (_m (-1142) (_v 3))) (_m (-1083) (_v 6))) (_m (-3021) (_v 9))) (_m 3158 (_v 8))) (_m 737 (_v 15))) (_n 0)))))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_B 30 (_L _0) (_L _0))))) (_B 36 (_B 33 (_B 32 (_L _0) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_J 19 (_J 18 (_V 13 0x16002871506020504760a1004640b8429802e10a5c0b8429509c30a48315829101450a42242c1d34280) (_J 20 (_V 13 0x161c28704760a1004640b8429802e10a5c0b8429509a70a5024483158291014c0a42242c1c041d34280) (_E (_v 7) 7 (_E (_v 2) 0 (_V 13 0x161c28704760a1004640b8429802e10a5c0b8429b09120c560a440530290890b07010a2e0a00269c29d) (_E (_v 7) 0 (_V 4 0x10401120108021e) (_E (_v 5) 6 (_E (_v 7) 6 (_E (_v 5) 5 (_E (_v 8) 5 (_E (_v 14) (-3) (_V 8 0x10703030117011b0101071d02230221) (_V 12 0x160028704760a100464270c28302e10a603ce429104260a400db028b11230a0017082a302e30a880b302a1)) (_E (_v 7) 4 (_E (_v 5) 4 (_E (_v 7) 3 (_E (_v 5) 3 (_E (_v 8) 11 (_E (_v 14) (-1) (_V 8 0x10703030117011b0101071d02280226) (_V 12 0x160028704760a100464270c28302e10a603ce429104260a400db028b11230a0017082a802e30a9c0b302a6)) (_E (_v 7) 1 (_E (_v 5) 2 (_V 9 0x10703030110010e01090101021e081d0329) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c28010950aa42bf02a8)) (_E (_v 10) 1 (_V 15 0x161c287011901be0a0c0b8429802e10a5c0b8429b014c0a401fa428e0bcd0a34317c289070118420a02f3402a918be0aa031582a7) (_V 15 0x5870a1c3850284011902e10a600b8429702e10a6c3158291014c0a40269c28e890c090907010a2e0a0022402a91228)))) (_V 14 0x9f40a1004647f0c28302e10a600b8429702e10a6c3158291043b0a3e242c1600282057e0a20d41828010950a982bf02a5)) (_V 9 0x10703030110010e01090101081d02250324)) (_V 14 0x9f40a1004647f0c28302e10a600b8429702e10a6c3158291043b0a3e242c1600282057e0a20d41828010950a902bf02a3)) (_E (_v 10) 1 (_V 15 0x161c287011901be0a0c0b8429802e10a5c0b8429b014c0a401fa428e0bcd0a34317c289070118420a02f3402a418be0a8c31582a2) (_V 15 0x5870a1c11b4284011909a70a0c0b8429802e10a5c0b8429b0c560a440530290890c0909070113d50a0022402a41223)))) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c2800afc0a8042542a1)) (_V 9 0x10703030110010e010901010220031f081d)) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c28010950a7c2bf029c)))) (_E (_v 2) 0 (_V 14 0x161c287046d0a1004640b8429802e10a5c0b8429b0c560a440530290890b090907010a2e0a00269c29d121c) (_E (_v 14) (-5) (_E (_v 10) 1 (_V 14 0x5db428708ec0a10086417082982adf0a5cab7c29b16260a3c5e6828d18ac0a2831b428107eb0a0005e68039f4a3a0a7878b829d) (_V 14 0x2c5c28708ec0a1008644ca828305c20a60177429705dd0a6c62b029102860a40044828c1701276b0a00448029f361e)) (_V 13 0xdb40a1c1e14284031928790a0c228c29825020a442698290019b0a2c0b3028205dd0a25336828011460a782ee829c)))))) (_J 18 (_V 13 0x16002871506020504760a1004640b8429802e10a5c0b8429509c30a48315829101450a42242c1d34280) (_J 20 (_V 13 0x161c28704760a1004640b8429802e10a5c0b8429509a70a5024483158291014c0a42242c1c041d34280) (_E (_v 7) 7 (_E (_v 2) 0 (_V 13 0x161c28704760a1004640b8429802e10a5c0b8429b09120c560a440530290890b07010a2e0a00269c29d) (_E (_v 7) 0 (_V 4 0x10401120108021e) (_E (_v 5) 6 (_E (_v 7) 6 (_E (_v 5) 5 (_E (_v 8) 5 (_E (_v 14) (-3) (_V 8 0x10703030117011b0101071d02230221) (_V 12 0x160028704760a100464270c28302e10a603ce429104260a400db028b11230a0017082a302e30a880b302a1)) (_E (_v 7) 4 (_E (_v 5) 4 (_E (_v 7) 3 (_E (_v 5) 3 (_E (_v 8) 11 (_E (_v 14) (-1) (_V 8 0x10703030117011b0101071d02280226) (_V 12 0x160028704760a100464270c28302e10a603ce429104260a400db028b11230a0017082a802e30a9c0b302a6)) (_E (_v 7) 1 (_E (_v 5) 2 (_V 9 0x10703030110010e01090101021e081d0329) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c28010950aa42bf02a8)) (_E (_v 10) 1 (_V 15 0x161c287011901be0a0c0b8429802e10a5c0b8429b014c0a401fa428e0bcd0a34317c289070118420a02f3402a918be0aa031582a7) (_V 15 0x5870a1c3850284011902e10a600b8429702e10a6c3158291014c0a40269c28e890c090907010a2e0a0022402a91228)))) (_V 14 0x9f40a1004647f0c28302e10a600b8429702e10a6c3158291043b0a3e242c1600282057e0a20d41828010950a982bf02a5)) (_V 9 0x10703030110010e01090101081d02250324)) (_V 14 0x9f40a1004647f0c28302e10a600b8429702e10a6c3158291043b0a3e242c1600282057e0a20d41828010950a902bf02a3)) (_E (_v 10) 1 (_V 15 0x161c287011901be0a0c0b8429802e10a5c0b8429b014c0a401fa428e0bcd0a34317c289070118420a02f3402a418be0a8c31582a2) (_V 15 0x5870a1c11b4284011909a70a0c0b8429802e10a5c0b8429b0c560a440530290890c0909070113d50a0022402a41223)))) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c2800afc0a8042542a1)) (_V 9 0x10703030110010e010901010220031f081d)) (_V 14 0x29b70a1004640b8429802e10a5c0b8429b0c560a4410ec28f1fc30a3a242c1600282057e0a20550c28010950a7c2bf029c)))) (_E (_v 2) 0 (_V 14 0x161c287046d0a1004640b8429802e10a5c0b8429b0c560a440530290890b090907010a2e0a00269c29d121c) (_E (_v 14) (-5) (_E (_v 10) 1 (_V 14 0x5db428708ec0a10086417082982adf0a5cab7c29b16260a3c5e6828d18ac0a2831b428107eb0a0005e68039f4a3a0a7878b829d) (_V 14 0x2c5c28708ec0a1008644ca828305c20a60177429705dd0a6c62b029102860a40044828c1701276b0a00448029f361e)) (_V 13 0xdb40a1c1e14284031928790a0c228c29825020a442698290019b0a2c0b3028205dd0a25336828011460a782ee829c))))))) 26 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,⟨rr4,rr6⟩⟩⟩,⟨⟨rr7,rr8⟩,⟨rr9,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨rr15,rr20⟩,⟨rr21.1,⟨rr21.2,rr23⟩⟩⟩,⟨⟨rr24.1,⟨rr24.2,rr25⟩⟩,⟨rr26,⟨rr28,rr29⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr30,rr37.1⟩,⟨rr37.2.1,⟨rr37.2.2,rr44⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:16 ≤ g := by clear * - ge gd;omega
  have rr21:16*(g/16) ≤ g ∧ g ≤ 16*(g/16) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr29:0 ≤ m+i := by clear * - ml;omega
  have rr31:t+2*xx0 ≤ r ∧ r ≤ t+2*xx0 := by clear * - rt;omega
  have rr33:0 ≤ yn := by clear * - yn₀;omega
  have rr34:yn ≤ 1 := by clear * - yn₁;omega
  have rr35:a+m ≤ 2*t+yn ∧ 2*t+yn ≤ a+m := by clear * - factor;omega
  have rr36:2*((m-w)/2) ≤ m-w ∧ m-w ≤ 2*((m-w)/2)+1 ∧ w+2*((m-w)/2) ≤ H := by clear * - floor;omega
  have rr37:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr38:u ≤ 0 ∨ 2*g ≤ r+i ∨ m+u-1 ≤ H ∨ m+g-((r+i)/2)-1 ≤ H ∨ 2*r-e-a ≤ H := by clear * - fee;omega
  have rr39:2*((r-k)/2) ≤ r-k ∧ r-k ≤ 2*((r-k)/2)+1 := by clear * - special;omega
  have rr40:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ m := by clear * - mo gpos eu en ii an;omega
  have rr41:r ≤ 2 ∨ e ≤ 0 ∨ 1 ≤ a ∨ 1 ≤ i ∨ 3 ≤ m := by clear * - mt3 gpos eu en ii an;omega
  have rr42:1 ≤ e ∨ 1 ≤ a ∨ 2*g ≤ r ∨ r ≤ k ∨ r-k ≤ 2*((r-k)/2) ∨ 2 ≤ m := by clear * - special gpos en an;omega
  have rr43:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _go 120 (_B 11 (_B 5 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_B 4 (_L (e)) (_L (k))))) (_B 8 (_B 6 (_L (w)) (_B 7 (_L (r)) (_L ((r-e)/2)))) (_B 9 (_L (a)) (_B 10 (_L (z)) (_L (u)))))) (_B 17 (_B 14 (_B 12 (_L (D)) (_B 13 (_L (u/2)) (_L (g)))) (_B 15 (_L (g/16)) (_B 16 (_L (m)) (_L (t))))) (_B 20 (_B 18 (_L (xx0)) (_B 19 (_L (yn)) (_L ((m-w)/2)))) (_B 21 (_L (H)) (_B 22 (_L ((r+i)/2)) (_L ((r-k)/2))))))) (_B 36 (_B 18 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_L (_le (_n 0) (_v 2))))) (_B 6 (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))))) (_B 13 (_B 11 (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8)))) (_B 12 (_L (_le (_n 0) (_v 9))) (_L (_le (_m 1 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))))) (_B 15 (_B 14 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 1 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11)))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1))))))))) (_B 27 (_B 22 (_B 20 (_B 19 (_L (_le (_n 16) (_v 13))) (_L (_le (_m 16 (_v 14)) (_v 13)))) (_B 21 (_L (_le (_v 13) (_m 16 (_v 14)))) (_L (_le (_n 0) (_v 9))))) (_B 24 (_B 23 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))) (_B 25 (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))) (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))))))) (_B 31 (_B 29 (_B 28 (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))) (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8)))))) (_B 30 (_L (_le (_n 0) (_a (_v 15) (_v 0)))) (_L (_le (_a (_v 16) (_m 2 (_v 17))) (_v 6))))) (_B 33 (_B 32 (_L (_le (_v 6) (_a (_v 16) (_m 2 (_v 17))))) (_L (_le (_n 0) (_v 18)))) (_B 34 (_L (_le (_v 18) (_n 1))) (_B 35 (_L (_le (_a (_v 8) (_v 15)) (_a (_m 2 (_v 16)) (_v 18)))) (_L (_le (_a (_m 2 (_v 16)) (_v 18)) (_a (_v 8) (_v 15)))))))))) (_B 54 (_B 45 (_B 40 (_B 38 (_B 37 (_L (_le (_m 2 (_v 19)) (_s (_v 15) (_v 5)))) (_L (_le (_s (_v 15) (_v 5)) (_a (_m 2 (_v 19)) (_n 1))))) (_B 39 (_L (_le (_a (_v 5) (_m 2 (_v 19))) (_v 20))) (_L (_le (_m 2 (_v 21)) (_a (_v 6) (_v 0)))))) (_B 42 (_B 41 (_L (_le (_a (_v 6) (_v 0)) (_a (_m 2 (_v 21)) (_n 1)))) (_L (_al (_le (_v 10) (_n 0)) (_al (_le (_m 2 (_v 13)) (_a (_v 6) (_v 0))) (_al (_le (_s (_a (_v 15) (_v 10)) (_n 1)) (_v 20)) (_al (_le (_s (_s (_a (_v 15) (_v 13)) (_v 21)) (_n 1)) (_v 20)) (_le (_s (_s (_m 2 (_v 6)) (_v 3)) (_v 8)) (_v 20)))))))) (_B 43 (_L (_le (_m 2 (_v 22)) (_s (_v 6) (_v 4)))) (_B 44 (_L (_le (_s (_v 6) (_v 4)) (_a (_m 2 (_v 22)) (_n 1)))) (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 2) (_v 8)) (_al (_bo (_le (_n 1) (_v 0)) (_le (_v 8) (_n 0))) (_le (_n 2) (_v 15))))))))))) (_B 49 (_B 47 (_B 46 (_L (_al (_le (_v 6) (_n 2)) (_al (_le (_v 3) (_n 0)) (_al (_le (_n 1) (_v 8)) (_al (_le (_n 1) (_v 0)) (_le (_n 3) (_v 15))))))) (_L (_al (_le (_n 1) (_v 3)) (_al (_le (_n 1) (_v 8)) (_al (_le (_m 2 (_v 13)) (_v 6)) (_al (_le (_v 6) (_v 4)) (_al (_le (_s (_v 6) (_v 4)) (_m 2 (_v 22))) (_le (_n 2) (_v 15))))))))) (_B 48 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-1408) (_v 1))) (_m (-8131) (_v 2))) (_m 3162 (_v 4))) (_m 2835 (_v 6))) (_m (-1142) (_v 3))) (_m (-1083) (_v 5))) (_m (-3021) (_v 13))) (_m 3158 (_v 11))) (_m 737 (_v 20))) (_n 0))) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_B 53 (_L _0) (_L _0)))))) (_B 63 (_B 58 (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))) (_B 60 (_B 59 (_L _0) (_L _0)) (_B 61 (_L _0) (_B 62 (_L _0) (_L _0))))) (_B 68 (_B 65 (_B 64 (_L _0) (_L _0)) (_B 66 (_L _0) (_B 67 (_L _0) (_L _0)))) (_B 70 (_B 69 (_L _0) (_L _0)) (_B 71 (_L _0) (_B 72 (_L _0) (_L _0)))))))) (_J 41 (_V 16 0xa008287164e0a1814bc49082a90e650a9839942a501390a0c399429d251d0a643ce42923dae0a38490828d12420a2c947428a0c820a04f448280) (_J 41 (_V 14 0x62d0a1c11d8286012f070f0a1024842a902e10a980b842a502e10a7407c82990a590a48315828e01f20a2ab4043e7c280) (_J 41 (_V 15 0x112260e1e63c8286242f67a40aa59e9029d03d30a6c2ed429a0100520e65221029201bc180e399e9028d67a40a2c04014838a4c260a04070a68380) (_J 41 (_E (_v 7) 4 (_V 9 0x30601040503011a01190212010a03080630) (_E (_v 3) 0 (_E (_v 7) 5 (_V 9 0x1040503011a01190212010a030806320331) (_E (_v 14) 1 (_J 46 (_Z 49 46) (_J 46 (_E (_v 10) 19 (_V 16 0x1348c2870a2f41970ab873282a90e650a9c732829d41970a64244829729f60a49ed7028e1ec20a347b0828b16230a05d1882801ec20ad0d6b82b1) (_E (_v 4) 10 (_V 17 0x458f0a1c56c0285062f1ac40ab845182a908a30a9d5ea828311460a746b1029911690a59281028e11690a30c1d0289248f0a0549ac2b511690ad183a02b2) (_V 15 0x8760a1c08bc17082a902e10a9c170829d1dae0a5c4760294028a0a0862b028e13450a24a68c28007c80ad40476003b3268a0ac84d542b1))) (_J 46 (_V 14 0x3168287022f0f610ab817082a902e10a9c170829d03e40a64387829714b20a4862b028e03e40a28056828120810a005c282b1) (_J 46 (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a001ec4003b301740a0eca7d242b1) (_J 46 (_E (_v 19) (-10) (_E (_v 10) 20 (_E (_v 4) 10 (_E (_v 7) 6 (_E (_v 12) 8 (_V 18 0x1163c287062f11460aa4228c2a757aa0a0c451829d6d2f0a66935829241020a45281028e41020a35040828b6d2f0a29d188288248f0a063c982b182040ae3a3102b7) (_V 18 0x1163c2874b380a1418bc45182a908a30a9d5ea828311460a74b0b429635880a50b0b428f1dd70a38b0b428c65fc0a24923c2810358800ecf2fe02b2585a0ae1b4bc2b6)) (_V 15 0x11620a1c05b4285022f05c20aa40b842a706020a0c170829d08ec0a6462b028e08ec0a28296428906620a0445a428014b20adc28402b6)) (_V 17 0x22f05c20aa40b842a705c20a74fe1829711d80a502c0028218ac0a3821d828d08760a2c2b3c2893a8f0a0021d82b5011d800ecc56782b23da30ac484a82b6)) (_V 17 0x2c38287022f05c20aa40b842a705c20a744d3829702980a58476029418ac0a380a6028c15dd0a243804919428002980ad40476003b32bba0ac819742b1)) (_V 16 0x3168287022f05c20aa40b842a705c20a9026982990e1e0a5c05d029218ac0a38269828a099f0a24056828126430a002e102b4133e0ac835ac2b1)) (_V 16 0x3168287022f05c20ab817082a902e10a9c0f902990e1e0a5c284029418ac0a380f9028a0f610a24056828126430a0284002b31ec20ac81ea42b1)))))) (_E (_v 7) 10 (_V 10 0x1040503011a01190213010a0308063420330331) (_E (_v 10) 43 (_E (_v 4) 21 (_J 46 (_Z 49 46) (_J 46 (_V 16 0x1163c287062f2c2d0ab845182a908a30a9d5ea828311460a74b0b429922d20a4d281028e0da20a24923c28141020ad86d102b4022d200ecc34882b1) (_J 46 (_V 14 0x3168287022f0f610ab817082a902e10a9c170829d03e40a64387829714b20a4862b028e03e40a28056828120810a005c282b1) (_J 46 (_V 5 0x105012e010901360234) (_J 46 (_E (_v 0) 0 (_E (_v 19) (-22) (_V 8 0x10701250403011d0101023602380437) (_E (_v 22) 0 (_V 6 0x105012e0109013602340239) (_E (_v 7) 11 (_V 13 0x107022a040301190213010a0308010120330331063a04390337) (_V 16 0xf864287082f17080aa42e102a7076f0a903e6429d23b00a6416d029762b00a388ec028a29640a24486428163600a0065882b652c80ae83b782b8)))) (_V 17 0x2a160a1c18bc58e828411460aa4228c2a711460a746b102994a040a38284028d0a100a2c6b1028a14fb0a2424582810a100ad4a7d82b405c90ac5a2942b7)) (_E (_v 0) 0 (_E (_v 19) (-21) (_V 8 0x107012e012504030101023602380337) (_E (_v 16) 0 (_V 5 0x12e01220121010a0239) (_E (_v 20) 22 (_E (_v 17) 10 (_V 18 0x415028711290a1408bc1f782a903ef0a9c1f782a307de0a803ef029f01ca0a0c1f7829918ac0a38685428905540a04651c28007f40ad8d0a82b41f780aec08702ba) (_V 17 0x1fc30a1c10bc220c2ae0b840aa417082a703010a9052c829e11d80a64c56028e11d80a28270c28137590a0038782b611d80ac4a5902bb14b20ae418082b8)) (_V 13 0x14430a1c05b4285022f11860a0c2f3429918ac0a382f3428a0a590a24250c28111690a003f482b614b20ad017082ba)))) (_V 17 0x34690a1c20bc5c202ae17080aa42e102a70b1d0a688ec029962b00a38180828d06020a2c8ec028a0d280a2421a428106020ad469402b416880ac613b02b7))))))) (_E (_v 14) 2 (_V 17 0x22f05c20aa40b842a705c20a74fe1829711d80a502c0028218ac0a3821d828d08760a2c2b3c2893a8f0a0084a82b608760ad456782b43da30ac40476003b7) (_V 17 0x4d230a1c28bc73282a90e650a9c732829d41970a64244829729f60a4ded7028e1ec20a347b0828b41970a28588c28174620a007b082b535ae0ac40a7d803b7))) (_E (_v 14) 2 (_V 17 0x22f05c20aa40b842a705c20a741a8829b3f860a5c62d02962c600a502c0028218ac0a3862d028c11710a24659428002c6000ed862d02b522e20ad0a6f42b1) (_J 46 (_Z 49 46) (_J 46 (_E (_v 7) 16 (_V 16 0x3168287022f24650ab817082a902e10a9dcf9828305c20a74820429a24650a64dbc829318ac0a394888288015a0a040dbc803b65b0e0ac691102b7) (_E (_v 14) 3 (_V 16 0x3168287022f03e40ab817082a902e10a9c170829d03e40a6438782970a100a5062b028e0f610a24056828120810a001ea42b1a1000ae07b082b7) (_E (_v 7) 21 (_V 16 0x3168287022f24650ab817082a902e10a9dcf9828305c20a74820429a24650a64dbc829318ac0a394888288015a0a056c382b1a4440ae40dbc803b8) (_E (_v 14) 4 (_V 16 0x3168287022f03e40ab817082a902e10a9c170829d03e40a6438782970a100a5062b028e0f610a24056828120810a001ea42b1a1000ae87b082b9) (_E (_v 7) 27 (_E (_v 7) 26 (_V 16 0x3168287022f24650ab817082a902e10a9dcf9828305c20a74820429a24650a64dbc829318ac0a394888288015a0a056c382b1a4440af00dbc803ba) (_E (_v 10) 106 (_V 18 0x1163c287062f6d2f0ab845182a908a30a9d5ea828311460a75b4bc299a4d60a4d281028e41020a35040828b74620a20923c2818f260ac504082bde8c40aec2935803ba) (_E (_v 14) 5 (_V 17 0x2c38287022f05c20aa40b842a705c20a744d3829702980a58476029418ac0a380a6028c15dd0a2438049194280065d0ac40476003be02980af4aee82bc) (_V 10 0x52e05040503011b0519061309080731603e123b)))) (_E (_v 14) 5 (_V 16 0x3168287022f03e40ab817082a902e10a9c170829d03e40a6438782970a100a5062b028e0f610a24056828120810a001ea42b1a1000af07b082bb) (_E (_v 7) 32 (_V 16 0x3168287022f24650ab817082a902e10a9dcf9828305c20a74820429a24650a64dbc829318ac0a394888288015a0a056c382b1a4440af40dbc803bc) (_E (_v 14) 6 (_V 16 0x3168287022f03e40ab817082a902e10a9c170829d03e40a6438782970a100a5062b028e0f610a24056828120810a001ea42b1a1000af87b082bd) (_E (_v 7) 37 (_V 16 0x3168287022f24650ab817082a902e10a9dcf9828305c20a74820429a24650a64dbc829318ac0a394888288015a0a056c382b1a4440afc0dbc803be) (_V 15 0x4a1c0a1c30bcee282ae228c0aa445182a7228c0a740c0429b152d0a68ee2829994080a3806d8289081c0a067b502802dd00ac40db02bf)))))))))) (_J 46 (_V 15 0x17bb0a1c40be54182ae2e100aa45c202a72e100a749b4c29b019d440e5e58a829640450a0b158028e962a0a338b8c280962a0ad4065bf83b1) (_J 46 (_E (_v 19) (-31) (_E (_v 22) (-1) (_V 16 0x62f4a1c0aac45182a908a30a9c4ca828311460a74d1bc29a1b0d0a66484c84002824a040a386c3428a7b3e0a0024802b61ac40ac650e02b8) (_E (_v 12) 31 (_V 18 0x8bd348c2ae05c20aa40b842a705c20a74afe42993f860a5d18682930b000a08d1bc29118ac0a38d1bc28d346f0a2cafe428a3a8f0a001186803b648720ac5a3782b9) (_E (_v 14) 3 (_E (_v 7) 16 (_V 18 0x407022f05c20aa40b842a768b20a0c170829d2a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c288107d0a00e7ec2b1621e0aecc5602b9) (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a027d242b101740a0eec1ec4003ba)) (_E (_v 7) 21 (_V 16 0x8bc62d02ae05c20aa40b842a7aab60a0c170829d3a8f0a68c864299525a0a4c2c0028218ac0a38c86428a7b3e0a2210a82b1f67c0aec1496803ba) (_E (_v 14) 4 (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a027d242b107b1000ef005d0283bb) (_E (_v 7) 26 (_V 16 0x8bc62d02ae05c20aa40b842a7aab60a0c170829d3a8f0a68c864299525a0a4c2c0028218ac0a38c86428a7b3e0a2210a82b1f67c0af41496803bc) (_E (_v 14) 5 (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a027d242b107b1000ef805d0283bd) (_E (_v 19) (-64) (_E (_v 7) 32 (_E (_v 12) 63 (_V 18 0x8bd348c2ae05c20aa40b842a705c20a74afe42993f860a5d18682930b000a08d1bc29118ac0a38d1bc28d346f0a2cafe428a3a8f0a0121c82b168de0b041186803be) (_V 18 0x407022f05c20aa40b842a768b20a0c170829d2a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c288107d0a00e7ec2b131580b0588782c0)) (_E (_v 14) 6 (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a027d242b107b1000f0405d0283c0) (_E (_v 7) 37 (_V 16 0x8bc62d02ae05c20aa40b842a7aab60a0c170829d3a8f0a68c864299525a0a4c2c0028218ac0a38c86428a7b3e0a2210a82b1f67c0b081496803c1) (_E (_v 14) 7 (_V 15 0xa2f7b840ab873282a90e650a9c732829d08760a6c04f6783977b100a50dc002827b5c0a3ae814289fa7d0a027d242b107b1000f0c05d0283c2) (_E (_v 7) 42 (_V 16 0x8bc62d02ae05c20aa40b842a7aab60a0c170829d3a8f0a68c864299525a0a4c2c0028218ac0a38c86428a7b3e0a2210a82b1f67c0b101496803c3) (_E (_v 14) 8 (_V 15 0x8760a1c08bc1f202ae05c20aa40b842a705c20a7476b829711d80a500a2828218ac0a386c3428929a30a002e342b1011d800f14d8682c4) (_E (_v 19) (-97) (_E (_v 14) 9 (_V 15 0x18b40a1c10bc2e102a905c20a9c6c342a530d80a0c9a4429d13450a688ec029431580a380ad028112b00a0047602b1023b000f1cd8682c6) (_E (_v 7) 53 (_V 16 0x8bc62d02ae05c20aa40b842a7aab60a0c170829d3a8f0a68c864299525a0a4c2c0028218ac0a38c86428a7b3e0a2210a82b1f67c0b201496803c7) (_V 15 0xc5a0a1c08bc17082a902e10a9c180828305c20a74142029a08ec0a6462b028e08ec0a29242405682811b790a00228c2b19248))) (_E (_v 12) 95 (_V 18 0x8bd348c2ae05c20aa40b842a705c20a74afe42993f860a5d18682930b000a08d1bc29118ac0a38d1bc28d346f0a2cafe428a3a8f0a0121c82b168de0b1c1186803c5) (_V 18 0x966c287082f17080aa42e102a717080a906940283207f0a688ec0299179a0a581994282179a0a3d2c5828e179a0a308ec028a958f0a008ec02b12f340b1cb8402c6))))))))) (_E (_v 19) (-63) (_E (_v 12) 63 (_V 19 0x22f47610ab817082a902e10a9c17082a42bf90a64fe18297461a0a4c2c002822ead0a4462b028e2ead0a34bab428b2bf90a29014428048720ac575682c10b840afc1186803be) (_V 18 0x966c287082f17080aa42e102a717080a906940283207f0a688ec0299179a0a581994282179a0a3d2c5828e179a0a308ec028a958f0a008ec02b12f340b04b8402bf)) (_V 16 0x3168287022f05c20aa40b842a705c20a900cd429a0cdb0a64052829707de0a4c62b028e0cdb0a280568281230e0a0028d82b10b840b01f7802be)))))))))) (_V 16 0x3168287022f05c20aa40b842a705c20a900cd429a0cdb0a64052829707de0a4c62b028e0cdb0a280568281230e0a01f7802b60a360ac42e102b7)) (_J 46 (_E (_v 7) 16 (_E (_v 19) (-31) (_E (_v 12) 31 (_V 19 0x458f0a1c18bc45182a908a30a9d5ea828311460a75b4bc299a4d60a4d04082914a040a39040828d41020a2db4bc28a74620a20923c2810a4d600eda3c982b182040ae7a3102b7) (_V 18 0x407022f05c20aa40b842a768b20a0c170829d2a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c288107d0a00e7ec2b131580ae588782b7)) (_V 16 0x3168287022f05c20aa40b842a705c20a900cd429a0cdb0a64052829707de0a4c62b028e0cdb0a280568281230e0a01f7802b60a360ac42e102b8)) (_E (_v 14) 3 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000ae07b082b7) (_E (_v 7) 21 (_V 16 0x3168287022f05c20aa40b842a773e60a0c170829d20810a68919429936f20a4c62b028e24650a294888288015a0a056c382b1a4440ae40dbc803b8) (_E (_v 14) 4 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000ae87b082b9) (_E (_v 7) 27 (_E (_v 7) 26 (_V 16 0x3168287022f05c20aa40b842a773e60a0c170829d20810a68919429936f20a4c62b028e24650a294888288015a0a056c382b1a4440af00dbc803ba) (_E (_v 19) (-54) (_E (_v 14) 5 (_E (_v 10) 106 (_V 18 0x19ae428704dc0a1430bc8a302a911460a9db4bc2a51dc00a0e3eec29d6b100a52502028e393a0a34e4e828b3a640a2492e4281393a0afc1ac4003beda5e0af5d3202bc) (_V 17 0x2c38287022f05c20aa40b842a705c20a744d3829702980a58476029418ac0a380a6028c15dd0a2438049194280065d0ac40a602bf011d800ef8aee82bc)) (_V 10 0x1040503011a01190213010a03080331203e063b)) (_E (_v 14) 5 (_E (_v 22) 0 (_V 17 0x2b40a1c08bc4d302ae05c20aa40b842a705c20a90d2d829711d80a50213028218ac0a389a442893ae90a005c442b126980afc0476003be0b840af534882bc) (_V 17 0x458f0a1c18bd04082aa11460aa4228c2a757aa0a0c451829d2c2d0a648b482934a040a38b0b428a33600a20923c2814e240ac608102bf66c00aec08b4803ba)) (_V 17 0x7b840a1c50bce6502a91cca0a9ce6502a445770a6c8d2c29a01df1a0e6407d7a0393f6b80a38077c6838a027ada0e2036102810249240ec47d7a003be73280af413d6d03bb)))) (_E (_v 14) 5 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000af07b082bb) (_E (_v 7) 32 (_E (_v 19) (-64) (_E (_v 12) 63 (_V 19 0x458f0a1c18bc45182a908a30a9d5ea828311460a75b4bc299a4d60a4d04082914a040a39040828d41020a2db4bc28a74620a20923c2818f260ac608102bfe8c40af42935803bc) (_V 18 0x407022f05c20aa40b842a768b20a0c170829d2a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c288107d0a00e7ec2b131580afd88782bd)) (_E (_v 12) 63 (_V 20 0x646c287022f05c20aa40b842a705c20a9093982832fe90a6537e829319820a4462b028e19820a34660828b2fe90a28d8982880e1b0a04fc482b133040afc2e102be6c4c0af4137e803bc) (_V 19 0x101c08bc17082a902e10a9c17082a451aa0a0c912029a08ec0a6462b02960afc0a0862b028f18ac0a3023b028a258b0a2070042802e770ac4c5602bf0b840af92c582bd))) (_E (_v 14) 6 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000af87b082bd) (_E (_v 7) 37 (_V 16 0x3168287022f05c20aa40b842a773e60a0c170829d20810a68919429936f20a4c62b028e24650a294888288015a0a056c382b1a4440afc0dbc803be) (_E (_v 14) 7 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000b007b082bf) (_E (_v 7) 42 (_V 16 0x3168287022f05c20aa40b842a773e60a0c170829d20810a68919429936f20a4c62b028e24650a294888288015a0a056c382b1a4440b040dbc803c0) (_E (_v 14) 8 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000b087b082c1) (_E (_v 7) 48 (_E (_v 19) (-97) (_V 16 0x62d0287042f0b840aa417082a71b790a95e7a028326fd0a74962429a11d80a64c56028e11d80a28d98028802b40a0520e02b136f20b11b3002c3) (_E (_v 12) 95 (_V 19 0x458f0a1c18bc45182a908a30a9d5ea828311460a75b4bc299a4d60a4d04082914a040a39040828d41020a2db4bc28a74620a20923c2818f260ac608102c5e8c40b0c2935803c2) (_V 19 0x101c08bc17082a902e10a9c17082a451aa0a0c912029a08ec0a6462b02960afc0a0862b028f18ac0a3023b028a258b0a2070042802e770ac4c5602c50b840b112c582c3))) (_E (_v 14) 9 (_V 16 0x3168287022f05c20aa40b842a705c20a740f902990e1e0a5c284029418ac0a380f9028a0f610a24056828120810a001ea42b1a1000b107b082c3) (_E (_v 7) 53 (_V 16 0x3168287022f05c20aa40b842a773e60a0c170829d20810a68919429936f20a4c62b028e24650a294888288015a0a056c382b1a4440b140dbc803c4) (_V 15 0xc5a0a1c08bc17082a902e10a9c180828305c20a74142029a08ec0a6462b028e08ec0a29242405682811b790a00228c2b19245)))))))))))))))) (_E (_v 7) 16 (_E (_v 19) (-31) (_E (_v 22) (-1) (_V 16 0x10bc2f342ae31680aac2e102a905c20a9d249434a0283230d0a68476029916000a08c56028e11d80a29765428011d80ac58b402b99238) (_E (_v 0) 0 (_E (_v 12) 31 (_V 15 0x1070403031906130211020d020b030a0508010160360531043b033a0a37) (_V 18 0x407022f05c20ab817082a902e10a9da2c82832a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c288163f0a00e7ec2b131580aed88782b7)) (_V 15 0x18b40a1c10bc2f342ae0b840aa417082a749250d280a0c296429a11d80a64c56028e11d80a280ad028111d80ac508b42ba9238))) (_V 16 0x3168287022f05c20aa40b842a705c20a900cd429a0cdb0a64052829707de0a4c62b028e0cdb0a280568281230e0a01f7802b60a360ac42e102b8)) (_E (_v 14) 3 (_V 16 0x3168287022f05c20ab817082a902e10a9c0f902990e1e0a5c284029418ac0a380f9028a0f610a24056828126430a001ea42b1a1000ae07b082b7) (_E (_v 7) 21 (_V 16 0x3168287022f05c20ab817082a902e10a9e2bb828326430a68a89c29942760a4c62b028e2a270a298da0288015a0a05b1502b1c6d00ae4109d803b8) (_E (_v 14) 4 (_V 16 0x3168287022f05c20ab817082a902e10a9c0f902990e1e0a5c284029418ac0a380f9028a0f610a24056828126430a001ea42b1a1000ae87b082b9) (_E (_v 7) 26 (_V 16 0x3168287022f05c20ab817082a902e10a9e2bb828326430a68a89c29942760a4c62b028e2a270a298da0288015a0a05b1502b1c6d00aec109d803ba) (_E (_v 14) 5 (_V 16 0x3168287022f05c20ab817082a902e10a9c0f902990e1e0a5c284029418ac0a380f9028a0f610a24056828126430a001ea42b1a1000af07b082bb) (_E (_v 7) 32 (_E (_v 19) (-64) (_V 16 0x3168287022f26fd0ab817082a902e10a9c84ec2a58aee0a0c990c29a08ec0a6462b028e08ec0a2908b4288015a0a052c642b142760afa11682bd) (_E (_v 22) (-1) (_V 16 0x62f11460ab928702ab11460aa4228c2a7132a0a0cd1bc29a1b0d0a66484c84002824a040a386c3428a8c840a006b102b194380afc24802bc) (_E (_v 12) 63 (_V 18 0x1348c2870a2f1cca0ab873282a90e650a9d065c29909120a5ca7d82931ec20a45ed7028e1ec20a347b0828b41970a28588c281912c0a00d6b82b13d840b000a7d803bc) (_V 19 0x101c08bc17082a902e10a9c17082a451aa0a0c912029a08ec0a6462b02960afc0a0862b028f18ac0a3023b028a258b0a2070042802e770ac4c5602c00b840af92c582bd)))) (_E (_v 14) 6 (_V 16 0x3168287022f05c20ab817082a902e10a9c0f902990e1e0a5c284029418ac0a380f9028a0f610a24056828126430a001ea42b1a1000af87b082bd) (_V 15 0x9438287062f11460ab845182a908a30a9c4ca82830f610a686c3429992134a040a386c3428a040e0a058da02801ac40ac424802be))))))))))))))))))) (_E (_v 10) 20 (_E (_v 7) 5 (_E (_v 0) 0 (_V 13 0x1070506040303190612020d020b030a0508010103340a330232) (_E (_v 14) 1 (_V 16 0x3168287022f0e1e0a1017082a902e10a9c170829d03e40a64284029418ac0a380f9028a0f610a240568281a1000ad4ba7c2b406750ac47b082b0) (_V 14 0x10705060304070303190613020d020b030a0508010160350a330232))) (_J 28 (_J 44 (_V 4 0x12c010902330131) (_J 44 (_Z 49 44) (_J 44 (_V 17 0x2a160a1c1724286062f1ac40ab045182a908a30a9c451829d163a0a706b102994a040a38284028d0a100a2c53ec28909160a0549ac28029f60acc28402b2) (_J 44 (_V 17 0x2a160a1c1724286062f526b0ab045182a908a30a9c451829d163a0a706b102994a040a38284028d0a100a2c6b1028a14fb0a24245828129f60acc28402b2) (_J 45 (_V 4 0x12d010902330131) (_J 45 (_Z 49 45) (_J 45 (_V 17 0x2a160a1c1724286062f1ac40ab445182ac11460aa4228c2a7163a0a706b102994a040a38284028d0a100a2c53ec28909160a058ec428029f60acc28402b2) (_J 45 (_V 17 0x2a160a1c1724286062f63b10ab445182ac11460aa4228c2a7163a0a706b102994a040a38284028d0a100a2c6b1028a14fb0a24245828129f60acc28402b2) (_V 17 0x2a160a1c1724286062f11460ab445182a908a30a9c58e829c1ac40a65281028e0a100a34284028b1ac40a2853ec28909160a058ec428029f60acc28402b2))))))))) (_J 44 (_V 4 0x12c010902330131) (_J 44 (_Z 49 44) (_J 44 (_Z 28 44) (_J 44 (_Z 52 53) (_E (_v 14) 1 (_V 16 0x316828707a90a1808bc17082ac05c20aa40b842a703e40ad00f902990e1e0a5c284029418ac0a383d84289015a0a04990c280a1000ad47b082b3) (_V 17 0x4d230a1cb2702860a2f1cca0ab024482841cca0aa439942a741970ad1065c29929f60a4ded7028e1ec20a347b0828b16230a0668f8280029f600ed47b082b2)))))))) (_J 28 (_E (_v 4) 10 (_J 44 (_V 8 0x92c05040503011b05190612050a0231) (_J 44 (_Z 49 44) (_J 44 (_V 14 0x3cec028754820a1858bee2cc2ac3f560aa47eac2a70113fe0e0cfd5829d06d10a6ee2cc29991da0a48043d9038e7ab00a075e902b3) (_J 44 (_E (_v 14) 1 (_V 11 0x134011801160214010c020920350133013202310430) (_V 15 0x1bbb0a1c23b0286022f0da20a1017082a902e10a9cf42028305c20a744d1429914b20a4c62b028e13450a2842ec281014b200ed47b082b3)) (_V 17 0x191b0a1c08bc17082ac05c20aa40b842a724e60a0c23b029907b90a5862b028e07b90a3023b028a12120a24386c281213b0acc1ee42b209260ac490902b0))))) (_E (_v 14) 1 (_J 44 (_V 8 0x92c05040503011b05190612050a0231) (_J 44 (_Z 49 44) (_J 44 (_E (_v 7) 5 (_V 15 0x13bde0e1828bfe9f42ac1cca0aa439942a71cca0a7404f67839c3a8f0a6fe9f4299b1860a48dc002827b5c0a380611803887b840acc0c23003b5) (_V 17 0x2c38287022f05c20aa40b842a705c20a744d3829c02980a58476029418ac0a380a6028c15dd0a2438049194280011d800ed00a602b20cf10ac4aee82b5)) (_J 44 (_V 15 0x6930a1808bcc8642ac05c20aa40b842a705c20a7476b829c08760a6847602940b000a0862b028e02590a240476003b418b40acc12c82b0) (_E (_v 21) 5 (_J 45 (_V 14 0x28bc0fcfa03ad1cca0ab004f6783841cca0aa439942a77fd70a6c0953943990251360e48dc002827b5c0a3809539438a7b840acf4c482b1) (_J 45 (_Z 49 45) (_J 45 (_V 8 0x52d0928011b05190612040002311235) (_J 45 (_V 15 0x12f28230ab40b842ac02e10aa43cec2a803010a0c22c429a04760a6416002820c560a3811d828a04760a2431682b308ec0ac0855c2b5) (_E (_v 10) 21 (_V 16 0x11d8286012f02e10ab40b842a902140aa07f0c29c04760a6416002820c560a3822c428d08b10a2c11d828a23ad0a00542c2b308b10ad81c242b5) (_V 17 0x12f02e10ab40b842a91fc30a700d4429b0c5a0a5858c029405800a08315828e0c5a0a3028a428911040a00058c003b40c550ac451482b00c5a0ad80b842b5)))))) (_V 16 0x5800a1c11d8286012f02e10ab00b842a90c580a9c270c29c01450a5823b02940c560a38051428c0a410a023b002b4153301450ac8573c2b5)))))) (_J 44 (_V 8 0x92c05040503011b05190612050a0231) (_J 44 (_Z 49 44) (_J 44 (_E (_v 7) 10 (_V 16 0xf708287c33e0a1828bed7e42ac1cca0aa439942a71cca0a751a5829c20810a6ed7e429990b60a4ded7028ed7a40a201b08281090b600ed006bd203b5) (_E (_v 14) 2 (_V 16 0x3168287022f03e40ab017082a902e10a9c170829d0e1e0a700f902990a100a5062b028e0f610a24056828120810a0019d42b1a1000ad87b082b5) (_E (_v 7) 16 (_E (_v 0) 0 (_V 9 0x706052c011b051906130908053812376036) (_V 15 0x6f2a0a1cc628286122f6fe90ab0cf482a919e90a9ccf4829d7f0e0a703d8429b6fe90a6406d8293de0c0a3830a8281d7a40ae06d802b6)) (_E (_v 14) 3 (_V 16 0x3168287022f03e40ab017082a902e10a9c170829d0e1e0a700f902990a100a5062b028e0f610a24056828120810a0019d42b1a1000ae07b082b7) (_E (_v 7) 21 (_V 16 0xf708287c33e0a1828bed7e42ac1cca0aa439942a71cca0a751a5829c20810a6ed7e429990b60a4ded7028ed7a40a201b0828101af480ee4242d803b8) (_E (_v 14) 4 (_V 16 0x3168287022f03e40ab017082a902e10a9c170829d0e1e0a700f902990a100a5062b028e0f610a24056828120810a0019d42b1a1000ae87b082b9) (_V 15 0x6f2a0a1cc628286122f6fe90ab0cf482a919e90a9ccf4829d7f0e0a703d8429b6fe90a6406d8293de0c0a3830a8281d7a40a006d802ba))))))) (_J 44 (_E (_v 7) 10 (_E (_v 19) (-22) (_E (_v 12) 20 (_V 15 0x107050603040703031906130211020d020b030a05080101603404380a36) (_V 18 0x40739fb0a1808bc41f42ac05c20aa40b842a768b20a0c170829d2a0a0a6823b029918ac0a582bf028218ac0a3c62b028c08ec0a28c43c28831580ae188782b6)) (_V 16 0x316828708ec0a1808bc8c382ac05c20aa40b842a705c20a90052829c03350a68336c29907de0a4c62b028e0cdb0a2805682817de00ad02e102b7)) (_E (_v 14) 2 (_V 16 0x3168287022f20810ab017082a902e10a9c170829d0e1e0a700f902990a100a5062b028e03e40a283d84289015a0a0419d42b1a1000adc7b082b6) (_E (_v 7) 15 (_V 10 0x30601040503011a01190213010a030806382037) (_E (_v 14) 3 (_V 16 0x3168287022f20810ab017082a902e10a9c170829d0e1e0a700f902990a100a5062b028e03e40a283d84289015a0a0419d42b1a1000ae47b082b8) (_V 15 0x94382871ac40a1818bd48882ac11460aa4228c2a7132a0a0c451829d0f610a686c3429992134a040a386c3428a040e0a0424802b9))))) (_J 45 (_V 14 0x28bc0fcfa03ad1cca0ab004f6783841cca0aa439942a77fd70a6c0953943990251360e48dc002827b5c0a3809539438a7b840acf4c482b1) (_J 45 (_Z 49 45) (_J 45 (_E (_v 7) 10 (_V 16 0x31682872f1c0a1808bca89c2ad05c20ab017082a902e10a9c387829c07a70a6ca89c29923da0a4c62b028e357e0a200568281023da00ed1abf02b5) (_E (_v 14) 2 (_V 16 0x3168287022f03e40ab417082ac05c20aa40b842a70e1e0a700f902990a100a5062b028e0f610a24056828126430a0019d42b1a1000ad87b082b5) (_E (_v 7) 15 (_V 16 0x31682872f1c0a1808bca89c2ad05c20ab017082a902e10a9c387829c07a70a6ca89c29923da0a4c62b028e357e0a2005682816afc0adc08f6803b6) (_E (_v 14) 3 (_V 16 0x3168287022f03e40ab417082ac05c20aa40b842a70e1e0a700f902990a100a5062b028e0f610a24056828126430a0019d42b1a1000ae07b082b7) (_E (_v 7) 21 (_V 16 0x31682872f1c0a1808bca89c2ad05c20ab017082a902e10a9c387829c07a70a6ca89c29923da0a4c62b028e357e0a2005682816afc0ae408f6803b8) (_E (_v 14) 4 (_V 16 0x3168287022f03e40ab417082ac05c20aa40b842a70e1e0a700f902990a100a5062b028e0f610a24056828126430a0019d42b1a1000ae87b082b9) (_E (_v 7) 26 (_V 16 0x31682872f1c0a1808bca89c2ad05c20ab017082a902e10a9c387829c07a70a6ca89c29923da0a4c62b028e357e0a2005682816afc0aec08f6803ba) (_V 15 0x94382870fd90a1818bc93502ad11460ab045182a908a30a9ca96829c05080a6c93502994a040a3b6c24103828159a10a0006d82bb)))))))) (_J 45 (_V 15 0x94382871ac40a1818bd8da02ad11460ab045182a908a30a9c4ca82830f610a686c3429992134a040a386c3428a040e0a0424802b4) (_E (_v 7) 10 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a2005682810427600ed31b402b5) (_E (_v 14) 2 (_V 16 0x3168287022f05c20ab417082a902e10a9c387829c03e40a64284029418ac0a380f9028a0f610a24056828126430a0019d42b1a1000ad87b082b5) (_E (_v 7) 15 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a200568281c6d00adc109d803b6) (_E (_v 14) 3 (_V 16 0x3168287022f05c20ab417082a902e10a9c387829c03e40a64284029418ac0a380f9028a0f610a24056828126430a0019d42b1a1000ae07b082b7) (_E (_v 7) 20 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a200568281c6d00ae4109d803b8) (_E (_v 10) 84 (_E (_v 7) 21 (_V 18 0x646c28739500a1808bc17082ad05c20aa40b842a724e60a0ca89c29942760a4c62b028e19820a34660828b2a270a28c1902880e1b0a0583202bb19820ae8109d803b8) (_V 17 0x2a160a1c1724286062f11460ab445182a908a30a9c58e829c1ac40a65281028e0a100a34284028b1ac40a2853ec28909160a058ec428029f60aec28402ba)) (_E (_v 14) 4 (_E (_v 10) 85 (_E (_v 4) 42 (_V 17 0x191b0a1c08bc17082ad05c20aa40b842a724e60a0c23b029907b90a5862b028e07b90a3023b028a12120a24386c28109260ac484ec2bd07b90ae890902b9) (_V 17 0x11d80a1810bc2e102ad0b840aa417082a77f0c0a702b3c2990e120a50580028231580a386eec28d1bbb0a2c2b3c28a80a20a01348c2bd1bbb0af384802bb)) (_V 17 0x22f05c20ab417082a902e10a9cfe1829c06a20a6c62d02962c600a502c0028218ac0a3862d028c11710a247c9c28015c90ac462d02bc02c6000eec8b882b9)) (_E (_v 7) 26 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a200568281c6d00af0109d803bb) (_E (_v 14) 5 (_V 16 0x3168287022f05c20ab417082a902e10a9c387829c03e40a64284029418ac0a380f9028a0f610a24056828126430a0019d42b1a1000af47b082bc) (_E (_v 7) 31 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a200568281c6d00af8109d803bd) (_E (_v 14) 6 (_V 16 0x3168287022f05c20ab417082a902e10a9c387829c03e40a64284029418ac0a380f9028a0f610a24056828126430a0019d42b1a1000afc7b082be) (_E (_v 7) 36 (_V 16 0x31682876c540a1808bc17082ad05c20aa40b842a78aee0a0c990c29a2a270a6509d829318ac0a38a89c28a63680a200568281c6d00b00109d803bf) (_E (_v 14) 7 (_V 16 0x3168287022f05c20ab417082a902e10a9c387829c03e40a64284029418ac0a380f9028a0f610a24056828126430a0019d42b1a1000b047b082c0) (_V 15 0xde540a1e35b8286242f67a40ab59e902a933d20a9c265429b3f870a6ad5e0299036c0a4c06f06038eb5780a2861502810241460e00db002c1)))))))))))))))))))))))) (_E (_v 7) 5 (_J 44 (_V 8 0x92c050405030533011b051906120231) (_J 44 (_Z 49 44) (_J 44 (_Z 28 44) (_J 44 (_Z 51 53) (_E (_v 0) 0 (_V 8 0x7060533011b05190612090805351234) (_V 15 0x4a1c0a1cb7402860c2f228c0ab08a302a911460a9cee282b303010a6c54b429a3b8a0a66502028e01b60a242070281c1600ad40db02b0)))))) (_J 44 (_V 4 0x12c010902340131) (_J 44 (_Z 49 44) (_J 44 (_Z 28 44) (_J 44 (_Z 51 53) (_E (_v 14) 1 (_V 18 0x8bc17082ac05c20aa40b842a7212a0a7084a82983f860a5c62d0296542c0a502c0028218ac0a3862d028c4d230a2501442800542c00ed669182b418b40ac812c42b1) (_E (_v 7) 10 (_V 16 0x1ee10287020f900e1850bce6502ac39940aa473282a701a5860ecd15dc29b234b0a680696183990182c00e4fdae028e0241460e203610281182c000ed4120a303b6) (_E (_v 2) 0 (_E (_v 14) 2 (_V 16 0x3168287022f05c20ab017082a902e10a9c0f902b303e40a64284029418ac0a383d84289015a0a04990c28006750ac684002b80e1e0adc7b082b6) (_E (_v 7) 15 (_V 16 0x31682872f1c0a1808bc17082ac05c20aa40b842a72a270acc1e9c29b2a270a648f6829318ac0a38d5f8288015a0a05abf02b9023da00ee038782b7) (_E (_v 14) 3 (_V 16 0x3168287022f05c20ab017082a902e10a9c0f902b303e40a64284029418ac0a383d84289015a0a04990c28006750ac684002ba1ec20ae438782b7) (_E (_v 7) 21 (_V 16 0x31682872f1c0a1808bc17082ac05c20aa40b842a72a270acc1e9c29b2a270a648f6829318ac0a38d5f8288015a0a05abf02bb023da00ee838782b7) (_E (_v 14) 4 (_V 16 0x3168287022f05c20ab017082a902e10a9c0f902b303e40a64284029418ac0a383d84289015a0a04990c28006750ac684002bc1ec20aec38782b7) (_E (_v 7) 26 (_V 16 0x31682872f1c0a1808bc17082ac05c20aa40b842a72a270acc1e9c29b2a270a648f6829318ac0a38d5f8288015a0a05abf02bd023da00ef038782b7) (_V 15 0x94382870fd90a1818bc45182ac11460aa4228c2a724d40acc142029b24d40a65281028edb09040e0a05668428001b60af4a9682b7))))))) (_E (_v 7) 11 (_E (_v 21) 11 (_E (_v 19) (-21) (_V 8 0x12c02280125011a0100023a04390437) (_E (_v 22) (-1) (_V 16 0xb84286012f02e10ab031682ab02e10aa411d82b308b10a6811d829905800a08315828e01950a2463a028018b40aec0b842b903010adc0ca82b6) (_E (_v 12) 20 (_V 14 0x10705280333031906130211020d020b010102006035043c0a390437) (_V 18 0x20704760a1804bc0b842a911550aa00b842a404760acc489029a04760a643158296057e0a08315828f0c560a30831828018ac0af017082ba258b0ae4a3542b7)))) (_V 7 0x106010401270108023902380137)) (_E (_v 14) 2 (_V 16 0x3168287022f05c20ab01ea428405c20aa40b842a703e40acc0f9029906750a5c284029418ac0a383d84289015a0a04b7b0280a1000ae47b082b8) (_E (_v 7) 16 (_V 10 0x30601040133011a011902130308063a20390537) (_E (_v 14) 3 (_V 16 0x3168287022f05c20ab01ea428405c20aa40b842a703e40acc0f9029906750a5c284029418ac0a383d84289015a0a04b7b0280a1000aec7b082ba) (_E (_v 7) 21 (_V 10 0x30601040133011a011902130308063c203b0537) (_E (_v 14) 4 (_V 16 0x3168287022f05c20ab01ea428405c20aa40b842a703e40acc0f9029906750a5c284029418ac0a383d84289015a0a04b7b0280a1000af47b082bc) (_V 15 0x94382871ac40a1818bc45182ac11460aa4228c2a71b0d0acc3d8429a1b0d0a66484d281028e040e0a058da028009200af44ca82b7))))))))))))))))))) (_V 12 0x37950287bb7e0a1890bd9e902a9265f0a6cfe1c29a01456a0e65221029201bc180e3b771828a18540a04079498380))))) 48 ⟨⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,⟨rr9,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,rr11⟩,⟨rr12,rr14.1⟩⟩,⟨⟨rr14.2,rr15⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22.1⟩⟩,⟨⟨rr22.2,rr23⟩,⟨rr24.1,⟨rr24.2,rr25⟩⟩⟩⟩,⟨⟨⟨rr26,rr27⟩,⟨rr29,rr31.1⟩⟩,⟨⟨rr31.2,rr33⟩,⟨rr34,⟨rr35.1,rr35.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr36.1,rr36.2.1⟩,⟨rr36.2.2,rr37.1⟩⟩,⟨⟨rr37.2,rr38⟩,⟨rr39.1,⟨rr39.2,rr40⟩⟩⟩⟩,⟨⟨⟨rr41,rr42⟩,⟨rr43,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x171
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (mid:Middle69 i v k r e w g a)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (tw4:(e-u)%4 ≤ 1) :
 0 ≤ (10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(g-g%16)+(6537)*(if 0<g then e else 0)+(2807)*ht := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p => msm g0 p.1 p.2
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr14:2*(u-z/2) ≤ k-r+w ∧ k-r+w ≤ 2*(u-z/2) := by clear * - ord zd;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*((u-z/2)/2)-(u-z/2) ≤ D := by clear * - lo zd;omega
  have rr17:2*((u-z/2)/2) ≤ (u-z/2) ∧ (u-z/2) ≤ 2*((u-z/2)/2)+1 := by clear * - ii zd;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 2*D ∨ k-r+w ≤ 2*D := by clear * - zl;omega
  have rr26:v ≤ 0 ∨ k ≤ 1-2*w ∧ 1-2*w ≤ k ∨ 2+r-2*w ≤ 2*k := by clear * - mt ii iv;omega
  have rr27:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w := by clear * - mz;omega
  have rr28:2*w ≤ r+2*i ∨ w+e ≤ r+g+i := by clear * - sp;omega
  have rr29:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr30:4*((e-(u-z/2))/4) ≤ e-(u-z/2) ∧ e-(u-z/2) ≤ 4*((e-(u-z/2))/4)+1 := by clear * - tw4 zd;omega
  have rr31:-2 ≤ ht := by clear * - hl;omega
  have rr32:4*((u-z/2)/4) ≤ (u-z/2) ∧ (u-z/2) ≤ 4*((u-z/2)/4)+3 := by clear * - ii zd;omega
  have rr33:1+4*((u-z/2)/4) ≤ (u-z/2) ∨ -1 ≤ ht := by clear * - h1 zd;omega
  have rr35:1+4*((u-z/2)/4) ≤ (u-z/2) ∨ 0 ≤ ht := by clear * - h0 g0 zd;omega
  have rr36:(u-z/2) ≤ 4*((u-z/2)/4)+2 ∨ -1 ≤ ht := by clear * - hh3 g0 zd;omega
  have rr37:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*0+(2807)*ht ≤ 0 := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 13 (_B 11 (_B 10 (_L (u)) (_L (z/2))) (_B 12 (_L (D)) (_L ((u-z/2)/2)))) (_B 15 (_B 14 (_L (g)) (_L (g/16))) (_B 16 (_L ((e-(u-z/2))/4)) (_B 17 (_L (ht)) (_L ((u-z/2)/4))))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_a (_v 0) (_v 2)) (_n 1)))))) (_B 8 (_B 6 (_L (_le (_n 0) (_v 3))) (_B 7 (_L (_le (_v 3) (_n 1))) (_L (_le (_n 0) (_v 4))))) (_B 9 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_B 10 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_B 13 (_L (_le (_n 0) (_v 8))) (_L (_le (_m 2 (_s (_v 9) (_v 10))) (_a (_s (_v 5) (_v 4)) (_v 6)))))) (_B 15 (_L (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 2 (_s (_v 9) (_v 10))))) (_B 16 (_L (_le (_g (_n 1)) (_v 11))) (_L (_le (_s (_m 2 (_v 12)) (_s (_v 9) (_v 10))) (_v 11)))))) (_B 20 (_B 18 (_L (_le (_m 2 (_v 12)) (_s (_v 9) (_v 10)))) (_B 19 (_L (_le (_s (_v 9) (_v 10)) (_a (_m 2 (_v 12)) (_n 1)))) (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 13))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))))) (_B 21 (_L (_le (_n 0) (_v 13))) (_B 22 (_L (_le (_v 13) (_n 0))) (_L (_le (_v 6) (_a (_v 4) (_v 0))))))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0))))) (_B 25 (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 2 (_v 11))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 2 (_v 11))))) (_L (_al (_le (_v 2) (_n 0)) (_al (_bo (_le (_v 5) (_s (_n 1) (_m 2 (_v 6)))) (_le (_s (_n 1) (_m 2 (_v 6))) (_v 5))) (_le (_s (_a (_n 2) (_v 4)) (_m 2 (_v 6))) (_m 2 (_v 5)))))))) (_B 27 (_L (_al (_le (_v 4) (_n 0)) (_al (_le (_n 2) (_v 4)) (_al (_le (_v 6) (_n 0)) (_le (_n 2) (_v 6)))))) (_B 28 (_L (_al (_le (_m 2 (_v 6)) (_a (_v 4) (_m 2 (_v 0)))) (_le (_a (_v 6) (_v 3)) (_a (_a (_v 4) (_v 13)) (_v 0))))) (_L (_le (_m 16 (_v 14)) (_v 13)))))) (_B 32 (_B 30 (_L (_le (_v 13) (_a (_m 16 (_v 14)) (_n 8)))) (_B 31 (_L (_le (_m 4 (_v 15)) (_s (_v 3) (_s (_v 9) (_v 10))))) (_L (_le (_s (_v 3) (_s (_v 9) (_v 10))) (_a (_m 4 (_v 15)) (_n 1)))))) (_B 33 (_L (_le (_g (_n 2)) (_v 16))) (_B 34 (_L (_le (_m 4 (_v 17)) (_s (_v 9) (_v 10)))) (_L (_le (_s (_v 9) (_v 10)) (_a (_m 4 (_v 17)) (_n 3)))))))) (_B 41 (_B 38 (_B 36 (_L (_al (_le (_a (_n 1) (_m 4 (_v 17))) (_s (_v 9) (_v 10))) (_le (_g (_n 1)) (_v 16)))) (_B 37 (_L (_al (_le (_a (_n 1) (_m 4 (_v 17))) (_s (_v 9) (_v 10))) (_le (_n 0) (_v 16)))) (_L (_al (_le (_s (_v 9) (_v 10)) (_a (_m 4 (_v 17)) (_n 2))) (_le (_g (_n 1)) (_v 16)))))) (_B 39 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-2284) (_v 1))) (_m (-7241) (_v 2))) (_m 2794 (_v 5))) (_m 3303 (_v 4))) (_m (-4907) (_v 3))) (_m (-2284) (_v 6))) (_m (-1622) (_v 13))) (_m 571 (_m 2 (_v 11)))) (_m 1096 (_m 16 (_v 14)))) (_m 6537 (_n 0))) (_m 2807 (_v 16))) (_n 0))) (_B 40 (_L _0) (_L _0)))) (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 45 (_L _0) (_B 46 (_L _0) (_L _0))))))) (_J 35 (_J 37 (_E (_v 14) (-1) (_V 3 0x11d01141027) (_E (_v 7) (-1) (_V 4 0x1070106010a0228) (_J 27 (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a80575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a082a042b) (_E (_v 15) 0 (_V 17 0x1c490a241098af702a02b7d0a7c23b02980e520a541d9c28205830a4d88bc2921b590a38160c28c212f0a2d0088280c45e0aa80448003a7adf40ab109782ab) (_V 15 0x38920a2484bc288018b780e1820995ee02a0f2200a78476029825ba0a503b382822c350a4de44028e2c350a317c542800224000e9c0f22003ac))) (_V 14 0x4f5828939810a18160c284032620e50a801ac429813020a541bb82821fc70a4e69682924d2d0a38e1782800134b40eab36002a7)) (_E (_v 17) (-1) (_V 4 0x1250111022a042b) (_J 26 (_V 7 0x123011e011a010b04290228042b) (_J 26 (_J 23 (_V 14 0x4cac2860126115e0a8c2bdc2a009eb0a6c379829a023b0a60712429706560a5423b028208af0a34295c28044800a9d15e02ab) (_E (_v 7) 0 (_V 4 0x106011a010a022d) (_V 16 0x7124284012616040a8c2bdc2a004a60a7808ec29813d60ab0195829508ec0a0822bc28d17d10a2ce9d828012980aa512002a72fa20ab560402ab))) (_J 26 (_J 23 (_V 16 0x49858102a30af70a80129829e13d60a6808ec2981c490a5c195829508ec0a0822bc28d17d10a2c78b428012980aa4be882a844800a9d60402ab) (_E (_v 7) 0 (_V 4 0x1060117010a022d) (_V 16 0x7124284012616040a8c2bdc2a004a60a784f5829a023b0a60195829508ec0a0822bc28d17d10a2ce9d828012980aa512002a72fa20ab560402ab))) (_V 14 0x4cac2861c490a10049845782a30af70a805f4429b1bcc0a6808ec29806560a5423b028208af0a342b5028044800a9d15e02ab))))))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a80692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 26 (_E (_v 12) (-1) (_J 19 (_V 10 0x10801040103021a021401130412020e010c082a) (_V 5 0x11a01130412020e082a)) (_E (_v 17) (-1) (_V 4 0x1250111042b022a) (_V 7 0x123011e011a010b04290228042b))) (_J 26 (_J 23 (_E (_v 15) 0 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 1 (_E (_v 17) (-1) (_V 17 0x1c490a250088288042601d1230e94af702a0abc10a7dc7c829407670a09169429311d80a3e4ac428e45a50a317c5428a0112000e9c1d12303adbe2a0ab00abc103aa) (_V 4 0x1230112042d022b)) (_V 16 0x13d60a240c9883942a019ba0a7c1ac429805830a5c4c0829506ee0a0868d02923d0e1fc70a2ccb6c280cd800a9cfe382ac34680aad9ba02aa)) (_V 15 0x13d60a240c9883942a039810a7c1ac429805830a5c4c0829506ee0a087f1c293b9170a48ff2c28e32db0a0336002a701722e0eaf98102aa)) (_E (_v 7) 0 (_V 4 0x106011a010a022c) (_V 15 0x5450a1804982bdc2a009eb0a6c712429706560a5423b0282115e0a4411d82900aea0a34379828b0a570a0112002a71bcc0ab0aea02ab))) (_V 14 0x4f5828825030a1804982bdc2a011d80a780fec29a1c490a5c195829508ec0a0811d828f08ec0a38295c28044800a9d1d802aa)) (_E (_v 15) 0 (_E (_v 17) (-1) (_V 5 0x1050125011f042c042b) (_V 14 0x4cac2861c490a10049869282a30af70a805f4429a023b0a604f582aa06560a5423b02820d250a34e9d828044800a9da4a02ac)) (_J 19 (_V 15 0x38920a2484bc2880167c80e1820995ee02a0ce700a7896e82940ece0a08b0d429323b00a3d9ce028e2c350a317c542800224000e9c0ce7003ab) (_V 14 0x1726c2861c490a1004982bdc2a049700a784f582aa06560a5423b028217d10a4c11d828f24b80a38e9d828044800a9c0497003ab)))) (_J 26 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 10 0x106011a021401130212010e010c010a022b042a) (_E (_v 15) 0 (_E (_v 17) (-1) (_V 5 0x1050125011f042d042c) (_V 4 0x1230112042d022a)) (_V 15 0x38920a2484bc2880167c80e1820995ee02a0ce700a7896e82940ece0a08b0d429323b00a3d9ce028e2c350a317c542800224000e9c0ce7003ac))) (_J 25 (_V 14 0x4cac28601260af70a804f5829a1c490a6408ec29806560a5423b028217d10a4d13e8292227d0a3878b428044800a9e27d02aa) (_J 25 (_V 14 0x4cac2861c490a1004982bdc2a013d60a6408ec29806560a5423b02822ba70a4db29829236530a38e9d828044800a9f65302aa) (_V 14 0x4cac2861c490a1004982bdc2a013d60a685f44299023b0a60195829508ec0a0913e8292227d0a38e9d828044800a9e27d02aa)))) (_E (_v 17) (-1) (_V 4 0x1250111042b022a) (_J 23 (_V 16 0x4987bc02a30af70a80129829e13d60a6808ec2981c490a5c195829508ec0a08349428d17d10a2c78b428012980aa4be882a844800a9def002ab) (_V 14 0x4cac2861c490a10049869282a30af70a804f5829a023b0a605f4429706560a5423b02820d250a34e9d828044800a9da4a02ab)))) (_E (_v 7) 0 (_V 7 0x10602040203011b021a010a022a) (_J 23 (_E (_v 15) 0 (_V 15 0x6570a24089857b82a01b380a7c5f5829b1b050a6811d82981f360a5c32b02950b810a08367028d0b1e0a2e24002a76ce00aac58f02aa) (_V 14 0x5f4428959f20a18089857b82a0339c0a789ac82831fc70a6832b029508ec0a3c673828e05f90a041afc28089000a9f39c02ab)) (_Z 43 26)))))))) (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a80575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a082a042b) (_J 25 (_E (_v 15) 0 (_V 16 0x4f58289032620e50a8066e829f05830a641ac429813020a541bb828234f80a48367c28e1fc70a2ccb6c28069f00aab36002a766e80ab0fe382ab) (_V 15 0x38920a2484bc288018b780e1820995ee02a0f2200a78476029825ba0a503b382822c350a4de44028e2c350a317c542800224000e9c0f22003ac)) (_J 25 (_J 23 (_V 13 0x1c850a2450b4286052636d30a80367c2990b270a606d642971fae0a54405c2824baa0a2d775c2800156800e9e5d502ab) (_E (_v 15) 0 (_V 15 0x1c490a241098af702a04cac0a7c9ac82ac08ec0a6084bc2ad19580a541d9c282c5bc0a48f22028e40220a00062de03aa0112000e9c04cac03ae) (_V 14 0x7124289c5bc0a181098af702a079100a789ac82ac08ec0a6084bc2ad19580a541d9c2823c880a3900882800112000e9c0791003ae))) (_V 14 0x4f5828939810a18160c284032620e50a807f1c29906b10a604c0829506ee0a0a69682924d2d0a38e1782800134b40eab36002a7)))) (_V 14 0x4f5828939810a18160c284032620e50a801ac429813020a541bb82821fc70a4e69682924d2d0a38e1782800134b40eab36002a7)) (_E (_v 17) (-1) (_V 4 0x1250111022a042b) (_J 23 (_V 16 0x49858102a30af70a80129829e13d60a6c08ec2981c490a5c68b029508ec0a0822bc28d03fb0a2c295c28012980aa41fd82a844800a9d60402ab) (_E (_v 7) 0 (_V 4 0x1060117010a022d) (_V 16 0x7124284012616040a8c2bdc2a004a60a7808ec29813d60ab0195829508ec0a0822bc28d17d10a2ce9d828012980aa512002a72fa20ab560402ab)))))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a80692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 23 (_E (_v 15) 0 (_E (_v 12) (-1) (_J 19 (_J 26 (_V 10 0x10801040103021a021401130412020e010c082b) (_J 26 (_E (_v 17) (-1) (_V 5 0x1050125011f042c042a) (_V 4 0x1230112042c022b)) (_J 26 (_E (_v 7) 1 (_E (_v 17) (-1) (_V 11 0x325011f011a02140113010e010c010a0c2d022c042a) (_V 4 0x1230112042d022b)) (_V 15 0xd3d0a240c9883942a00c880a7c4f2c29a1fe70a5c4c082950d870a08358828f06440a34b3e428b400d0a0336002a759f20ab0c8802aa)) (_V 15 0x17d10a24089857b82a026560a7c9ac82831fc70a6811d82980cac0a55441829215580a3817e428106bf0a0224002a7a20c0aae65602aa)))) (_V 15 0x13d60a240c9883942a039810a7c1ac429805830a5c4c0829506ee0a087f1c293b9170a48ff2c28e32db0a0336002a701722e0eaf98102aa)) (_E (_v 17) (-1) (_V 4 0x1250111042c022b) (_V 16 0x4987bc02a30af70a80129829e13d60a6c08ec2981c490a5c68b029508ec0a08349428d03fb0a2c295c28012980aa41fd82a844800a9def002ac))) (_V 15 0x13d60a20842028601260af70a80476029e1c490a5c195829508ec0a0811d828f08ec0a380fec28b0a570a001fd82a844800a9d1d802aa)) (_E (_v 15) 0 (_E (_v 17) (-1) (_V 5 0x1050125011f042c042b) (_V 14 0x4cac2861c490a10049869282a30af70a8008ec29813d60aa85f4429706560a5423b02820d250a34e9d828044800a9da4a02ac)) (_J 19 (_V 15 0x38920a2484bc2880167c80e1820995ee02a0ce700a7896e82940ece0a08b0d429323b00a3d9ce028e2c350a317c542800224000e9c0ce7003ab) (_V 14 0x1726c2861c490a1004982bdc2a049700a784f582aa06560a5423b028217d10a4c11d828f24b80a38e9d828044800a9c0497003ab))))))))) (_E (_v 14) (-1) (_V 3 0x11d01141027) (_E (_v 7) (-1) (_V 4 0x1070106010a0228) (_J 27 (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a94575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_V 15 0x38920a2484bc28899580a1820995ee02a511d80a6096e82940ece0a08b0d4293f2200a49e44028e2c350a317c542800224000e9c0791003aa) (_V 14 0x4f5828939810a180c9883942a506b10a60160c29713020a541bb82821fc70a4e69682924d2d0a38cb6c280cd800a9c04d2d03aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 15 0x5450a1804982bdc2a5115e0a8c27ac29b023b0a60712429706560a5423b028208af0a34379828b0a570a006f302a844800a9d15e02ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_V 13 0x8af0a24204828615d60a10089857b82a504760a60367c2aa0cac0a5424a42821e440a2d034828089000a9cf2202ab)))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a94692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a042b082a) (_V 15 0x4f5828919ba0a180c9883942a506b10a60160c29713020a541bb82827a123d0e1fc70a2ccb6c280cd800a9cfe382abf42a)) (_V 14 0x4f5828939810a180c9883942a506b10a60160c29713020a541bb82821fc70a4dfe582923fcb0a38cb6c280cd800a9ffcb02aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 15 0x5450a1804982bdc2a51a4a0a8c27ac29b023b0a60712429706560a5423b02820d250a34379828b0a570a006f302a844800a9da4a02ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_J 25 (_V 13 0x5750a24191028601260af70a9419d429903770aa8195829503770a0811d828f0ce70a2c4d0c28044800a9c67382ab) (_J 25 (_E (_v 15) 0 (_V 15 0x1e260a245354284052636d30a94714829f08bc0a642c9c2981fae0a5439d82820e290a350e1428b6f6a0a00055a003a771480ab61c282ab) (_V 14 0x7124289b3e40a181098af702a567380a789ac82ac212f0aa8656029507670a08476028f339c0a3900882800112000e9c0673803ad)) (_V 13 0x3d90a18e248284022615ee0a94349429904760a609eb02aa0cac0a544760282227d0a2dd3b028089000a9d13e82ab))))))) (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a94575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_V 15 0x38920a2484bc28899580a1820995ee02a511d80a6096e82940ece0a08b0d4293f2200a49e44028e2c350a317c542800224000e9c0791003aa) (_V 14 0x4f5828939810a180c9883942a506b10a60160c29713020a541bb82821fc70a4e69682924d2d0a38cb6c280cd800a9c04d2d03aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 16 0x4982bdc2a516040a8c129829e13d60a6c08ec2981c490a5c68b029508ec0a0822bc28d03fb0a2c295c28012980aa41fd82a844800a9d60402ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_V 13 0x8af0a24204828615d60a10089857b82a504760a60367c2aa0cac0a5424a42821e440a2d034828089000a9cf2202ab)))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a94692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a042b082a) (_V 15 0x4f5828919ba0a180c9883942a506b10a60160c29713020a541bb82827a123d0e1fc70a2ccb6c280cd800a9cfe382abf42a)) (_V 14 0x4f5828939810a180c9883942a506b10a60160c29713020a541bb82821fc70a4dfe582923fcb0a38cb6c280cd800a9ffcb02aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 16 0x4982bdc2a51ef00a8c129829e13d60a6c08ec2981c490a5c68b029508ec0a08349428d03fb0a2c295c28012980aa41fd82a844800a9def002ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_J 25 (_V 13 0x5750a24191028601260af70a9419d429903770aa8195829503770a0811d828f0ce70a2c4d0c28044800a9c67382ab) (_J 25 (_E (_v 15) 0 (_V 15 0x1e260a245354284052636d30a94714829f08bc0a642c9c2981fae0a5439d82820e290a350e1428b6f6a0a00055a003a771480ab61c282ab) (_V 14 0x7124289b3e40a181098af702a567380a789ac82ac212f0aa8656029507670a08476028f339c0a3900882800112000e9c0673803ad)) (_V 13 0x3d90a18e248284022615ee0a94349429904760a609eb02aa0cac0a544760282227d0a2dd3b028089000a9d13e82ab))))))))))) (_J 36 (_E (_v 14) (-1) (_V 3 0x11d01141027) (_E (_v 7) (-1) (_V 4 0x1070106010a0228) (_J 27 (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a8c575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_V 15 0x38920a2484bc28899580a1820995ee02a311d80a6096e82940ece0a08b0d4293f2200a49e44028e2c350a317c542800224000e9c0791003aa) (_V 14 0x4f5828939810a180c9883942a306b10a60160c29713020a541bb82821fc70a4e69682924d2d0a38cb6c280cd800a9c04d2d03aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 15 0x5450a18049845782a40af70a8c27ac29b023b0a60712429706560a5423b028208af0a34379828b0a570a006f302a844800a9d15e02ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_V 13 0x8af0a24204828615d60a10089857b82a304760a60367c2aa0cac0a5424a42821e440a2d034828089000a9cf2202ab)))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a8c692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a042b082a) (_V 15 0x4f5828919ba0a180c9883942a306b10a60160c29713020a541bb82827a123d0e1fc70a2ccb6c280cd800a9cfe382abf42a)) (_V 14 0x4f5828939810a180c9883942a306b10a60160c29713020a541bb82821fc70a4dfe582923fcb0a38cb6c280cd800a9ffcb02aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 15 0x5450a18049869282a40af70a8c27ac29b023b0a60712429706560a5423b02820d250a34379828b0a570a006f302a844800a9da4a02ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_J 25 (_V 13 0x5750a24191028601260af70a8c19d429903770aa8195829503770a0811d828f0ce70a2c4d0c28044800a9c67382ab) (_J 25 (_E (_v 15) 0 (_V 15 0x1e260a245354284052636d30a8c714829f08bc0a642c9c2981fae0a5439d82820e290a350e1428b6f6a0a00055a003a771480ab61c282ab) (_V 14 0x7124289b3e40a181098af702a367380a789ac82ac212f0aa8656029507670a08476028f339c0a3900882800112000e9c0673803ad)) (_V 13 0x3d90a18e248284022615ee0a8c349429904760a609eb02aa0cac0a544760282227d0a2dd3b028089000a9d13e82ab))))))) (_J 24 (_E (_v 15) (-1) (_V 14 0xfec28702a90a14712428401260af70a8c575029f13d60a58195829508ec0a0811d828f0aea0a349a8028057500aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_V 15 0x38920a2484bc28899580a1820995ee02a311d80a6096e82940ece0a08b0d4293f2200a49e44028e2c350a317c542800224000e9c0791003aa) (_V 14 0x4f5828939810a180c9883942a306b10a60160c29713020a541bb82821fc70a4e69682924d2d0a38cb6c280cd800a9c04d2d03aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 16 0x49858102a40af70a8c129829e13d60a6c08ec2981c490a5c68b029508ec0a0822bc28d03fb0a2c295c28012980aa41fd82a844800a9d60402ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_V 13 0x8af0a24204828615d60a10089857b82a304760a60367c2aa0cac0a5424a42821e440a2d034828089000a9cf2202ab)))) (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a8c692829f023b0a604f5829606560a5423b02820d250a349a8028069280aa512002a7) (_J 23 (_E (_v 12) (-1) (_J 19 (_E (_v 7) 0 (_V 12 0x108020601040103021401130412020e010c020a042b082a) (_V 15 0x4f5828919ba0a180c9883942a306b10a60160c29713020a541bb82827a123d0e1fc70a2ccb6c280cd800a9cfe382abf42a)) (_V 14 0x4f5828939810a180c9883942a306b10a60160c29713020a541bb82821fc70a4dfe582923fcb0a38cb6c280cd800a9ffcb02aa)) (_E (_v 17) (-1) (_V 4 0x1220111042b022a) (_V 16 0x4987bc02a40af70a8c129829e13d60a6c08ec2981c490a5c68b029508ec0a08349428d03fb0a2c295c28012980aa41fd82a844800a9def002ab))) (_E (_v 7) 0 (_V 4 0x1060117010a022b) (_J 25 (_V 13 0x5750a24191028601260af70a8c19d429903770aa8195829503770a0811d828f0ce70a2c4d0c28044800a9c67382ab) (_J 25 (_E (_v 15) 0 (_V 15 0x1e260a245354284052636d30a8c714829f08bc0a642c9c2981fae0a5439d82820e290a350e1428b6f6a0a00055a003a771480ab61c282ab) (_V 14 0x7124289b3e40a181098af702a367380a789ac82ac212f0aa8656029507670a08476028f339c0a3900882800112000e9c0673803ad)) (_V 13 0x3d90a18e248284022615ee0a8c349429904760a609eb02aa0cac0a544760282227d0a2dd3b028089000a9d13e82ab)))))))))) (_E (_v 14) (-1) (_V 3 0x11d01141027) (_E (_v 7) (-1) (_V 4 0x1070106010a0228) (_J 27 (_J 24 (_J 26 (_J 23 (_V 13 0x115e0a241098af702a40d9f0a6c770c29a08ec0a60aeb029719580a5449482824cac0a2ceae828099580aa00448003a7) (_Z 23 26)) (_J 26 (_J 23 (_V 12 0x45782894cac0a181098af702a40d9f0a6cbba429a08ec0a60aeb029719580a5449482823aba0a000448003a7) (_V 12 0x22bc28926560a185758284022615ee0a90791029a04760a60367c2a90cac0a5424a428240d20a0224002a7)) (_J 26 (_J 23 (_E (_v 15) (-1) (_V 14 0xfec28702a90a1404982bdc2a415d40a7c712429713d60a58195829508ec0a0811d828f0aea0a34295c28044800a9d5d402a9) (_E (_v 15) 0 (_E (_v 12) (-1) (_V 16 0x4f5828801260af70a903cc029f023b0a60712429706560a5423b0282257e0a482c9c28e03fb0a2c295c28007f60aa112002a74afc0aacf3002aa) (_V 15 0x2530a2404982bdc2a40cdd0a6808ec29812fd0a5c195829506990a08204829104090a344cac28b19870a0099582a844800a9c40902ab)) (_V 15 0x13d60a2095f828601260af70a90593829e023b0a60712429706560a5423b02820b270a380fec28b0a570a001fd82a844800a9d64e02aa))) (_V 12 0x22bc28926560a185758284022615ee0a9011d82980d9f0aa479102970cac0a5424a428240d20a0224002a7)) (_V 12 0x22bc28926560a185758284022615ee0a90791029b2ee90a6811d82980cac0a5424a4282044a0a0224002a7)))) (_E (_v 15) 0 (_J 19 (_J 26 (_J 23 (_V 13 0x692828904262bdc0a90f46c88e429a08ec0a601ff029719580a5425982824cac0a2d0e9828099580aa00448003a7) (_Z 23 26)) (_J 26 (_V 12 0x1a4a0a2532b028607fc0a101098af702a43d1b2a730a6823b029819580a5425982824ba20a000448003a7) (_J 26 (_E (_v 15) (-1) (_V 14 0xfec287071f0a14712428401260af70a90692829f023b0a604f5829606560a5423b02820d250a349a8028044800a9da4a02aa) (_E (_v 12) (-1) (_V 16 0xe248289212f0a2020995ee02a499580a7c476029825ba0a503b382822c350a4c05106039255600a38b0d428c5f150a000995803a90224000e9c0a20c03ab) (_J 23 (_V 15 0x2530a2404982bdc2a40cdd0a684bf429706560a541a6428208120a4411d829006440a344cac28b19870a0099582a844800a9c64402ab) (_V 12 0xd250a24995828603fe0a10089857b82a404760a60f4b055602970cac0a5412cc282260e0a0224002a7)))) (_V 12 0x349428926560a182280284022615ee0a90128828315580a6ca9cc29a04760a6032b029504b30a0a24002a7)))) (_J 23 (_J 26 (_V 13 0x692828904262bdc0a90f46c88e429a08ec0a601ff029719580a5425982824cac0a2d0e9828099580aa00448003a7) (_J 26 (_V 14 0x38f8289082657b80a92656029f39fb0a6da04429a11d80a62a54029732b00a54e4882824cac0a3583d82800265600ea40890003a7) (_J 26 (_E (_v 12) (-1) (_V 15 0x1260af70a904cac29f13d60a6808ec2981c490a5c195829508ec0a085f4429358250a4889f428e1e2d0a0132b02a944800a9ec1282aa) (_V 15 0x27424089857b82a425d50a68d8782970cac0a5444ec28208120a4c23b029004760a34995828b3b200a0132b02a889000a9c47602aa)) (_V 12 0x349428926560a182280284022615ee0a90128828315580a6ca9cc29a04760a6032b029504b30a0a24002a7)))) (_V 12 0xd250a24995828603fe0a10089857b82a404760a60f4a855602970cac0a5412cc282260e0a0224002a7))) (_V 15 0x13d60a2084202861c490a1004982bdc2a411d80a78195829508ec0a0811d828f08ec0a380fec28b26a00a011d802a907f60aa112002a7))) (_J 24 (_J 23 (_E (_v 15) (-1) (_V 14 0xfec28702a90a1404982bdc2a415d40a7c712429713d60a58195829508ec0a0811d828f0aea0a34295c28057500aa512002a7) (_E (_v 15) 0 (_E (_v 12) (-1) (_V 16 0x4f5828801260af70a903cc029f023b0a60712429706560a5423b0282257e0a482c9c28e03fb0a2c295c28007f60aa112002a74afc0aacf3002aa) (_V 15 0x4a60a2004982bdc2a40f300a6c08ec2981c490a5c561829508ec0a08204829104090a340fec28b0a570a001fd82a844800a9c40902ab)) (_V 15 0x13d60a2095f828601260af70a90593829e023b0a60712429706560a5423b02820b270a380fec28b0a570a001fd82a844800a9d64e02aa))) (_V 12 0x22bc28926560a185758284022615ee0a9011d82980d9f0aa479102970cac0a5424a428240d20a0224002a7)) (_E (_v 15) 0 (_J 19 (_E (_v 12) (-1) (_V 16 0xe248289212f0a2020995ee02a499580a7c476029825ba0a503b382822c350a4c05106039255600a38b0d428c5f150a000995803a90224000e9c0a20c03aa) (_J 23 (_V 15 0x5510a241498db4c2a45fd70a6de0a4297664d0a549d2c2820c9c0a4ca168291164e0a407d5028d0c9c0a30b1a02800156800e9df5402aa) (_V 12 0xd250a24995828603fe0a10089857b82a404760a60f4ac55602970cac0a5412cc282260e0a0224002a7))) (_J 23 (_J 26 (_V 12 0x7209022615ee0a90995829b044b0a6811d829836ca0a5ccc0829511660a0832cc29315200a0224002a7) (_J 26 (_V 14 0x6bd428907264cc10a9130c829f39fb0a6cdb4829a0f9d0a6168ac29766550a548dfc28226190a358d582800130c80ea4077e003a7) (_J 26 (_E (_v 12) (-1) (_V 15 0x1260af70a904cac29f13d60a6808ec2981c490a5c195829508ec0a085f4429358250a4889f428e1e2d0a0132b02a944800a9ec1282aa) (_V 14 0x1c824089857b82a426560a6cac60db2829733020a54459828208680a4c2258290044b0a34548028089000a9c44b02aa)) (_V 12 0x349428910fe0a18089857b82a415580a6c546c29a04760a600ff829722040a5412cc2820cb80a0224002a7)))) (_V 12 0xd250a24995828603fe0a10089857b82a404760a60f4a855602970cac0a5412cc282260e0a0224002a7))) (_V 15 0x13d60a2084202861c490a1004982bdc2a411d80a78195829508ec0a0811d828f08ec0a380fec28b26a00a011d802a907f60aa112002a7)))))))) 39 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,⟨rr3,rr4⟩⟩⟩,⟨⟨rr5,⟨rr6,rr7⟩⟩,⟨rr8,⟨rr9,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,⟨rr11,rr14.1⟩⟩,⟨rr14.2,⟨rr15,rr16⟩⟩⟩,⟨⟨rr17.1,⟨rr17.2,rr18⟩⟩,⟨rr20.1,⟨rr20.2,rr21⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr23,⟨rr25,rr26⟩⟩,⟨rr27,⟨rr28,rr29.1⟩⟩⟩,⟨⟨rr29.2,⟨rr30.1,rr30.2⟩⟩,⟨rr31,⟨rr32.1,rr32.2⟩⟩⟩⟩,⟨⟨⟨rr33,⟨rr35,rr36⟩⟩,⟨rr37,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:2*u ≤ z+k-r+w ∧ z+k-r+w ≤ 2*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr19:w ≤ r+i ∨ 2*w+e ≤ r+2*g+2*i ∨ 10*w+4*e ≤ 8*r+8*g+10*i+4 := by clear * - ml;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr31:4*((e-u)/4) ≤ e-u ∧ e-u ≤ 4*((e-u)/4)+1 := by clear * - tw4;omega
  have rr32:-2 ≤ ht := by clear * - hl;omega
  have rr33:4*(u/4) ≤ u ∧ u ≤ 4*(u/4)+3 := by clear * - ii;omega
  have rr34:1+4*(u/4) ≤ u ∨ -1 ≤ ht := by clear * - h1;omega
  have rr35:g ≤ 7 ∨ 9 ≤ g ∨ u ≤ 0 ∨ u ≤ 4*(u/4) ∨ 2+4*(u/4) ≤ u ∨ 0 ≤ ht := by clear * - hs;omega
  have rr36:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (k)) (_L (w))) (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 14 (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_B 13 (_L (u/2)) (_L (g))))) (_B 16 (_B 15 (_L (g/8)) (_L (g/16))) (_B 17 (_L ((e-u)/4)) (_B 18 (_L (ht)) (_L (u/4))))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_v 1) (_v 0))) (_B 4 (_L (_le (_n 0) (_v 2))) (_L (_le (_a (_v 0) (_v 2)) (_n 1)))))) (_B 8 (_B 6 (_L (_le (_n 0) (_v 3))) (_B 7 (_L (_le (_v 3) (_n 1))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))))) (_B 9 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_n 0) (_v 9))) (_B 13 (_L (_le (_m 2 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 2 (_v 10)))))) (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_L (_le (_m 2 (_v 12)) (_v 10)))))) (_B 20 (_B 18 (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))) (_B 19 (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_al (_le (_a (_m 2 (_v 5)) (_v 3)) (_a (_a (_v 6) (_m 2 (_v 13))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 5)) (_m 4 (_v 3))) (_a (_a (_a (_m 8 (_v 6)) (_m 8 (_v 13))) (_m 10 (_v 0))) (_n 4)))))) (_L (_le (_n 8) (_v 13))))) (_B 21 (_L (_le (_m 8 (_v 14)) (_v 13))) (_B 22 (_L (_le (_v 13) (_m 8 (_v 14)))) (_L (_le (_n 0) (_v 9)))))))) (_B 34 (_B 28 (_B 25 (_B 24 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))) (_B 26 (_L (_le (_v 13) (_v 6))) (_B 27 (_L (_al (_le (_m 2 (_v 13)) (_a (_v 5) (_v 6))) (_le (_s (_m 2 (_v 13)) (_v 0)) (_v 6)))) (_L (_al (_le (_v 5) (_a (_v 6) (_v 0))) (_bo (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))) (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5)))))))) (_B 31 (_B 29 (_L (_le (_m 16 (_v 15)) (_v 13))) (_B 30 (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8)))) (_L (_le (_m 4 (_v 16)) (_s (_v 3) (_v 10)))))) (_B 32 (_L (_le (_s (_v 3) (_v 10)) (_a (_m 4 (_v 16)) (_n 1)))) (_B 33 (_L (_le (_g (_n 2)) (_v 17))) (_L (_le (_m 4 (_v 18)) (_v 10))))))) (_B 40 (_B 37 (_B 35 (_L (_le (_v 10) (_a (_m 4 (_v 18)) (_n 3)))) (_B 36 (_L (_al (_le (_a (_n 1) (_m 4 (_v 18))) (_v 10)) (_le (_g (_n 1)) (_v 17)))) (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 10) (_n 0)) (_al (_le (_v 10) (_m 4 (_v 18))) (_al (_le (_a (_n 2) (_m 4 (_v 18))) (_v 10)) (_le (_n 0) (_v 17)))))))))) (_B 38 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-2284) (_v 1))) (_m (-7241) (_v 2))) (_m 2794 (_v 4))) (_m 3303 (_v 6))) (_m (-4907) (_v 3))) (_m (-2284) (_v 5))) (_m (-1622) (_v 13))) (_m 571 (_m 2 (_v 11)))) (_m 1096 (_m 16 (_v 15)))) (_m 6537 (_v 3))) (_m 2807 (_v 17))) (_n 0))) (_B 39 (_L _0) (_L _0)))) (_B 43 (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))) (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))))))) (_J 27 (_J 35 (_J 26 (_E (_v 16) (-1) (_V 15 0x5c1004942bdc2a015d40a7c112029d13d60a6c0fec2991c320a602ba829701ed0a4c23b028204760a382ba828c0a6e0a015d402a6) (_V 15 0x22ec28706ba0a1804942bdc2a00d180a78112029d06a30a0c196c29a0aa80a4cc40811d828e068c0a341a3028b0cb70a00d1802a6)) (_V 12 0x5750a1c5c1004942bdc2a004480a740ddc29b09700a68197829810d20a4c0ddc28204760a3819cc280)) (_V 12 0x5750a1c5c1804942bdc2a304480a740ddc29b09700a6419d429807620a4c0ddc28204760a383f30280)) (_J 18 (_J 35 (_E (_v 16) (-1) (_V 15 0x5c1804942bdc2a015d40a7c112029d03fb0a6471242980aea0a5c07b429308ec0a084f5829204760a382ba828c0a570a015d402a7) (_V 16 0x8bb0a1c1ae828601250af70a80346029e04480a741a8c283065b0a982aa0293310204760a381a3028d068c0a2c196c28a0cb70a00d1802a7)) (_V 12 0x5750a1c5c1004942bdc2a304480a7425c0299065e0a601d8829303770a080ddc29204760a383f8c280)) (_J 18 (_J 35 (_E (_v 16) (-2) (_V 15 0xffc0a1c64a8285052536d30a80b4d029f15680a74f6002994d7d0a605a682971ca00a086674292164e0a385a6828c43af0a02d3402a7) (_E (_v 16) (-1) (_E (_v 7) 3 (_V 5 0x1060119011301080229) (_E (_v 4) 4 (_V 15 0x27190a1caf10285032520e50a8062a829f0cd80a751e24283330a0a6431542972ce00a4c358828e0c550a30315428139c90aa98aa02a8) (_E (_v 14) 1 (_E (_v 12) 1 (_V 17 0x1250af70a804ff829f04480a7408382991c490a6023b028225d60a4411d828e08ec0a3423b028b01ed0a2478b428013d60aa80f682a94ff80aa12eb02ac) (_E (_v 18) 0 (_V 4 0x1220110042d022c) (_J 36 (_Z 19 36) (_J 36 (_V 3 0x1240115082b) (_J 36 (_V 3 0x1240110022c) (_J 36 (_Z 35 36) (_J 36 (_V 5 0x1060124011e0427042d) (_V 18 0x4f58287032520e50a902fd82a327340a78336029d062a0a64160c29806ee0a08358828f06ee0a341bb828b199d0a24cb6c280333a0aa673402a72fd80ab46b102ac)))))))) (_V 16 0x13d60a1d14100c9483942a00ddc0a78336029d1fc70a6414f8298199d0a501bb82820d620a381bb828d06ee0a2ccc80280cce80aacddc02a7)))) (_V 16 0x8bb0a1c1ae828601250af70a80346029e04480a741a8c283065b0a982aa0293310204760a381a3028d068c0a2c196c28a0cb70a00d1802a8))) (_E (_v 16) (-2) (_V 15 0xffc0a1c64a8285052536d30a8cb4d029f15680a74f6002994d7d0a605a682971ca00a086674292164e0a385a6828c43af0a02d3402a7) (_V 15 0x4f582874506032520e50a8c377029e0cd80a747f1c29905830a60667429306ee0a08358828e06ee0a341bb828b32db0a00ddc02a7))) (_J 35 (_E (_v 16) (-2) (_E (_v 14) 1 (_V 16 0x9ce4285052536d30a81b49029f15680a749ef42998d6d0a60da4829731e10a54b27028209eb0a48593828e36920a30cecc280018f080ea006d2403a7) (_V 13 0x36920a1c33d82850a256da60a80ab4029d654e0a650248298350a0a508a9828203770a48b27028e9df80a0006a1403a8)) (_E (_v 12) 1 (_E (_v 7) 3 (_V 5 0x1060119011301080229) (_E (_v 16) (-1) (_E (_v 0) 0 (_E (_v 4) 4 (_V 12 0x1070205021f0403011901170113010c0101032b082a032c) (_V 17 0x1250af70a804ff829f04480a7408382991c490a6023b028225d60a4411d828e08ec0a3423b028b01ed0a2478b42804ff80aa80f682a94bac0aa04f582ac)) (_V 15 0x13d60a1c365c285032520e50a80336029d1fc70a64160c298199d0a4c1bb82820ddc0a44358828e06ee0a341bb828b32db0aac6ee02a8)) (_V 17 0x17f30a1c0c9483942a01e500a78336029d0af10a0c315c2a612840a4c0b442820d620a383ca028d0f280a2c315c28a0b360a24aa8428079400aa859b02a9))) (_E (_v 7) 3 (_V 5 0x1060119011301080229) (_E (_v 18) 0 (_V 4 0x1220110042a0228) (_J 36 (_Z 19 36) (_J 36 (_E (_v 14) 1 (_V 3 0x1240115082b) (_V 16 0x13d60a1d14100c9483942a00ddc0a78336029d1fc70a6414f8298199d0a501bb82820d620a381bb828d06ee0a2ccc8028037700a9f33a02ab)) (_J 36 (_V 3 0x12401100228) (_J 36 (_Z 35 36) (_J 36 (_V 5 0x1060124011e042a0427) (_V 18 0x4f58287032520e50a902fd82a327340a78336029d062a0a64160c29806ee0a08358828f06ee0a341bb828b199d0a24cb6c2802fd80aa8cce82a91ac40aa273402a7)))))))))) (_E (_v 16) (-2) (_E (_v 14) 1 (_V 16 0x9ce4285052536d30a8db49029f15680a749ef42998d6d0a60da4829731e10a54b27028209eb0a48593828e36920a30cecc280018f080ea006d2403a7) (_V 13 0x36920a1c33d82850a256da60a8cab4029d654e0a650248298350a0a508a9828203770a48b27028e9df80a0006a1403a8)) (_V 15 0x4f582874506032520e50a8c377029e0cd80a747f1c29905830a60667429306ee0a08358828e06ee0a341bb828b32db0a00ddc02a7)))))) 38 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr2,⟨rr3,rr4⟩⟩⟩,⟨⟨rr5,⟨rr6,rr9⟩⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩⟩,⟨⟨⟨rr12,⟨rr14.1,rr14.2⟩⟩,⟨rr15,⟨rr16,rr17.1⟩⟩⟩,⟨⟨rr17.2,⟨rr19,rr20⟩⟩,⟨rr21.1,⟨rr21.2,rr22.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr22.2,rr23⟩,⟨rr24,⟨rr25,rr27⟩⟩⟩,⟨⟨rr30.1,⟨rr30.2,rr31.1⟩⟩,⟨rr31.2,⟨rr32,rr33.1⟩⟩⟩⟩,⟨⟨⟨rr33.2,⟨rr34,rr35⟩⟩,⟨rr36,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-2*D ≤ r+i := by clear * - near;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 2*n ∨ 2*g-r-i ≤ 4*n := by clear * - near;omega
  have rr30:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr36:n-2 ≤ ht := by clear * - hn near;omega
  have rr37:n ≤ 3 ∨ 3 ≤ ht := by clear * - hn near;omega
  have rr38:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 7 (_B 3 (_B 1 (_L (i)) (_B 2 (_L (b)) (_L (v)))) (_B 5 (_B 4 (_L (e)) (_L (r))) (_B 6 (_L (k)) (_L (w))))) (_B 10 (_B 8 (_L (a)) (_B 9 (_L (g)) (_L (D)))) (_B 12 (_B 11 (_L (u)) (_L (n))) (_B 13 (_L (g/16)) (_L (ht)))))) (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_v 1) (_v 0)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_n 0) (_v 3))) (_L (_le (_n 0) (_v 4)))))) (_B 8 (_B 6 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_B 7 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6)))) (_L (_le (_n 0) (_v 7))))) (_B 9 (_L (_le (_n 8) (_v 8))) (_B 10 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 5) (_s (_v 4) (_v 6)))))))) (_B 16 (_B 13 (_B 12 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_s (_v 8) (_m 2 (_v 9))) (_a (_v 4) (_v 0))))) (_B 14 (_L (_le (_v 10) (_n 0))) (_B 15 (_L (_le (_n 0) (_v 10))) (_L (_le (_n 1) (_v 11)))))) (_B 19 (_B 17 (_L (_al (_le (_s (_s (_a (_v 7) (_m 2 (_v 8))) (_v 6)) (_v 4)) (_m 2 (_v 11))) (_le (_s (_s (_m 2 (_v 8)) (_v 4)) (_v 0)) (_m 4 (_v 11))))) (_B 18 (_L (_le (_m 16 (_v 12)) (_v 8))) (_L (_le (_v 8) (_a (_m 16 (_v 12)) (_n 8)))))) (_B 20 (_L (_le (_s (_v 11) (_n 2)) (_v 13))) (_B 21 (_L (_al (_le (_v 11) (_n 3)) (_le (_n 3) (_v 13)))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-2284) (_v 1))) (_m (-7241) (_v 2))) (_m 2794 (_v 5))) (_m 3303 (_v 4))) (_m (-4907) (_v 3))) (_m (-2284) (_v 6))) (_m (-1622) (_v 8))) (_m 571 (_m 2 (_v 9)))) (_m 1096 (_m 16 (_v 12)))) (_m 6537 (_v 3))) (_m 2807 (_v 13))) (_n 0)))))))) (_J 16 (_V 14 0xa5b02861fd60a0c1454db4c29315680a48610c28219160a40129c28f0b270a30711828a330d0a200cc028119160a1ce388280) (_J 20 (_V 13 0x13d60a18365c283031543730a5083942930cd80a48645829006b10a301bb828a05830a24cacc28806ee0a044c50280) (_V 12 0x15eb0a18365c2851ceb0a101054af7029411200a4823b028c0dc50a2865e0289b4080dc50a04d96c280))) 22 ⟨⟨⟨⟨rr0,rr2⟩,⟨rr3,⟨rr5,rr7⟩⟩⟩,⟨⟨rr8,⟨rr9,rr11⟩⟩,⟨rr20,⟨rr23,rr24.1⟩⟩⟩⟩,⟨⟨⟨rr24.2,rr25⟩,⟨rr27.1,⟨rr27.2.1,rr27.2.2⟩⟩⟩,⟨⟨rr28,⟨rr30.1,rr30.2⟩⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr2:b ≤ i := by clear * - bi;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:2*u ≤ z+k-r+w ∧ z+k-r+w ≤ 2*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:8 ≤ g := by clear * - ge gd;omega
  have rr21:8*(g/8) ≤ g ∧ g ≤ 8*(g/8) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr29:16*(g/16) ≤ g ∧ g ≤ 16*(g/16)+8 := by clear * - gd;omega
  have rr30:4*((e-u)/4) ≤ e-u ∧ e-u ≤ 4*((e-u)/4)+1 := by clear * - tw4;omega
  have rr31:-2 ≤ ht := by clear * - hl;omega
  have rr32:4*(u/4) ≤ u ∧ u ≤ 4*(u/4)+3 := by clear * - ii;omega
  have rr33:1+4*(u/4) ≤ u ∨ -1 ≤ ht := by clear * - h1;omega
  have rr34:g ≤ 7 ∨ 9 ≤ g ∨ u ≤ 0 ∨ u ≤ 4*(u/4) ∨ 2+4*(u/4) ≤ u ∨ 0 ≤ ht := by clear * - hs;omega
  have rr35:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (k)) (_L (w))) (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 14 (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_B 13 (_L (u/2)) (_L (g))))) (_B 16 (_B 15 (_L (g/8)) (_L (g/16))) (_B 17 (_L ((e-u)/4)) (_B 18 (_L (ht)) (_L (u/4))))))) (_B 25 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_v 1) (_v 0))))) (_B 4 (_L (_le (_n 0) (_v 2))) (_B 5 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))))) (_B 9 (_B 7 (_L (_le (_v 3) (_n 1))) (_B 8 (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5)))) (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))))) (_B 10 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_m 2 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)))) (_B 14 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 2 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11))))) (_B 16 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 17 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1))))))) (_B 21 (_B 19 (_L (_le (_n 8) (_v 13))) (_B 20 (_L (_le (_m 8 (_v 14)) (_v 13))) (_L (_le (_v 13) (_m 8 (_v 14)))))) (_B 23 (_B 22 (_L (_le (_n 0) (_v 9))) (_L (_le (_v 9) (_n 0)))) (_B 24 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6))))))))) (_B 37 (_B 31 (_B 28 (_B 26 (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))) (_B 27 (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))) (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2)))))) (_B 29 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))) (_B 30 (_L (_le (_m 16 (_v 15)) (_v 13))) (_L (_le (_v 13) (_a (_m 16 (_v 15)) (_n 8))))))) (_B 34 (_B 32 (_L (_le (_m 4 (_v 16)) (_s (_v 3) (_v 10)))) (_B 33 (_L (_le (_s (_v 3) (_v 10)) (_a (_m 4 (_v 16)) (_n 1)))) (_L (_le (_g (_n 2)) (_v 17))))) (_B 35 (_L (_le (_m 4 (_v 18)) (_v 10))) (_B 36 (_L (_le (_v 10) (_a (_m 4 (_v 18)) (_n 3)))) (_L (_al (_le (_a (_n 1) (_m 4 (_v 18))) (_v 10)) (_le (_g (_n 1)) (_v 17)))))))) (_B 43 (_B 40 (_B 38 (_L (_al (_le (_v 13) (_n 7)) (_al (_le (_n 9) (_v 13)) (_al (_le (_v 10) (_n 0)) (_al (_le (_v 10) (_m 4 (_v 18))) (_al (_le (_a (_n 2) (_m 4 (_v 18))) (_v 10)) (_le (_n 0) (_v 17)))))))) (_B 39 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m (-2284) (_v 1))) (_m (-7241) (_v 2))) (_m 2794 (_v 4))) (_m 3303 (_v 6))) (_m (-4907) (_v 3))) (_m (-2284) (_v 5))) (_m (-1622) (_v 13))) (_m 571 (_m 2 (_v 11)))) (_m 1096 (_m 16 (_v 15)))) (_m 6537 (_v 3))) (_m 2807 (_v 17))) (_n 0))) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0)))) (_B 46 (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0))))))) (_J 36 (_E (_v 7) 2 (_E (_v 16) (-2) (_V 17 0x4262bdc0a855d402a0b6e00a0c448029e09570a6d280429a295c0a64aea029625240a488ec028211d80a38aea028c295c0a2a0dd8288015d400ea0041bb03a7) (_E (_v 18) 0 (_V 14 0x107050603040423070303190612020d020b030a0508010110290a27) (_J 37 (_Z 18 37) (_J 37 (_V 9 0x306010402250503011a0119010a03080627) (_J 37 (_V 3 0x12501240429) (_J 37 (_Z 36 37) (_J 37 (_V 5 0x1060125011f04290428) (_V 17 0x8ec0a1cb5c828601260af70a94377029f38bb0a0c112029e0c550a684d0c29924780a4811d828e06ee0a341bb828b13430a2897d028837700aa12fa02a7)))))))) (_E (_v 16) (-2) (_E (_v 14) 1 (_E (_v 4) 8 (_E (_v 0) 0 (_V 12 0xd050a20011b05160414050c0109052b052a202928280227) (_E (_v 1) 0 (_V 17 0x4ef60a141498db4c2a16d240a8055a029e13d60a6e35b429736920a596678294164e0a38da4828c27bd0a24b2702ac604f0aac0b33c03a901b4900ea13de82a7) (_E (_v 4) 7 (_V 13 0xd0505040a200503011b05160414050c0109052d202928280227) (_V 14 0xfbb0284052636d30a8455a029e08ec0a6d3a042972df60a50b270282164e0a38734c28936920ab6a4c42ab016fb00ea4e6982a7)))) (_E (_v 16) (-3) (_V 16 0xfd80285022615ee0a84aea02a008900a78152429b0d3f0a680e5829715d40a58650029411d80a0823b028e15d40a3052b8280aea00aaf28002a9) (_E (_v 12) 3 (_V 18 0x4982bdc2a111f00a80112029e1c490a5c083829408ec0a088f2029104760a3823b028d08ec0a2c0fec2891e2d0a011e402ac13d60aa841c02a947c00aa01fd82a7) (_V 17 0x62641ca0a8466c029e14c90a6c3c5c29a6d5a0a5d05f02965f780a50d62028268340a406b1028f417c0a3076502893e0a0a000417c03ac02fbc00ea4eca02a7)))) (_E (_v 15) 0 (_V 4 0x11e0113102a0829) (_E (_v 14) 2 (_V 14 0x417c287131a0a140c9883942a12e190a0c417829a05f90a641c402940a650a08358828e05f90a28a5ac28038800aaf36002aa) (_E (_v 7) 7 (_V 15 0x5750a1c8c3428601260af70a851a5c28313430a683f3029919420a4c0ddc28204760a383f3028a296b0a214b582acca100aad12002aa) (_E (_v 16) (-5) (_E (_v 14) 3 (_V 16 0xfd80285022615ee0a84aea02a008900a78152429b0d3f0a680e5829715d40a58650029411d80a0823b028e15d40a3052b8280aea00ab728002ae) (_V 14 0x417c287131a0a140c9883942a12e190a0c336029e105e0a6817e429905c80a4c29942820d620a3817e428a296b0a00b9002ae)) (_E (_v 14) 3 (_E (_v 16) (-4) (_E (_v 12) 7 (_E (_v 7) 8 (_V 19 0x27190a1c0c9883942a12d6e0a811e2428339c90a65824029388560a44358828e2d740a34b5d028b39c90a2902202880c550a040c12003abcd800aaa04402b10110ac0ec2d6e02af) (_V 17 0x13d60a1cb578285032620e50a84336029e05830a5c18a829406ee0a0837702910d620a381bb828d06ee0a2c7f1c28932db0a00fe382b11bb80ac0c5402ae)) (_E (_v 18) 3 (_V 4 0x123011004310230) (_V 18 0x1584287102601b3a00e92bdc02a1b3440a7d120029e26b20a6daf0c29aa3de0a5aeea0294895f0a091d8028fa3de0a32ab4428002cd100eb41b3a003b18ec00ac01775003ae))) (_V 18 0x5fcc287032620e50a84794029f0af10a0c315c29905ac0a4c0b442820d620a383ca028d0f280a2c315c28a0b360a24aa84280166c0ab0b5802abcd800aa9e5002af)) (_V 17 0x22ec28706ba0a1804982bdc2a10d180a7c1a8c28304480a78196c2990aa80a4cc40811d828e068c0a341a3028b065b0a2832dc28034600ab555002ae))))))) (_E (_v 12) 1 (_E (_v 16) (-1) (_E (_v 7) 3 (_V 15 0x107030405200703031906120911020d020b030a050801010a2b142a1229) (_E (_v 0) 0 (_E (_v 14) 1 (_E (_v 4) 4 (_V 12 0x1070305022004030116010c01090101032c022b082a032e) (_V 18 0x4982bdc2a111f00a80112029e1c490a5c083829408ec0a088f2029104760a3823b028d08ec0a2c0fec2891e2d0a0041c02ad07f60aad1f002aa47900aa44f582ae)) (_V 17 0x22ec287065e0a1404982bdc2a106a30a0c112029e065b0a642aa029331020d180a4411d828e068c0a341a3028b065b0a2832dc28055400ab468c02a9)) (_V 17 0x14dd0a1cb15c285032620e50a84336029e03150a64059c29705e70a0847e02910d620a3823f028d08fc0a2c0c5428a1aa40a24c3342ac35480aac8fc02a9))) (_V 16 0x8bb0a1c1ae828601260af70a84346029f06a30a0c112029e065b0a642aa0292310204760a381a3028d068c0a2c196c28a0cb70a00d1802aa)) (_E (_v 18) 0 (_V 4 0x1230110042a0229) (_E (_v 14) 1 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114082b) (_J 37 (_V 3 0x12501100229) (_J 37 (_Z 36 37) (_J 37 (_V 5 0x1060125011f042a0428) (_V 19 0x13d60a1c0c9883942a512200a90b57829f0cd80a78160c297062a0a501bb82820d620a3c1bb828d06ee0a2c7f1c28932db0a00c5402ab48800aa86b102a9b5780aa0fe382a7)))))) (_V 17 0x22ec28706ba0a1804982bdc2a10d180a7c1a8c28304480a78196c2990aa80a4cc40811d828e068c0a341a3028b065b0a2832dc28055400aacd1802a8)))))) (_E (_v 7) 2 (_E (_v 16) (-2) (_V 17 0x4262bdc0a915d402a0b6e00a0c448029e09570a6d280429a295c0a64aea029625240a488ec028211d80a38aea028c295c0a2a0dd8288015d400ea0041bb03a7) (_E (_v 18) 1 (_E (_v 18) 0 (_V 14 0x107050603040423070303190612020d020b030a05080101102a0a27) (_J 37 (_Z 18 37) (_J 37 (_V 9 0x306010402250503011a0119010a03080627) (_J 37 (_V 3 0x1250122042a) (_J 37 (_V 14 0x107050603040425070303190612020d020b030a0508010110290a27) (_J 37 (_V 5 0x1060125011f042a0428) (_V 17 0x8ec0a1cb5c828601260af70a94377029f38bb0a0c112029e0c550a684d0c29924780a4811d828e06ee0a341bb828b13430a2897d028837700aa12fa02a7))))))) (_V 5 0x1060122011f04290428))) (_E (_v 16) (-2) (_E (_v 14) 1 (_E (_v 18) 1 (_E (_v 0) 0 (_E (_v 4) 8 (_V 12 0xd050a20011b05160414050c0109052c052b202928280227) (_V 17 0x1260af70a903f842a305ff0a80112029e03fb0a683174297020e0a5023b028204760a3813c428d04f10a2c68c82800fdb0ab0fe102aa10700aa45ff02a8)) (_V 17 0x4ef60a141498db4c2a46d240a8055a029e13d60a6e35b429736920a5966782942c9c0a08593828e36920a309ef428933b30aac0b33c03a901b4900ea13de82a7)) (_V 16 0x4ee0285022615ee0a90aea02a208900a78152429b0d3f0a680e5829715d40a58650029411d80a0823b028e15d40a3052b8280aea00aab28002a9)) (_E (_v 15) 0 (_V 4 0x11e0113102a0829) (_E (_v 14) 2 (_V 14 0x417c287131a0a140c9883942a42e190a0c417829a05f90a641c402940a650a08358828e05f90a28a5ac28038800aaf36002aa) (_E (_v 7) 7 (_V 15 0x5750a1c8c3428601260af70a911a5c28313430a683f3029919420a4c0ddc28204760a383f3028a296b0a214b582acca100aad12002aa) (_E (_v 16) (-5) (_V 16 0x12f028709420a1404982bdc2a402e40a80452c28304480a781aa429a01070a6405c829604300a0811d828e01720a30041c28a0e0c0a002e402ad) (_E (_v 12) 7 (_V 17 0x22ec287065e0a1404982bdc2a406a30a0c196c29906600a4cc408346029104760a381a3028d068c0a2c196c28a0cb70a00cc002ab44800aa868c02ae) (_V 17 0x4bc0a1c133028501260af70a90064829f114b0a0c112029e06a90a68041c29901720a5810c028204760a3c05c828c01070a28383028006480ab423b02ae))))))) (_E (_v 12) 1 (_E (_v 7) 3 (_V 17 0x27190a1cb5b8286032620e50a911e242830cd80a78e7242996d680a496ba02910d620a38b5d028d2d740a2ce72428a40880a20315428181100aaad7402a9) (_V 17 0x14dd0a1cb15c285032620e50a90336029e03150a64059c29705e70a0847e02910d620a3823f028d08fc0a2c0c5428a1aa40a24c33428035480aa88fc02a9)) (_E (_v 3) 0 (_E (_v 18) 0 (_V 4 0x1230110042b0229) (_E (_v 0) 0 (_E (_v 7) 3 (_V 14 0x107041f040303190612020d020b030a050801010a2d032c092a1028) (_V 18 0x53742870cfd0a140c9883942a41f5a0a7c336029e03150a64059c29705e70a08358828f08fc0a3423f028b03150a286a9028930cd0a00d5202ad1ac40aa5f5a02a8)) (_V 18 0x53742870cfd0a140c9883942a41f5a0a7c336029e03150a64059c29705e70a08358828f08fc0a3423f028b03150a286a9028930cd0ab06b102a97d680aa0d5202a7))) (_E (_v 14) 1 (_J 28 (_E (_v 18) 1 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114082b) (_J 37 (_V 3 0x12501100229) (_J 37 (_V 18 0x4f5828703261b3e0a9483942a40cd80a78160c29c062a0a501bb82820d620a3c1bb828d06ee0a2c7f1c28932db0a01b3e02ac31500aaccb842aa1ac40aa4fe382a7) (_J 37 (_E (_v 18) 0 (_V 4 0x12301100229042d) (_V 5 0x1060125011f0428042d)) (_V 17 0x13d60a1c0c9883942a50ddc0a7c336029e05830a7018a829406ee0a08358828e06ee0a341bb828b1fc70a24cb6c28031500aac94142aa37700aa0fe382a7)))))) (_V 5 0x1060122011f042c0428)) (_E (_v 18) 1 (_J 37 (_Z 18 37) (_J 37 (_V 3 0x1250114082b) (_J 37 (_V 3 0x12501100229) (_J 37 (_V 18 0x712428704262bac0a94af702a411200a78160c2ac05830a640b3829207670a08476028f0cea0a3433a828b212f0a250088280aeb00ab4ea9c2aa23b00aa509782a7) (_J 37 (_E (_v 18) 0 (_V 4 0x12301100229042e) (_V 5 0x1060125011f0428042e)) (_V 17 0x372b0a1c20995ee02a52e0c0a7c890029e08380ab0059c29a08380a6440d428223b00a385c1828d17060a2d14b028981ab0a0128402aab8300aa229602a7)))))) (_V 5 0x1060122011f042d0428))) (_V 17 0x22ec28706ba0a1804982bdc2a40d180a7c1a8c28304480a78196c2990aa80a4cc40811d828e068c0a341a3028b065b0a2832dc28055400aacd1802a8))))))) 39 ⟨⟨⟨⟨⟨rr0,⟨rr1,rr2⟩⟩,⟨rr3,⟨rr4,rr5⟩⟩⟩,⟨⟨rr6,⟨rr9,rr10.1⟩⟩,⟨rr10.2,⟨rr11,rr12⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,rr15⟩⟩,⟨rr16,⟨rr17.1,rr17.2⟩⟩⟩,⟨⟨rr20,⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22.1,rr22.2⟩,⟨rr23,rr24.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr24.2,⟨rr25,rr26⟩⟩,⟨rr27,⟨rr29.1,rr29.2⟩⟩⟩,⟨⟨rr30.1,⟨rr30.2,rr31⟩⟩,⟨rr32.1,⟨rr32.2,rr33⟩⟩⟩⟩,⟨⟨⟨rr34,⟨rr35,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x126 {j:ℕ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (tw4:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) :
 0 ≤ (10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz := msm g0
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr8:0 ≤ k+i := by clear * - ki;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr18:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k := by clear * - sh;omega
  have rr20:0 ≤ g ∧ g ≤ 0 := by clear * - g0;omega
  have rr21:w ≤ r+i := by clear * - wi;omega
  have rr23:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0 := by clear * - z3 vn ii iv;omega
  have rr25:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D := by clear * - zl;omega
  have rr28:4*((e+u)/4) ≤ e+u ∧ e+u ≤ 4*((e+u)/4)+1 := by clear * - tw4;omega
  have rr29:16 ≤ h := by clear * - hh;omega
  have rr31:h ≤ 16 ∨ 32 ≤ h ∧ h ≤ 32 ∨ 64 ≤ h := by clear * - gap;omega
  have rr32:0 ≤ c := by clear * - cn;omega
  have rr33:-h-e-u+4*((e+u)/4) ≤ y := by clear * - yl tw4;omega
  have rr34:e+u+y ≤ g ∨ g+2*h ≤ e+u+y := by clear * - roundG;omega
  have rr36:e+u+y ≤ g-2*h ∨ g ≤ e+u+y := by clear * - rMinus;omega
  have rr38:e+u-z ≤ -1 ∨ z-e-u ≤ y := by clear * - zy0 g0;omega
  have rr39:0 ≤ e+u-z ∨ e+u-z-2 ≤ y := by clear * - zy0 g0;omega
  have rr40:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad g0;omega
  exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_L ((r-e)/2))))) (_B 12 (_B 10 (_B 9 (_L (a)) (_L (z))) (_B 11 (_L (u)) (_L (D)))) (_B 14 (_B 13 (_L (g)) (_L ((e+u)/4))) (_B 15 (_L (h)) (_B 16 (_L (c)) (_L (y))))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3))))) (_B 6 (_B 5 (_L (_le (_v 3) (_n 1))) (_L (_le (_n 0) (_v 4)))) (_B 7 (_L (_le (_n 0) (_a (_v 5) (_v 0)))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6))))))) (_B 12 (_B 10 (_B 9 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3))))) (_B 11 (_L (_le (_n 0) (_v 8))) (_L (_le (_n 0) (_v 9))))) (_B 14 (_B 13 (_L (_le (_m 1 (_v 10)) (_a (_s (_a (_v 9) (_v 5)) (_v 4)) (_v 6)))) (_L (_le (_a (_s (_a (_v 9) (_v 5)) (_v 4)) (_v 6)) (_m 1 (_v 10))))) (_B 15 (_L (_le (_g (_n 1)) (_v 11))) (_B 16 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 12))) (_m 2 (_v 6))) (_v 5)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 5))))) (_L (_le (_n 0) (_v 12)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_v 12) (_n 0))) (_L (_le (_v 6) (_a (_v 4) (_v 0))))) (_B 20 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_n 2) (_v 4)) (_le (_v 6) (_n 0))))) (_L (_al (_le (_s (_s (_v 4) (_v 5)) (_v 6)) (_m 1 (_v 11))) (_le (_a (_s (_v 5) (_v 4)) (_v 6)) (_m 1 (_v 11))))))) (_B 23 (_B 22 (_L (_le (_m 4 (_v 13)) (_a (_v 3) (_v 10)))) (_L (_le (_a (_v 3) (_v 10)) (_a (_m 4 (_v 13)) (_n 1))))) (_B 24 (_L (_le (_n 16) (_v 14))) (_L (_al (_le (_v 14) (_n 16)) (_al (_bo (_le (_n 32) (_v 14)) (_le (_v 14) (_n 32))) (_le (_n 64) (_v 14)))))))) (_B 29 (_B 27 (_B 26 (_L (_le (_n 0) (_v 15))) (_L (_le (_a (_s (_s (_g (_v 14)) (_v 3)) (_v 10)) (_m 4 (_v 13))) (_v 16)))) (_B 28 (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 16)) (_v 12)) (_le (_a (_v 12) (_m 2 (_v 14))) (_a (_a (_v 3) (_v 10)) (_v 16))))) (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 16)) (_s (_v 12) (_m 2 (_v 14)))) (_le (_v 12) (_a (_a (_v 3) (_v 10)) (_v 16))))))) (_B 31 (_B 30 (_L (_al (_le (_s (_a (_v 3) (_v 10)) (_v 9)) (_g (_n 1))) (_le (_s (_s (_v 9) (_v 3)) (_v 10)) (_v 16)))) (_L (_al (_le (_n 0) (_s (_a (_v 3) (_v 10)) (_v 9))) (_le (_s (_s (_a (_v 3) (_v 10)) (_v 9)) (_n 2)) (_v 16))))) (_B 32 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 564 (_v 1))) (_m (-9998) (_v 2))) (_m 3283 (_v 5))) (_m 4991 (_v 4))) (_m (-2092) (_v 3))) (_m (-1724) (_v 6))) (_m (-3277) (_v 12))) (_m 2899 (_m 1 (_v 11)))) (_m 101 (_v 15))) (_m 380 (_v 16))) (_n 0))) (_B 33 (_L _0) (_L _0))))))) (_J 28 (_V 16 0x11f06bc0a7020e029a651905400a5c20e029613890a442d4c28e06bc0a341af028b138f0a18330c28501700a109c3828202340a04ea60280) (_J 27 (_C 7 (-1) (_V 4 0x220010801050104) (_J 20 (_J 29 (_J 15 (_J 24 (_V 16 0x107ded2029d05f00a68065029905f00a6017c02962d4c0a509b982902d0d0a3ded2028d2d0d0a289c38287061f0a196a602832fde0a04846c280) (_J 24 (_J 30 (_Z 29 30) (_V 14 0x107c17c029e75580a7406502992d4c0a509b982902d0d0a3ded2028d2d0d0a289c38287061f0a196a602832fde0a04846c280)) (_J 30 (_Z 29 30) (_V 14 0x107c17c029e75580a7406502992d4c0a509b982902d0d0a3ded2028d2d0d0a289c38287061f0a196a602832fde0a04846c280)))) (_J 30 (_Z 29 30) (_V 13 0x47c05f029e309e0a7594642d4c2940ccd0a444d2028f321a0a341a1428729ee0a0c33e828208b90a048210280))) (_J 19 (_V 14 0x4d402a0011f017c0a7594642d4c29427060a4c4e242920ccd0a4405f028c09a80a24081c0c7428502360a044e28280) (_V 13 0x13890a84047c05f029d65190b530a5081382930ccd0a4405f028c020709a80a109c1828202360a053864280))) (_J 15 (_J 29 (_J 30 (_Z 29 30) (_V 13 0x41f05f00a786b0029d01940a64b53029426e60a40b43428f20b00a34b43428a270e0a1c187c2862fde0a04846c280)) (_J 19 (_V 14 0x182402a0051f076c0a7407e4299389f0a50698829306410a44738028f076c0a30738028a30480a24a8e4287353d0a051348280) (_V 13 0x47c05f029d651901b30a504d202930ccd0a44268028e017c0a301a1428709a80a1033e828208b90a048210280))) (_J 29 (_J 24 (_J 30 (_Z 29 30) (_V 13 0x47c05f029e19f80a7594642d4c2940ccd0a444d2028f1b740a341a1428713480a0c33e828208b90a048210280)) (_J 24 (_J 30 (_Z 29 30) (_V 13 0x47c05f029e19f80a7594642d4c2940ccd0a444d2028f1b740a341a1428713480a0c33e828208b90a048210280)) (_J 30 (_Z 29 30) (_V 13 0x47c05f029e19f80a7594642d4c2940ccd0a444d2028f1b740a341a1428713480a0c33e828208b90a048210280)))) (_J 19 (_V 14 0x13500a80047c05f029d65190b530a5033e82930ccd0a44134028f017c0a3026a028906850a1c134028508b90a044e28280) (_V 13 0x47c05f029d65190b530a5039e02930ccd0a44134028f017c0a301a1428709a80a1033e828208b90a048210280)))))) (_J 29 (_J 15 (_J 30 (_Z 29 30) (_V 14 0x107c17c029e480c0a74065029926e60a40b43428f2d4c0a3937f028d2d0d0a289c38287061f0a18b5302832fde0a04846c280)) (_J 30 (_Z 29 30) (_V 13 0x47c05f029e254b0a759464333429113480a3c2d4c28e26c70a341a142871e9b0a0c33e828208b90a048210280))) (_J 19 (_J 20 (_C 7 (-1) (_V 4 0x220010801050104) (_V 14 0x4d402a0011f017c0a7594642d4c29427060a4c4e242920ccd0a4405f028c09a80a24081c0c7428502360a044e28280)) (_C 7 (-1) (_V 4 0x220010801050104) (_J 15 (_V 14 0x182402a0051f076c0a7407e4299389f0a50698829306410a44738028f076c0a30738028a30480a24a8e4287353d0a051348280) (_V 14 0x13500a80047c05f029d65190b530a5033e82930ccd0a44134028f017c0a3026a028906850a1c134028508b90a044e28280)))) (_V 13 0x14642a0021f02f80a772864a7d8293199a0a445a9828e02f80a302d5c28713500a1083002820fbf0a0533b4280))))) 32 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr4,rr5⟩⟩,⟨⟨rr6,rr7⟩,⟨rr8,rr9⟩⟩⟩,⟨⟨⟨rr10.1,rr10.2⟩,⟨rr11,rr12⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨rr15,⟨rr18,rr20.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20.2,rr21⟩,⟨rr23,rr25⟩⟩,⟨⟨rr28.1,rr28.2⟩,⟨rr29,rr31⟩⟩⟩,⟨⟨⟨rr32,rr33⟩,⟨rr34,rr36⟩⟩,⟨⟨rr38,rr39⟩,⟨rr40,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr20:64 ≤ g := by clear * - ge gd;omega
  have rr24:g ≤ r := by clear * - far;omega
  have rr28:w ≤ 2*r+i := by clear * - far;omega
  have rr29:4*((e+u)/4) ≤ e+u ∧ e+u ≤ 4*((e+u)/4)+1 := by clear * - tw4;omega
  have rr33:0 ≤ c := by clear * - cn;omega
  have rr34:-h-e-u+4*((e+u)/4) ≤ y := by clear * - yl tw4;omega
  have rr39:4*h ≤ g := by clear * - lower es ge;omega
  have rr45:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  linarith only[rr0,rr1,rr15,rr20,rr24,rr28,rr29,rr33,rr34,rr39,rr4,rr45,rr6,rr9]
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr7:0 ≤ r := by clear * - rn;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:64 ≤ g := by clear * - ge gd;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-1*D ≤ r+i := by clear * - near;omega
  have rr26:v ≤ 0 ∨ 2 ≤ r := by clear * - near ii iv;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n := by clear * - near;omega
  have rr29:4*((e+u)/4) ≤ e+u ∧ e+u ≤ 4*((e+u)/4)+1 := by clear * - tw4;omega
  have rr30:16 ≤ h := by clear * - hh;omega
  have rr33:0 ≤ c := by clear * - cn;omega
  have rr35:e+u+y ≤ g ∨ g+2*h ≤ e+u+y := by clear * - roundG;omega
  have rr37:e+u+y ≤ g-2*h ∨ g ≤ e+u+y := by clear * - rMinus;omega
  have rr39:4*h ≤ g := by clear * - lower es ge;omega
  have rr44:g-4*h ≤ c := by clear * - cg es;omega
  have rr45:n-h-1 ≤ y := by clear * - ny0 near;omega
  have rr47:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (r)) (_L (k))) (_B 7 (_L (w)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 13 (_B 11 (_B 10 (_L (u/2)) (_L (u))) (_B 12 (_L (g)) (_L (D)))) (_B 15 (_B 14 (_L (n)) (_L ((e+u)/4))) (_B 16 (_L (h)) (_B 17 (_L (c)) (_L (y))))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_n 0) (_v 0))) (_L (_le (_n 0) (_v 1)))) (_B 3 (_L (_le (_n 0) (_v 2))) (_B 4 (_L (_le (_n 0) (_v 3))) (_L (_le (_v 3) (_n 1)))))) (_B 7 (_B 6 (_L (_le (_n 0) (_v 4))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 5)) (_v 6))))) (_B 8 (_L (_le (_s (_v 4) (_v 3)) (_m 2 (_v 7)))) (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 4) (_v 3)))) (_L (_le (_n 0) (_v 8))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_m 2 (_v 9)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 9)) (_n 1))))) (_B 13 (_L (_le (_n 64) (_v 11))) (_B 14 (_L (_le (_v 2) (_v 3))) (_L (_le (_v 5) (_s (_v 4) (_v 6))))))) (_B 17 (_B 16 (_L (_le (_s (_v 4) (_v 6)) (_v 5))) (_L (_le (_s (_v 11) (_m 1 (_v 12))) (_a (_v 4) (_v 0))))) (_B 18 (_L (_al (_le (_v 2) (_n 0)) (_le (_n 2) (_v 4)))) (_B 19 (_L (_le (_v 10) (_n 0))) (_L (_le (_n 0) (_v 10)))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_le (_n 1) (_v 13))) (_L (_al (_le (_s (_s (_a (_v 8) (_m 2 (_v 11))) (_v 6)) (_v 4)) (_m 1 (_v 13))) (_le (_s (_s (_m 2 (_v 11)) (_v 4)) (_v 0)) (_m 2 (_v 13)))))) (_B 23 (_L (_le (_m 4 (_v 14)) (_a (_v 3) (_v 10)))) (_B 24 (_L (_le (_a (_v 3) (_v 10)) (_a (_m 4 (_v 14)) (_n 1)))) (_L (_le (_n 16) (_v 15)))))) (_B 27 (_B 26 (_L (_le (_n 0) (_v 16))) (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 17)) (_v 11)) (_le (_a (_v 11) (_m 2 (_v 15))) (_a (_a (_v 3) (_v 10)) (_v 17)))))) (_B 28 (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 17)) (_s (_v 11) (_m 2 (_v 15)))) (_le (_v 11) (_a (_a (_v 3) (_v 10)) (_v 17))))) (_B 29 (_L (_le (_m 4 (_v 15)) (_v 11))) (_L (_le (_s (_v 11) (_m 4 (_v 15))) (_v 16))))))) (_B 35 (_B 32 (_B 31 (_L (_le (_s (_s (_v 13) (_v 15)) (_n 1)) (_v 17))) (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 564 (_v 1))) (_m (-9998) (_v 2))) (_m 3283 (_v 5))) (_m 4991 (_v 4))) (_m (-2092) (_v 3))) (_m (-1724) (_v 6))) (_m (-3277) (_v 11))) (_m 2899 (_m 1 (_v 12)))) (_m 101 (_v 16))) (_m 380 (_v 17))) (_n 0)))) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 37 (_B 36 (_L _0) (_L _0)) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))))))) (_J 21 (_V 15 0x31f04740a78047429c012f0a6411d029521f90a400e7428e20fe0a340d7428c04740a24542c28610730a14e6082841ba70a0450c4280) (_J 27 (_V 15 0x11f0fea0a79947439b829b0b5e0a601fd42950e6e0a4c2d4c290370e0cfa0a359c301a1428606b80a1022e42814200) (_C 7 (-1) (_V 4 0x220010701050104) (_J 17 (_C 9 (-1) (_V 3 0x2210113010b) (_C 0 0 (_C 14 (-1) (_V 4 0x423011701130103) (_C 3 0 (_V 13 0x26a02a4011f017c0a6d946405f02920cfa0a442d4c290370e020c06850a181fd428508b90a0420dc280) (_J 26 (_C 7 0 (_C 13 63 (_V 7 0x226022501220115020c01070104) (_C 5 0 (_V 9 0x327012403220220010f0108010604020101) (_V 14 0x4e3c2a702e00a80047c05f029b6519017c0a489c382910b530a401af028e020c01700a2020e028402340a046f18280))) (_V 14 0xfea0a94047c05f029b6519017c0a4833e82910b530a40dc3808301fd428806850a1806cc28408b90a0420dc280)) (_V 15 0x3fa82a0011f651d017c0a680590298017c0a4833e82910b530a40dc399c301fd428806850a1806cc28408b90a0420dc280)))) (_V 14 0x8370a883fa82a0011f017c0a6d946405f02920cfa0a442d4c290370e020c07f50a201a1428601b30a1022e4281))) (_C 7 0 (_V 4 0x221011101070104) (_V 14 0xfea0a84047c05f029b6519017c0a482d4c290370e0cfa0a3408301fd428806850a183ab428408b90a0420dc280)))))) 32 ⟨⟨⟨⟨⟨rr0,rr1⟩,⟨rr3,⟨rr5,rr6⟩⟩⟩,⟨⟨rr7,rr9⟩,⟨rr10.1,⟨rr10.2,rr11⟩⟩⟩⟩,⟨⟨⟨rr17.1,rr17.2⟩,⟨rr20,⟨rr23,rr24.1⟩⟩⟩,⟨⟨rr24.2,rr25⟩,⟨rr26,⟨rr27.1,rr27.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr27.2.2,rr28⟩,⟨rr29.1,⟨rr29.2,rr30⟩⟩⟩,⟨⟨rr33,rr35⟩,⟨rr37,⟨rr39,rr44⟩⟩⟩⟩,⟨⟨⟨rr45,rr47⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0:0 ≤ i := by clear * - ii;omega
  have rr1:0 ≤ b := by clear * - bn;omega
  have rr3:0 ≤ v := by clear * - vn;omega
  have rr4:i+v ≤ 1 := by clear * - iv;omega
  have rr5:0 ≤ e := by clear * - en;omega
  have rr6:e ≤ 1 := by clear * - eu;omega
  have rr9:4*v-3*i+b ≤ 2*k-w := by clear * - so;omega
  have rr10:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e := by clear * - er;omega
  have rr11:0 ≤ a := by clear * - an;omega
  have rr12:0 ≤ z := by clear * - zn;omega
  have rr14:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u := by clear * - ord;omega
  have rr15:-1 ≤ D := by clear * - lo;omega
  have rr16:2*(u/2)-u ≤ D := by clear * - lo;omega
  have rr17:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1 := by clear * - ii;omega
  have rr20:64 ≤ g := by clear * - ge gd;omega
  have rr21:64*(g/64) ≤ g ∧ g ≤ 64*(g/64) := by clear * - gd;omega
  have rr22:0 ≤ z ∧ z ≤ 0 := by clear * - zz;omega
  have rr23:v ≤ e := by clear * - ve ii iv en;omega
  have rr24:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - high;omega
  have rr25:w ≤ 2*r+i-4*v := by clear * - high;omega
  have rr26:5*w ≤ 4*g+4*r-2*e+5*i+2 := by clear * - high;omega
  have rr27:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a := by clear * - high ii iv;omega
  have rr28:4*((e+u)/4) ≤ e+u ∧ e+u ≤ 4*((e+u)/4)+1 := by clear * - tw4;omega
  have rr29:16 ≤ h := by clear * - hh;omega
  have rr31:h ≤ 16 ∨ 32 ≤ h ∧ h ≤ 32 ∨ 64 ≤ h := by clear * - gap;omega
  have rr32:0 ≤ c := by clear * - cn;omega
  have rr33:-h-e-u+4*((e+u)/4) ≤ y := by clear * - yl tw4;omega
  have rr34:e+u+y ≤ g ∨ g+2*h ≤ e+u+y := by clear * - roundG;omega
  have rr35:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y := by clear * - round2;omega
  have rr36:e+u+y ≤ g-2*h ∨ g ≤ e+u+y := by clear * - rMinus;omega
  have rr37:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y := by clear * - rPlus;omega
  have rr38:4*h ≤ g := by clear * - lower es ge;omega
  have rr39:g ≤ 4*h ∨ 8*h ≤ g := by clear * - upper es;omega
  have rr40:g ≤ 8*h ∨ 12*h ≤ g := by clear * - gt3 es;omega
  have rr41:g ≤ 12*h ∨ 16*h ≤ g := by clear * - gt4 es;omega
  have rr42:g ≤ 4*h ∨ 12*h ≤ g ∨ g ≤ c := by clear * - cd es;omega
  have rr43:g-4*h ≤ c := by clear * - cg es;omega
  have rr44:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (i)) (_L (b))) (_B 3 (_L (v)) (_L (e)))) (_B 6 (_B 5 (_L (k)) (_L (w))) (_B 7 (_L (r)) (_B 8 (_L ((r-e)/2)) (_L (a)))))) (_B 14 (_B 11 (_B 10 (_L (z)) (_L (u))) (_B 12 (_L (D)) (_B 13 (_L (u/2)) (_L (g))))) (_B 16 (_B 15 (_L (g/64)) (_L ((e+u)/4))) (_B 17 (_L (h)) (_B 18 (_L (c)) (_L (y))))))) (_B 58 (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_n 0) (_v 0))) (_B 2 (_L (_le (_n 0) (_v 1))) (_L (_le (_n 0) (_v 2))))) (_B 5 (_B 4 (_L (_le (_a (_v 0) (_v 2)) (_n 1))) (_L (_le (_n 0) (_v 3)))) (_B 6 (_L (_le (_v 3) (_n 1))) (_L (_le (_a (_s (_m 4 (_v 2)) (_m 3 (_v 0))) (_v 1)) (_s (_m 2 (_v 4)) (_v 5))))))) (_B 10 (_B 8 (_L (_le (_s (_v 6) (_v 3)) (_m 2 (_v 7)))) (_B 9 (_L (_le (_m 2 (_v 7)) (_s (_v 6) (_v 3)))) (_L (_le (_n 0) (_v 8))))) (_B 12 (_B 11 (_L (_le (_n 0) (_v 9))) (_L (_le (_m 1 (_v 10)) (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5))))) (_B 13 (_L (_le (_a (_s (_a (_v 9) (_v 4)) (_v 6)) (_v 5)) (_m 1 (_v 10)))) (_L (_le (_g (_n 1)) (_v 11))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_s (_m 2 (_v 12)) (_v 10)) (_v 11))) (_B 16 (_L (_le (_m 2 (_v 12)) (_v 10))) (_L (_le (_v 10) (_a (_m 2 (_v 12)) (_n 1)))))) (_B 19 (_B 18 (_L (_le (_n 64) (_v 13))) (_L (_le (_m 64 (_v 14)) (_v 13)))) (_B 20 (_L (_le (_v 13) (_m 64 (_v 14)))) (_L (_le (_n 0) (_v 9)))))) (_B 25 (_B 23 (_B 22 (_L (_le (_v 9) (_n 0))) (_L (_le (_v 2) (_v 3)))) (_B 24 (_L (_le (_v 5) (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)))) (_L (_le (_s (_a (_m 2 (_v 13)) (_v 8)) (_v 6)) (_v 5))))) (_B 27 (_B 26 (_L (_le (_v 5) (_s (_a (_m 2 (_v 6)) (_v 0)) (_m 4 (_v 2))))) (_L (_le (_m 5 (_v 5)) (_a (_a (_s (_a (_m 4 (_v 13)) (_m 4 (_v 6))) (_m 2 (_v 3))) (_m 5 (_v 0))) (_n 2))))) (_B 28 (_L (_al (_le (_v 2) (_n 0)) (_bo (_le (_v 8) (_n 1)) (_le (_n 1) (_v 8))))) (_L (_le (_m 4 (_v 15)) (_a (_v 3) (_v 10))))))))) (_B 43 (_B 36 (_B 32 (_B 30 (_L (_le (_a (_v 3) (_v 10)) (_a (_m 4 (_v 15)) (_n 1)))) (_B 31 (_L (_le (_n 16) (_v 16))) (_L (_al (_le (_v 16) (_n 16)) (_al (_bo (_le (_n 32) (_v 16)) (_le (_v 16) (_n 32))) (_le (_n 64) (_v 16))))))) (_B 34 (_B 33 (_L (_le (_n 0) (_v 17))) (_L (_le (_a (_s (_s (_g (_v 16)) (_v 3)) (_v 10)) (_m 4 (_v 15))) (_v 18)))) (_B 35 (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 18)) (_v 13)) (_le (_a (_v 13) (_m 2 (_v 16))) (_a (_a (_v 3) (_v 10)) (_v 18))))) (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 18)) (_a (_v 13) (_m 2 (_v 16)))) (_le (_a (_v 13) (_m 4 (_v 16))) (_a (_a (_v 3) (_v 10)) (_v 18)))))))) (_B 39 (_B 37 (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 18)) (_s (_v 13) (_m 2 (_v 16)))) (_le (_v 13) (_a (_a (_v 3) (_v 10)) (_v 18))))) (_B 38 (_L (_al (_le (_a (_a (_v 3) (_v 10)) (_v 18)) (_a (_v 13) (_m 4 (_v 16)))) (_le (_a (_v 13) (_m 6 (_v 16))) (_a (_a (_v 3) (_v 10)) (_v 18))))) (_L (_le (_m 4 (_v 16)) (_v 13))))) (_B 41 (_B 40 (_L (_al (_le (_v 13) (_m 4 (_v 16))) (_le (_m 8 (_v 16)) (_v 13)))) (_L (_al (_le (_v 13) (_m 8 (_v 16))) (_le (_m 12 (_v 16)) (_v 13))))) (_B 42 (_L (_al (_le (_v 13) (_m 12 (_v 16))) (_le (_m 16 (_v 16)) (_v 13)))) (_L (_al (_le (_v 13) (_m 4 (_v 16))) (_al (_le (_m 12 (_v 16)) (_v 13)) (_le (_v 13) (_v 17))))))))) (_B 50 (_B 46 (_B 44 (_L (_le (_s (_v 13) (_m 4 (_v 16))) (_v 17))) (_B 45 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 10009 (_v 0))) (_m 564 (_v 1))) (_m (-9998) (_v 2))) (_m 3283 (_v 4))) (_m 4991 (_v 6))) (_m (-2092) (_v 3))) (_m (-1724) (_v 5))) (_m (-3277) (_v 13))) (_m 2899 (_m 1 (_v 11)))) (_m 101 (_v 17))) (_m 380 (_v 18))) (_n 0))) (_L _0))) (_B 48 (_B 47 (_L _0) (_L _0)) (_B 49 (_L _0) (_L _0)))) (_B 54 (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))) (_B 56 (_B 55 (_L _0) (_L _0)) (_B 57 (_L _0) (_L _0))))))) (_B 82 (_B 70 (_B 64 (_B 61 (_B 59 (_L _0) (_B 60 (_L _0) (_L _0))) (_B 62 (_L _0) (_B 63 (_L _0) (_L _0)))) (_B 67 (_B 65 (_L _0) (_B 66 (_L _0) (_L _0))) (_B 68 (_L _0) (_B 69 (_L _0) (_L _0))))) (_B 76 (_B 73 (_B 71 (_L _0) (_B 72 (_L _0) (_L _0))) (_B 74 (_L _0) (_B 75 (_L _0) (_L _0)))) (_B 79 (_B 77 (_L _0) (_B 78 (_L _0) (_L _0))) (_B 80 (_L _0) (_B 81 (_L _0) (_L _0)))))) (_B 94 (_B 88 (_B 85 (_B 83 (_L _0) (_B 84 (_L _0) (_L _0))) (_B 86 (_L _0) (_B 87 (_L _0) (_L _0)))) (_B 91 (_B 89 (_L _0) (_B 90 (_L _0) (_L _0))) (_B 92 (_L _0) (_B 93 (_L _0) (_L _0))))) (_B 100 (_B 97 (_B 95 (_L _0) (_B 96 (_L _0) (_L _0))) (_B 98 (_L _0) (_B 99 (_L _0) (_L _0)))) (_B 103 (_B 101 (_L _0) (_B 102 (_L _0) (_L _0))) (_B 105 (_B 104 (_L _0) (_L _0)) (_B 106 (_L _0) (_L _0)))))))) (_J 34 (_C 7 22 (_C 12 39 (_J 36 (_V 17 0x52c01f90aac9e8c2a42f0f0a84614c29e2f0f0a74e7602980e050a44e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_C 7 21 (_V 14 0xa2f042e031806110210020c020a0309050701060505030307020101) (_C 15 19 (_V 17 0xb0b40ac13ed02ad032c04740a9004bc2a02c2d0a74ea7829853490a4487e428d27b90a309ee428a3a9e0a249f6828727190a186294285273a0a08b6d4281) (_J 27 (_C 0 0 (_V 14 0x331042e0a2d031806110210020c020a030905070106050504020101) (_V 18 0x14d242b104ac0ac1d8d82af43fe0ab818b023a02a4025e0a8004ac29c20980a6c87cc29821ff0a410fc828d17ec0a305fb028a21f30a24ec6c288326f0a18fe9c281)) (_V 17 0x3a9e0ac561682ae4fb40ab40cb011d02a4012f0a80ea7829853490a44b0b429021f90a349ee428c27b90a289f6828727190a191348285273a0a08b6d4281))))) (_J 36 (_V 19 0x50960ab93ed02ad032c012f0aad40102a454780a851b5029e54780a74ea7829806520a3c87e428e27b90a309ee428a3a9e0a249f6828727190a183e98284273a0a08b6d4281) (_C 12 40 (_C 7 21 (_V 16 0x1430012604220421041d06180711040c040a06090a070206060506030e020201) (_J 31 (_C 15 19 (_V 5 0x431022e011d010f0104) (_J 39 (_C 3 0 (_C 0 0 (_V 16 0x6330632142d012604220421041d06180711040c040a06090a07020608020201) (_C 11 (-1) (_C 4 40 (_V 13 0x33501340230022e0115010e010b010801060104030307020101) (_V 18 0x33e10ad538c82b35f1c0ac8d7182af022c9426a82402500a872880094029d0cc30a6138702961ae30a405a9828d1a3b0a3068ec28a0cc30a2411a0281)) (_V 18 0xb530ad038502b3052c0ac851702b00aae0abc04b194ac05f02a401940a7c15d829805b20a58155c29003db0a300f6c28a05760a2428b828808570a182a2c281))) (_J 27 (_C 4 41 (_V 18 0xea782b343f20aca6b102b043f20ab80cb004bc2ab344c0a9c3c502a213880a87a5d029f13880a744b9429521f90a384b9428b4d620a209c64286273a0a08b6d4281) (_V 18 0x33e10acc82242b22d4c0ab808b328acc0ac2a730e10a88cf642a1f7ad0a7ccf6429d4e1c0a6c330c29816a60a3868ec28c1a3b0a28330c28904680a0538c8280)) (_V 19 0x3a9e0acc25502b243f20ab93ed02ad032c05230a9926c82a24e260a8404bc2a0399a0a7d389829d3a9e0a6087e428e27b90a309ee428a27da0a1c9c64286273a0a08b6d4281))) (_V 15 0x42f0a2d0627301e03180210020c020a0309050701060505030307020101))) (_J 31 (_V 15 0x42f0a2d0626181f03180210020c020a0309050701060505030307020101) (_V 15 0x42f0a2d0626181f03180210020c020a0309050701060505030307020101)))) (_V 17 0x1c2f322d062618221821181d0f180e0f0a0c0a0a0f091907050601050f0323020501)))) (_J 36 (_V 17 0x52c01f90aac9e8c2a42f0f0a84614c29e2f0f0a74e7602980e050a44e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_J 31 (_J 39 (_V 17 0x26900ab404b194ac327c2a7372201b30a84d70c29f01b30a742d4c2960b530a34dc30dc284d2028806850a18069c28308b90a0454c4280) (_V 17 0x52c01f90aac38142a727a30a88bc3c2a139350a78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280)) (_J 31 (_C 7 44 (_C 12 79 (_V 15 0x4300a2f0626181f03180210020c020a0309050701060505030307020101) (_V 19 0x43f20ac1bb302af0e120ab80cb0464c2a64fea0a8951782a1012f0a81517829d43f20a6087e428e2df10a30b7c428a43f20a24dd982872a350a1825502833cfe0a08c344281)) (_J 39 (_V 17 0x26900abcd70c2ae012c652b0c9f0a9cdc8806cc2a101b30a742d4c2960b530a34dc30dc284d2028806850a18069c28308b90a0454c4280) (_V 17 0x52c01f90aac38142a727a30a88bc3c2a139350a7cbc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280))) (_C 0 0 (_C 7 89 (_V 16 0xa2f032e0426022202210e1f021d0318020c020a030905070106030504020101) (_C 14 4 (_V 18 0xd70c00ec269002af042c01b30a9b70881b302a101940a801b3029d2d4c0a58d70c2932d4c0a377033702934802881a140a181a7028322e40a055310280) (_J 42 (_C 7 111 (_V 17 0x50c407002b0062e012604220421041d06180712040c040a06090a070206060508020201) (_C 14 5 (_V 18 0xd70c00eca69002b1042c01b30a9b70881b302a101940a801b3029d2d4c0a58d70c2932d4c0a377033702934802881a140a181a7028322e40a055310280) (_V 18 0x121002b2142c2f0f0a9a7a302a2bc3c0a841f902a0bc3c0a779d8029801210a4b89f028d9e8c0a327a3028ae7600a273e1028604e40a14c3e0282fb940a067da0280))) (_J 42 (_V 17 0x52c01f90aac38142aa27a30a88bc3c2a171490a7cbc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_V 18 0x905003b0142c07e40aa8bc3c2a69e8c0a8af0f02a1bc3c0a779d8029809050a4b89f028d9e8c0a327a3028ae7600a273e1028604e40a14c3e0282fb940a067da0280))))) (_V 17 0x27da0ab814b030302a627a30a88bc3c2a101f90a80048429f2f0f0a74e760298389f0a349e8c28c27a30a28e76028933e10a1804e42850c3e0a08fb94281)))))) (_C 7 20 (_V 9 0x62d01190118021101090307030501030502) (_J 39 (_J 35 (_C 7 21 (_C 15 21 (_C 12 41 (_V 18 0x161682b04fb40ab80cb004bc2ab010b0a9c11d02a23a9e0a61560c2912c2d0a4087e428d27b90a309ee428a3a9e0a249f6828727190a191348285273a0a08b6d4281) (_V 19 0x43f20ac004b0a03af5c240ab80cb004bc2ab010b0a9c11d02a24b0a0a7412a82993a9e0a61560c29121f90a38927428c249d0a28ea782892e120a1c962c28633aa0a08b09c281)) (_J 31 (_V 17 0x16ae02af13d40ab408b328ac96102a702f80a8a4d2029f16ae0a700fac29a13870a64669829516a60a34669828b09ea0a2060f828504680a049c50280) (_J 31 (_V 10 0x122e0626181f011a051805090907070505030502) (_V 10 0x122e0626181f011a051805090907070505030502)))) (_J 31 (_V 16 0xfe802ae022cca2b15e00a9c0be02a254b80a7c0868143c2990c840a580be029516a60a340be028b1fd00a202d5c2860fbf0a049c50280) (_J 31 (_C 7 42 (_C 15 42 (_V 18 0x2c2d02b14fb40ac00cb14d242a604740a8804bc2a001560c0e7cb0b429d3a9e0a6087e428d27b90a309ee428a3a9e0a249f6828727190a186294285273a0a08b6d4281) (_V 18 0x2d5c0ac60b502b0012c1bc30a9805f02a2652072040a7c2d5c29c27190a644e282980cd30a542d4c28d0cd30a2c4e28289416a0a1d59a428575560a0808d0281)) (_V 16 0xfe802b054b80abc08b328ac57802a702f80a880868143c2990c840a580be029516a60a340be028b1fd00a202d5c2860fbf0a049c50280)) (_C 7 84 (_V 10 0x62f0226081f0119011801090307030501030502) (_C 7 85 (_C 15 85 (_C 0 0 (_V 15 0x33208310a300626181f021d0318020c020a030905070106030504020101) (_V 18 0x2ac182b29a280ac66ab02af0c2c04bc0aac10b02a711d00a889a2829d24390a64fdc829887e40a3452e828c14ba0a28fdc82894d560a215d3c28619780a09c6fc281)) (_C 14 4 (_V 18 0x24d2003b25ab80ac44f502af022cca2bb22702f80a885ab829c03eb0a684e1c29919a60a54934829316a60a34669828b09ea0a2060f828504680a049c50280) (_V 10 0x6002b21230011a0518061205090907070505030502))) (_C 14 4 (_V 17 0x152e003b13fa00ac008b328aec89c0be02a2021a050f0a64321029602f80a5454b829316a60a340be028b1fd00a202d5c2860fbf0a049c50280) (_C 7 106 (_C 12 212 (_V 19 0x585a0acd3ed02b21560c00ec40cb004bc2ab010b0a9c11d02a23a9e0a61560c2922c2d0a4087e428d27b90a309ee428a3a9e0a249f6828727190a191348285273a0a08b6d4281) (_V 19 0x5a982b382c40ac81c81003b1012c652b5927017c0a889c4c299138a0a60333c2951c810a482d4c28e0ccf0a2c4e2828941620a1c08192c2828575460a0808d8281)) (_C 14 5 (_V 17 0x152e003b33fa00ac808b328aec89c0be02a2021a050f0a64321029602f80a5454b829316a60a340be028b1fd00a202d5c2860fbf0a049c50280) (_C 7 127 (_V 10 0x634803301190118021201090307030501030502) (_C 14 6 (_C 3 0 (_C 12 255 (_V 18 0x178782b730480ad83ed1003b3052c01f90aac06f42a7076c0a88e7602983ed10a48bc3c290389f0a349e8c28c27a30a28e76028933e10a1830f82823ee50a049f68280) (_V 17 0x10fc82b716340ad82d41003b5032c012f0aac042c2a704740a880d8829a29b10a6499b42952d410a4c87e428e266d0a2c1818c6c828206a20a04ea78280)) (_J 27 (_V 17 0x149c0ad8193a003b54bc40ad008b328aec89c0be02a220c00a6c041429a02f80a5464e829316a60a340be028b25e20a202d5c2860fbf0a049c50280) (_C 7 128 (_C 12 255 (_V 18 0x3be02b90a930adc78182b4022cca2bb22702f80a8811c82990a930a601df029016a60a34121028c04840a283c0c2880f150a181134285137d0a047204280) (_V 19 0xb5302b919d50ad83c44003b55a4a0ad008b328aec89c0be02a2138f0a6c4e0c299138f0a5c66782953c440a4c5a9828e199e0a2cb4942880406046c0a04ea8c280)) (_V 18 0xb3f82b803170adc0cbc2b603be000ed408b328aec89c0be02a208300a640c5c29802f80a543be029316a60a340be028b167f0a202d5c2860fbf0a048ff4280)))) (_C 7 148 (_V 10 0x636803501190118021201090307030501030502) (_C 14 7 (_C 7 149 (_C 12 297 (_V 19 0x20c00ae430f82b60472000ed408b328aec89c0be02a213770a60472029210600a405a9828d0d680a3035a028a13770a24187c28813870a1834c428517ef0a044e74280) (_C 15 149 (_V 20 0x4b0a03ba43f20ae570902b81560c00ed40cb004bc2ab010b0a9c11d02a24b0a0a7412a82993a9e0a61560c29221f90a38927428c249d0a28ea782892e120a1c962c28633aa0a08b09c281) (_V 18 0x16ae02ba0934800edc4f502b6022cca2bb22702f80a885ab829c03eb0a684e1c29919a60a54934829316a60a34669828b09ea0a2060f828504680a049c50280))) (_V 17 0xfe802b8054b800edc08b328aec89c0be02a2021a050f0a64321029602f80a5454b829316a60a340be028b1fd00a202d5c2860fbf0a049c50280)) (_C 7 170 (_V 18 0x2abc02b80e40800edc08b328aec89c0be02a22c2d0a649c5029802f80a54e40829216a60a340be028b27140a2555e02870b570a19a3202858ff40a083efc281) (_C 14 8 (_V 17 0x1526003b93f880ae008b328aec89c0be02a205190a64317029602f80a54549829316a60a340be028b1fc40a202d5c28618040fbf0a049c50280) (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 572 (_V 18 0x178782ba1795400ee43cb017ac2ab05370a9c59102a2ad880a6179542928d2d0a42a77428d76e90a31dba428aad880a266e8c28690d80a1492e8282bcaf0a05de38280) (_C 7 191 (_V 19 0x621303bb16a60ae86c29003b9032c012f0aac042c2a704740a89d4e42993a9e0a6099b42956c290a4887e428e266d0a2cea78289c4260a1c181b8478285015fd20e081a88281) (_C 15 191 (_V 19 0x3f2480ef0096d883bb87e40ae848b01c682ab06420a9c6ae02a2fc920a746ce4298c5480a5b2f5828e16040a30581028a1b390a2404b6c43887e6d0a1adcac284a6150a040511ec380) (_E (_s (_m 6 (_v 18)) (_m 1 (_v 13))) 2 (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 574 (_C 3 0 (_V 8 0xc3f083e013d183c03270622061c0c10) (_E (_s (_m 3 (_v 15)) (_m 1 (_v 13))) 0 (_C 8 0 (_C 14 9 (_J 27 (_V 18 0xcf6e003c2755a0b06e5302bf0b570af409ba303bb062c025e0aac906c2a74cf20a8ba95029b755a0a5d33c8295cf6e0a4d0fc828d4cf20a2c04dd183880d380a07aa58280) (_Z 65 67)) (_V 8 0x4002c2043e013d03270622041206100605)) (_V 19 0x3a650b0452602c020c00af8f7202bc24ba0aec18b009782ab02160a9c23a02a23a650a60c48029043f20a34a0e028c28380a2849742883a950a189e4c28547cd0a04eb5c280)) (_V 18 0x394402c0662c0af804cc203bb0c2c04bc0aac10b02a711d00a8aaf3029c3a650a64916829599420a421f9028d245a0a2e66102883ac50a1a18a028555350a07a9e0280))) (_C 12 383 (_V 17 0x3f8a0afc86c82be1a140aec08b328aec89c0be02a203230a68464c29915be0a544b1828e03e00a3456f828b0d0a0a2007d0286065c0a049c50280) (_C 14 9 (_V 18 0x2dfe800f0389f02bf63640aec28b00fc82ab037a0a9c3b602a2138f0a69863c29980160a56dfe8293713e0a3a005828b31b20a2050181f00285161c0a070d90280) (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 636 (_V 18 0x178782c11795400f003cb017ac2ab05370a9c59102a2ad880a6179542928d2d0a42a77428d76e90a31dba428aad880a266e8c28690d80a1492e8282bcaf0a05de38280) (_E (_s (_m 3 (_v 15)) (_m 1 (_v 13))) (-1) (_V 18 0x5e5503c26e411e2c0bd60aac29b82a72c880a88046bfc39d015b100e629438054c5438dedd20a33b74828a015b100e2404dd1838606b10a1525d028201795e0e07bc70280) (_C 12 425 (_V 4 0x343014140400112) (_E (_s (_m 3 (_v 7)) (_m 1 (_v 13))) (-2) (_V 18 0x390202c42c43082c03280aac0b202a70be00a8ac3542999c500a602fd8295160e5a820a342fd828b9c500a240558303872d510a18068d303850240280e08fbc4281) (_C 15 213 (_V 4 0x345014240400112) (_E (_s (_m 3 (_v 15)) (_m 1 (_v 13))) 1 (_J 27 (_E (_s (_m 3 (_v 4)) (_m 2 (_v 13))) 2 (_C 0 0 (_C 14 10 (_V 4 0x4049014603450113) (_E (_s (_m 3 (_v 4)) (_m 2 (_v 13))) (-1) (_V 12 0x54a12480442031c03180315030b03090606030518020601) (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 701 (_V 18 0xe9982cb33e10b283a7c003c9062c025e0aac08582a708e80a8ba95029b26490a60e9f029257990a410fc828d4eb10a313ac428a26490a24e7c02850d380a07aa58280) (_C 7 234 (_V 4 0x34c404901440112) (_E (_s (_m 3 (_v 7)) (_m 1 (_v 13))) 0 (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 703 (_V 19 0x27a20b39dca02cc29f30b2808c02c2062c025e0aac08582a708e80a88069029cea540a6c21fc2983b730a410fc828d30e70a30c39c28a087f0a24ee502880d380a07aa58280) (_C 14 11 (_V 4 0x404f014d034c0113) (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 765 (_V 18 0xe9982d00e9f000f3ccf842ca062c025e0aac08582a708e80a8ba95029b26490a60e9f029257990a410fc828d4eb10a313ac428a26490a24e7c02850d380a07aa58280) (_C 12 511 (_V 4 0x3510150404f0112) (_C 14 12 (_V 18 0x16a0800f4a1f902d116340b1018b009782ab02160a9c23a02a20ba00a6c314429a37a10a6533682955a820a4d0fc828e4cda0a2c85382880c060d440a05d4f0280) (_E (_s (_m 3 (_v 12)) (_m 1 (_v 13))) 829 (_V 18 0xe9982d30e9f000f48cf842ca062c025e0aac08582a708e80a8ba95029b26490a60e9f029257990a410fc828d4eb10a313ac428a26490a24e7c02850d380a07aa58280) (_E (_s (_m 3 (_v 7)) (_m 1 (_v 13))) (-1) (_E (_s (_m 6 (_v 18)) (_m 1 (_v 13))) (-3) (_C 3 0 (_V 8 0x3560254014801190118010903070402) (_C 8 0 (_V 18 0x3aad02d70172da0f585a8c2d52c53019f080f1030b012f02ab48150a9e66882a201d4a80e6faad029799e40a55083a1e8828d99e40a2c09ba303881a700a040754b0380) (_V 7 0x55706540548011a051809070705))) (_V 18 0x4e582d527b80b50594cf73c2ca062c364e0a99b2702a3025e0a83a95029b44130a6084390f4428d6c7b0a31b1ec28a44130a24ee502870d380a07aa58280)) (_V 18 0x135002d42c5306740b2830b012f02ab042c0a9c47402a23aef0a64492029812120a55083a1e8828d12120a2c492028973e00a20e8ec28654ab0a07ae30280)))))))) (_V 16 0x54b82cd164c022cca2bb22702f80a880868143c2990c840a580be029516a60a340be028b1fd00a202d5c2860fbf0a049c50280)))))) (_V 18 0x1a3620f2004202c59aac0b1060b025e02ab08580a9c8e802a2421c6f1d0a64c63829823e20a54043f2038d23e20a2cc638289e8020a221fcc28632f00a0af34c281)) (_V 17 0x16ae02c7584601080b1618302c4182c09780aac21602a723a00a88071c7039b0f570a69e23429923a00a54043f2038d23a00a2f244828834e00a040b9460380)) (_E (_s (_m 3 (_v 7)) (_m 1 (_v 13))) (-1) (_V 18 0x234000f200c36403c701b80b14a0b03f202ab0de80a9ced802a26e1c900a0a6a8fdc299030d900e60ef3829501c4f80e34ef3828b034e000e1f8a5428603b09a0e1404ead4381) (_V 18 0x157ec0f2256582c702680b14e0b058602ab13780a9d4c802a29a1c0cbc0a6b963429995960a614ee8295027a280e354ee828b0203e20e2004f4dc38601b8970e040ec268380))) (_V 17 0x78d82c61645069c0b1008b328aec89c0be02a216ae0a700fac29a13870a64669829516a60a34669828b09ea0a2060f828504680a049c50280)))))))))) (_V 17 0x179542bddc3a3c2cee770a980773b83a317ac0a800ad880398014a0a380a98a838d01dba40e30076e9038a02b6200e2409ba303860d620a164ba028202f2bc0e040778e0380))))))))))))))))))) (_V 16 0x48b01c682ab139e0a9c6ae02a3167f0a6926c02998c4a0a606ae02950d9e0a472f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280)) (_J 42 (_V 3 0x22a01270111) (_J 42 (_J 37 (_C 15 63 (_J 35 (_V 17 0x52c01f90aac38142aa27a30a8cbc3c2a122030a78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_V 17 0xbc3c0ab814b007e42ab3d140aa81db02a302f2bc0e78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280)) (_J 35 (_V 17 0x880c0ab92cb0765c2abb0480aa809d2403a302e3e40e840b078439d0363a80e600d454438d02528d0e30094a3438a0363a80e240c28bc38612570a16de8828203af6b0e04095718380) (_C 7 63 (_V 10 0x62f022a181e0119011801090307030501030502) (_C 12 127 (_J 27 (_V 19 0xbba0ac051702af02180ab804b194ac05f02a3045c0a7a187016c829b05760a6017742900b530a340f6c28c03db0a2815d82890a2e0a20215c2860a8b0a043850280) (_V 18 0x13770ac483002b00c3e0abc08b328ac44582aa02f80a8f570029e13770a60418029016a60a3435a028c0d680a28187c28813870a1834c428517ef0a044e74280)) (_J 41 (_J 31 (_V 17 0x389f02b063640abc28b00fc82abbb740aa43b602a3089dd80e7c4e3c29a618f0a660058295713e0a3a005828b31b20a2050181f00285161c0a070d90280) (_J 31 (_C 7 127 (_V 17 0x2abc02b2022cca2b38500aa80be02a302ac780e7cb0b429927140a600be029516a60a340be028b27140a2555e02870b570a19a3202858ff40a083efc281) (_V 17 0x73e00ac80735603b1062c025e0aaca2802a908e80a8c6efc2990c740a6023a029543f20a3423a028b0c740a24e7c028822050a1832f02822f3d0a05a320280)) (_V 16 0x48b01c682ab06000aa46ae02a306780a7c59fc29a49b00a6631282981ab80a572f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280))) (_V 17 0x52c01f90aac38142a927a30a94bc3c2a10ad10a78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280)))))) (_C 14 4 (_V 17 0x180000eb848b01c682ab1ab80a960fa029e167f0a6926c02998c4a0a606ae029506000a4f2f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280) (_C 7 106 (_V 18 0xaaf00abc3850003ae022cca2b02f80a943aa029e2c2d0a649c5029802f80a54e14029216a60a340be028b27140a2555e02870b570a19a3202858ff40a083efc281) (_C 14 5 (_V 17 0x576000ec0fe202af022cca2b02f80a943aa029e05190a64317029602f80a54576029316a60a340be028b1fc40a202d5c28618040fbf0a049c50280) (_C 7 127 (_V 10 0x631803001190118021201090307030501030502) (_C 14 6 (_J 31 (_V 17 0x7ee000ec988402b1062c025e0aac23a02a112600a7c23a029d174b0a6455702981fb80a4d0fc828d155c0a24c42028826790a1832f028233b10a057f80280) (_J 31 (_V 17 0x180000ec848b01c682ab1ab80a960fa029f167f0a6926c02998c4a0a606ae029506000a4f2f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280) (_V 4 0x4032012a0c1f0113))) (_J 31 (_V 16 0x2e8002b2122c071a0aac6ae02a137200a7c6ae029d13870a68f150299982a0a600ba0292cbd60a3660a8289736b0a19b0282859b130a071e28280) (_J 31 (_C 14 10 (_V 17 0x180000ed048b01c682ab1ab80a960fa029f167f0a6926c02998c4a0a606ae029506000a4f2f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280) (_C 7 234 (_V 17 0x27c402b50d56000ed018802b3022cca2b02f80a840be029d27b90a649c5029835580a485a9828d27140a253e202870cd30a197f8028584140a0844ec281) (_C 14 11 (_V 17 0x7ee000ed988402b512600acc18b009782ab08e80a8423a029d174b0a6455702981fb80a4d0fc828d155c0a24c42028826790a1832f028233b10a057f80280) (_V 16 0x2e8002b637200acc48b01c682ab1ab80a846ae029d13870a68f150299982a0a600ba0292cbd60a3660a8289736b0a19b0282859b130a071e28280)))) (_V 17 0x8b328afe09408002a1a81f02000a74091c29a07300a6441e8298f81516a60a37e02c41e82890c570a18330828510bf0a045a68280))))))))) (_J 35 (_C 7 42 (_C 15 42 (_V 18 0x2c2d02af4fb40ab80cb004bc2aa54780a9c11d02a202aca80e78b0b429d3a9e0a6087e428d27b90a309ee428a3a9e0a249f6828727190a186294285273a0a08b6d4281) (_V 18 0x2d5c0abe0b502ae012c652a1c280a9c05f02a2e4380a782d5c29c27190a644e282980cd30a542d4c28d0cd30a2c4e28289416a0a1d59a428575560a0808d0281)) (_J 40 (_J 31 (_V 16 0xfe802ae022cca2a15e00aa00be02a2a9100a7c0868143c2990c840a580be029516a60a340be028b1fd00a202d5c2860fbf0a049c50280) (_J 31 (_C 7 84 (_V 10 0x6300227101f0119011801090307030501030502) (_C 15 85 (_V 17 0xbc3c0ac414b007e42aa3d140a9c1db02a201f7780e7cbc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_V 17 0x16ae02b113d40ac00498c03af022cca2a25840aa00be02a216ae0a700fac29a13870a64669829516a60a34669828b09ea0a2060f828504680a049c50280))) (_C 7 170 (_V 17 0x2abc02af022cca2a38500a9c0be02a201c8700e7cb0b429927140a600be029516a60a340be028b27140a2555e02870b570a19a3202858ff40a083efc281) (_C 14 8 (_V 18 0x2666003b073e00abc18b009782aa023a0aa023a02a21bbf0a6431d029808e80a54999829343f20a3423a028b0c740a24e7c028822050a1832f02822f3d0a05a320280) (_V 17 0xae002b0122c071a0aa81ab82a81ab80a8859fc29a49b00a6631282981ab80a56b84b2f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280))))) (_V 17 0x52c01f90aa838142a827a30a8cbc3c2a129e70a78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280))) (_J 41 (_V 16 0x48b01c682aa06000aa46ae02a322e00a7859fc29a49b00a6631282981ab80a572f5828d1ab80a2e3128289660f0a1a03482858db70a074da8280) (_J 37 (_V 17 0x52c01f90aa838142a927a30a94bc3c2a112b50a78bc3c29d39d80a60e27c28d27a30a309e8c28a39d80a24cf8428601390a1430f82823ee50a049f68280) (_V 17 0x22cca2af82502000a840f4029e02000a74091c29a07300a6441e8298f81516a60a37e02c41e82890c570a18330828510bf0a045a68280))))))))) 45 ⟨⟨⟨⟨⟨⟨rr0,⟨rr1,rr3⟩⟩,⟨⟨rr4,rr5⟩,⟨rr6,rr9⟩⟩⟩,⟨⟨rr10.1,⟨rr10.2,rr11⟩⟩,⟨⟨rr12,rr14.1⟩,⟨rr14.2,rr15⟩⟩⟩⟩,⟨⟨⟨rr16,⟨rr17.1,rr17.2⟩⟩,⟨⟨rr20,rr21.1⟩,⟨rr21.2,rr22.1⟩⟩⟩,⟨⟨⟨rr22.2,rr23⟩,⟨rr24.1,rr24.2⟩⟩,⟨⟨rr25,rr26⟩,⟨rr27,rr28.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr28.2,⟨rr29,rr31⟩⟩,⟨⟨rr32,rr33⟩,⟨rr34,rr35⟩⟩⟩,⟨⟨rr36,⟨rr37,rr38⟩⟩,⟨⟨rr39,rr40⟩,⟨rr41,rr42⟩⟩⟩⟩,⟨⟨⟨rr43,⟨rr44,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem uDCN (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  let j8:ℚ:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  j8≤y ∧ (y≤28672 ∨ 38464≤y ∨ y≤4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)+1728 ∨ 5*j8≤71546+2*y):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 obtain ⟨dir,cover⟩:=ucG.uCRW (ucG.A73.uCbS _) A B J e Jn en gPow dPow num S
 refine ⟨by exact_mod_cast dir,?_⟩
 rcases cover with lo|hi|bg|⟨_,_,_,cut⟩
 ·left;exact_mod_cast lo
 ·right;left;exact_mod_cast hi
 ·right;right;left
  rw[←uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast bg
 ·right;right;right;exact_mod_cast cut

theorem uCAS (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  59920≤y ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high.2
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem uCAS75 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  (59920≤y ∧ 2097152≤34*y+4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)) ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left
  constructor
  ·exact_mod_cast high.2
  have qt:=Int.cast_le (R:=ℚ).mpr high.1
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem uBT4 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (wn:(J*e).derivative≠0) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  (8*65351≤8*y+(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2) ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+12*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRR A B J e Jn en gPow dPow num wn S with high|low
 ·left
  rw[←uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast high
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
open ucn in
private theorem odd65 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uAt2 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def uAAf (D:ubN):Finset L:=
 (urW D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def u4H (D:ubN) (x:L):ℤ:=
 if x∈uAAf D then 1 else 0
theorem uAsh (S:Finset L):
  ((∑ x∈S,u4H D x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
 unfold u4H
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uAAf D)⊆uAAf D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uAAf D).card=(urW D).card:=by
  rw[uAAf,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((urW D).card:ℚ)
 exact_mod_cast le
theorem uACD (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
  1≤u4H D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2≤pnt.leading ∨ 1≤pnt.middle:=by
   have c:0≤pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.uiX
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear * - ha c odd split he bit
   omega
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  have cond:i∈urW D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2≤ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (odd65 D _).2.trans (uAt2 _ _ D.ucc lead).2
   ·left
    have mid:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (odd65 D _).1.trans (uAt2 _ _ input.bn mid).2
  have mem:x∈uAAf D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[u4H,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
/-- At a site with the third-order credit, the leading order is exactly one. -/
theorem uBN3 {strong:Bool} {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
    (ft:EFrame strong j l i b v k r e w g a z u n d)
    (src:g=0 → (i=1 ∨ v=1) → e=0) :
    g=0 → e=1 → i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega

theorem contactSourceE874 (data:A.TerminalData B r) (x:L) {kind:TerminalSiteKind} {m:ℤ}
 (atx:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 let t:=2*n.terminalDenominator+n.finalSource
 (n.firstCoefficient<t → 0<n.secondNumerator → n.finalSource=0 → t<2*n.secondNumerator → n.initialSource=0) ∧
 (n.firstCoefficient<t → 0<n.secondNumerator → n.finalSource=1 → t<2*n.secondNumerator+kind.lowAllowance-1 → n.initialSource=1):=by
 intro n t
 have p (hl:n.firstCoefficient<t) (hg:0<n.secondNumerator):0<n.firstNumerator:=by
  have ss:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have dd:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have cd:n.secondNumerator=0∨n.secondDenominator=0:=pr.coprime_second
  have cc:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
  have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
  unfold t at hl
  clear * - hl hg ss dd cd cc fd;omega
 constructor
 ·intro hl hg e0 _
  exact uCcH data x m atx pr hg e0 (p hl hg)
 intro hl hg e1 _
 have node:kind.isNode=1:=by
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  exact cases0.resolve_left (fun no=>one_ne_zero (e1.symm.trans (pr.exteriorY1 no hg)))
 exact (pr.originY node).trans (if_pos (p hl hg))

private def e8MarkPaid (b k r w g a:ℤ):ℤ :=
 if b=1 ∧ k=6 ∧ r=7 ∧ w=13 ∧ g=8 ∧ a=4 then 1 else 0

private def e8PurePaid (i v k r e w g a:ℤ):ℤ :=
 if i=0 ∧ v=0 ∧ k=7 ∧ r=7 ∧ e=1 ∧ w=12 ∧ g=8 ∧ a=3 then 1 else 0

private def e8OuterPaid (k r e g a:ℤ):ℤ :=
 if k=7 ∧ r=6 ∧ e=0 ∧ g=8 ∧ a=1 then 1 else 0

private theorem e8SiteBudget {i b v k r e w g a z u n d:ℤ}
    (ft:EFrame false 3 2 i b v k r e w g a z u n d):
    let M:=e8MarkPaid b k r w g a
    let P:=e8PurePaid i v k r e w g a
    let O:=e8OuterPaid k r e g a
    0≤M ∧ 0≤P ∧ 0≤O ∧ 4*M+2*P≤a-a%2 ∧
      4*v-3*i+b+M+2*P+3*O≤2*k-w:=by
 intro M P O
 have outerBound (hk:k=7) (hr:r=6) (he:e=0) (hg:g=8) (ha:a=1):w≤11 ∧ v=0:=by
  have vn:=ft.st.vn
  rcases ft.cases with ⟨h0,_⟩|⟨_,_,hv,far|near|large⟩
  ·omega
  ·obtain ⟨small,_⟩:=far
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=near
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=large
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
 have ii:=ft.st.ii
 have bi:=ft.st.bi
 have vn:=ft.st.vn
 have iv:=ft.st.iv
 have ss:=ft.st.so
 have an:=ft.an
 dsimp only [M,P,O,e8MarkPaid,e8PurePaid,e8OuterPaid]
 split <;> split <;> split
 all_goals first | omega | (rename_i h; have ho:=outerBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2; omega)

section
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000
variable {i b v k r e w g a z u n D M cr mark pure out fer sy ch:ℤ}
open Int.Internal.Linear.Expr renaming var → qV
open Int.Internal.Linear.Expr renaming mulL → qM
open Int.Internal.Linear.Expr renaming add → qA
open Int.Internal.Linear.Expr renaming num → qN
open ugQ.Formula renaming le → qL
open ugQ.Formula renaming alt → qD
open ugQ.Formula renaming both → qB
open ugQ.Proof renaming step → qS
open ugQ.Proof renaming sum → qT
open Lean.RArray renaming branch → qR
open Lean.RArray renaming leaf → qF
private def rateTable0 : Lean.RArray ugQ.Formula := (qR 22 (qR 11 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))))) (qR 8 (qR 6 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 9 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qR 10 (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 16 (qR 13 (qR 12 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0)))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))) (qR 15 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))))) (qR 19 (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qR 18 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0)))))))) (qR 33 (qR 27 (qR 24 (qR 23 (qF (qL (qM (-1) (qV 7)) (qN 0))) (qF (qL (qV 7) (qN 0)))) (qR 25 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0))) (qR 26 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0)))))) (qR 30 (qR 28 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qR 29 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0)))) (qR 32 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))))))) (qR 39 (qR 36 (qR 34 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qR 35 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0)))))) (qR 37 (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0)))) (qR 38 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0))))))) (qR 42 (qR 40 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 26))) (qM (-29) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qR 41 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0)))))) (qR 43 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qR 44 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))))))))))
private def rateCert0 : ugQ.Proof := (qS 38 (qS 32 (qT 16 3 0x8040082c082a) (qS 31 (qT 13 3 0x40f9050816) (qS 30 (qT 13 4 0x81e204101c80a) (qS 35 (qS 34 (qT 19 19 0x1811090231d03c0207da010160260084e0806c300d05819050300b05c580882c0f0581a2b0283a030c80309802) (qT 19 19 0x5c110581e0103ed0080b0130042704036180682c0c870180582e2c044160782c0d0c8140b01824028580400802)) (qS 36 (qS 41 (qS 37 (qT 19 19 0x38129e829190460207da010160260084e0806c300d058191a8300b05c580882c0f0581a0e01c56028600219000) (qT 19 19 0x2c12858290103ed0080b0130042704036180682c0c870180582e2c044160782c0d0c8140b0182402804010c000)) (qS 42 (qT 20 15 0x2c055108520203ed00400104e0803618034160320b8300b02e2c0221e8141d00a0680218000) (qT 20 19 0x640540e0480103e68040f404c0084e040360c0340b032338300582e160221e81e1e81a0700e0780a3d0080c0043d000))) (qT 20 15 0x210480203ed00400104e0803618034160320b8300b02e2c0201e8141080c2d80a0680218000)))))) (qS 32 (qT 16 3 0x8040082c082a) (qS 31 (qT 13 3 0x40f9050816) (qS 41 (qT 19 18 0x108290103ed0081c0130042704036180682c0c82c17380262c04038070700c070143d0243a028280207000) (qT 20 18 0x108520203ed00405c04c0104e0803618034160320b02e2e0262c0200b81c0b8181e8140b8121d00a0680218000)))))
private theorem rateCheck0 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:(-1)*r≤0) (f10L:(-1)*i+(-1)*k≤0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f12L:(-1)*a≤0) (f14L:(8)*dq1+(-1)*z≤0) (f15L:(-8)*dq1+z≤0) (f16L:k+(-1)*r+(-4)*u+w+z≤0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f18L:(-1)+(-1)*D≤0) (f19L:(-1)*D+(2)*dq2+(-1)*u≤0) (f20L:(2)*dq2+(-1)*u≤0) (f21L:(-1)+(-2)*dq2+u≤0) (f23L:(-1)+a+(-2)*dq3≤0) (f26L:(-15)+(-16)*dq5+g≤0) (f27L:(-1)*g≤0) (f28L:g≤0) (f29L:(-1)*i+(-1)*r+w≤0) (f33L:(-1)*cr≤0) (f34L:(-1)*mark≤0) (f35L:(-1)*pure≤0) (f39L:(2)*dq7+e+(-1)*fer≤0) (f40L:(-2)*dq7+(-1)*e+fer≤0) (f52L:(1)+dq0≤0 ∨ (-1)*dq0≤0) (f54L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f57L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (f72L:v≤0 ∨ (1)+(-1)*v≤0) (f73L:i≤0 ∨ (1)+(-1)*i≤0) (f77L:k≤0 ∨ (1)+(-1)*k≤0) (f84L:(-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0) (f86L:dq0≤0 ∨ (1)+(-1)*dq0≤0) (f92L:dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-29)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (rBitsL:v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq7HiL:(-1)+(-2)*dq7+fer≤0) (dq7RemL:(2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0) : False := by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) rateTable0 rateCert0
 ·simp only [rateTable0,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f20L⟩⟩,⟨f21L,⟨f23L,f26L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f33L,f34L⟩⟩⟩,⟨⟨f35L,⟨f39L,f40L⟩⟩,⟨f52L,⟨f54L,f57L⟩⟩⟩⟩,⟨⟨⟨f72L,⟨f73L,f77L⟩⟩,⟨f84L,⟨f86L,f92L⟩⟩⟩,⟨⟨badL,⟨bBitsL,rBitsL⟩⟩,⟨dq2RemL,⟨dq7HiL,dq7RemL⟩⟩⟩⟩⟩⟩
 ·decide +kernel
private def rateTable1 : Lean.RArray ugQ.Formula := (qR 22 (qR 11 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))))) (qR 8 (qR 6 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 9 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 16 (qR 13 (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 15 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 19 (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qR 18 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))))) (qR 20 (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))))))) (qR 33 (qR 27 (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0))))))))) (qR 30 (qR 28 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qR 29 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qR 32 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))))))) (qR 38 (qR 35 (qR 34 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))) (qR 36 (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0)))) (qR 37 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))))) (qR 41 (qR 39 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qR 40 (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0)))) (qF (qD (qL (qV 5) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))))) (qR 42 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qR 43 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 26))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))))))))
private def rateCert1 : ugQ.Proof := (qS 30 (qT 13 5 0x103c41820a901c80a) (qS 32 (qT 13 3 0x4101044812) (qS 33 (qT 20 19 0x2e042030402d03c018540c03a2403821036080300b02a9c0284201c0b818138160b814338101680c170060f80224000) (qS 34 (qT 13 3 0x4111084820) (qS 31 (qT 20 20 0x7003e84044030402d03c018540c03a2403821036080300b02a9c0284201e0b818138160b814338101680c170060f80224000) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 39 (qT 16 4 0x804e083440280816) (qT 19 15 0x1c013810200105410074600e0b01b0b8320a060c00a1600e060163d0203c028340118000)) (qS 26 (qT 12 3 0x83483082a) (qS 36 (qT 19 18 0x108241e8348407c04100042a0403a180702c0d884160102a6805058070840d068160e0201e028280207000) (qS 37 (qT 19 19 0xce12bd01f01040b207802150201d0c0381606c940b8f4160102a6805058070f40d06816590186002060024b800) (qS 38 (qS 35 (qT 17 12 0x102340130309438482013040602028081008070402830100802) (qT 20 20 0x3d046b804c1f04803040018540c03a24038210360802e0302a9c0282e0264201c0b818138160b814338101e80c0f80224000)) (qT 21 19 0x4201303d068010400042a0100e8180700b036084160040a868050420240b00e0420680d02c0701003c050840200a00828000))))))))))))
private theorem rateCheck1 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)+e≤0) (f6L:(2)*dq0+e+(-1)*r≤0) (f7L:(-2)*dq0+(-1)*e+r≤0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f9L:(-1)*a≤0) (f10L:(-1)*z≤0) (f11L:(-8)*dq1+g≤0) (f12L:k+(-1)*r+(-4)*u+w+z≤0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f14L:(-1)+(-1)*D≤0) (f15L:(-1)*D+(2)*dq2+(-1)*u≤0) (f16L:(-1)+(-2)*dq2+u≤0) (f17L:(-1)+a+(-2)*dq3≤0) (f18L:(4)*dq4+(-1)*u≤0) (f19L:(-3)+(-4)*dq4+u≤0) (f20L:(-1)+dq1+(-2)*dq5≤0) (f21L:(8)+(-1)*g≤0) (f22L:z≤0) (f23L:(-1)*e+v≤0) (f24L:g+(-1)*r≤0) (f25L:(-1)*i+(-2)*r+w≤0) (f26L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f28L:(-1)*cr≤0) (f29L:(-1)*mark≤0) (f30L:(-1)*pure≤0) (f49L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f50L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f51L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f53L:(-1)+u≤0 ∨ (2)+(-1)*u≤0) (f54L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f57L:(-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0) (f58L:v≤0 ∨ (1)+(-1)*v≤0) (f63L:(-12)+w≤0 ∨ (13)+(-1)*w≤0) (f64L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f65L:dq5≤0 ∨ (1)+(-1)*dq5≤0) (f67L:e≤0 ∨ (1)+(-1)*e≤0) (enonL:(-1)*e≤0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) : False := by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) rateTable1 rateCert1
 ·simp only [rateTable1,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f5L,⟨f6L,f7L⟩⟩,⟨f8L,⟨f9L,f10L⟩⟩⟩⟩,⟨⟨⟨f11L,f12L⟩,⟨f13L,⟨f14L,f15L⟩⟩⟩,⟨⟨f16L,⟨f17L,f18L⟩⟩,⟨f19L,⟨f20L,f21L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩,⟨⟨f28L,⟨f29L,f30L⟩⟩,⟨f49L,⟨f50L,f51L⟩⟩⟩⟩,⟨⟨⟨f53L,f54L⟩,⟨f57L,⟨f58L,f63L⟩⟩⟩,⟨⟨f64L,⟨f65L,f67L⟩⟩,⟨enonL,⟨badL,iBitsL⟩⟩⟩⟩⟩⟩
 ·decide +kernel
private def rateTable2 : Lean.RArray ugQ.Formula := (qR 15 (qR 7 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 5 (qR 4 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 6 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))))) (qR 11 (qR 9 (qR 8 (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0)))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 13 (qR 12 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))) (qR 14 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qF (qL (qV 10) (qN 0))))))) (qR 23 (qR 19 (qR 17 (qR 16 (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))) (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0)))) (qR 18 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0))))) (qR 21 (qR 20 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 22 (qF (qL (qA (qA (qM (2) (qV 25)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))))) (qR 27 (qR 25 (qR 24 (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 25)) (qN 0)) (qL (qM (-1) (qV 25)) (qN 0))))) (qR 26 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 22))) (qM (208) (qV 24))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))))) (qR 29 (qR 28 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0)))) (qR 30 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 25)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 25))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))))))))))
private def rateCert2 : ugQ.Proof := (qS 15 (qT 19 22 0x2c0f0783a010681e0a820130c0241604458080f00e6001a6803058058040a078120b01c1e0303005130080200c3c010380106800) (qS 25 (qT 22 22 0x5900c81e81e05a0e80183405a0a80c026090090210221080802e01c8000689c0183d00580181402e0482c80e02e0300180a0ce0201700403e00805800) (qS 24 (qT 20 22 0x48030840323a83a018341682a240280c0262402421022420202e01c1801a9c018018140b812108100b80c0180a338081e806170040f802) (qS 23 (qT 13 3 0x40b902880a) (qT 20 21 0x302e2d03084032018341e82c1682a080280c0262402421022420202e01c1801a9c0180b812108100b80c33808170040f8021c000)))))
private theorem rateCheck2 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:(-1)*v≤0) (f5L:(-1)*r≤0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f7L:(-1)*a≤0) (f8L:(-1)*z≤0) (f9L:(8)*dq0+(-1)*g≤0) (f10L:(-8)*dq0+g≤0) (f11L:k+(-1)*r+(-4)*u+w+z≤0) (f12L:(-1)+a+(-2)*dq1≤0) (f13L:(-1)+(-2)*dq2+n≤0) (f14L:(-1)+dq0+(-2)*dq3≤0) (f15L:(1)+(-1)*dq0≤0) (f16L:u≤0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0) (f18L:(-1)*D+(2)*dq2≤0) (f20L:(-1)*cr≤0) (f21L:(-1)*mark≤0) (f22L:(-1)*pure≤0) (f24L:(-1)*fer+(-1)*i≤0) (f25L:(2)*dq4+e+(-1)*fer≤0) (f27L:fer+(-1)*r≤0) (f31L:(1)+dq1≤0 ∨ (-1)*dq1≤0) (f32L:(1)+dq4≤0 ∨ (-1)*dq4≤0) (f33L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq1+(208)*dq3+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (dq1LoL:(-1)*a+(2)*dq1≤0) (dq4HiL:(-1)+(-2)*dq4+fer≤0) (dq4RemL:(2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0) : False := by
 apply ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) rateTable2 rateCert2
 ·simp only [rateTable2,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f24L⟩,⟨f25L,f27L⟩⟩⟩,⟨⟨⟨f31L,f32L⟩,⟨f33L,badL⟩⟩,⟨⟨iBitsL,dq1LoL⟩,⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩
 ·decide +kernel
private def rateTable3 : Lean.RArray ugQ.Formula := (qR 33 (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qM (-1) (qV 8)) (qN 0)))) (qR 11 (qF (qL (qM (-1) (qV 9)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))))) (qR 14 (qR 13 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 15 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)))) (qR 19 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 22 (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))) (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))))) (qR 28 (qR 26 (qR 25 (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0)))) (qR 27 (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0))))) (qR 30 (qR 29 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qR 32 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))))))))) (qR 50 (qR 41 (qR 37 (qR 35 (qR 34 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 36 (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0))))))))))))))) (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))))) (qR 39 (qR 38 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0)))) (qR 40 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))))) (qR 45 (qR 43 (qR 42 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0))))) (qR 44 (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))) (qR 47 (qR 46 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 3))) (qN 0))))) (qR 48 (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)))) (qR 49 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0))))))))) (qR 58 (qR 54 (qR 52 (qR 51 (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qR 53 (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))))) (qR 56 (qR 55 (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0))))) (qR 57 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0))))))) (qR 62 (qR 60 (qR 59 (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0)))) (qR 61 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 25))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))))) (qR 64 (qR 63 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))) (qR 65 (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))) (qR 66 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))))))))))))
private def rateCert3 : ugQ.Proof := (qS 39 (qT 13 3 0x413904c812) (qS 48 (qS 40 (qT 16 14 0x805050601830302a4024101a101418120810280e280a180838060802) (qS 41 (qS 47 (qS 44 (qT 15 11 0x616142f40523060c0a880d1014302420410030802) (qS 50 (qT 15 11 0xa19202918306054406880a181210206021c030802) (qS 49 (qS 51 (qS 45 (qT 23 20 0xcc00b403019819c310600640f90b03d0140008270008780080880301080581f03383203d058d900a03201101602003d0381b206003c0503d008) (qT 22 19 0x27005a086190378584301490805001813803078060110480421080f8108302100802201a088050108121b20402d00a11001824802)) (qS 52 (qT 13 4 0x834219101c80a) (qT 18 21 0xf0681419808620e190c8589014ac05004138087810110c0422c0f80832d00a160200e06868180e05110101e0307006))) (qT 15 11 0x618942f40523060c0a880d101410206021c030802)))) (qS 46 (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 13 4 0x420217a0c080e) (qS 32 (qT 12 2 0x84080a) (qS 32 (qS 45 (qT 17 11 0x401681080085c082f101401064082c40140808810381018) (qT 22 19 0x27005a0861790c0524201400604e00c1e0180441201084203e0420c084020088068220140420486c8100b40284400609200837800)) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 18 19 0xc8402c17a4052b0140087810110c0422c0f80832d00a0082658080381a1a060381444040780a1c0185002) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 15 12 0xe080a1720280830105840a9011081c102440418041002) (qT 18 19 0xb0402c17a4052b0140087810110c042020cb40280209960200e06868180e05110101e028700614008c800))))))))) (qS 28 (qT 19 20 0x7a070cc17340292c050180c0021e020220c0421607c020c9a014008262c04052068340c148140c01c36028600233800) (qT 14 10 0x20e085c814a06020c102a2068814403900a)))) (qS 52 (qT 20 18 0x750687a0520104e00878040440c0420b03e338341e82c0102a340281601e1e81c068183a80e4200a910060c004) (qS 45 (qS 42 (qS 47 (qT 20 19 0x1785e33054890687a05200878040440c0420b03e008323d02e1e82c34028008261601e1e81c068184480c0c00433800) (qS 29 (qT 19 18 0x1e81d2d05e660a9e8148043c04044180842c0f804191e82c6805002098b00f1e81c0d0301e028600233800) (qT 24 19 0x4783a06485e8f005a0f405200107800804401804201603e01e83404883203d02c4e002800102602c01e03d01c09c01800f00a018004048800))) (qS 44 (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 18 9 0x10400a1602854801684060020d9002808060200e) (qS 32 (qT 12 2 0x84080a) (qS 32 (qT 18 9 0x1040021601854801680834040c90028080602006) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 12 2 0x840858) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 14 7 0x204021608548180834403900a) (qS 36 (qT 12 2 0x848800) (qS 36 (qT 12 2 0x848858) (qS 36 (qT 12 2 0x848806) (qS 36 (qT 14 7 0x204821608548180834403900a) (qS 36 (qT 18 12 0x4120285806152005a101482060020d8102c400a0101c08060100e) (qS 36 (qS 29 (qT 23 18 0x9881d09884806e081480168098300028780280880f01080a41b00283272805000a0983700f07281801301c0180281e00209b000) (qT 23 18 0x1781d03d04802c080092152f002d01e0680020f00201100c02101e834060064d600a00081302c01e0d603003c0300c002048800)) (qS 36 (qT 18 9 0x20480a1602854801680836040b90028080601006) (qS 36 (qT 13 4 0x424418101c80a) (qS 36 (qT 18 9 0x10480a1602854801684060020d9002808060200e) (qS 36 (qT 12 2 0x84880a) (qS 36 (qT 12 2 0x848854) (qS 36 (qT 18 9 0x28480a162005a101800836400a0201808038100a) (qS 36 (qT 12 2 0x84882a) (qS 36 (qT 16 4 0x848805a40280818) (qS 36 (qT 19 10 0x82402858070a90016810300083602064800a0200c0100e) (qS 36 (qT 16 8 0x28482858906008362830302a480e380a) (qS 29 (qT 24 20 0x7a03a00804801604005485805585496005a0f405207806000107801804202583600103203d02c51802800102602c01e03d01c0a301803c00e018004) (qT 19 10 0x101d02858090a980168041b020320205cc00a0300c01006)))))))))))))))))))))))))) (qS 43 (qT 23 20 0x660ac0ce1633002d0c00680f40a40021e00202200c04201607c0ce0c82c41701e82c6c80500020980b00f01e81c0d90301800300dc0300c004) (qS 46 (qT 16 13 0x305c10568052206008361030202c201c0810100e400860060802) (qS 47 (qT 15 8 0x90bca15841b2830205cc0a94043806) (qS 35 (qS 53 (qT 23 19 0x1981a80602306005e0f90b19801683d0290008780080880301080581f03383203d058d900a019c1301601e03d0381b206003c0503d008) (qT 23 17 0x506a07808c26217102c2c4f005a0380c000a1e00a02203c04206e07c0540d9be01406e01e0df03003803804c05131008)) (qS 35 (qT 12 4 0x846808806804) (qS 35 (qT 12 2 0x84685c) (qS 35 (qT 23 18 0x4c4231cc058a400b404c1800143c0140440780840dc0f80a41b00283272805000a0983700f07281801301c0180289880403c004) (qS 35 (qT 12 2 0x84685e) (qS 35 (qT 13 4 0x423418101c80a) (qS 35 (qT 19 18 0x198232d05ee10b1e8148043c04044180842c0f804191e82c6805002098b00f1e81c0d0301e029e8040c004) (qS 35 (qT 18 10 0xa11a005a101800836400a0201808038100a0a0202806) (qS 35 (qT 12 2 0x84682a) (qS 35 (qT 16 4 0x846805a40280818) (qS 35 (qT 23 19 0xcc1183002f070858cc00b41e81480043c00404401808402c0f819c1901e82c6c80500020980b00f01e81c0d903001e0281e80400c004) (qS 35 (qT 16 9 0x2846906008362830302a480e380a28082806) (qS 53 (qT 23 19 0x1981a80602306005e0e10b19801683d02900087800808802c0f819c1901e82c6c80500ce0980b00f01e81c0d903001e0281e80400c004) (qT 23 17 0x506a07808c262170e4c2c4f005a0380c000a1e00a02203703e02a06cdf00a03700f06f81801c01c0260289880403c004))))))))))))))))))) (qT 22 16 0x9c01684506001813803078060110480421080f8110360ca0c08401e0ca0485b81008a0382d80a04e00815800))))) (qS 40 (qT 20 20 0x5c0503d0600304e018780c044240422103e0802e0302a9c0282e0244201e0b81a138180b814338101e80c1f0060f80224000) (qS 41 (qT 18 20 0x9014ac05058180087810110c0422c0f808320e0bb40280209960200e06868180e05110102c030a80614008c800) (qS 45 (qS 30 (qT 12 2 0x83c82a) (qS 30 (qT 16 4 0x83c805a40280818) (qS 30 (qT 13 5 0x83c83020b9018806) (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 19 18 0x164202103c940a4021e020220c0421607c020c928171282c6805002098b00f1281c0d03018040300206800) (qS 32 (qT 12 2 0x84080a) (qS 32 (qT 24 20 0x4b84001b83c95005a0f405211206000204e00107800804401804201603e04b83207a02e03d02c51002802c01e03d01c0a201808900c01800404b800) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 19 18 0x15c202103c940a4021e020220c0421607c020c89416340280104c58078940e068180c0201e029280406004) (qS 32 (qT 12 2 0x840806) (qS 32 (qS 29 (qT 12 2 0x83a840) (qT 23 20 0x6607406e1033002d07a0521800c00021e00202200c04201607c0ce0c82c41701e82c6c80500020980b00f01e81c0d903018003006002033800)) (qS 29 (qT 19 18 0x1281d0b0404207928148043c0404418084020c89416340280104c58078940e068180c0201e028300206800) (qT 24 20 0x4a83a01604001b83c95005a0f405211206000107800804401804204b83207a02e03d02c51002800102602c01e03d01c0a201808900c01800404b800))))))))))))) (qS 54 (qT 23 16 0x4500d9d40168090270090780900883601086301f0278360bc0606300782280c05e0122250200e00281d40107a000) (qS 55 (qT 22 20 0x4f01b90c06c8201680504e00a1e0140440f01083703e07a0c09e0241b80782781a0860582781407a048600100960284f0060900081d800) (qS 56 (qT 20 19 0x218705806ed005a0204e0107808044180421603e078360b034148300b02c2c0200b01c1481219010160060100203800) (qS 32 (qT 12 2 0x84082a) (qS 32 (qS 57 (qT 22 20 0xd801c8418400b81c0dc06e00a1e0140440f01083703e0360d8028320dc0b81b82cad00a0028261b80801b81c15a0603e81000a0083e800) (qT 21 17 0x10007216820018138060f018044240211080f84f068050305c0142100782e030050122dc082780182700443000)) (qS 32 (qT 12 2 0x84080a) (qS 32 (qS 62 (qT 19 17 0x2c07d100e008138083c0804430084580f81c1b06030d0050b0080680c060123d02020028340112000) (qS 44 (qS 28 (qS 57 (qT 23 20 0x9800e43201f00c0201e806e00409c0041e00402201804202c07c01e0d814c1a01803207a058b200a01601003d01c0b20300b00180c002018000) (qT 22 16 0xc001c81204e0241e048044360108c603e09e0d85e0308a00a18c01e1140605e01244a0403800a0ea0087a000)) (qT 12 2 0x838840)) (qT 19 20 0x320b00410100370204e020f020110c0211603e21068040c82016680282004070078200e0d018390203c029d00304802))) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 19 19 0x6010100370204e020f020110c0211603e0106c3c0d02016680282004070078200e0d0183902038029a00304802) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 19 19 0xe81010037010781008860108b01f1083402064100b34014010262004070078200e0d018390203c028240119000) (qT 21 20 0x210201801b80c09c030780c0221201081d06c060340d0180300b270050300202a00f0300704e0301a0122ac080400281b0042e000)))))))))))))))))
private theorem rateCheck3 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f10L:(-1)*a≤0) (f11L:(-1)*z≤0) (f12L:(8)*dq1+(-1)*g≤0) (f13L:(-8)*dq1+g≤0) (f14L:k+(-1)*r+(-4)*u+w+z≤0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f16L:(-1)+(-1)*D≤0) (f17L:(-1)*D+(2)*dq2+(-1)*u≤0) (f18L:(2)*dq2+(-1)*u≤0) (f19L:(-1)+(-2)*dq2+u≤0) (f21L:(-1)+a+(-2)*dq3≤0) (f23L:(-1)+dq1+(-2)*dq4≤0) (f24L:(8)+(-1)*g≤0) (f25L:z≤0) (f26L:(-1)*e+v≤0) (f27L:a+(2)*g+(-1)*r+(-1)*w≤0) (f28L:(-1)*a+(-2)*g+r+w≤0) (f29L:(-1)*i+(-2)*r+(4)*v+w≤0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0) (f31L:v≤0 ∨ (1)+(-1)*a≤0) (f32L:v≤0 ∨ (-1)+a≤0) (f35L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f37L:(-1)*cr≤0) (f38L:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (f39L:(-1)*mark≤0) (f40L:(-1)*pure≤0) (f42L:b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0) (f43L:(1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0) (f47L:(2)*dq6+e+(-1)*fer≤0) (f48L:(-2)*dq6+(-1)*e+fer≤0) (f65L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f66L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f67L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f68L:(-11)+w≤0 ∨ (12)+(-1)*w≤0) (f74L:(-2)+a≤0 ∨ (3)+(-1)*a≤0) (f75L:i≤0 ∨ (1)+(-1)*i≤0) (f76L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f79L:(-5)+k≤0 ∨ (6)+(-1)*k≤0) (f83L:(-6)+r≤0 ∨ (7)+(-1)*r≤0) (f84L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f89L:a≤0 ∨ (1)+(-1)*a≤0) (f90L:(-5)+r≤0 ∨ (6)+(-1)*r≤0) (f91L:b≤0 ∨ (1)+(-1)*b≤0) (f92L:(-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0) (f94L:(-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0) (f95L:(-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0) (f96L:(-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0) (f97L:(-16)+r≤0 ∨ (17)+(-1)*r≤0) (f102L:(-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0) (f103L:(-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0) (gecaseL:(1)+(-1)*g≤0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq4+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0) (vBitsL:v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) : False := by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) rateTable3 rateCert3
 ·simp only [rateTable3,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f19L,f21L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,f26L⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,f30L⟩⟩,⟨⟨f31L,f32L⟩,⟨f35L,⟨f37L,f38L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39L,f40L⟩,⟨f42L,f43L⟩⟩,⟨⟨f47L,f48L⟩,⟨f65L,f66L⟩⟩⟩,⟨⟨⟨f67L,f68L⟩,⟨f74L,f75L⟩⟩,⟨⟨f76L,f79L⟩,⟨f83L,⟨f84L,f89L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f90L,f91L⟩,⟨f92L,f94L⟩⟩,⟨⟨f95L,f96L⟩,⟨f97L,f102L⟩⟩⟩,⟨⟨⟨f103L,gecaseL⟩,⟨badL,vBitsL⟩⟩,⟨⟨dq2RemL,dq3RemL⟩,⟨dq6LoL,⟨dq6HiL,dq6RemL⟩⟩⟩⟩⟩⟩⟩
 ·decide +kernel
private theorem e8Rate0
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*D)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : (-1)*r≤0 := by clear * - rn;omega
  have f10L : (-1)*i+(-1)*k≤0 := by clear * - ki;omega
  have f11L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f12L : (-1)*a≤0 := by clear * - an;omega
  have f14L : (8)*dq1+(-1)*z≤0 := by clear * - zd;omega
  have f15L : (-8)*dq1+z≤0 := by clear * - zd;omega
  have f16L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f17L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f18L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f19L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f20L : (2)*dq2+(-1)*u≤0 := by clear * - ;omega
  have f21L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f23L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f26L : (-15)+(-16)*dq5+g≤0 := by clear * - ;omega
  have f27L : (-1)*g≤0 := by clear * - g0;omega
  have f28L : g≤0 := by clear * - g0;omega
  have f29L : (-1)*i+(-1)*r+w≤0 := by clear * - wi;omega
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f52L : (1)+dq0≤0 ∨ (-1)*dq0≤0 := by clear * - ;omega
  have f54L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f57L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have f72L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f73L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f77L : k≤0 ∨ (1)+(-1)*k≤0 := by clear * - ;omega
  have f84L : (-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0 := by clear * - ;omega
  have f86L : dq0≤0 ∨ (1)+(-1)*dq0≤0 := by clear * - ;omega
  have f92L : dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0 := by clear * - ;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-29)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  exact @rateCheck0 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f20L f21L f23L f26L f27L f28L f29L f33L f34L f35L f39L f40L f52L f54L f57L f72L f73L f77L f84L f86L f92L badL bBitsL rBitsL dq2RemL dq7HiL dq7RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)+e≤0 := by clear * - eu;omega
  have f6L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f7L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f8L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f9L : (-1)*a≤0 := by clear * - an;omega
  have f10L : (-1)*z≤0 := by clear * - zn;omega
  have f11L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f12L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f13L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f14L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f15L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f16L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f17L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f18L : (4)*dq4+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-3)+(-4)*dq4+u≤0 := by clear * - ;omega
  have f20L : (-1)+dq1+(-2)*dq5≤0 := by clear * - gd;omega
  have f21L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f22L : z≤0 := by clear * - zz;omega
  have f23L : (-1)*e+v≤0 := by
   clear * - f23
   omega -splitDisjunctions
  have f24L : g+(-1)*r≤0 := by clear * - far;omega
  have f25L : (-1)*i+(-2)*r+w≤0 := by clear * - far;omega
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f49L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f50L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f51L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f53L : (-1)+u≤0 ∨ (2)+(-1)*u≤0 := by clear * - ;omega
  have f54L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f57L : (-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0 := by clear * - ;omega
  have f58L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f63L : (-12)+w≤0 ∨ (13)+(-1)*w≤0 := by clear * - ;omega
  have f64L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f65L : dq5≤0 ∨ (1)+(-1)*dq5≤0 := by clear * - ;omega
  have f67L : e≤0 ∨ (1)+(-1)*e≤0 := by clear * - ;omega
  have enonL : (-1)*e≤0 := by
   clear * - enon
   omega -splitDisjunctions
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  exact @rateCheck1 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f28L f29L f30L f49L f50L f51L f53L f54L f57L f58L f63L f64L f65L f67L enonL badL iBitsL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : (-1)*v≤0 := by clear * - vn;omega
  have f5L : (-1)*r≤0 := by clear * - rn;omega
  have f6L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f7L : (-1)*a≤0 := by clear * - an;omega
  have f8L : (-1)*z≤0 := by clear * - zn;omega
  have f9L : (8)*dq0+(-1)*g≤0 := by clear * - gd;omega
  have f10L : (-8)*dq0+g≤0 := by clear * - gd;omega
  have f11L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f12L : (-1)+a+(-2)*dq1≤0 := by clear * - ;omega
  have f13L : (-1)+(-2)*dq2+n≤0 := by clear * - ;omega
  have f14L : (-1)+dq0+(-2)*dq3≤0 := by clear * - gd;omega
  have f15L : (1)+(-1)*dq0≤0 := by clear * - ge gd;omega
  have f16L : u≤0 := by clear * - near;omega
  have f17L : a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0 := by clear * - near;omega
  have f18L : (-1)*D+(2)*dq2≤0 := by clear * - near;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f31L : (1)+dq1≤0 ∨ (-1)*dq1≤0 := by clear * - ;omega
  have f32L : (1)+dq4≤0 ∨ (-1)*dq4≤0 := by clear * - ;omega
  have f33L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq1+(208)*dq3+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have dq1LoL : (-1)*a+(2)*dq1≤0 := by
   clear * -
   unfold dq1
   omega
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  have dq4RemL : (2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact @rateCheck2 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f20L f21L f22L f24L f25L f27L f31L f32L f33L badL iBitsL dq1LoL dq4HiL dq4RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := lt_of_lt_of_le (by decide : (0:ℤ)<4) ge
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f10L : (-1)*a≤0 := by clear * - an;omega
  have f11L : (-1)*z≤0 := by clear * - zn;omega
  have f12L : (8)*dq1+(-1)*g≤0 := by clear * - gd;omega
  have f13L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f14L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f15L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f16L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f17L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f18L : (2)*dq2+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f21L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+dq1+(-2)*dq4≤0 := by clear * - gd;omega
  have f24L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f25L : z≤0 := by clear * - zz;omega
  have f26L : (-1)*e+v≤0 := by
   clear * - f26
   omega -splitDisjunctions
  have f27L : a+(2)*g+(-1)*r+(-1)*w≤0 := by clear * - high;omega
  have f28L : (-1)*a+(-2)*g+r+w≤0 := by clear * - high;omega
  have f29L : (-1)*i+(-2)*r+(4)*v+w≤0 := by clear * - high;omega
  have f30L : (-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0 := by clear * - high;omega
  have f31L : v≤0 ∨ (1)+(-1)*a≤0 := by clear * - high ii iv vn;omega
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f65L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f66L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f67L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f68L : (-11)+w≤0 ∨ (12)+(-1)*w≤0 := by clear * - ;omega
  have f74L : (-2)+a≤0 ∨ (3)+(-1)*a≤0 := by clear * - ;omega
  have f75L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f76L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f79L : (-5)+k≤0 ∨ (6)+(-1)*k≤0 := by clear * - ;omega
  have f83L : (-6)+r≤0 ∨ (7)+(-1)*r≤0 := by clear * - ;omega
  have f84L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f89L : a≤0 ∨ (1)+(-1)*a≤0 := by clear * - ;omega
  have f90L : (-5)+r≤0 ∨ (6)+(-1)*r≤0 := by clear * - ;omega
  have f91L : b≤0 ∨ (1)+(-1)*b≤0 := by clear * - ;omega
  have f92L : (-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0 := by clear * - ;omega
  have f94L : (-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0 := by clear * - ;omega
  have f95L : (-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0 := by clear * - ;omega
  have f96L : (-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0 := by clear * - ;omega
  have f97L : (-16)+r≤0 ∨ (17)+(-1)*r≤0 := by clear * - ;omega
  have f102L : (-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0 := by clear * - ;omega
  have f103L : (-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq4+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have vBitsL : v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0 := by
   clear * - ii bi bn vn iv
   omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  exact @rateCheck3 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f35L f37L f38L f39L f40L f42L f43L f47L f48L f65L f66L f67L f68L f74L f75L f76L f79L f83L f84L f89L f90L f91L f92L f94L f95L f96L f97L f102L f103L gecaseL badL vBitsL dq2RemL dq3RemL dq6LoL dq6HiL dq6RemL

private def shared0Table0 : Lean.RArray ugQ.Formula := (qR 35 (qR 17 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0)))) (qR 11 (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))) (qR 14 (qR 13 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0)))) (qR 15 (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))) (qR 16 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))))))) (qR 26 (qR 21 (qR 19 (qR 18 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))))) (qR 23 (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0)))) (qR 24 (qF (qL (qM (-1) (qV 7)) (qN 0))) (qR 25 (qF (qL (qV 7) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0))))))) (qR 30 (qR 28 (qR 27 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 29 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0))))) (qR 32 (qR 31 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0)))) (qR 33 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 34 (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 52 (qR 43 (qR 39 (qR 37 (qR 36 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 29)) (qV 13)) (qM (-1) (qV 4))) (qN 0)))) (qR 38 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 29))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 29)) (qM (2) (qV 30))) (qN 0))))) (qR 41 (qR 40 (qF (qL (qA (qA (qN (-1)) (qV 29)) (qM (-2) (qV 30))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0)))) (qR 42 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 31))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0))))))) (qR 47 (qR 45 (qR 44 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0))))) (qR 46 (qF (qD (qL (qV 5) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 3)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 3))) (qN 0)))))) (qR 49 (qR 48 (qF (qD (qL (qV 30) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 30))) (qN 0)))) (qF (qD (qL (qA (qA (qA (qA (qN (1)) (qV 31)) (qM (3) (qV 0))) (qM (2) (qV 3))) (qM (-2) (qV 2))) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 31)) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (2) (qV 2))) (qN 0))))) (qR 50 (qF (qD (qL (qA (qN (2)) (qV 31)) (qN 0)) (qL (qA (qN (-1)) (qM (-1) (qV 31))) (qN 0)))) (qR 51 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))))) (qR 61 (qR 56 (qR 54 (qR 53 (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))) (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0))))) (qR 55 (qF (qD (qL (qA (qN (-3)) (qV 4)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0)))))) (qR 58 (qR 57 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0))))) (qR 59 (qF (qD (qL (qV 24) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 24))) (qN 0)))) (qR 60 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 26))) (qM (-21) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))))))) (qR 65 (qR 63 (qR 62 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))) (qR 64 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0))))) (qR 67 (qR 66 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))))) (qR 68 (qF (qD (qB (qL (qA (qA (qM (2) (qV 29)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 29)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 29))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 69 (qF (qD (qB (qL (qA (qM (-1) (qV 29)) (qM (2) (qV 30))) (qN 0)) (qL (qA (qV 29) (qM (-2) (qV 30))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 29))) (qM (2) (qV 30))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 29)) (qM (-2) (qV 30))) (qN 0))))) (qF (qD (qB (qL (qA (qA (qM (-1) (qV 14)) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qV 14) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (-1) (qV 14))) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))))))))))))
private noncomputable def shared0Cert0 : ugQ.Proof := (qS 43 (qT 13 3 0x4159054818) (qS 57 (qS 62 (qS 48 (qT 13 6 0x20c085041a205a028802) (qS 44 (qT 16 3 0x8058082e082c) (qS 45 (qS 53 (qT 20 18 0xc06a1505ad0058040603407d1005601076020520d03a0703801036098320d0303402421816168120b80205000) (qS 50 (qT 19 19 0xb419094350a85ad00b0681f4402b00876020a404140341d038380106c040d0801906830340481a058240216800) (qS 61 (qT 12 2 0x87a864) (qT 20 19 0x1287a1505ad00583407d100560107602052020500d03a0703801036020340d8320d030340241f816100080980221000)))) (qS 42 (qT 13 4 0x82a204902080c) (qS 53 (qT 19 19 0x221a8c82a0205ad00b008180d03e88056010ec04148341d038380106c0e0c834181a0242402c32038280307002) (qS 52 (qT 21 23 0x4381a0250d4680580d03e8201590e10400876008290041408708c4383e0341d00e0e00106c448340801901a0c034048438180340b02a0305a01004804) (qS 50 (qT 19 23 0xb419020341286ad00b0681f4302b00876020a404140082202040020781a0e81c1c00836200641a0c008151a0240d02c22030240217800) (qS 61 (qT 12 2 0x87a864) (qT 20 23 0x1287a08068d00583407d0c05601076020520205002044040400203c0d03a07038010360d8320d0300202a340241f8161100c100080980223000))))))))) (qS 44 (qT 16 3 0x8058082e082c) (qS 45 (qT 20 21 0xa85a680583007c94072080560087601052010500683a03838008360103422832068301a024128201281c068162d0080480431000) (qS 52 (qT 20 25 0xc4068680583007c940720805662082008760105201050310463103e0683a03838008363203422832068301a024128201281c31018068160a80c2d00804804) (qS 47 (qS 54 (qS 49 (qT 20 25 0x60620986c10068680586407cfc07200876010520405004044080400403c0683a038380083639032068300402a1a0241f8201f81c0280c470080b00442800) (qT 20 20 0x20620586c680586407cfc0720805600876010520683a038380083635032068301a0241f8201f81c0a80c470080b00446800)) (qS 49 (qS 55 (qT 13 4 0x83721b10b4810) (qT 20 24 0x3906e0c0624005ed00580107602052080502004e1004a080440803c0d03a0703801036138320d0300802a340221f8161c80e3180c10008098021d000)) (qS 55 (qT 13 4 0x83721b10b4810) (qT 20 18 0x2906e04062d00581005601076020520d03a07038010360b8320d030340221f8161480e2980c100080980225000)))) (qT 20 24 0x4a05e2d0680185ad00580c0560107602052020502504c1284802044168400203c0d03a07038010360d8320d0300202a340221f816100080980223000)))))) (qS 44 (qT 16 3 0x8058082e082c) (qS 61 (qT 20 21 0x2d07a6805880072080560087601052010500683a03838008360103406830400261a0221001e1001a06816228140a80c0480404000) (qT 20 21 0x1687ad00584c072100560107602052020500d03a0703801036020340d03026026340220981e0981a23816018141500c0d80211000)))))
private theorem shared0Check0 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)*e≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:(-1)*r≤0) (f10L:(-1)*i+(-1)*k≤0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f12L:(-1)*a≤0) (f14L:(8)*dq1+(-1)*z≤0) (f15L:(-8)*dq1+z≤0) (f16L:k+(-1)*r+(-4)*u+w+z≤0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f18L:(-1)+(-1)*D≤0) (f19L:(-1)*D+(2)*dq2+(-1)*u≤0) (f21L:(-1)+(-2)*dq2+u≤0) (f22L:(-1)*a+(2)*dq3≤0) (f23L:(-1)+a+(-2)*dq3≤0) (f26L:(-15)+(-16)*dq5+g≤0) (f27L:(-1)*g≤0) (f28L:g≤0) (f29L:(-1)*i+(-1)*r+w≤0) (f32L:(-1)*M+(-1)*i≤0) (f33L:(-1)*cr≤0) (f34L:(-1)*mark≤0) (f35L:(-1)*pure≤0) (f37L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f38L:M+a+(-2)*fer+(-1)*sy≤0) (f39L:(2)*dq7+e+(-1)*fer≤0) (f40L:(-2)*dq7+(-1)*e+fer≤0) (f42L:(-1)*sy≤0) (f43L:(-1)+sy≤0) (f44L:(2)*dq8+fer+(-1)*r≤0) (f45L:(-1)+(-2)*dq8+(-1)*fer+r≤0) (f46L:(-1)*dq8+(2)*dq9≤0) (f47L:(-1)+dq8+(-2)*dq9≤0) (f48L:(-1)+M+(-2)*dq10+(-1)*w≤0) (f49L:(-1)*ch+(2)*dq10+w≤0) (f52L:(1)+dq0≤0 ∨ (-1)*dq0≤0) (f54L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f57L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (f61L:e≤0 ∨ (1)+(-1)*e≤0) (f62L:(-1)+k≤0 ∨ (2)+(-1)*k≤0) (f64L:dq9≤0 ∨ (1)+(-1)*dq9≤0) (f67L:(1)+dq10+(3)*i+(2)*k+(-2)*v≤0 ∨ (-1)*dq10+(-3)*i+(-2)*k+(2)*v≤0) (f70L:(2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0) (f72L:v≤0 ∨ (1)+(-1)*v≤0) (f73L:i≤0 ∨ (1)+(-1)*i≤0) (f74L:(1)+dq7≤0 ∨ (-1)*dq7≤0) (f77L:k≤0 ∨ (1)+(-1)*k≤0) (f82L:(-3)+r≤0 ∨ (4)+(-1)*r≤0) (f84L:(-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0) (f86L:dq0≤0 ∨ (1)+(-1)*dq0≤0) (f92L:dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0) (f95L:dq3≤0 ∨ (1)+(-1)*dq3≤0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(-21)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (rBitsL:v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq7LoL:(2)*dq7+(-1)*fer≤0) (dq7HiL:(-1)+(-2)*dq7+fer≤0) (dq7RemL:(2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0) (dq8RemL:(2)*dq8+fer+(-1)*r≤0 ∧ (-2)*dq8+(-1)*fer+r≤0 ∨ (1)+(2)*dq8+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq8+(-1)*fer+r≤0) (dq9RemL:(-1)*dq8+(2)*dq9≤0 ∧ dq8+(-2)*dq9≤0 ∨ (1)+(-1)*dq8+(2)*dq9≤0 ∧ (-1)+dq8+(-2)*dq9≤0) (dq10RemL:(-1)*M+(2)*dq10+w≤0 ∧ M+(-2)*dq10+(-1)*w≤0 ∨ (1)+(-1)*M+(2)*dq10+w≤0 ∧ (-1)+M+(-2)*dq10+(-1)*w≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) shared0Table0 shared0Cert0 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,f7L⟩⟩⟩,⟨⟨⟨f8L,f9L⟩,⟨f10L,f11L⟩⟩,⟨⟨f12L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f21L,f22L⟩⟩,⟨⟨f23L,f26L⟩,⟨f27L,⟨f28L,f29L⟩⟩⟩⟩,⟨⟨⟨f32L,f33L⟩,⟨f34L,f35L⟩⟩,⟨⟨f37L,f38L⟩,⟨f39L,⟨f40L,f42L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f43L,f44L⟩,⟨f45L,f46L⟩⟩,⟨⟨f47L,f48L⟩,⟨f49L,f52L⟩⟩⟩,⟨⟨⟨f54L,f57L⟩,⟨f61L,f62L⟩⟩,⟨⟨f64L,f67L⟩,⟨f70L,⟨f72L,f73L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f74L,f77L⟩,⟨f82L,f84L⟩⟩,⟨⟨f86L,f92L⟩,⟨f95L,⟨badL,bBitsL⟩⟩⟩⟩,⟨⟨⟨rBitsL,dq2RemL⟩,⟨dq3RemL,dq7LoL⟩⟩,⟨⟨dq7HiL,dq7RemL⟩,⟨dq8RemL,⟨dq9RemL,dq10RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared0Table1 : Lean.RArray ugQ.Formula := (qR 37 (qR 18 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 13 (qR 11 (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))) (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 15 (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0)))) (qR 16 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))))) (qR 27 (qR 22 (qR 20 (qR 19 (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0)))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0))))) (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))))))) (qR 32 (qR 29 (qR 28 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qR 31 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0)))))) (qR 34 (qR 33 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 35 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 36 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 56 (qR 46 (qR 41 (qR 39 (qR 38 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0))))))))) (qR 40 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 43 (qR 42 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0)))) (qR 44 (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))) (qR 45 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))))))) (qR 51 (qR 48 (qR 47 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 49 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qR 50 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0))))))) (qR 53 (qR 52 (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qR 54 (qF (qD (qL (qA (qA (qN (-2)) (qM (-1) (qV 25))) (qV 10)) (qN 0)) (qL (qA (qA (qN (3)) (qV 25)) (qM (-1) (qV 10))) (qN 0)))) (qR 55 (qF (qD (qL (qA (qA (qA (qA (qN (-1)) (qM (-1) (qV 27))) (qV 29)) (qM (-1) (qV 5))) (qV 13)) (qN 0)) (qL (qA (qA (qA (qA (qN (2)) (qV 27)) (qM (-1) (qV 29))) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))))))) (qR 65 (qR 60 (qR 58 (qR 57 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0))))) (qR 59 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))))) (qR 62 (qR 61 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0)))))))))))) (qR 63 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 26))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qR 64 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))))))) (qR 70 (qR 67 (qR 66 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))) (qR 68 (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))) (qR 69 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)))))) (qR 72 (qR 71 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 73 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 74 (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def shared0Cert1 : ugQ.Proof := (qS 43 (qS 47 (qT 13 3 0x4179044812) (qS 54 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 50 (qS 56 (qS 53 (qT 20 28 0x2e06a2e0704c0644605a1805e030560187c03052018500304a2604621842030401383c0a83a0183806036030309c0284e01c0b818138160b814350102300c080080700614002) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0x1c80d0600e55806aa5032060178060aca208c00c3e00c148030a00304a01823282108060801383c0541d0060e00c06c4082c5a0141580989c0384081a0b40b03c0413201012004)))) (qT 21 26 0x2700e4b80701b03207c168240bc0305604c460061f0060a40185008c23072108270780a83a00c1c00c0d82d0600102e1701300c0889c0380b81805c0a0d40401f01814002))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0xd40d3f00e0800640c036020178020ac3408c0043e0341480d0a00104a224210041000d0780383a0041c0080d8020601f82c1a0141f8090340381f81a0340b05c0288e0100b004)))) (qT 20 22 0xd00723a0641406c0c05e020561308c0107c0c05206050230420d03c0703a01038020360b8320f030020223401c1f8101200a1000809802))) (qT 14 7 0x1064416a06c4148850611080c))) (qS 51 (qS 58 (qS 56 (qS 48 (qS 65 (qT 20 26 0x30822e0600e0740a06c1805e03056020920187c0104e0c046030401383c0a83a0183806036238300102e2082a9c0284e01c0b818138160b814350101400219800) (qS 38 (qT 13 5 0x84c83a223106082a) (qS 38 (qT 12 2 0x84c82a) (qS 38 (qT 20 26 0x2c84c030832e060370748c06c0c05e03056430920187c2184e618460303e1383c0a83a01838030300102e9c028060224e01c0b818138160b81435010140021f800) (qS 38 (qT 12 2 0x84c878) (qS 38 (qT 13 5 0x84c83340a901c80a) (qT 12 2 0x84c883))))))) (qS 49 (qT 13 3 0x41890c0820) (qS 46 (qT 20 24 0x7c05c9c0620606c1205e030560187c05078030461383c0a83a0183803036248300102e2182a9c028030224e01e0b818138160b81435010140021c800) (qS 55 (qT 20 26 0x3506e7e05c59074bc06c0405e010565d0921488c0087c2e84e01048760460103e0683c0383a00838010304702e1f82c34028020221a01c1f81a068160b00434800) (qS 52 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 19 23 0x1a01c8183418070040d818178082b0087c0208c1a0f01c1d008380206c0e0c83c180202e0c04c04088d00e0181803028420402c0109800)) (qS 26 (qT 12 3 0x83483082a) (qT 19 27 0xd40d234347e05c220cc281b0202f01056081240a230043e0204e020900a118081f0683c07074020e008181f82c6805008088d00e1f81a0d02c2203804040b004)))) (qT 17 12 0x1c34061ba00e020662013040602028081008070402830100802)))))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 25 0x35034fc038034198040d80605e0082b004230010f80683c01c1d0020e00206c010300fc160d00a0fc048010220d00e07e0680d02c0680e01c0511c0201600845800)))) (qT 20 20 0xd00720c0660406c0c05e020560208c0107c0d03c0703a01038020360b8320f030020223401c1f8100600e100080980223000))) (qS 48 (qT 20 25 0x2e0600c0740606c0c05e030560308a0187c08078030480303e1383c0a83a01838248300102e2182a9c028060224e01c0b818138160b81435010140021f800) (qS 49 (qT 13 3 0x41890c0820) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 56 (qS 46 (qT 20 26 0x7c05c9c0620c0740606c0c05e030560308a0187c08078030480303e1383c0a83a01838248300102e2182a9c028060224e01e0b818138160b81435010140021f800) (qS 55 (qT 19 26 0x1a8377e05cba0b4101d010360405e020ac021f00824010440207c1a0f01c1d0083802060ca0b8fc16340280404468070fc0d068165d01852020580249000) (qS 52 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 19 25 0x68072020d0601c0203a0206c080bc04158043e0104802088040f8341e0383a010700e0c83c180402e0c04c08088d00e0181803028420402c010a800)) (qS 26 (qT 12 3 0x83483082a) (qT 19 26 0x1a81a46868fc0b8101d068330206c080bc04158043e0104802088040f8341e0383a01070040c0fc16340280404468070fc0d068160d01c0a02804040b004)))) (qT 17 12 0x1c34061ba00e020662013040602028081008070402830100802)))) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 12 3 0x83483082a) (qT 21 27 0xd40d3f00e004074068330081b0080bc010560043e004120020880103e0341e00e0e801070010300fc160d00a0fc048020220d00e07e0680d02c0680e0140511c0201600846800)))) (qT 20 23 0xd0072080740c0660406c0805e020560107c02048020440203e0d03c0703a010380b8320f0300202e040223401c1f8100600e0e0080980223000))))))) (qS 53 (qS 46 (qT 20 24 0x2e05c430660606c1205e030560187c26878030461383c0a83a0183803036030300102e9c028030224e01c0b818138160b814350102180c140021c800) (qT 14 3 0x185c81a8824)) (qS 57 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807240280816) (qS 26 (qT 13 4 0x41a41990f080c) (qS 52 (qT 21 25 0x960683901a0c01cab00d41205e0182b0061f0060a40185000c2104e0f015074018380181b00c0b881058b40282b01300c0889c0384081a0b40b03c0402400809000) (qT 19 22 0x44340b834400e4a419820360c05e040ac041f010230d03c0e074040e0101b1882ef005008089a00e0f0163f020520304c0113000))))) (qT 20 22 0x800720c05e020560107c0205201050010420d03c0703a01038020360b8320a0300202e28028020223401c050161f8100e0080980220000)))))) (qS 47 (qT 13 3 0x4179044812) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 57 (qT 16 4 0x8072083440280816) (qT 20 17 0x900720c05e020560107c0d03c0703a010380d8320903020028020223401c040161f810100080980223000)) (qS 26 (qT 12 3 0x83483082a) (qS 56 (qS 49 (qT 18 20 0x90188605e04158087c1a0f0383a020e0d830360ab40280408920206807048181a05848144804010061c0089800) (qS 46 (qT 18 20 0xb01734062181781056021f0683c0e0e80838360c0d82ad00a010226807848181a05848144804010061c0089800) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 51 (qS 52 (qT 19 20 0x820d01819b902e318340c0bc04158043e0683c07074020e0e416340280204468070e40d06816030200c038180509804) (qS 55 (qT 19 20 0x6c0dd8c16bf02e0605e020ac021f0341e0383a01070c60b8fc16340280204468070fc0d06816630185602058024a000) (qT 17 12 0xc370e1a040cd00702013040602028081008070402830100802))) (qT 21 20 0x35033068170570681e05e0282b00a1f0410781183a0141c0d40b80d05904028028112080700d0342081625c080d4030290042f800))))) (qT 21 19 0x5a01c0510680605e0082b0021f00d0780383a0041c05a0b0680505a024008110680702d03406816024080d40200d00838000)))))))
private theorem shared0Check1 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)+e≤0) (f6L:(2)*dq0+e+(-1)*r≤0) (f7L:(-2)*dq0+(-1)*e+r≤0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f9L:(-1)*a≤0) (f10L:(-1)*z≤0) (f11L:(-8)*dq1+g≤0) (f12L:k+(-1)*r+(-4)*u+w+z≤0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f14L:(-1)+(-1)*D≤0) (f15L:(-1)*D+(2)*dq2+(-1)*u≤0) (f16L:(-1)+(-2)*dq2+u≤0) (f17L:(-1)+a+(-2)*dq3≤0) (f18L:(4)*dq4+(-1)*u≤0) (f19L:(-3)+(-4)*dq4+u≤0) (f20L:(-1)+dq1+(-2)*dq5≤0) (f21L:(8)+(-1)*g≤0) (f22L:z≤0) (f23L:(-1)*e+v≤0) (f24L:g+(-1)*r≤0) (f25L:(-1)*i+(-2)*r+w≤0) (f26L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f27L:(-1)*M+(-1)*i≤0) (f28L:(-1)*cr≤0) (f29L:(-1)*mark≤0) (f30L:(-1)*pure≤0) (f32L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f33L:M+a+(-2)*fer+(-1)*sy≤0) (f34L:(-1)*fer+(-1)*i≤0) (f35L:(2)*dq6+e+(-1)*fer≤0) (f36L:(-2)*dq6+(-1)*e+fer≤0) (f37L:(-1)*sy≤0) (f38L:(-1)+sy≤0) (f39L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f40L:(2)*dq7+fer+(-1)*r≤0) (f41L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f42L:(-1)+dq7+(-2)*dq8≤0) (f43L:(-1)+M+(-2)*dq9+(-1)*w≤0) (f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f45L:(-1)*ch+(2)*dq9+w≤0) (f49L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f50L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f51L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f53L:(-1)+u≤0 ∨ (2)+(-1)*u≤0) (f54L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f55L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f57L:(-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0) (f58L:v≤0 ∨ (1)+(-1)*v≤0) (f60L:(-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0) (f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0) (f63L:(-12)+w≤0 ∨ (13)+(-1)*w≤0) (f64L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f65L:dq5≤0 ∨ (1)+(-1)*dq5≤0) (f70L:dq6≤0 ∨ (1)+(-1)*dq6≤0) (gecaseL:(1)+(-1)*g≤0) (enonL:(-1)*e≤0) (cPaidL:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3LoL:(-1)*a+(2)*dq3≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) (dq7RemL:(2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0) (dq8LoL:(-1)*dq7+(2)*dq8≤0) (dq8RemL:(-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) shared0Table1 shared0Cert1 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f30L,f32L⟩⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f43L⟩,⟨f44L,⟨f45L,f49L⟩⟩⟩⟩,⟨⟨⟨f50L,f51L⟩,⟨f53L,⟨f54L,f55L⟩⟩⟩,⟨⟨f57L,f58L⟩,⟨f60L,⟨f62L,f63L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f64L,f65L⟩,⟨f70L,gecaseL⟩⟩,⟨⟨enonL,cPaidL⟩,⟨badL,⟨iBitsL,bBitsL⟩⟩⟩⟩,⟨⟨⟨syBitsL,dq2RemL⟩,⟨dq3LoL,⟨dq3RemL,dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨dq8LoL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared0Table2 : Lean.RArray ugQ.Formula := (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 7 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0)))) (qR 11 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 14 (qR 13 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))) (qR 15 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qF (qL (qV 10) (qN 0))))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))) (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0)))) (qR 19 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 22 (qR 21 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 23 (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 25)) (qM (-1) (qV 5))) (qV 13)) (qN 0)))))) (qR 28 (qR 26 (qR 25 (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 26))) (qM (-1) (qV 6))) (qN 0)))) (qR 27 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 26))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))))) (qR 30 (qR 29 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0))))) (qR 31 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 22))) (qM (208) (qV 24))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qR 32 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qF (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)))))))))
private noncomputable def shared0Cert2 : ugQ.Proof := (qS 27 (qT 13 3 0x40d902c80c) (qS 29 (qS 28 (qS 16 (qT 22 25 0x228200400e0280360141000283c0140d0050320140b82082a0460a002826014090820222d807a2801c4100688a0180b6050248100b60382280c196028330040ba00808000) (qT 20 24 0xb8208403808036010400083c01034010320102e0682a0382800826010241a0221201eb801c3401a5c01804814108100480e1200a030060400407002)) (qT 21 22 0x2700703303a1801b01810006078060340fc190180b84e054150280181307e09138044b001e9c00d0b00504e0242c00e3a4050d00205000832802)) (qS 28 (qS 16 (qT 22 24 0x92080200380280e8280360141000283c0140d00502e0820a81182800a098820222b807a4801c410068920180ae050288100ae0382480c1920282f0040b600810000) (qT 22 23 0x248206b00e00603a0600d8030400060f00303400c0b81382a02a0a0018261380882e01e9200709c01a4900600b8140d60400b80e0d40280500601001014002)) (qT 19 22 0x3401c0303a2006c08100081e0203401064080b86815070280204c02091a0112001ed00342005068090800e47014600206c0114000))))
private theorem shared0Check2 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:(-1)*v≤0) (f3L:(-1)+i+v≤0) (f5L:(-1)*r≤0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f7L:(-1)*a≤0) (f8L:(-1)*z≤0) (f9L:(8)*dq0+(-1)*g≤0) (f10L:(-8)*dq0+g≤0) (f11L:k+(-1)*r+(-4)*u+w+z≤0) (f12L:(-1)+a+(-2)*dq1≤0) (f13L:(-1)+(-2)*dq2+n≤0) (f14L:(-1)+dq0+(-2)*dq3≤0) (f15L:(1)+(-1)*dq0≤0) (f16L:u≤0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0) (f18L:(-1)*D+(2)*dq2≤0) (f19L:(-1)*M+(-1)*i≤0) (f20L:(-1)*cr≤0) (f21L:(-1)*mark≤0) (f22L:(-1)*pure≤0) (f24L:(-1)*fer+(-1)*i≤0) (f26L:(-2)*dq4+(-1)*e+fer≤0) (f27L:fer+(-1)*r≤0) (f28L:(-1)+M+(-2)*dq5+(-1)*w≤0) (f29L:(-1)*ch+(2)*dq5+w≤0) (f31L:(1)+dq1≤0 ∨ (-1)*dq1≤0) (f33L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f35L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq1+(208)*dq3+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0) (vBitsL:v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0) (dq4LoL:(2)*dq4+(-1)*fer≤0) : False := by
 exact ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) shared0Table2 shared0Cert2 ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f19L,f20L⟩⟩,⟨⟨f21L,f22L⟩,⟨f24L,f26L⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,f31L⟩⟩,⟨⟨f33L,f35L⟩,⟨badL,⟨vBitsL,dq4LoL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared0Table3 : Lean.RArray ugQ.Formula := (qR 51 (qR 25 (qR 12 (qR 6 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))))) (qR 9 (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 11 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 18 (qR 15 (qR 13 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 21 (qR 19 (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 23 (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))) (qR 24 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))))))) (qR 38 (qR 31 (qR 28 (qR 26 (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))) (qR 27 (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))))) (qR 29 (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0))) (qR 30 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0))))))) (qR 34 (qR 32 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qR 33 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 36 (qR 35 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qF (qL (qM (-1) (qV 18)) (qN 0)))) (qR 37 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0))))))))))))))))))) (qR 44 (qR 41 (qR 39 (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))) (qR 40 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))))) (qR 42 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 43 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))))) (qR 47 (qR 45 (qF (qL (qM (-1) (qV 15)) (qN 0))) (qR 46 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0)))))))))) (qR 49 (qR 48 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qA (qA (qN (-1)) (qM (2) (qV 7))) (qV 0)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))) (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)))) (qR 50 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))))))))) (qR 76 (qR 63 (qR 57 (qR 54 (qR 52 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qR 53 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))))) (qR 55 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qR 56 (qF (qD (qL (qA (qN (1)) (qV 29)) (qN 0)) (qL (qM (-1) (qV 29)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))))) (qR 60 (qR 58 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qR 59 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0)))))) (qR 61 (qF (qD (qL (qA (qN (-3)) (qV 27)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 27))) (qN 0)))) (qR 62 (qF (qD (qL (qA (qN (-1)) (qV 22)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))))))) (qR 69 (qR 66 (qR 64 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qR 65 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 12) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 12))) (qN 0)))))) (qR 67 (qF (qD (qL (qA (qN (-3)) (qV 28)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 28))) (qN 0)))) (qR 68 (qF (qD (qL (qA (qN (-1)) (qV 29)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 29))) (qN 0)))) (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0))))))) (qR 72 (qR 70 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qR 71 (qF (qD (qL (qV 29) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 29))) (qN 0)))) (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))))) (qR 74 (qR 73 (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0))))) (qR 75 (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0))))))))) (qR 89 (qR 82 (qR 79 (qR 77 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qR 78 (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))))) (qR 80 (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0)))) (qR 81 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-8)) (qV 28)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 28))) (qN 0))))))) (qR 85 (qR 83 (qF (qD (qL (qA (qN (-8)) (qV 10)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 10))) (qN 0)))) (qR 84 (qF (qD (qL (qA (qN (-15)) (qV 16)) (qN 0)) (qL (qA (qN (16)) (qM (-1) (qV 16))) (qN 0)))) (qF (qD (qL (qA (qN (-8)) (qV 21)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 21))) (qN 0)))))) (qR 87 (qR 86 (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0))))) (qR 88 (qF (qD (qL (qA (qN (-7)) (qV 28)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 28))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 29)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 29))) (qN 0)))))))) (qR 95 (qR 92 (qR 90 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qR 91 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (52) (qV 12))) (qM (-22) (qV 1))) (qM (2) (qV 16))) (qV 17)) (qM (16) (qV 24))) (qM (208) (qV 25))) (qM (2) (qV 5))) (qM (-13) (qV 7))) (qM (127) (qV 0))) (qM (63) (qV 3))) (qM (7) (qV 18))) (qM (13) (qV 19))) (qM (32) (qV 4))) (qM (-142) (qV 2))) (qM (-45) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))))) (qR 93 (qF (qD (qB (qL (qV 5) (qN 0)) (qL (qM (-1) (qV 5)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 5)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0))))) (qR 94 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0)))))))) (qR 98 (qR 96 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 97 (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 25))) (qV 7)) (qN 0))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))))) (qR 100 (qR 99 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 101 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def s0c3p0 : ugQ.Proof := (qT 16 14 0x8072187e508a1832302c4026101c1016181408122810280c20060802)
private noncomputable def s0c3p1 : ugQ.Proof := (qT 17 9 0x1807a143f2422810702832180c0a0509020380c)
private noncomputable def s0c3p2 : ugQ.Proof := (qT 17 10 0x300f4908a041c0a0c86030281424080e03050102806)
private noncomputable def s0c3p3 : ugQ.Proof := (qT 16 14 0x8072285e508a1832302c4026101c1016181408122810180838060802)
private noncomputable def s0c3p4 : ugQ.Proof := (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c84540b102080c) (qT 12 2 0x85c85e)))
private noncomputable def s0c3p5 : ugQ.Proof := (qS 101 (qS 67 (qS 71 (qS 75 (qT 13 4 0x84b224902080c) (qT 14 7 0x1096423a086432c862215080e)) (qS 47 (qT 14 4 0x217a08c4190860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 s0c3p3 (qS 62 (qS 58 (qS 72 (qS 63 (qT 15 13 0x187e80e8a17a84518326058407080b18141024a0410030802) (qT 20 26 0x1e07e04890800749c0721208e0608c18070220920306a090c2018b4030580304e138480a84601842018329c02a4e0220c81c1381a0c816358120300a0100614802)) (qT 15 13 0x189080e8a17a84518326058407080b081250206021c030802)) (qS 61 (qS 59 (qT 19 25 0x35876fc0e8182381046050708c074bc2480835030c201168041600827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qS 63 (qT 17 8 0x143f0a1da00f4105e2045020e040342010) (qT 22 25 0x3487ed601e87e0740cc1f00608e0082304603a1922480106a00c308008b40041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004))) (qT 16 10 0x807a185e308a0836083210180814181008082806))) (qT 16 9 0x287c385e908a08382832302c481028082806))) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 63 (qS 57 s0c3p0 (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 20 27 0x2e088800749c0720305e1208e0608c1808a0f0700306a018b4090520304e138480a84601842018329c02a048284e0220c81c1381a0c816358120c01001006148021e000)) (qS 59 (qT 19 25 0x35876fc0e80417830470208c0a0e1180e978490106a06184022d00827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qS 46 (qT 14 4 0x217208c4190860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qS 61 (qT 16 11 0x807a0844085c0876108e208c1064086008520834101a) s0c3p1) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qS 61 (qT 21 26 0x2f00f4008441042e0061d8fc0e80105e0a8470802308e0740106a0045a03c1900f0c00a8520082701a1200708c0a8380101a07e0b868054040280d01007e0786b0340b004) s0c3p1))))))))) s0c3p4)))))) (qS 57 (qT 21 27 0x6701c8080fc0505e0f04702823050114280700283500a2d01e0a40504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090500407e00c31802) (qS 92 (qS 62 (qS 58 (qT 20 26 0x8c0749c0721987e0305e1208e0608c180701a8920306a090c2018b40304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 46 (qT 14 4 0x217208c4190860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c8b8) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 19 24 0xcd0b9f81d1903e3387e021960822808424703a020d41a300045a010620d0900e1180421010406a0687e0bb101604028340407e07808080b004) (qT 12 2 0x85c85e))))))) (qT 16 9 0x287c38b8908a08382832302c481028082806)) (qS 77 (qS 62 (qS 58 (qT 20 27 0x800742e0b99c0721e07e0305e5608e8e08c0f0700306a018b444064220602b0520304e138480a84601842018329c02a048284e0220c81c1381a0c816358120100614802) (qS 61 (qT 22 26 0xd601e87e0740cc1f0688b90d21f80105e33c2399408c11c0e80106a0022d0c9064192180678520041380684800e118008420d40d01f82e0d00a8040280680801f81e1c60680b004) s0c3p2)) (qS 58 (qT 21 26 0x2600e82e87c0a05cc101c8200fc0505e0f0470282300a0d4028b4078290141384109011846014210920c8880590402a0a014208088570382081a15c0b1920485e00c2d802) (qS 61 (qT 22 26 0xd601e87e074198268688b90d21f80105e33c2399408c11c0e80106a0022d0c9064192180678520041380684800e118008420d40d01f82e0d00a8370280680801f81e1c60680b004) (qT 17 10 0x300f4287c4845020e05064301824080e03050102806)))) (qS 58 (qT 20 27 0x8c0741809a268b99c0721987e0305e4708e7008c0306a018b4350641a860238520304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120700616002) (qS 95 (qT 21 26 0xcd17d7a0747284d00c1782411c0608cb404519c0e8060d4018b40482900c138270900a84600c210d60e0d90645e82e4e015138080bd03c1381a5a0080f4030dc01021004) (qT 16 10 0x28be509a908a08382832302c4810380c28082806))))))))))))) (qT 13 3 0x4219108864)) (qS 76 (qS 75 (qT 13 4 0x84b224902080c) (qT 13 6 0x212d09884221890a880e)) (qS 47 (qT 14 4 0x21790ca8230860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 s0c3p3 (qS 58 (qS 63 (qT 15 13 0x187e80e8a17a84518326058407080b18141024a0410030802) (qS 64 (qS 72 (qT 22 26 0x582429008007a1f84c0720182600208c0201c01a03a0b62480106a00c308008b40041600104e01a12003846002108140340040c00982e5f00a80c0240680880981e0be0680b012) (qT 15 13 0x189080e8a17a84518326058407080b081250206021c030802)) (qT 22 24 0x9c02002287e4d01d1380720302600c08c0c01c0238920181a8060c200c2d02704805411803042018100168322700882601c098058108141c60480600a0700182f802))) (qS 59 (qS 61 (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c85e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c42f422a058810) (qT 22 26 0xce1733007a00a1d87e07400c178cc0ca6682300808a0201c04703a0041a8008b41981803385001a12003846002108348400ca0d01f82e0d00a81a02007e0786c81a0100400b004)))))) (qT 16 8 0x807a0876085e108a0832101808140810)) (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c85e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c42f422a058810) (qS 61 (qT 16 15 0x807a085c0876085e20ca408c108a1060085008400834101a081008080806) (qT 16 10 0x807a185e308a0836083210180814181008082806)))))))))) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 57 (qT 16 14 0x8072508a1832302c4026101c1016181408122810280c180838060802) (qS 46 (qT 14 4 0x21710ca8230860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qS 59 (qS 63 (qS 58 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 20 27 0x4844800742e05c9c0720305e56098440ca8e08c180700306a018b4220602b0520304e138480a84601842018329c02a4e0220c81c1381a0c8163581201006148021e000) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qT 20 27 0x18448c0742685c9c0720305e47098350ca7008c180700306a018b41a860238520304e138480a846060320902c9c02a4e0220f81c1381a0f81637012070061600219800))))))))) (qT 20 26 0x7e074358763305c0105e640985e0cabe08c050704703a0106a008b42f060320520104e068480384600842008321f82e3402a018281a0201f81e0681a0b00434800)) (qT 19 27 0x681f8803b1a05c680e404179904c2c0cab4118141c0a81d0106a0116858180c8290104e0d0900e1180421008320d05cd00a80c141a0220d03c1a068640901802)) (qS 61 (qS 77 (qS 58 (qT 15 11 0x101d0c3b208a20384058409101020186021c030802) (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x84485c) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 16 11 0x844807a0876085c109810ca208c086008520834101a) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 22 26 0xd21107e07419826b5807a1a21700105e33c260c90ca6502304703a0041a8008b4192180678520041380684800e118008420d40d01f82e0d00a8370280680801f81e1c60680b004) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483a) (qS 38 (qT 12 2 0x84c800) (qS 38 (qT 22 26 0xd2130008441f81d06609ad601e86885c004178cf0983243299408c11c0e80106a0022d06486019e1480104e01a120038460d40d01f82e0d00a8370280680801f81e1c60680b004) (qS 38 (qT 12 2 0x84c806) (qS 38 (qT 12 2 0x84c83a) (qS 38 (qT 16 15 0x84c2074109a807a105c209820ca408c106010520834082e0828081e101a) (qS 38 (qT 20 23 0x1f84c00844b807a030760d05c0105e060980208c4703a0106a008b4030520104e068480384604838020343402a040281a0201d81a0b0041e000) (qS 38 (qT 14 7 0x84c2171098432a08c2180852) (qS 38 (qT 13 4 0x426422902080c) (qS 38 (qT 12 2 0x84c85c) (qS 38 (qT 12 2 0x84c80c) (qS 38 (qT 12 2 0x84c876) (qS 38 (qT 16 12 0x84c109a807a085c109810ca208c0860085208340828101a) (qS 38 (qT 12 2 0x84c82c) (qS 38 (qT 15 3 0x213203d081a) (qS 38 (qT 16 11 0x84c807a0876085c109810ca208c086008520834101a) (qS 38 (qT 13 3 0x2132134828) (qT 21 26 0xd098008443f03a5e01e8030ec2085c0082f0542601e1942008c2381d0041a80116807860054290041380708c0a8380101a07e0b868054040280d01007e0786b0340b004)))))))))))))))))))))))))) (qS 58 (qT 20 25 0xac0741009a1f8760405c68072040980408c0206a010b4020520d048070460104202040020320202c6802a340221e01c0d01a1e0162e8120e8083a80618802) (qT 21 26 0xfc0e80809aa403d06e170020bc0909801865020230890740106a0045a006180090a40104e0342400e118010840b0380101907e0b8680541a0200fc0f0be068050100b004))) s0c3p2)) s0c3p4)))))))))))
private noncomputable def s0c3p6 : ugQ.Proof := (qT 13 3 0x42010f482a)
private noncomputable def s0c3p7 : ugQ.Proof := (qS 66 (qS 69 (qS 70 (qS 63 (qS 57 s0c3p0 (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 20 27 0x2e088800749c0721e08c0608a0f0700306a018b41206609062030580304e138480a84601842018329c02a048284e0220c81c1381a0c816358120301001006148021e000)) (qS 61 (qS 59 (qT 19 25 0x35876fc0e82823028384603a64124041a8045a06066060c4041600827068480708c021080419010303f05cd00a80c141a0203f03c1a068580234800) (qT 23 26 0x52c3b70007a1f80e828a1f80a0460da08a11c0740081a80085a00c06600c0c40081600102700d04800e08c0041081ac1c00403407e05c1a00a80401403402007e03c3b406836808016004)) s0c3p1))) (qS 47 (qS 75 (qT 13 4 0x84b224902080c) (qS 57 (qT 21 27 0x6701c8190bc0407e050450a01c00a0d4028b40283300a1880a0b00504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090140407e00c31802) (qS 55 (qT 14 4 0x81b90662188856) (qS 58 (qT 20 25 0x8c0740606e9c0720905e1987e18070238920306a018b4030580304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qS 62 (qT 22 24 0xcc1f35807a1f81d00206e00c1783487e1180e8678920041a8008b40041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qS 92 (qT 16 9 0x38b8287c908a08382832302c481028082806) (qT 23 25 0xa58b9e500f49d81d00503707509601e0bc01e1f8b181d00506a0051680141600282702084802308c00a1081981c00a03413b05c4100a80a01408202013b03c4160681d407037004))) s0c3p2))))) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qS 57 s0c3p3 (qS 58 (qT 20 26 0x8c0749c0721987e1e08c18070238920306a018b41206609062030580304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qS 62 (qT 22 25 0x3307cd601e87e0740d21f80a08c1180e8678920041a8008b4018198030620041600104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qT 16 9 0x287c385e908a08382832302c481028082806)) (qT 16 10 0x807a185e308a0836083210180814181008082806)))) (qS 47 (qT 13 6 0x10bc87e84540b102080c) (qS 68 (qS 75 (qT 13 4 0x84b224902080c) (qS 57 (qT 16 12 0x807228881832302c4026101c101618140812180838060802) (qS 46 (qS 55 (qT 14 4 0x81b90662188856) (qS 62 (qS 58 (qT 20 25 0x8c0740606e0905c9c0720305e1987e18070238920306a018b40304e138480a84601842060320902c9c02a4e0220f81c1381a0f816370120300a0700616002) (qS 61 (qT 22 24 0xd601e87e0740cc1f00206e00c1700105e0d21f84603a19e2480106a0022d00104e01a12003846002108350340040c01f82e0d00a8040280680801f81e1c60680b004) (qT 16 8 0x807a1888083608321018081408082806))) (qT 15 8 0x50f9222041c2832605840294042806))) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 13 4 0x42e425911080e) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 3 0x217111102c) (qT 12 2 0x85c85e)))))))) (qS 57 (qT 21 27 0x6701c80a0bc0407e19046028228500e00506a0145a0781981e0c40504e1042404611805084308322e0164100a99c04c8202019c0e0820686702c26814344090140407e00c31802) (qS 77 (qS 58 (qT 20 27 0x800749c0722e0880305e1e07e1e08c0608a0f0700306a018b412066090620304e138480a84601842018329c02a048284e0220c81c1381a0c81635812030100100614802) (qS 61 (qT 22 26 0xd601e87e074198268688880041783487e0282300208a11c0e80106a0022d00606600c1880104e01a120038460021083503407e0b83402a0dc0a01a02007e0787181a0040400b004) s0c3p2)) (qS 58 (qT 20 27 0x8c0741809a9c072268880305e1987e1e08c0608a0306a018b412066090620304e138480a84601842060320902c9c02a4e0220f81c1381a0f81637012030100700616002) (qS 95 (qT 21 26 0xcd17d7a0747284d00c1783c1195608a3381d00c1a803168120660483100c138270900a84600c210d60e0d90645e82e4e015138080bd03c1381a558080f4030dc01021004) (qT 16 10 0x28be509a908a08382832302c4810380c28082806)))))))))))) s0c3p5) (qS 71 (qT 13 6 0x211d08a84221890a880e) (qS 70 (qS 61 (qS 57 (qT 20 27 0x7c0721e08c4708a180700306a018b41206609062030580304e138480a84601842060320902c9c02a3e0264e0200f81c1381a0f816370122380e2680a070061600219800) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qT 18 27 0xd83ed01ca807a28231c08a180e8106a022d060660c18810580413868480e1180842080d0f0301a0bb402a100a1a0221a078b81a32048e00e06008c800))))) (qS 64 s0c3p6 (qT 20 23 0x800801408c100700206a010b40c06606062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000))) (qS 57 (qT 20 27 0x7c0720608c1208e3508a180700306a090c2018b4030580304e138480a84601842060320902c9c02a3e0264e0200f81c1381a0f816370121a80e1d80a070061600219800) (qS 61 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qS 58 (qT 18 27 0x24074a01eb407208230608e7c228106a0c30808b404160104e1a12038460210820340c0c3402a100a1a0220a070b81a0a05910123e038d80a18008c800) (qT 20 25 0xfc0746483e6807a0408c0608e8c03a0206a030c2010b4008580084e0d04807046010420184005834020303f02e6802a08028340203f01e1a01a1600403000))))) (qS 64 s0c3p6 (qS 79 (qT 22 25 0x7809ed00200280841001c00806a0102d0080660601880805802013834048070118040420d60d81e0320f0098d002003c0700f01603805085812020028b40060b600836000) (qT 19 26 0x1804f0a084200e0081a8085a020660c0c40816010270d0480e08c041080c1c1103608064180bb4015180223804018078680d1c8120a014a0018340111000)))))))) (qS 67 (qT 13 3 0x4219108866) (qS 69 (qS 61 (qS 57 (qT 16 14 0x8072508a1832302c4026101c1016181408122810280c180838060802) (qT 21 27 0x1301ca900f41908a010431d0210100e01b03a008350022d0740c01d85a0ec2801a1200708c008420f4200500d01305c3402a060120680881303c2f81a0440a02c048190200b80c)) s0c3p2) (qS 61 (qS 72 (qS 76 (qT 20 24 0x76098c807a5708a04086100701003a0206a0d8c4010b41e85a2d8541e8500d0480704601042208400b8346802a340202601a110141f8122b80e09802) (qT 20 23 0x40980d890c807a5708a04086100700206a020c2010b40d0480704601042020400b834100306802a340202601a1f8122b80e1d80a098021e800)) (qS 93 (qT 21 23 0xb62e8251219007a040432b8210400e01c03a020350082d0ae0c02d8500d02403811804084318400b81a0100c1a0054680202600d0fc048260040f800) (qS 46 (qT 13 3 0x2172108860) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 20 24 0x2485cc807a4508a04086120841003a0206a010b4090600585a058500d0480704601042078400b8346802a08028340202601a1f8122280e0980219000) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 22 22 0x2c4170140860f40e80a06a0142d00505a0141404104808c1180504203c1000483808c0d0130304000b20802a0a00a1040201040689d8120be0087d000) (qT 12 2 0x85c8bb)))))))) (qS 64 s0c3p6 (qS 78 (qT 22 23 0xc809c9c0200300700181a8030b4018198030620061680185009c1201504600c108078400b20d80a0322700801901a0160505e812018028820060720082d800) (qS 88 (qS 79 (qT 22 26 0x630278320b0ac0270280700141a8028b40781980f0620141600504e0821201184600a1082d8324100a8c60262080803181c0d60603181608e050678120140283b0060c200807000) (qS 71 (qT 18 27 0xe08ed027a60b0201c0106a022d140662818810581c150104e1a12038460210830381c0d868321a0bb402a68088681e1a0684814320487006060084000) (qS 84 (qT 18 28 0x4c2a0508ed02788070041a808b40419808620416028520413868480e11808420c0e070361a0c8682ed00a9a0221a078681a12050c812260407006060084000) (qS 82 (qT 20 27 0x800a4560a89c09e1e0b00f0700306a018b41206609062030580304e138480a84601842018329c02a048284e0220c81c1381a0c816358122b00e2e00a01006148021e000) (qS 85 (qT 24 26 0xe500aa2760a40750a80320b00bd83a00506a0028b401e06600f06200505800504e02084801184600284203303800a0340a583009d82e82c02a01402808202009d81e10581a03a80e037004007800) (qT 20 23 0x800aa140b0100700206a010b40c06606062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000)))))) (qS 84 (qS 82 (qS 76 (qS 86 (qT 16 10 0x30ac809c08360832101808141810180c08082806) (qS 81 (qT 13 6 0x21450ac84c21890a880e) (qS 79 (qT 20 27 0x6409e440a222098060b0180700306a0e0c4018b4220601b05a030541b050138480a846018421e040018329c02a320264e0200c81c1381a0c81619814358120100614802) (qT 20 27 0x9c09e470a222098800a4180700306a0e0c4018b403066220601b05a030541b050138480a846018421e040018329c02a4e0220c81c1381a0c81619814358120100614802)))) (qS 79 (qT 22 27 0x19c09e078260280a80282c2e009c0a01c00506a00a2d00505803c1480504e0821201184600a108308324100a8ce0262080803381c0ee0603381609a050688120500403f0060c600804000) (qT 20 25 0xd009e080985c0a4080b040080200700406a040c2020b41a0480e04602042040401f836040320302eb002a680220301e1601a3d8120400a580061180222000))) (qT 20 24 0x7e0a4780a8020b0080700106a008b40085a008500684803846008420184035836008321f82e3402a1a0201f81e0681a3c0103b00c02808918060b004)) (qS 81 (qS 71 (qT 13 6 0x211d0a285421890a880e) (qS 85 (qT 21 24 0x8005503023878150040b0010350183080216802058010270341200e08c0104200c1c0100d020060e802a040140d00803a0341f8120f00704c0281300419000) (qT 20 23 0x800aa0c0a2040b0100700206a010b406062020580204e0d048070460104210836050322802a340200501a010141f8120200a320060980210000))) (qS 79 (qT 20 25 0x6409e440a8060b0180700306a018b40185a01850138480a8460184204840018329c02a320264e0200c81c1381a0c816358122200e2500a010061480219800) (qS 82 (qT 20 26 0x800a49c09e030a2440a8180700306a018b4030660185a01850138480a8460184204840018329c02a4e0220c81c1381a0c816358122200e2500a010061480219800) (qS 85 (qT 23 26 0x35805507e0a418e14400c2a02241d00106a0011680041983183003205a0640a001a12001c230008420660800d40d00141801f82e7180540100a00d01001f81e0e303400603805802001800) (qT 20 23 0xe00aa300700606a030b406066030620185a01850270481504603042078402c8360a032c802a9c0201901a058145e8120600a820061c8022d800)))))))))))))
private noncomputable def s0c3p8 : ugQ.Proof := (qS 64 s0c3p6 (qT 22 23 0x2a00801942f95a09a0482381c0b80481a8090b404819809062024148750480fc118090420481002c8381dc0c8900309600a9d402012c0691b81215600834000))
private noncomputable def s0c3p9 : ugQ.Proof := (qS 71 (qS 101 (qS 67 (qT 14 7 0x2086432d08e22e08922188854) (qS 61 (qT 23 25 0x6b007a65010c3f01d04605c00183a0040d40042d0c90320c90600cb0b41961400682400704600208419e1003501a08e03007e05c1a00a80401403402007e03c38c0680b002001800) (qS 64 s0c3p6 (qS 78 (qT 23 23 0x960273a80400120cb1330740481a80485a0090620090b40121403a82403f04601208405a1001041c0240360be0641200a0ea01004b01a23702414c0282ac01047800) (qS 84 (qS 79 (qT 17 15 0x20278a151809c145c060e830644026080e0c060202c0812140806020700c0802) (qT 21 27 0x1a02791e1511809c010659162e0320740206a0085a004188010b4008500682401c118020840284018c1b04a0c81a05c6802a040140d00881a03c160180c80911e0413800c03002)) (qS 81 (qT 13 6 0x21450a884721890a880e) (qS 79 (qT 20 27 0x6409e030a2440a8030cb0c03a0306a018b40185a01850138480a8460184204840018329c02a0c028320264e0200c81c1381a0c816358122200e2500a010061480219800) (qS 82 (qT 20 27 0x800a49c09e030a2440a8030cb0c03a0306a018b40185a01850138480a8460184204840018329c02a0c0284e0220c81c1381a0c816358122200e2500a010061480219800) (qS 85 (qT 23 26 0x35805507e0a418e14400c2a0008658448b80020d40022d03183003205a0640a001a12001c230008420660800d40d02381801f82e7180540100a00d01001f81e0e303400603805802001800) (qT 22 23 0x2a00aa04832c9983a0481a8090b40241880485a012140750480fc1180904205a100208380900d85f0329600a8480287500804b01a46e0485300a15600847800)))))))))) (qS 69 (qS 46 (qT 13 4 0x42e42391248c4) (qS 46 (qT 12 2 0x85c82c) (qS 46 (qT 12 2 0x85c8b8) (qS 46 (qT 12 2 0x85c80a) (qS 46 (qT 13 5 0x85c84522e2058810) (qS 61 (qT 22 25 0x35807a0ce170cc08e1f81d00208c2b02e00183a1922480106a0022d0660540ce1400684800e118008420d21003503411c0c01f82e0d00a8040280680801f81e1c60680b004) (qT 17 10 0x300f4908a1c5c0a0e810702832180c1204050102806))))))) (qS 66 (qT 13 6 0x210908a84721890a880e) (qS 67 (qT 13 3 0x4219108866) (qS 64 (qT 24 25 0xd600803280861920ca0fc07408c0b800183a00206a0010b40c906006585a06585000d04800704600104206784006a03408e03003f02e71802a00802803402003f01e0e301a016004001800) (qS 78 (qT 23 23 0x960273a804009983a0240d40242d0090330090620090b40121403a82403f04601208405a1001041c0240360be0641200a0ea01004b01a23702414c0282ac01047800) (qS 79 (qT 23 26 0x16404f26809c8201001b20e8050350050b40140cc0141880142d00285008209008c1180282100c8400980640a00a0b20131040200b20381340602c80b0ca0120140141880182e001010800) (qS 87 (qT 20 27 0x4f0ae3409ea009c4a08e240b80c83a0106a008b4010662806201058250540104e0684803846008421a0360a8320682e3402a040281a0220681e0d8180c8125300601802) (qS 88 (qT 13 3 0x42c115c866) (qS 82 (qT 20 26 0x800a48e0b09c09e440ca1d03a0306a018b4220601285a12850138480a8460184215840018329c02a0c0284e0220c81c1381a0c816358120300a010061480208800) (qS 85 (qT 23 25 0x6800aa0fc1486082c0600650400b80020d40022d03003003085a0610a001a12001c230008420630800060d819c1a04103003f05cdd00a80201401a02003f03c1ba06805802001800) (qT 22 23 0x2a00aa2660e81206a0242d0120660241880485a012140750480fc1180904205a100208380900d85f0329600a8480287500804b01a46e0485300a15600847800)))))))))))) (qS 77 (qS 69 (qS 61 (qS 59 (qT 19 25 0x358760c11df81d01046430b805074bc2480835008b4020b00c1480827068480708c021080419470303f05cd00a820141a0203f03c1a068580234800) (qS 63 (qT 17 8 0x143f0a1da00f4408a085c020e040342010) (qS 62 (qT 22 25 0x3307c1de1fb5807a0182387e074008230648920041a8008b4004160030520041380684800e118008420d40d00403007e0b83402a0100a01a02007e0787181a10c0200b004) (qT 16 9 0x287c908a38b808382832302c481028082806)))) (qT 17 10 0x300f4908a1c5c0a0e810702832180c1204050102806)) (qS 61 (qT 22 26 0xd601e8c908a1982680608e1f81d00208c0041a8030c20022d0010580041380684800e118008420d40d04703007e0b83402a0dc0a01a02007e0787181a1920381e80a02c01034800) (qS 64 s0c3p6 (qS 79 (qS 83 (qT 22 23 0x320a6d002012208e0e81a8910c20102d03a0660741883a0580e8138340480701180404203a0e0078361500c8220300800a0d00201f80480300a09800832000) (qS 78 (qT 23 18 0x15c04e0120a6ea01002680e80485a07504807e08c02410810c1c0240360a40641200a0ea01005701a2370241540282ac01059000) (qT 22 27 0x13409c59027a080800642383003a0141a80c8c200a2d00506600a1880505801413820848046118028420980c8140282c8098820200b2070268180b205865012014028310060b80080e800))) (qS 62 (qS 87 (qS 85 (qT 23 27 0x1c802a9d404f05a08e09e0740481a8168610090b40240cc0241880902c01204e0ea0900fc1180482102d8380bd06c0ac0c83a81773802a0900507500883a80f0e701a1c20241b40280d801092000) (qT 21 23 0x6002a83c15c3403a0303500c2d00c0cc120620302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)) (qS 88 (qT 13 3 0x42c115c866) (qS 82 (qT 20 27 0x800a4060b0440ae9c09e5608e0783a0306a2b0c2018b422060030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358120300a01006148021e000) (qS 100 (qS 81 (qS 85 (qT 23 25 0x5000aa1f81480102c0060470290b80040d40042d00102c00605200409c0341200382300104202307003a0d80201a05403007e05cba00a80401403402007e03c1740680b002003000) (qT 21 23 0x6002a848144120c9060580d00e80c0d4030b40302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)) (qS 85 (qT 23 26 0x3580550ca0a20fc1480cc1f06784700106a0431840022d0008330648600020b01181480082700684800708c0021081a81a04703003f05ce300a80201401a02003f03c1c606805802034800) (qT 22 24 0xa802a8090c91682388303a0481a82d0c20242d0120660481601204e1d41203f046024108208380900d85f0329600a8480287500804b01a46e0485300a1560085e000))) (qS 85 (qT 23 26 0x3580550648c80fc1480082c06485703307c19e11c0041a810c610008b40020b01181480082700684800708c0021081a81a04703003f05ce300a80201401a02003f03c1c606805802034800) (qT 22 24 0xa802a85a08e20c0e81206a0b4308090b4048198090620481601204e1d41203f046024108208380900d85f0329600a8480287500804b01a46e0485300a1560085e000)))))) (qT 22 27 0x6507c2a02783c08e0642e00c06a0182d00c0660181880c0580781480c04e1381202a046018108238381340c88a0300540ba7002a0c00a0540223900801501e138068b28120ba00831000)))))) (qS 69 (qS 95 (qT 16 10 0x28be908a509a38b808382832302c481028082806) (qT 16 10 0x28be908a509a38b808382832302c481028082806)) (qS 95 (qS 101 (qS 67 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) (qT 19 23 0x1001e8a0430c0cb1817ca0268185c0206a0216818188102c0204e1a0901c11808210583820064400c34015340200a0347e0484c0105000)) (qS 31 (qT 13 4 0x41f422901c80a) (qT 19 25 0x2b03e1410c1832c0c5f8509ac40e8e02e00835008b4060c4041600827068480708c021080419390303105cd00a8d0101881e0d0340e0483c0202800)))) (qS 61 (qT 22 26 0xd601e9940860102fc0308e1f81d0448b80041a8008b4324190648600c8168018520c81400684800e118008420cc1003503411c0c01f82e0d00a81a02007e0787181a02c01001800) (qS 64 s0c3p6 (qT 22 23 0x2a008004832c650be5682681208e0702e01206a0242d009062024148750480fc118090420481002c8381dc0c8900309600a9d402012c0691b81215600834000)))) (qS 61 (qT 22 26 0xd601e8c60ca0102fc0308a1f81d18e08c1122e00106a0022d0630600c81683205001a12003846002108330400d40d04703007e0b83402a0680801f81e1c60680180e02c01001800) s0c3p8)) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) s0c3p8) (qS 31 (qT 13 4 0x41f422901c80a) (qT 20 25 0x4703e0f09a9c0745c0b80206a010b402066010620085a008500d048070460104202840010325e0302702e6802a00828340202701e0d01a0c0120a00407800))))))))
private noncomputable def s0c3p10 : ugQ.Proof := (qT 21 26 0x10134008442241e5201e8020bc0208c0304c1f81d00612c1b8b9008350022d0060a40104e0342400e11816070020320fc170d00a8340401f81e17c0d006038050100b004)
private noncomputable def s0c3p11 : ugQ.Proof := (qS 70 (qS 47 (qS 55 (qT 14 4 0x81b90662188856) (qS 61 (qS 30 (qT 23 25 0x16303ce500f40281b80782f2760740ea12c2962e4028350028b400a0b0014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 23 25 0x4283c8f00f40101b80302f0fc07419212c19a2e4010350010b40040b00081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e1380341920380b002045800)) (qS 64 s0c3p6 (qT 21 22 0x3001000c06e0902f07c2e4680740606a0185a0181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 22 22 0x2c81781408c0281a8050b40501980a062104120230460141080a0400160e01e0341400c10802c8200a8280284100804101a2760483b00c0be0092f000) (qS 61 (qS 30 (qT 23 26 0xb181e72807a00a0bc0c82313b03a07509614b1720141a80145a01e06601e0c4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 23 26 0x2141e47807a0040bc0502307e03a0c90960cd1720081a80085a00c06600c0c40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e1380341920380b002045800)) (qS 64 s0c3p6 (qT 21 23 0x6002000c0bc3c08c0f85c8d00e80c0d4030b4120330481880c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))))))) (qS 101 (qS 67 (qS 71 (qT 14 7 0x108e82190cb4258862215080e) (qS 69 (qS 47 (qT 14 4 0x217a08c4190860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 61 (qS 30 (qT 23 26 0xb181e72807a00a0bc078238050462760740ae12c2962e4028350028b401e0a4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800) (qT 23 26 0x2141e47807a0040bc030238020460fc07417a12c19a2e4010350010b400c0a40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e13803417a0380b002045800)) (qT 17 10 0x300f4908a141d020e05064301824080e03050102806))))))) (qS 61 (qS 30 (qT 23 26 0xb181e72807a0ea1140c82180f065a7607414b1720141a80145a00f06200a0b0014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ea0381b802007800) (qT 22 26 0xcc0f35807a33c2280a08601832c7e0740862e40106a0022d0030620041600104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686780e02c01034800)) (qS 64 s0c3p6 (qT 21 23 0x6002007810c240cb0f85c8d00e80c0d4030b4090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000))))) (qT 13 3 0x4219108864)) (qS 69 (qS 47 (qT 14 4 0x21790ca8230860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 13 6 0x10bd08a8162041018800) (qS 61 (qS 30 (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x8448b9) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 12 2 0x84483a) (qS 34 (qT 12 2 0x844800) (qS 34 (qS 77 (qT 22 26 0x1982683484411c0f35807a0041780208c0182607e074324258688b90041a8008b400c1480104e01a120038460021083503407e0b83402a0dc0a01a02007e0787181a1920380b004) (qT 21 26 0x101344483ca403d00417804118060983f03a00c258371720106a0045a00c1480209c0684801c2300210816070020320fc170d00a8340401f81e17c0d006038050100b004)) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 12 2 0x84483c) (qS 38 (qT 12 2 0x84c800) (qS 38 (qS 77 (qT 22 26 0x1982683484c0021104703cd601e80105e008230060981f81d0c90961a22e40106a0022d0030520041380684800e1183503407e0b83402a0dc0a01a02007e0787181a1920380b004) s0c3p10) (qS 38 (qT 12 2 0x84c806) (qS 38 (qT 12 2 0x84c83c) (qS 38 (qS 77 (qT 16 12 0x109a084c807a2074209610b90834082e0828081e101a100e) s0c3p10) (qS 38 (qT 22 24 0x2761300284458c0f33807a0141780a08c0782601809611c2e40506a00a2d00f05201413820848046118138380280d10402a0500a08202021e0680c00e0dc010a5000) (qS 38 (qT 13 4 0x426425917280e) (qS 38 (qT 13 4 0x426422902080c) (qS 38 (qT 12 2 0x84c8b9) (qS 38 (qT 12 2 0x84c80c) (qS 38 (qT 19 26 0x1ac26008448e07804178104606098fc0e978259985c8283a020d4022d018290104e0d0900e11804191f82e68054100a0d0101f81e0d034bc038580234800) (qS 38 (qS 77 (qT 16 9 0x109a084c807a109608b908340828101a080e) s0c3p10) (qS 38 (qT 12 2 0x84c82c) (qS 38 (qT 15 3 0x213203d081a) (qS 38 (qT 22 26 0xcc1300084411c0f35807a0041780208c0182607e074324258688b90041a8008b400c1480104e01a120038460d40d01f82e0d00a8040280680801f81e1c60686480e02c01034800) (qS 38 (qS 77 (qT 13 3 0x4269098828) (qT 21 25 0x1809a34c26006110c80796808a03046018262f40e80306a00c5a00c148270900a846018200d60e0d90645e82e4e015138080bd03c1381a5a00810c030e201021004)) (qT 23 26 0x104260028442c6079ca01e80282f00a08c03c1309d81d02b84b0a58b900a0d400a2d00782900504e02308c0cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800))))))))))))))))))))))))) (qT 23 26 0x2141e47807a0040bc0102300604c0fc07417a12c19a2e4010350010b400c0a40081380682400704600208408e0d82341a03f02e0d00540200a01a01003f01e13803417a0380b002045800)) (qT 17 10 0x300f4908a141d020e05064301824080e03050102806))))))) (qS 71 (qT 13 6 0x211d08a84221890a880e) (qS 61 (qS 93 (qS 30 (qT 23 25 0x16303c005175dc01e83904500a08c4ec0e82842e4028350028b40050a008212008c2300284200f0800c60e008c1a09d82e2080540500a04101009d81e21d0340e40381b802007800) (qT 22 26 0xcc0f35807a018238c908a0082307e0740862e40106a0022d00105800c1480104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686480e02c01034800)) (qS 30 (qT 23 26 0xb181e0050bbe500f40782382b84500a08c4ec0e82962e4028350028b401e0a4014138104240118460050840cc0e00501a09d82e2080540500a04101009d81e20b0340ae0381b802007800) (qT 22 26 0xcc0f0010bbd601e80608e3242280208c1f81d0218b90041a8008b400c1480104e01a120038460021083503411c0c01f82e0d00a8040280680801f81e1c60686480e02c01034800))) (qS 64 s0c3p6 (qT 21 23 0x6002003c1081f0b91a01d0181a80616806066090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))))))
private noncomputable def s0c3p12 : ugQ.Proof := (qS 92 (qS 70 (qS 57 (qT 21 26 0x3180e43208c1bc1d0141a8051681e066078310141600a09c2084808c2300a1085b0645602c820150500a18c04c8202018c0e0820686302c67812028050ec0186100407000) (qS 59 (qS 58 (qT 21 26 0x2900e904072190460de0e80a0d4028b40f03303c1880a0b00504e10424046118050842d8322b0164100a8280508202218c0e0820686302c67812028050ec0186100407000) (qT 19 25 0x7e0746b0ec28232305c0283a64124041a8045a06066060c4041600827068480708c021080419470303f05cd00a820141a0203f03c1a068580234800)) (qS 62 (qS 58 (qT 19 26 0x3203a15876680e428230141d0106a01168181981831010580209c1a1201c230084201064d00a820141a022250381a068940b19012020142e02144030e002) (qS 61 (qS 63 (qT 18 8 0xa1fb007a081f04876020e0203418068100a) (qT 22 25 0x7a87ed601e87e0740cc1f00a08c19e2480106a0022d00606600c188010580041380684800e118008420d40d00103007e0b83402a0100a01a02007e0787181a1180200b004)) (qS 64 s0c3p6 (qT 21 23 0x600200781183403a0303500c2d0480cc120620302c0181384e09015046018210320e01806c280323c0150600a1380400f01a2f40907c0283900417000)))) (qS 68 (qT 15 8 0x9110a1f041c2832605840294042806) (qS 69 (qT 13 4 0x8452221170810) (qS 31 (qT 12 2 0x83e82c) (qS 31 (qS 61 (qT 15 3 0x101e841f081a) (qS 64 s0c3p6 (qT 20 23 0x800801407c1408c030b80206a010b40c06606062020580204e0d04807046010420583810032100302802a08028340200501a1f8120980205000))) (qS 31 (qT 13 4 0x41f422901c80a) (qT 18 26 0x640f8287c241db40722823140b8041a808b418198306204160104e1a1203846021080832540c0682ed00a8402868088681e1a068c812060081000))))))))) (qS 58 (qS 66 (qS 57 (qT 21 26 0x3180e4190841bc1d0141a80516805066078310141600a09c2084808c2300a1085b0645602c820150500a18c04c8202018c0e0820686302c67812028050ec0186100407000) (qS 68 (qT 15 11 0xa22203a183a3064c0b080e101610246021c030802) (qS 69 (qT 13 4 0x8452221170810) (qT 20 27 0x5608a9c0720f084800740783a0306a018b40306609062030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e2e00a01006148021e000)))) (qS 57 (qT 21 26 0x2b80e4050841b01d0141a805168050660142d00a14041090118460142101e100490644402c820150500a15c04c8202015c0e0820685702c64812028050bc0185b00408800) (qT 20 26 0x9c07247084800741d03a0306a018b403066220601285a12850138480a8460184215840018329c02a0c0284e0220c81c1381a0c816358120300a010061480208800))) s0c3p9)) (qS 75 (qT 13 4 0x84b224902080c) (qS 66 (qS 58 (qS 57 (qT 21 26 0x3180e4190840285c8de0e80a0d4028b40283303c1880a0b00504e10424046118050842d8322b0164100a828050c6026410100c6070410343181633c090ec0186100407000) (qS 63 (qS 76 (qT 14 7 0x209821f883a431085a2140840) (qS 47 (qT 20 27 0x785e9c07280074560962e0b90783a0306a018b40306601862030580304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e01006148021e000) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 20 24 0x3685e16074030840306a018b40306603062138480a846018420304009034030305802c9c02a0c0284e0200581c1381a05816320120a0081100266000) (qS 70 (qT 20 27 0x1e08c0305e9c07280074560962e0b90783a0306a018b412066090620304e138480a84601842018329c02a0c0284e0220c81c1381a0c816358122b00e01006148021e000) (qS 34 (qT 12 2 0x84482c) (qS 34 (qT 12 2 0x8448b9) (qS 34 (qT 12 2 0x84480c) (qS 34 (qT 12 2 0x84483a) (qS 34 (qT 12 2 0x844800) (qS 34 (qT 12 2 0x84487e) (qS 34 (qT 12 2 0x844806) (qS 34 (qT 21 26 0x5e0880a08c0282f078262080e5300740a05c8ba0e80a0d4028b4078290141384109011846014210920c8880590402a0a014208088570382081a15c0b1920485b00410000) (qT 20 27 0x18440608c0305e120989c07280074440962e0b90783a0306a018b4090520304e138480a846018329c02a0c0284e0220c81c1381a0c816358122200e01006148021e000)))))))))))))))) (qT 20 26 0x1b07e9c07280074030844a096280b90a83a0306a018b40306603062138480a8460184203040018329c02a0c0284e0220c81c1381a0c816358122500e0100614802))) (qS 76 (qT 13 6 0x213108484b21890a880e) s0c3p11)) (qS 67 (qT 13 3 0x4219108866) (qS 61 (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qT 20 24 0x45098c807a0408657084148b90206a010b42b8600585a22852058500d0480704601042078400b834100306802a08028340202601a1f8120980219000)) (qS 64 s0c3p6 (qS 78 (qT 23 23 0x960273a80400530b91330740481a80485a0120660120c40121680242807504807e08c0241080b42002083804806c17c0c8240141d402009603446e0482ac01047800) (qS 88 (qS 79 (qT 22 26 0x630278320b0ac0270050b90de0e80506a00a2d01e06603c1880505801413820848046118028420b60c90402a0500a0c60262080803181c0d60603181619e0483b0060c200807000) (qS 84 (qT 21 27 0x1502a27013c3c0b00385c8e80e80c0d4030b4120330481880c0b00604e1382405411806084158380fc1b0b80c84e05d3802a0c0142700884e03c2701a258090a80401200411000) (qS 85 (qT 23 24 0x8001544e02a0320580ad0b90140d40142d01e03301e0620140b00281382082402304600a08400e0e00a01b0140348100540a00a08201008101a13b02427003817c0107d000) (qT 21 23 0x6002a8781601f0b91a01d0181a80616824066090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000)))) (qS 83 (qS 93 (qS 76 (qT 14 8 0x82608ba20e90c421408402020806) (qT 23 23 0x9c82601285d1710a660c1613e0270a805c98306a0121684e41481282807504807e08c024108d402000283822c064ea00a8240141d402005403046e04848004055802)) (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qT 22 23 0x23209804c2ece10a67982c37809c4e02e4f306a0242d11905204c138750480fc11809042380100068380900d8be032ea00a8480287500800601a46e04855802))) (qS 79 (qT 22 21 0x16c09e01429a2809c0142e43683a00a2d0208480461180284208a0c90402a0500a0b60262080802d81c0920602d816196048330060ba0080d000) (qS 84 (qT 19 22 0x150546809e0414c5c0e8085a0d0480e08c041083c1c0a8361e064340bb4015080286804434078680d190122a02010030180104000) (qS 76 (qT 14 8 0x826083a431085a21408402020806) (qS 81 (qS 71 (qT 13 6 0x211d0a285421890a880e) (qS 85 (qT 23 24 0x8001540f02387e0540140b015a1720281a80285a00a05803c0a40281382082402304600a08400e0e00a01b0140348100540a00a08201008101a13b0241f803817c0107d000) (qT 21 23 0x6002a8481440c0b00f85c8d00e80c0d4030b4090310181600c09c270480a82300c108190700c036140191e00a8300509c0200780d17a0483900417000))) (qS 47 (qT 13 3 0x217a144860) (qS 47 (qT 12 2 0x85e82c) (qS 47 (qT 12 2 0x85e80c) (qS 47 (qT 12 2 0x85e8b9) (qS 47 (qT 20 24 0x3a85eaa0a2a809e040a61a0c0020b4550602a85a2a8501a0480e046020422a8403a834040301502e1002854022140201501e348124600808802b6800) (qS 85 (qT 22 26 0xb402a83a0a208c2a06809e008298138b90042d01d06003a1680e850034120070460041080e84002a0d8168340340b9d002a0200a0340220340783a01a0640481180e00c0081b000) (qT 22 24 0xa802a81205e168260800b920c0e81206a0242d0120660241882d052048138750480fc118090420820e02403617c0ca5802a1200a1d402012c0691b8121560085e000))))))))))))))))))))
private noncomputable def shared0Cert3 : ugQ.Proof := (qS 53 (qS 73 (qS 56 (qT 13 3 0x41c1050814) (qS 58 (qT 15 11 0x101d144918326058407080b181410246021c030802) (qS 75 (qS 70 (qT 20 26 0xa08c020967e074080703c8920106a008b40606603062010580104e06848038460084237036020321f82e0302c3402a1a0201f81e0681a0101002808978060b004) (qT 20 24 0x208c020967e074080703b0920106a008b40085a008500684803846008420184035836008321f82e3402a1a0201f81e0681a0101002808918060b004)) (qT 13 4 0x84b224901c80a)))) (qS 29 (qS 56 (qT 13 3 0x41c1050814) s0c3p7) s0c3p12)) (qS 73 (qS 56 (qT 13 3 0x41c1050814) (qS 58 (qT 15 11 0x101d144918326058407080b181410246021c030802) (qT 20 19 0x7e074080703d8920106a008b406848038460084237036010321f82e0202c3402a1a0201f81e0681a02808978060b004))) (qS 56 (qT 13 3 0x41c1050814) (qS 69 (qS 63 (qS 57 s0c3p0 (qS 75 (qT 13 4 0x84b224902080c) (qS 58 (qS 68 (qT 15 11 0xa22203a187e3064c0b080e1016302820490030802) (qT 18 19 0xd888b01d34072181c0106a022d068480e1180842d00a8102868088481c1a06848164804810061c0089800)) (qS 61 (qS 30 (qS 59 (qT 19 18 0x1b03b4703cfc0e8181c18c490106a011681a1201c23008423f05cd00a808141a0203f03c1a068580234800) (qT 23 21 0xa087611c079bc01e87e03a09d87e1a41140081a80085a00d04800e08c0041081a41c00603407e05c1a00a80401403402007e03c3ac06834808016004)) (qT 22 21 0x3303cd801e87e074238258208920041a8008b401a120038460021083603411c0c01f82e0d00a8040280680801f81e1ca0684700e02c01034800)) s0c3p1)))) (qS 57 (qT 21 20 0xc603901c1f8500e00506a0145a0821202308c02842144191440b208054c6026410100c6070410343181611c0a19e0487600c30802) (qS 72 (qS 58 (qT 18 19 0x2c074042434072261f8807036248106a022d068480e1180842d00a9a02212070681a120592012040187002) (qS 61 (qT 22 19 0x36007a1f81d0370901ee1f80807019e2480106a0022d00684800e118008420d80d01f82e0d00a81a02007e0787281a11c0200b004) s0c3p2)) (qS 68 (qS 58 (qT 15 11 0x101d144418903064c0b080e101610246021c030802) (qS 61 (qS 62 (qT 22 19 0x3307cd801e87e0741ee1f8678920041a8008b401a120038460021083603407e0b83402a0100a01a02007e0787281a11c0200b004) (qT 15 8 0x50f9222041c2832605840294042806)) (qT 16 8 0x807a1888089008360832101808082806))) (qS 58 (qT 18 19 0x2c074362203090d01c8987e041a808b41a12038460210b402a100a1a02212070681a120592012040187002) (qS 61 (qT 23 21 0x75007a4ec0e8282220b543f0cc08a00a0d400a2d0104240118460050840cc0e00781a09d82e2080540500a04101009d81e215034198040b1804037004) (qT 17 10 0x300f428904845020e05064301824080e03050102806))))))) (qS 57 (qT 20 22 0x7c0724708a180700306a018b4138480a84601842030320602c9c02a3e0264e0200f81c1381a0f816370122380e2380a070061600219800) (qS 61 (qS 31 (qT 12 2 0x83e82c) (qS 31 (qT 15 3 0x20fa03d081a) (qS 31 (qT 13 4 0x41f422901c80a) (qT 21 22 0x5d07cf007a4a0392682280a0d4028b410424046118050840f0342681804a0ba0805414028250110e00802503c3e81a22c091340381d0043e800)))) (qS 64 s0c3p6 (qS 79 (qT 22 19 0xa809ed00200400700201a8040b40d01201c046010108308360680c8540263400801501c05405812014222048ac0060c200832000) (qT 20 21 0x4809e200700406a020b41a0480e046020420203822836040320902ed002a24022440200901e1a01a3a8120400a580060e80222000)))))))))
private theorem shared0Check3 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)*e≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f10L:(-1)*a≤0) (f11L:(-1)*z≤0) (f12L:(8)*dq1+(-1)*g≤0) (f13L:(-8)*dq1+g≤0) (f14L:k+(-1)*r+(-4)*u+w+z≤0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f16L:(-1)+(-1)*D≤0) (f17L:(-1)*D+(2)*dq2+(-1)*u≤0) (f18L:(2)*dq2+(-1)*u≤0) (f19L:(-1)+(-2)*dq2+u≤0) (f21L:(-1)+a+(-2)*dq3≤0) (f23L:(-1)+dq1+(-2)*dq4≤0) (f24L:(8)+(-1)*g≤0) (f25L:z≤0) (f26L:(-1)*e+v≤0) (f27L:a+(2)*g+(-1)*r+(-1)*w≤0) (f28L:(-1)*a+(-2)*g+r+w≤0) (f29L:(-1)*i+(-2)*r+(4)*v+w≤0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0) (f31L:v≤0 ∨ (1)+(-1)*a≤0) (f32L:v≤0 ∨ (-1)+a≤0) (f35L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f36L:(-1)*M+(-1)*i≤0) (f37L:(-1)*cr≤0) (f38L:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (f39L:(-1)*mark≤0) (f40L:(-1)*pure≤0) (f42L:b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0) (f43L:(1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0) (f45L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f46L:M+a+(-2)*fer+(-1)*sy≤0) (f47L:(2)*dq6+e+(-1)*fer≤0) (f48L:(-2)*dq6+(-1)*e+fer≤0) (f49L:fer+(-1)*r≤0) (f50L:(-1)*sy≤0) (f51L:(-1)+sy≤0) (f52L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f53L:(-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0) (f54L:(2)*dq7+fer+(-1)*r≤0) (f55L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f56L:(-1)*dq7+(2)*dq8≤0) (f57L:(-1)+dq7+(-2)*dq8≤0) (f58L:(-1)+M+(-2)*dq9+(-1)*w≤0) (f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f60L:(-1)*ch+(2)*dq9+w≤0) (f63L:(1)+dq8≤0 ∨ (-1)*dq8≤0) (f65L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f66L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f67L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f68L:(-11)+w≤0 ∨ (12)+(-1)*w≤0) (f72L:(-3)+dq6≤0 ∨ (4)+(-1)*dq6≤0) (f73L:(-1)+dq1≤0 ∨ (2)+(-1)*dq1≤0) (f74L:(-2)+a≤0 ∨ (3)+(-1)*a≤0) (f75L:i≤0 ∨ (1)+(-1)*i≤0) (f76L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f78L:D≤0 ∨ (1)+(-1)*D≤0) (f80L:(-3)+dq7≤0 ∨ (4)+(-1)*dq7≤0) (f81L:(-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0) (f83L:(-6)+r≤0 ∨ (7)+(-1)*r≤0) (f84L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f86L:dq8≤0 ∨ (1)+(-1)*dq8≤0) (f88L:dq6≤0 ∨ (1)+(-1)*dq6≤0) (f89L:a≤0 ∨ (1)+(-1)*a≤0) (f90L:(-5)+r≤0 ∨ (6)+(-1)*r≤0) (f91L:b≤0 ∨ (1)+(-1)*b≤0) (f92L:(-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0) (f93L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f94L:(-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0) (f95L:(-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0) (f96L:(-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0) (f97L:(-16)+r≤0 ∨ (17)+(-1)*r≤0) (f98L:(-8)+dq7≤0 ∨ (9)+(-1)*dq7≤0) (f99L:(-8)+u≤0 ∨ (9)+(-1)*u≤0) (f100L:(-15)+ch≤0 ∨ (16)+(-1)*ch≤0) (f101L:(-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0) (f102L:(-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0) (f103L:(-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0) (f104L:(-7)+dq7≤0 ∨ (8)+(-1)*dq7≤0) (f105L:(-3)+dq8≤0 ∨ (4)+(-1)*dq8≤0) (gecaseL:(1)+(-1)*g≤0) (badL:(1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq4+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0) (vBitsL:v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0) (eBitsL:e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq4HiL:(-15)+(-16)*dq4+g≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) (dq7RemL:(2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0) (dq8RemL:(-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) shared0Table3 shared0Cert3 ⟨⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨f3L,⟨f4L,f5L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,⟨f13L,f14L⟩⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f21L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,f26L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27L,⟨f28L,f29L⟩⟩,⟨f30L,⟨f31L,f32L⟩⟩⟩,⟨⟨f35L,⟨f36L,f37L⟩⟩,⟨⟨f38L,f39L⟩,⟨f40L,f42L⟩⟩⟩⟩,⟨⟨⟨f43L,⟨f45L,f46L⟩⟩,⟨f47L,⟨f48L,f49L⟩⟩⟩,⟨⟨f50L,⟨f51L,f52L⟩⟩,⟨⟨f53L,f54L⟩,⟨f55L,f56L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f57L,⟨f58L,f59L⟩⟩,⟨f60L,⟨f63L,f65L⟩⟩⟩,⟨⟨f66L,⟨f67L,f68L⟩⟩,⟨f72L,⟨f73L,f74L⟩⟩⟩⟩,⟨⟨⟨f75L,⟨f76L,f78L⟩⟩,⟨f80L,⟨f81L,f83L⟩⟩⟩,⟨⟨f84L,⟨f86L,f88L⟩⟩,⟨⟨f89L,f90L⟩,⟨f91L,f92L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f93L,⟨f94L,f95L⟩⟩,⟨f96L,⟨f97L,f98L⟩⟩⟩,⟨⟨f99L,⟨f100L,f101L⟩⟩,⟨⟨f102L,f103L⟩,⟨f104L,f105L⟩⟩⟩⟩,⟨⟨⟨gecaseL,⟨badL,vBitsL⟩⟩,⟨eBitsL,⟨syBitsL,dq2RemL⟩⟩⟩,⟨⟨dq3RemL,⟨dq4HiL,dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem e8SharedRate0
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*D)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*cr+(7)*mark+(13)*pure+(2)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*e≤0 := by clear * - en;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : (-1)*r≤0 := by clear * - rn;omega
  have f10L : (-1)*i+(-1)*k≤0 := by clear * - ki;omega
  have f11L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f12L : (-1)*a≤0 := by clear * - an;omega
  have f14L : (8)*dq1+(-1)*z≤0 := by clear * - zd;omega
  have f15L : (-8)*dq1+z≤0 := by clear * - zd;omega
  have f16L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f17L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f18L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f19L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f21L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f22L : (-1)*a+(2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f26L : (-15)+(-16)*dq5+g≤0 := by clear * - ;omega
  have f27L : (-1)*g≤0 := by clear * - g0;omega
  have f28L : g≤0 := by clear * - g0;omega
  have f29L : (-1)*i+(-1)*r+w≤0 := by clear * - wi;omega
  have f32L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f44L : (2)*dq8+fer+(-1)*r≤0 := by clear * - ;omega
  have f45L : (-1)+(-2)*dq8+(-1)*fer+r≤0 := by clear * - ;omega
  have f46L : (-1)*dq8+(2)*dq9≤0 := by clear * - ;omega
  have f47L : (-1)+dq8+(-2)*dq9≤0 := by clear * - ;omega
  have f48L : (-1)+M+(-2)*dq10+(-1)*w≤0 := by clear * - ;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have f52L : (1)+dq0≤0 ∨ (-1)*dq0≤0 := by clear * - ;omega
  have f54L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f57L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have f61L : e≤0 ∨ (1)+(-1)*e≤0 := by clear * - ;omega
  have f62L : (-1)+k≤0 ∨ (2)+(-1)*k≤0 := by clear * - ;omega
  have f64L : dq9≤0 ∨ (1)+(-1)*dq9≤0 := by clear * - ;omega
  have f67L : (1)+dq10+(3)*i+(2)*k+(-2)*v≤0 ∨ (-1)*dq10+(-3)*i+(-2)*k+(2)*v≤0 := by clear * - ;omega
  have f70L : (2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0 := by clear * - ;omega
  have f72L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f73L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f74L : (1)+dq7≤0 ∨ (-1)*dq7≤0 := by clear * - ;omega
  have f77L : k≤0 ∨ (1)+(-1)*k≤0 := by clear * - ;omega
  have f82L : (-3)+r≤0 ∨ (4)+(-1)*r≤0 := by clear * - ;omega
  have f84L : (-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0 := by clear * - ;omega
  have f86L : dq0≤0 ∨ (1)+(-1)*dq0≤0 := by clear * - ;omega
  have f92L : dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0 := by clear * - ;omega
  have f95L : dq3≤0 ∨ (1)+(-1)*dq3≤0 := by clear * - ;omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(-21)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8RemL : (2)*dq8+fer+(-1)*r≤0 ∧ (-2)*dq8+(-1)*fer+r≤0 ∨ (1)+(2)*dq8+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq8+(-1)*fer+r≤0 := by
   clear * -
   unfold dq8
   omega
  have dq9RemL : (-1)*dq8+(2)*dq9≤0 ∧ dq8+(-2)*dq9≤0 ∨ (1)+(-1)*dq8+(2)*dq9≤0 ∧ (-1)+dq8+(-2)*dq9≤0 := by
   clear * -
   unfold dq9
   omega
  have dq10RemL : (-1)*M+(2)*dq10+w≤0 ∧ M+(-2)*dq10+(-1)*w≤0 ∨ (1)+(-1)*M+(2)*dq10+w≤0 ∧ (-1)+M+(-2)*dq10+(-1)*w≤0 := by
   clear * -
   unfold dq10
   omega
  exact @shared0Check0 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f21L f22L f23L f26L f27L f28L f29L f32L f33L f34L f35L f37L f38L f39L f40L f42L f43L f44L f45L f46L f47L f48L f49L f52L f54L f57L f61L f62L f64L f67L f70L f72L f73L f74L f77L f82L f84L f86L f92L f95L badL bBitsL rBitsL dq2RemL dq3RemL dq7LoL dq7HiL dq7RemL dq8RemL dq9RemL dq10RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)+e≤0 := by clear * - eu;omega
  have f6L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f7L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f8L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f9L : (-1)*a≤0 := by clear * - an;omega
  have f10L : (-1)*z≤0 := by clear * - zn;omega
  have f11L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f12L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f13L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f14L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f15L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f16L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f17L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f18L : (4)*dq4+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-3)+(-4)*dq4+u≤0 := by clear * - ;omega
  have f20L : (-1)+dq1+(-2)*dq5≤0 := by clear * - gd;omega
  have f21L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f22L : z≤0 := by clear * - zz;omega
  have f23L : (-1)*e+v≤0 := by
   clear * - f23
   omega -splitDisjunctions
  have f24L : g+(-1)*r≤0 := by clear * - far;omega
  have f25L : (-1)*i+(-2)*r+w≤0 := by clear * - far;omega
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f27L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f34L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f43L : (-1)+M+(-2)*dq9+(-1)*w≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f45L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have f49L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f50L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f51L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f53L : (-1)+u≤0 ∨ (2)+(-1)*u≤0 := by clear * - ;omega
  have f54L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f55L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f57L : (-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0 := by clear * - ;omega
  have f58L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f60L : (-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0 := by clear * - ;omega
  have f62L : (-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0 := by clear * - ;omega
  have f63L : (-12)+w≤0 ∨ (13)+(-1)*w≤0 := by clear * - ;omega
  have f64L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f65L : dq5≤0 ∨ (1)+(-1)*dq5≤0 := by clear * - ;omega
  have f70L : dq6≤0 ∨ (1)+(-1)*dq6≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have enonL : (-1)*e≤0 := by
   clear * - enon
   omega -splitDisjunctions
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3LoL : (-1)*a+(2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8LoL : (-1)*dq7+(2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  have dq8RemL : (-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  exact @shared0Check1 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f30L f32L f33L f34L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f49L f50L f51L f53L f54L f55L f57L f58L f60L f62L f63L f64L f65L f70L gecaseL enonL cPaidL badL iBitsL bBitsL syBitsL dq2RemL dq3LoL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8LoL dq8RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : (-1)*v≤0 := by clear * - vn;omega
  have f3L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*r≤0 := by clear * - rn;omega
  have f6L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f7L : (-1)*a≤0 := by clear * - an;omega
  have f8L : (-1)*z≤0 := by clear * - zn;omega
  have f9L : (8)*dq0+(-1)*g≤0 := by clear * - gd;omega
  have f10L : (-8)*dq0+g≤0 := by clear * - gd;omega
  have f11L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f12L : (-1)+a+(-2)*dq1≤0 := by clear * - ;omega
  have f13L : (-1)+(-2)*dq2+n≤0 := by clear * - ;omega
  have f14L : (-1)+dq0+(-2)*dq3≤0 := by clear * - gd;omega
  have f15L : (1)+(-1)*dq0≤0 := by clear * - ge gd;omega
  have f16L : u≤0 := by clear * - near;omega
  have f17L : a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0 := by clear * - near;omega
  have f18L : (-1)*D+(2)*dq2≤0 := by clear * - near;omega
  have f19L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f26L : (-2)*dq4+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f28L : (-1)+M+(-2)*dq5+(-1)*w≤0 := by clear * - ;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have f31L : (1)+dq1≤0 ∨ (-1)*dq1≤0 := by clear * - ;omega
  have f33L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f35L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq1+(208)*dq3+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have vBitsL : v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0 := by
   clear * - ii bi bn vn iv
   omega
  have dq4LoL : (2)*dq4+(-1)*fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact @shared0Check2 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f3L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f24L f26L f27L f28L f29L f31L f33L f35L badL vBitsL dq4LoL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*e≤0 := by clear * - en;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f10L : (-1)*a≤0 := by clear * - an;omega
  have f11L : (-1)*z≤0 := by clear * - zn;omega
  have f12L : (8)*dq1+(-1)*g≤0 := by clear * - gd;omega
  have f13L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f14L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f15L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f16L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f17L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f18L : (2)*dq2+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f21L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+dq1+(-2)*dq4≤0 := by clear * - gd;omega
  have f24L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f25L : z≤0 := by clear * - zz;omega
  have f26L : (-1)*e+v≤0 := by
   clear * - f26
   omega -splitDisjunctions
  have f27L : a+(2)*g+(-1)*r+(-1)*w≤0 := by clear * - high;omega
  have f28L : (-1)*a+(-2)*g+r+w≤0 := by clear * - high;omega
  have f29L : (-1)*i+(-2)*r+(4)*v+w≤0 := by clear * - high;omega
  have f30L : (-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0 := by clear * - high;omega
  have f31L : v≤0 ∨ (1)+(-1)*a≤0 := by clear * - high ii iv vn;omega
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f36L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f49L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f58L : (-1)+M+(-2)*dq9+(-1)*w≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f60L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have f63L : (1)+dq8≤0 ∨ (-1)*dq8≤0 := by clear * - ;omega
  have f65L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f66L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f67L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f68L : (-11)+w≤0 ∨ (12)+(-1)*w≤0 := by clear * - ;omega
  have f72L : (-3)+dq6≤0 ∨ (4)+(-1)*dq6≤0 := by clear * - ;omega
  have f73L : (-1)+dq1≤0 ∨ (2)+(-1)*dq1≤0 := by clear * - ;omega
  have f74L : (-2)+a≤0 ∨ (3)+(-1)*a≤0 := by clear * - ;omega
  have f75L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f76L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f78L : D≤0 ∨ (1)+(-1)*D≤0 := by clear * - ;omega
  have f80L : (-3)+dq7≤0 ∨ (4)+(-1)*dq7≤0 := by clear * - ;omega
  have f81L : (-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0 := by clear * - ;omega
  have f83L : (-6)+r≤0 ∨ (7)+(-1)*r≤0 := by clear * - ;omega
  have f84L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f86L : dq8≤0 ∨ (1)+(-1)*dq8≤0 := by clear * - ;omega
  have f88L : dq6≤0 ∨ (1)+(-1)*dq6≤0 := by clear * - ;omega
  have f89L : a≤0 ∨ (1)+(-1)*a≤0 := by clear * - ;omega
  have f90L : (-5)+r≤0 ∨ (6)+(-1)*r≤0 := by clear * - ;omega
  have f91L : b≤0 ∨ (1)+(-1)*b≤0 := by clear * - ;omega
  have f92L : (-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0 := by clear * - ;omega
  have f93L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f94L : (-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0 := by clear * - ;omega
  have f95L : (-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0 := by clear * - ;omega
  have f96L : (-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0 := by clear * - ;omega
  have f97L : (-16)+r≤0 ∨ (17)+(-1)*r≤0 := by clear * - ;omega
  have f98L : (-8)+dq7≤0 ∨ (9)+(-1)*dq7≤0 := by clear * - ;omega
  have f99L : (-8)+u≤0 ∨ (9)+(-1)*u≤0 := by clear * - ;omega
  have f100L : (-15)+ch≤0 ∨ (16)+(-1)*ch≤0 := by clear * - ;omega
  have f101L : (-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0 := by clear * - ;omega
  have f102L : (-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0 := by clear * - ;omega
  have f103L : (-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0 := by clear * - ;omega
  have f104L : (-7)+dq7≤0 ∨ (8)+(-1)*dq7≤0 := by clear * - ;omega
  have f105L : (-3)+dq8≤0 ∨ (4)+(-1)*dq8≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq4+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have vBitsL : v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0 := by
   clear * - ii bi bn vn iv
   omega
  have eBitsL : e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0 := by
   clear * - en eu
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq4HiL : (-15)+(-16)*dq4+g≤0 := by
   clear * -
   unfold dq4
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8RemL : (-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  exact @shared0Check3 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f35L f36L f37L f38L f39L f40L f42L f43L f45L f46L f47L f48L f49L f50L f51L f52L f53L f54L f55L f56L f57L f58L f59L f60L f63L f65L f66L f67L f68L f72L f73L f74L f75L f76L f78L f80L f81L f83L f84L f86L f88L f89L f90L f91L f92L f93L f94L f95L f96L f97L f98L f99L f100L f101L f102L f103L f104L f105L gecaseL badL vBitsL eBitsL syBitsL dq2RemL dq3RemL dq4HiL dq6LoL dq6HiL dq6RemL dq7RemL dq8RemL

private def shared1Table0 : Lean.RArray ugQ.Formula := (qR 31 (qR 15 (qR 7 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 5 (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))) (qR 6 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))))) (qR 11 (qR 9 (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0)))) (qR 10 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))))) (qR 13 (qR 12 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qM (-1) (qV 8)) (qN 0)))) (qR 14 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))))))) (qR 23 (qR 19 (qR 17 (qR 16 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))) (qR 18 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))))) (qR 21 (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))) (qR 22 (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0))) (qF (qL (qM (-1) (qV 7)) (qN 0)))))) (qR 27 (qR 25 (qR 24 (qF (qL (qV 7) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0)))) (qR 26 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0))))) (qR 29 (qR 28 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0)))))))) (qR 46 (qR 38 (qR 34 (qR 32 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qR 33 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))))) (qR 36 (qR 35 (qF (qL (qM (-1) (qV 15)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 15)) (qN 0)))) (qR 37 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 31))) (qV 6)) (qN 0)))))) (qR 42 (qR 40 (qR 39 (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 41 (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 3)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 3))) (qN 0)))))) (qR 44 (qR 43 (qF (qD (qL (qA (qN (2)) (qV 31)) (qN 0)) (qL (qA (qN (-1)) (qM (-1) (qV 31))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qR 45 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))))))) (qR 54 (qR 50 (qR 48 (qR 47 (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0))))) (qR 49 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0)))))) (qR 52 (qR 51 (qF (qD (qL (qV 24) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 24))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 31)) (qN 0)) (qL (qM (-1) (qV 31)) (qN 0))))) (qR 53 (qF (qD (qL (qA (qN (-2)) (qV 3)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 3))) (qN 0)))) (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 26))) (qM (-26) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0)))))) (qR 58 (qR 56 (qR 55 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0))))) (qR 57 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))))) (qR 60 (qR 59 (qF (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))) (qR 61 (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))))) (qF (qD (qB (qL (qA (qA (qM (-1) (qV 14)) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qV 14) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (-1) (qV 14))) (qM (2) (qV 31))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0)))))))))))
private noncomputable def s1c0p0 : ugQ.Proof := (qT 16 3 0x8050082c082a)
private noncomputable def s1c0p1 : ugQ.Proof := (qT 20 20 0x2505e02054e0050050730106a0104a0603a06038070360d0340c8300c02e30022050181e8161280e2c80c0a0080c80221000)
private noncomputable def s1c0p2 : ugQ.Proof := (qS 51 (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qS 40 s1c0p0 (qT 19 22 0x38028238580a0cdf018828270086a010940c120181d030380706c1a0d018190602e7c04c600887c0f0f81a1202c7005068061e008))) (qS 40 s1c0p0 (qT 19 22 0x380280d05c280cdf018828270086a010942a120181d030380706c1a0d054190602e7c04c600887c0f0f81a2102c340303c0103800))) (qS 40 s1c0p0 (qS 55 (qT 19 21 0x2a06ee00a00419be0310504e010d402128181d030380706c1a0d030173e026300443e0787c0d060164402834030180208800) (qT 19 22 0x503770050580c41413804350084a010900c0e8181c038360d068020c830171602630044160782c0d1081606028340303c010a800))))
private noncomputable def s1c0p3 : ugQ.Proof := (qS 57 (qS 49 (qS 40 s1c0p0 (qS 42 (qS 45 (qT 20 26 0x8005a17054e0050600620a04e400760106a0104a0c848200462003e0603a06038070360d0342c8322b0300c02e300240c0200c01c20018188161a00c2200806802) (qS 47 (qS 60 (qT 20 24 0x1a07917054e005060062050730106a0104a0c8481a0400603a06038070360d0340c8322b0300c02e300240c0200c01c0501818816220080680220000) (qS 56 (qT 20 24 0x300711405a23054e0050050730106a0104a12848050440a0400503c0603a06038070360d0340d8321f0300c02e300241e8161000c0a0080c80201000) (qT 20 27 0x62070008781105e0a05a0405470050f4062028730086a0084a0284802844048400283c0303a030380383606834368300602e180241e8201e81c08810420080900442000))) (qT 20 24 0x2305e0405ae0050050730106a0104a0104801044020400103c0603a06038070360d0340d8300c02e30022040181e8161180e2980c0a0080c80220000))) (qS 61 (qS 45 (qS 38 (qT 13 4 0x826204902080c) (qT 21 27 0x158133b00b41e87a1f82a380140c00c40a04e6d83b0041a80209476046088211d80f80c074060380381b0340d0af0640c02e1801203008018038760180c40b0ac0384401006802)) (qS 51 (qS 47 (qS 60 (qS 56 (qT 20 24 0x3007112079230661005a1287be0050050730106a0104a040441a0400403c0603a06038070360d0340e8321f0300c02e30024010181e8160a0080c802) (qT 20 23 0x320700d079010547005094062028730086a0084a0d0400303a030380383606834220300602e18024128201281c02818060162a0080300432800)) (qS 50 (qT 20 27 0x68064848785905e70066e405a3907be005060062390730106a0104a39044128423903c0603a06038070360d034578300c02e300240c0200c01c188162c8102200806802) (qS 56 (qT 20 24 0x3007102064230661005a1287be0050040730106a0104a04044080400403c0603a06038070360d0340e8321f0300c02e300241e8161200c0a0080c802) (qT 20 22 0x62070050640c05e0105470050f40620086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)))) s1c0p1) (qS 47 (qS 56 (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 25 0x685c30098601c4102d0087be00a0021cc20270086a010940211008200083c060740c0e01c1b0683407060180b8c012128161801c200184c0104800) (qS 43 (qT 19 24 0x500ac46170c0388205a010f7c014004398404e010d402128042201040010780c0e8181c038360d0683e0c03017180240d02c3003014021a000) (qS 55 (qT 12 2 0x86e856) (qT 20 19 0x1286e3007102066e00500a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161a00c0a0080c80221000))))) (qT 20 22 0x620700c05e0106670050f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 20 0x2505e02066e0050050730106a0104a0603a06038070360d0340c8300c02e30022050181e8161280e2c80c0a0080c80221000)))) (qS 47 (qS 56 (qS 51 (qS 45 (qT 21 26 0x2dc0b41a0700c83d0cc150e00a064062028272dc1d8010d40084a2dc2316e0f8060740303801c1b01a0d0850640602e0c012032080190385b8180480b0700481a0181e008) (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qT 20 24 0x1c0581405a0806630071e0050050730106a0104a05048050440a0400503c0603a06038070360d034118300c02e300241e8160d8121000c0a0080c802)) (qS 43 (qT 19 24 0x400ac36170502d04066300e3c014014398086a010940a120142205040050780c0e8181c038360d0683e0c03017180241102c20030040216000) (qS 55 (qT 12 2 0x86e856) (qT 20 24 0xd86e1405a0806630071e0050050730106a0104a05048050440a0400503c0603a06038070360d034118300c02e300241e8161000c0a0080c8021c000))))) (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 20 0xf0b868130083318071e00a01413804350084a060740c0e01c1b0683405060180b8c012130161a01c28018500104000) (qS 43 (qT 19 19 0xa8158942e01066300e3c014028270086a010940c0e8181c038360d0683e0c03017180240c02c3403018021b000) (qS 55 (qT 12 2 0x86e856) (qT 20 20 0x1286e0206630071e0050050730106a0104a0603a06038070360d0340c8300c02e30024050181e8161a00c0a0080c80221000)))))) (qT 20 23 0x620700c05e0105470050f4062028730086a0084a0303a030380383606834340300602e180241e8201e81c02818060100700c420080900444800)) s1c0p1)))) s1c0p2) (qS 49 (qS 42 (qS 48 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 40 s1c0p0 (qT 20 27 0xe00501405a250603c054600620106a0104a1f048050440a0400503c0603a06038070360d0341a0323d8300c02e05028300240c0200c01c18816128102280c2200806802))) (qS 40 s1c0p0 (qS 47 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 50 (qS 60 (qT 20 23 0x1a079e005017054600620a04e0106a0104a0c8481a0400603a06038070360d0340c8322b0300c02e300240c0200c01c18816220080680220000) (qT 20 27 0x8487868064e405a5905ee005070054600620106a0104a3904839044128423903c0603a06038070360d034578300c02e39028300240c0200c01c188162c8102200806802)) (qS 56 (qT 20 21 0x300710a064e0050230600106a0104a010480603a06038070360d034010320d8300c02e300241e8161180e0880c0a0080c8021f000) (qT 20 23 0x62070050640d05e70050f40620086a0084a008480303a03038038360683400832348300602e180241e8201e81c068100680c420080900443800)))) (qT 20 20 0x2305ee00500a04e0106a0104a010480603a06038070360d034010320d8300c02e300221e8161180e2b80c0a0080c8021f000)))) (qS 51 (qS 48 (qS 50 (qS 45 (qT 14 9 0x205a21c904e41d884620f88322020806) (qS 44 (qT 14 13 0x1858816906481820664120844410083c20c903020a1010) (qS 38 (qT 13 4 0x826204902080c) (qS 40 s1c0p0 (qT 20 22 0xe00501904c3905802054600620a04e0106a0104a0603a06038070360d0341e8300c02e300240c0200c01c188160c80e0d80c2200806802))))) (qS 40 s1c0p0 (qS 55 (qS 46 (qS 44 (qT 14 8 0x816105c419884820c88168018802) (qT 20 21 0x170582206ee00500a06402054600620106a0104a0603a06038070360d0341e8300c02e300240c0200c01c188160c8121a00c06802)) (qT 19 22 0xc42e4206ee00a014190603001054600c4021a804250303a060700e0d8341a1b8300c05c6009030100601c0c0204c03048021b000)) (qT 13 4 0x437418102080c)))) (qS 40 s1c0p0 (qS 47 (qS 56 (qT 20 20 0x30071e005025060020540a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161280e0780c0a0080c80221000) (qT 20 22 0x620700c05e7005001054f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 19 0x2505ee0050020540a04e0106a0104a0603a06038070360d0340c8300c02e300221e8161280e2c80c0a0080c80221000)))) (qS 40 s1c0p0 (qS 47 (qS 56 (qS 38 (qT 13 4 0x826204902080c) (qS 46 (qT 19 20 0xf0b868130c038f0050020cc1413804350084a060740c0e01c1b0683405060180b8c012130161a01c28018500104000) (qS 43 (qT 19 19 0xa8158942e18071e00a00419828270086a010940c0e8181c038360d0683e0c03017180240c02c3403018021b000) (qS 55 (qT 12 2 0x86e856) (qT 20 19 0x1286e30071e0050020660a04e0106a0104a0603a06038070360d0340c8300c02e300241e8161a00c0a0080c80221000))))) (qT 20 22 0x620700c05e7005001066f40620504e0086a0084a0303a030380383606834340300602e180241e8201e81c060100700c420080900444800)) (qT 20 19 0x2505ee0050020660a04e0106a0104a0603a06038070360d0340c8300c02e300221e8161280e2c80c0a0080c80221000))))) s1c0p2))
private noncomputable def shared1Cert0 : ugQ.Proof := (qS 39 (qT 13 3 0x4139050818) s1c0p3)
private theorem shared1Check0 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)*e≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:(-1)*r≤0) (f10L:(-1)*i+(-1)*k≤0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f12L:(-1)*a≤0) (f14L:(8)*dq1+(-1)*z≤0) (f15L:(-8)*dq1+z≤0) (f16L:k+(-1)*r+(-4)*u+w+z≤0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f18L:(-1)+(-1)*D≤0) (f19L:(-1)*D+(2)*dq2+(-1)*u≤0) (f21L:(-1)+(-2)*dq2+u≤0) (f23L:(-1)+a+(-2)*dq3≤0) (f26L:(-15)+(-16)*dq5+g≤0) (f27L:(-1)*g≤0) (f28L:g≤0) (f29L:(-1)*i+(-1)*r+w≤0) (f32L:(-1)*M+(-1)*i≤0) (f33L:(-1)*cr≤0) (f34L:(-1)*mark≤0) (f35L:(-1)*pure≤0) (f36L:(-1)*out≤0) (f37L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f38L:M+a+(-2)*fer+(-1)*sy≤0) (f39L:(2)*dq7+e+(-1)*fer≤0) (f40L:(-2)*dq7+(-1)*e+fer≤0) (f42L:(-1)*sy≤0) (f43L:(-1)+sy≤0) (f48L:(-1)+M+(-2)*dq10+(-1)*w≤0) (f49L:(-1)*ch+(2)*dq10+w≤0) (f52L:(1)+dq0≤0 ∨ (-1)*dq0≤0) (f54L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f57L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (f62L:(-1)+k≤0 ∨ (2)+(-1)*k≤0) (f70L:(2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0) (f72L:v≤0 ∨ (1)+(-1)*v≤0) (f73L:i≤0 ∨ (1)+(-1)*i≤0) (f74L:(1)+dq7≤0 ∨ (-1)*dq7≤0) (f77L:k≤0 ∨ (1)+(-1)*k≤0) (f84L:(-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0) (f86L:dq0≤0 ∨ (1)+(-1)*dq0≤0) (f92L:dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0) (f95L:dq3≤0 ∨ (1)+(-1)*dq3≤0) (f97L:(1)+dq10≤0 ∨ (-1)*dq10≤0) (f99L:(-2)+k≤0 ∨ (3)+(-1)*k≤0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-26)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (rBitsL:v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq7LoL:(2)*dq7+(-1)*fer≤0) (dq7HiL:(-1)+(-2)*dq7+fer≤0) (dq7RemL:(2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0) (dq10RemL:(-1)*M+(2)*dq10+w≤0 ∧ M+(-2)*dq10+(-1)*w≤0 ∨ (1)+(-1)*M+(2)*dq10+w≤0 ∧ (-1)+M+(-2)*dq10+(-1)*w≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) shared1Table0 shared1Cert0 ⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨⟨f3L,f4L⟩,⟨f5L,f6L⟩⟩⟩,⟨⟨⟨f7L,f8L⟩,⟨f9L,f10L⟩⟩,⟨⟨f11L,f12L⟩,⟨f14L,f15L⟩⟩⟩⟩,⟨⟨⟨⟨f16L,f17L⟩,⟨f18L,f19L⟩⟩,⟨⟨f21L,f23L⟩,⟨f26L,f27L⟩⟩⟩,⟨⟨⟨f28L,f29L⟩,⟨f32L,f33L⟩⟩,⟨⟨f34L,f35L⟩,⟨f36L,f37L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f38L,⟨f39L,f40L⟩⟩,⟨⟨f42L,f43L⟩,⟨f48L,f49L⟩⟩⟩,⟨⟨⟨f52L,f54L⟩,⟨f57L,f62L⟩⟩,⟨⟨f70L,f72L⟩,⟨f73L,f74L⟩⟩⟩⟩,⟨⟨⟨⟨f77L,f84L⟩,⟨f86L,f92L⟩⟩,⟨⟨f95L,f97L⟩,⟨f99L,badL⟩⟩⟩,⟨⟨⟨bBitsL,rBitsL⟩,⟨dq2RemL,dq3RemL⟩⟩,⟨⟨dq7LoL,dq7HiL⟩,⟨dq7RemL,dq10RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared1Table1 : Lean.RArray ugQ.Formula := (qR 37 (qR 18 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 13 (qR 11 (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))) (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 15 (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0)))) (qR 16 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))))) (qR 27 (qR 22 (qR 20 (qR 19 (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0)))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0))))) (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))))))) (qR 32 (qR 29 (qR 28 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 30 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qR 31 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qM (-1) (qV 20)) (qN 0)))))) (qR 34 (qR 33 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0)))) (qR 35 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 36 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 55 (qR 46 (qR 41 (qR 39 (qR 38 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0))))))))) (qR 40 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 43 (qR 42 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0)))) (qR 44 (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))) (qR 45 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))))))) (qR 50 (qR 48 (qR 47 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0))))) (qR 49 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))))) (qR 52 (qR 51 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0))))) (qR 53 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qR 54 (qF (qD (qL (qA (qN (-9)) (qV 3)) (qN 0)) (qL (qA (qN (10)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qM (-1) (qV 25))) (qV 10)) (qN 0)) (qL (qA (qA (qN (3)) (qV 25)) (qM (-1) (qV 10))) (qN 0))))))))) (qR 64 (qR 59 (qR 57 (qR 56 (qF (qD (qL (qA (qA (qA (qA (qN (-1)) (qM (-1) (qV 27))) (qV 29)) (qM (-1) (qV 5))) (qV 13)) (qN 0)) (qL (qA (qA (qA (qA (qN (2)) (qV 27)) (qM (-1) (qV 29))) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))) (qR 58 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0)))))) (qR 61 (qR 60 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))) (qR 62 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qR 63 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 26))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))))) (qR 69 (qR 66 (qR 65 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))) (qR 67 (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))) (qR 68 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)))))) (qR 71 (qR 70 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 72 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 73 (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def shared1Cert1 : ugQ.Proof := (qS 43 (qS 47 (qT 13 3 0x4179044812) (qS 55 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 50 (qS 57 (qS 54 (qT 21 29 0x6406c32039414191160b41e05e0182b124228060f80305200c281081287308c420420901f0480f02a074270382281b00c0aaa00509001c0c80c0a8058320283f012340081160302800c32002) (qS 58 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807440280816) (qS 26 (qT 12 3 0x83483082a) (qT 23 28 0x1a10689801b25f83201e05e0060ac97e2280183e0030520030a04c21289842101203e0240780540e81381c1338360e405800c0a8a80140980261200381c80681500b12d81204502003002881004013804)))) (qT 21 27 0x7001d1400e40e05a0882f008158040f80205200828002128010840c03e0601e0380e83407002836050190680c05004c018223000e0280601402842010038060040283c0042b800))) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 24 0xe00741a06e0a05e010560107c0e052070500384a0d044038420603e0603c0703a0d038048360c8320d0303001c028121e8101100a0a0080c8021c800)) (qS 26 (qT 12 3 0x83483082a) (qT 21 28 0x1a01a7a01ca080c81706e0282f002158ed1140087c0602901814088094440420181f00c0f007074068382241b07a0b001054380283d0120600703d0340701621c090640288401009004))))) (qT 14 7 0x1064416a06e4148850611080c))) (qS 54 (qS 46 (qS 49 (qS 71 (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 73 (qS 38 (qT 21 28 0x3c2600c24c300b40188f64031048178060ac0307c0182400c1002407c1203c0a81d09c0e0820604402aa8014018088c80409001c0c80c0a80583202868010060060500186400445000) (qS 38 (qT 12 2 0x84c82a) (qS 38 (qT 20 29 0x2084c3e05a640620f06e0905e01856060900187c0304e0184807846018400903e0903c0a83a138380182aa802803022320204801c0c818150160c814340101f00c0a0061900222800) (qS 38 (qT 12 2 0x84c878) (qS 38 (qT 22 27 0x8b04c01824c0308f6401883305e0181580607c006128018420900f82403c0a80e84e03801e0d91c02aa800a0048223200812001c0c8060540160c8050d00100600282800619000882800) (qT 22 28 0x6130060930c01680308f6401883305e0181580607c0061082403e0900f02a03a1380e0078361cc0c07902aa800a0048223200812001c0c8060540160c8050d00100600302800619000882800)))))) (qT 20 28 0x6092640620f06e0905e018560187c018780304e0184807846018400903e0903c0a83a138381f0302082aa802803022320204801c0c818150160c814340100a0061900222800))) (qT 20 28 0x308e640620f06e0905e01856060900187c018780184807846018400903e0903c0a83a138381f0302082aa802803022320204801c0c818150160c814340100a0061900222800)) (qT 22 28 0x900189e805c0c01b82705e018158120900181f00904e012120180460121002403e0900f02a03a1380e0018361fc0c08502aa800a00a82248007832018150058320143400402800619000888800)) (qT 14 3 0x185c81b0824)) (qS 51 (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 22 0xe00740e0660206e0805e010560108a0107c0603e0603c0703a0d038010360c8320d0300a02e010223001c1e8100700e1300a0c80216000)) (qS 26 (qT 12 3 0x83483082a) (qS 52 (qT 21 26 0x18c0d09c034120337a01b0060dc0c05e00c2b006228030f80903e0481e02a0e827070018362dc160060a9500507a02600c11120070b703415016090070540283600806000) (qS 57 (qS 56 (qS 45 (qT 13 5 0x105a41820a901c80a) (qT 21 29 0x10e05a4e0387a01b01e0dc0905e00c2b0182400f1140187c01827006120030800903e0481e02a0e8270709002e2dc160060a9500507a02601811120070b703415016438060d802036008d9800)) (qT 17 12 0xc38401c870d020662013040602028081008070402830100802)) (qT 19 26 0x3d03934034180cde81b008370405e010ac02228043e0303e060780e0e8341c008363d058020a9c01400822300387a068380b0600e0e01508020480244000)))))) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 24 0xf00741105e020560207c02052010500084a008420c03e0c03c0e03a1a03802836190320d03068028018226001c0d0163d0100800a14008190023f800)) (qS 26 (qT 13 4 0x41a41990f080c) (qS 52 (qT 21 25 0x7e0683301a4a01b0060dc0c05e00c2b006228030f80903e0481e02a0e827070018361bc160060a9500504a02600c111200706f034150160900800c0281200818000) (qS 50 (qT 14 8 0x8190868422884a21088362048808) (qS 53 (qT 18 25 0xc86a0819240687c198106e0c1780856021f008480211008400c0f8303c0e0e868383c0b8082ae00a0102260070701656040f80c04020c802) (qT 19 24 0x250d4081907c1a0106e060bc02158043e008480108802100181f0303c070741a0e00415380280204460070380b0601001014a8020180245000))))))))))) (qS 47 (qT 13 3 0x4179044812) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qT 20 19 0x800740805e010560107c0603e0603c0703a0d0380d832060300a02e30028010223001c060161e8100f00a0c80216000)) (qS 26 (qT 12 3 0x83483082a) (qS 45 (qT 13 5 0x105a41820a901c80a) (qS 48 (qT 18 22 0x48180505a101780856021f0303e0c0f0383a1a0e098302a0ab802802089801c1206070161205118100a030400622008b000) (qS 49 (qT 13 3 0x41890c0820) (qS 57 (qS 54 (qT 18 24 0xa81b2a072c0188505a101780856021f0303e0c0f0383a1a0e098302a0ab802802089801e1206070161205118100a030400622008b000) (qS 56 (qT 21 23 0x2761c3d00d91a05a0602f006158030f80903e0481e02a0e8270708582e2dc1600c0a9500507a02600c11120070b7034150164680610202036008e4000) (qS 51 (qS 52 (qT 21 23 0x3181a0420cde806c4ec1a030178030ac0187c0481f0240f015074138382dc1600c0a9500507a02600c11120070b703415016084070600283600806000) (qT 17 12 0x1c340819830e100722013040602028081008070402830100802)) (qS 52 (qT 19 22 0x160346806c4806810178042b0087c0607c0c0f01c1d0683827058040a9c0141a02601044600709c0d070160b0200a0281c0207800) (qT 19 23 0x361a0c03348072080bc02158043e0303e060780e0e8341c0982e02054e00a09013008223003812060380b04814230203003044010b000))))) (qT 21 22 0x2700e4240340202f002158010f80303e0181e00e0e80d0701382c008150e00a09c048008220c00e04e0680e02c05810014050b00200700833800))))))))))
private theorem shared1Check1 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)+e≤0) (f6L:(2)*dq0+e+(-1)*r≤0) (f7L:(-2)*dq0+(-1)*e+r≤0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f9L:(-1)*a≤0) (f10L:(-1)*z≤0) (f11L:(-8)*dq1+g≤0) (f12L:k+(-1)*r+(-4)*u+w+z≤0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f14L:(-1)+(-1)*D≤0) (f15L:(-1)*D+(2)*dq2+(-1)*u≤0) (f16L:(-1)+(-2)*dq2+u≤0) (f17L:(-1)+a+(-2)*dq3≤0) (f18L:(4)*dq4+(-1)*u≤0) (f19L:(-3)+(-4)*dq4+u≤0) (f20L:(-1)+dq1+(-2)*dq5≤0) (f21L:(8)+(-1)*g≤0) (f22L:z≤0) (f23L:(-1)*e+v≤0) (f24L:g+(-1)*r≤0) (f25L:(-1)*i+(-2)*r+w≤0) (f26L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f27L:(-1)*M+(-1)*i≤0) (f28L:(-1)*cr≤0) (f29L:(-1)*mark≤0) (f30L:(-1)*pure≤0) (f31L:(-1)*out≤0) (f32L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f33L:M+a+(-2)*fer+(-1)*sy≤0) (f35L:(2)*dq6+e+(-1)*fer≤0) (f36L:(-2)*dq6+(-1)*e+fer≤0) (f37L:(-1)*sy≤0) (f38L:(-1)+sy≤0) (f39L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f40L:(2)*dq7+fer+(-1)*r≤0) (f41L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f42L:(-1)+dq7+(-2)*dq8≤0) (f43L:(-1)+M+(-2)*dq9+(-1)*w≤0) (f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f45L:(-1)*ch+(2)*dq9+w≤0) (f49L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f50L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f51L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f53L:(-1)+u≤0 ∨ (2)+(-1)*u≤0) (f54L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f55L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f57L:(-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0) (f58L:v≤0 ∨ (1)+(-1)*v≤0) (f59L:(-9)+k≤0 ∨ (10)+(-1)*k≤0) (f60L:(-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0) (f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0) (f63L:(-12)+w≤0 ∨ (13)+(-1)*w≤0) (f64L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f65L:dq5≤0 ∨ (1)+(-1)*dq5≤0) (gecaseL:(1)+(-1)*g≤0) (enonL:(-1)*e≤0) (cPaidL:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq3LoL:(-1)*a+(2)*dq3≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) (dq7RemL:(2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0) (dq8LoL:(-1)*dq7+(2)*dq8≤0) (dq8RemL:(-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) shared1Table1 shared1Cert1 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f18L,f19L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f30L,f31L⟩⟩⟩,⟨⟨f32L,f33L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f43L⟩,⟨f44L,⟨f45L,f49L⟩⟩⟩⟩,⟨⟨⟨f50L,f51L⟩,⟨f53L,f54L⟩⟩,⟨⟨f55L,f57L⟩,⟨f58L,⟨f59L,f60L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f62L,f63L⟩,⟨f64L,f65L⟩⟩,⟨⟨gecaseL,enonL⟩,⟨cPaidL,⟨badL,iBitsL⟩⟩⟩⟩,⟨⟨⟨bBitsL,syBitsL⟩,⟨dq3LoL,⟨dq3RemL,dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨dq8LoL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared1Table2 : Lean.RArray ugQ.Formula := (qR 21 (qR 10 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 4 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))))) (qR 7 (qR 6 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 8 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qR 9 (qF (qL (qM (-1) (qV 9)) (qN 0))) (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))))))) (qR 15 (qR 12 (qR 11 (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 13 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))) (qR 14 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))))) (qR 18 (qR 16 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qR 17 (qF (qL (qV 10) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))))) (qR 19 (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0))) (qR 20 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))))))) (qR 31 (qR 26 (qR 23 (qR 22 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 24 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qR 25 (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 25)) (qV 5)) (qM (-1) (qV 13))) (qN 0)))))) (qR 28 (qR 27 (qF (qL (qA (qA (qM (-2) (qV 25)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))) (qR 29 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 26))) (qM (-1) (qV 6))) (qN 0))) (qR 30 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 26))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))))))) (qR 36 (qR 33 (qR 32 (qF (qD (qL (qA (qN (1)) (qV 25)) (qN 0)) (qL (qM (-1) (qV 25)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))) (qR 34 (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))) (qR 35 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0)))))))))))))) (qR 39 (qR 37 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 22))) (qM (224) (qV 24))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qR 38 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0))))) (qR 40 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 22))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 22))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 41 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 25)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 25))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0)))))))))))
private noncomputable def s1c2p0 : ugQ.Proof := (qT 20 24 0x800400084a0503c0b022008480083a008380302e0302c0382a06828008261802412020b801e3801c5801a0481610012048101180c020080400408802)
private noncomputable def shared1Cert2 : ugQ.Proof := (qS 17 (qT 19 25 0x602201090020e8041c0302e060580e0a83414008263004888083400f3801c300340a060440b0601211020220389c060100a0401030010540104800) (qS 30 (qT 13 3 0x40f103080e) (qS 33 (qS 37 (qS 32 s1c2p0 (qT 18 23 0x300405a12a1042140f00848020e910380c0b8302c0e0a86828440998024f8080801ee0070f81618050f8105c030200868010e002)) (qS 32 s1c2p0 (qT 18 23 0x300402a12c503c02120083a020e0302e0c0b0382a1a0a008266009120202007b801c12058601412041180c2c0282008100108802))) (qS 32 (qT 22 23 0x19004000c1080f03c088088018480060e80902e0240b00a82a04e0a0480240c80823801e2a00711001a032058320120320403400c0180200a00406400800800) (qS 31 (qT 20 24 0x4503e90040030420f03c22850018480183a228300902e0902c0a82a1382848024320201801ea801c0c816120140c8103400c2200a060080a00419002) (qT 20 24 0xc03e90040030420f03c018480183a06036060320902e0902c0a82a1382848024320201801ea801c0c816120140c8103400c1c00a0a0041900222800))))))
private theorem shared1Check2 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:(-1)*v≤0) (f3L:(-1)+i+v≤0) (f4L:(-1)+e≤0) (f5L:(-1)*r≤0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f7L:(-1)*a≤0) (f8L:(-1)*z≤0) (f9L:(8)*dq0+(-1)*g≤0) (f10L:(-8)*dq0+g≤0) (f11L:k+(-1)*r+(-4)*u+w+z≤0) (f12L:(-1)+a+(-2)*dq1≤0) (f13L:(-1)+(-2)*dq2+n≤0) (f14L:(-1)+dq0+(-2)*dq3≤0) (f15L:(1)+(-1)*dq0≤0) (f16L:u≤0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0) (f18L:(-1)*D+(2)*dq2≤0) (f19L:(-1)*M+(-1)*i≤0) (f20L:(-1)*cr≤0) (f21L:(-1)*mark≤0) (f22L:(-1)*pure≤0) (f23L:(-1)*out≤0) (f24L:(-1)*fer+(-1)*i≤0) (f25L:(2)*dq4+e+(-1)*fer≤0) (f26L:(-2)*dq4+(-1)*e+fer≤0) (f27L:fer+(-1)*r≤0) (f28L:(-1)+M+(-2)*dq5+(-1)*w≤0) (f29L:(-1)*ch+(2)*dq5+w≤0) (f31L:(1)+dq1≤0 ∨ (-1)*dq1≤0) (f32L:(1)+dq4≤0 ∨ (-1)*dq4≤0) (f33L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f35L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (gecaseL:(1)+(-1)*g≤0) (cPaidL:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq1+(224)*dq3+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (dq1LoL:(-1)*a+(2)*dq1≤0) (dq1RemL:(-1)*a+(2)*dq1≤0 ∧ a+(-2)*dq1≤0 ∨ (1)+(-1)*a+(2)*dq1≤0 ∧ (-1)+a+(-2)*dq1≤0) (dq4HiL:(-1)+(-2)*dq4+fer≤0) (dq4RemL:(2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0) : False := by
 exact ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) shared1Table2 shared1Cert2 ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,⟨f8L,f9L⟩⟩⟩⟩,⟨⟨⟨f10L,f11L⟩,⟨f12L,⟨f13L,f14L⟩⟩⟩,⟨⟨f15L,⟨f16L,f17L⟩⟩,⟨f18L,⟨f19L,f20L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21L,f22L⟩,⟨f23L,⟨f24L,f25L⟩⟩⟩,⟨⟨f26L,f27L⟩,⟨f28L,⟨f29L,f31L⟩⟩⟩⟩,⟨⟨⟨f32L,f33L⟩,⟨f35L,⟨gecaseL,cPaidL⟩⟩⟩,⟨⟨badL,⟨iBitsL,dq1LoL⟩⟩,⟨dq1RemL,⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def shared1Table3 : Lean.RArray ugQ.Formula := (qR 49 (qR 24 (qR 12 (qR 6 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))))) (qR 9 (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 11 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 18 (qR 15 (qR 13 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 21 (qR 19 (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))))) (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qR 23 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))))))) (qR 36 (qR 30 (qR 27 (qR 25 (qF (qL (qV 9) (qN 0))) (qR 26 (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0))) (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))))) (qR 28 (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0))) (qR 29 (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0)))))) (qR 33 (qR 31 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qR 32 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0)))) (qF (qL (qA (qA (qM (4) (qV 26)) (qM (-1) (qV 5))) (qV 10)) (qN 0))))) (qR 34 (qF (qL (qA (qA (qA (qN (-3)) (qM (-4) (qV 26))) (qV 5)) (qM (-1) (qV 10))) (qN 0))) (qR 35 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))))))) (qR 42 (qR 39 (qR 37 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qR 38 (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))) (qF (qL (qM (-1) (qV 18)) (qN 0))))) (qR 40 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qR 41 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0)))))))))))))))))) (qR 45 (qR 43 (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))) (qR 44 (qF (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 20))) (qN 0))))))))))))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))))) (qR 47 (qR 46 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qR 48 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 73 (qR 61 (qR 55 (qR 52 (qR 50 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qR 51 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0)))))))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qA (qA (qN (-1)) (qM (2) (qV 7))) (qV 0)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))))) (qR 53 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qR 54 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)))))) (qR 58 (qR 56 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qR 57 (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 30))) (qM (-1) (qV 6))) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))))) (qR 59 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 30))) (qV 6)) (qN 0))) (qR 60 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))))))) (qR 67 (qR 64 (qR 62 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qR 63 (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-1)) (qV 26)) (qV 10)) (qN 0)) (qL (qA (qA (qN (2)) (qM (-1) (qV 26))) (qM (-1) (qV 10))) (qN 0)))))) (qR 65 (qF (qD (qL (qA (qN (-1)) (qV 22)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 22))) (qN 0)))) (qR 66 (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))))) (qR 70 (qR 68 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qR 69 (qF (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 29)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 29))) (qN 0)))))) (qR 71 (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)))) (qR 72 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 29) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 29))) (qN 0))))))))) (qR 85 (qR 79 (qR 76 (qR 74 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qR 75 (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0)))))) (qR 77 (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0)))) (qR 78 (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0))))))) (qR 82 (qR 80 (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))) (qR 81 (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0)))))) (qR 83 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qR 84 (qF (qD (qL (qA (qN (-8)) (qV 21)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0)))))))) (qR 91 (qR 88 (qR 86 (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0)))) (qR 87 (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0))))) (qR 89 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (48) (qV 12))) (qM (-18) (qV 1))) (qV 16)) (qM (13) (qV 17))) (qM (10) (qV 24))) (qM (224) (qV 25))) (qM (-4) (qV 5))) (qM (-12) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (7) (qV 18))) (qM (6) (qV 20))) (qM (6) (qV 19))) (qM (31) (qV 4))) (qM (-132) (qV 2))) (qM (-44) (qV 6))) (qN 0))) (qR 90 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))) (qR 94 (qR 92 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qR 93 (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))))) (qR 96 (qR 95 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0)))))) (qR 97 (qF (qD (qB (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qB (qL (qA (qA (qA (qN (1)) (qM (2) (qV 28))) (qV 13)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)) (qL (qA (qV 28) (qM (-2) (qV 29))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 28))) (qM (2) (qV 29))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))))))))))))
private noncomputable def s1c3p0 : ugQ.Proof := (qT 14 4 0x61ea07e210080c)
private noncomputable def s1c3p1 : ugQ.Proof := (qS 74 (qS 66 (qS 70 (qS 68 (qS 61 (qT 15 11 0x101e944618843068c0b880e1016302820490030802) (qT 14 11 0x207a622188442688302078812203880a8018802)) (qT 21 28 0xc44404623039129b40804404d014240600f005076004390022c0060dc0186a00430002160060a00304e01c2601a1203706c42032030180e00b0300440601e1ec0d1100381200836800)) (qS 30 (qT 22 27 0x4203c18e23035094cf0200050903d01e0050760021c8008b000c1b80186a0021800085800c1400304e00e130068480d00d81e8300e00b0620240600881e81e1ba0680200c02401036800) (qT 12 2 0x83c894))) (qT 21 28 0x12442068253181006d09a028481901e00a0ec008720045800c1b8030d4008600042c00c1400609c0384c034240640d83c0640c8301c016068090300440c81e1c40d0240486d01c1680a)) (qS 70 (qS 61 (qT 15 11 0x101e944618943068c0b880e101610246021c030802) (qS 68 (qT 17 12 0x1444281ea0100109a041d0a0c0503c201a04070602850102806) (qS 66 (qS 43 (qT 17 11 0xa1585108a07a80400426810742830140f08068101c180a) (qS 43 (qT 21 25 0x988562cc463502000c134190900143900a2c01e0dc0786a0143000a1601e0a00f04e08c26082120070745283803c1b4600b019054780201ec0d00c0385a008ac800) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qT 12 2 0x85688c) (qS 43 (qT 12 2 0x85680a) (qS 43 (qT 13 4 0x42b223213480e) (qS 43 (qT 12 2 0x85682e) (qS 43 (qT 15 3 0x215a040081a) (qS 43 (qT 12 2 0x856894) (qS 43 (qT 15 7 0xa159442488c1074a0d1817100a) (qS 62 (qT 21 27 0x19e1f00c0acf407a1444600a252201340a090008390042c00c0dc0306a008300041600c09c0704c068240020d9080643d030380160140a8600403d01e0700d220038240086d000) (qT 17 7 0xa1f05108208c8040020e84034100a)))))))))))) (qS 65 (qT 21 25 0x140822a04207a222a81004d09a028480021c8011600306e00c35002180010b0030500182700e1300d09015836124190e00b0050541802018c0d09a0383b01009004) (qT 15 8 0x5105223041d2834605c40294042806))))) (qS 51 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 61 (qT 21 27 0x3701e89c094078662e0461e0202400f0030720185800c1b8030d4030600182c0481402409c1504c138240240daa00580f02a4801104c0707203413016328090300301000c2f002) (qT 24 27 0x4c407a2bc04a00c86610c08cd6808016c08e0050720050b000506e00286a00506000505801e05001e04e02304c04104806503a00f03613103023002c01902a0f002013101e1f301a0b601029400805a004)) (qS 37 (qT 12 2 0x84a806) (qS 37 (qS 61 (qT 15 13 0x407a709462528471834605c407080b08125020a030c040802) (qT 21 27 0x3d01ea34094028660144a37c238020e4010b0008370021a8020c001058030280181380e0980d04833c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800)) (qS 68 (qS 66 (qT 19 27 0x92211e0440d04a050ccba230144a60078020e4042c008370086a020c00416030280604e0e098020d860187002c0a054c0088600f0e01a6d02410032b00324802) (qS 61 (qT 19 27 0x1401e8bc420d04a050cc6a230144a60078020e4042c008370086a020c00416030280604e0e098020db80160502a6004420070700d080164502410030300310802) (qT 17 12 0x503d0a220311900801047020e85060281e100d0404050102806))) (qS 31 (qS 61 (qT 20 28 0xda07a8403e678880d04a0286602894600781008e01072010b00106e0086a0106001058060500604e0704c008367002c0502a300222a81c0e01a2a816080100c00c120046d000) (qT 24 27 0x4c407a29403e04104a00c86610c08cd6808016c08e0050720050b000506e00286a00506000505801e05001e04e02304c06503a00f03613103023002c01902a0f002013101e1f301a0b601005a004028000)) (qS 61 (qT 14 10 0x81e8888225208e20d102e2070816404100c) (qT 23 26 0x7a03d04403e01a09400a198320464680800020e40042c00083700086a0020c00041600302800604e00e0980840e02381b03d0300e00580140a81801003d01e1360340100300900204c000)))))))))))) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 61 (qT 20 27 0x6e07a2704a018662e08c3c0800f0909007801872018b00906e0486a01858090500904e0a84c1384804836a802c0782a480220981c1c81a09816328120600c0400617802) (qS 79 (qT 22 26 0x1942787a07a1e21280086618e2333c080014240008720022c00306e0061a80085800c1400304e00e130068480d00d81e8300e00b03502a0600801e81e1ba0680200c10802009004) (qT 20 27 0x8f09ef407a4484a010660a090df08e01072010b00606e0306a01058060500604e0704c0d0482283a448343d0307002c42828300203d01e0e01a6f8102e80c8400812004))) (qS 37 (qT 12 2 0x84a806) (qS 37 (qS 61 (qT 15 13 0x407a709462528471834605c407080b08125020a030c040802) (qT 21 27 0x3d01ea34094010660144a028241be11c01072008580181b8060d401058030280181380e0980d04833c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800)) (qS 68 (qS 66 (qT 19 27 0x92211e0440d04a020ccba230144a0a090c00f0041c808580606e060d40416030280604e0e098020d860187002c0a054c0088600f0e01a6d02410032b00324802) (qS 61 (qT 20 27 0x6e07a270841384a018662e08c3c0800f0909007801872018b00906e0486a01858090500904e0a84c04836a802c0782a480220981c1c81a09816328120600c0400617802) (qT 17 12 0x503d0a220311900801047020e85060281e100d0404050102806))) (qS 66 (qS 89 (qS 61 (qT 20 28 0xda07a840b2678880d04a01066028940a090600781008e01072010b00606e0306a01058060500604e0704c008367002c0502a300222a81c0e01a2a816080100c00c120046d000) (qT 23 27 0x9881e8a505902084a0050cc2182335a04001909016c11c00a1c80145800f06e00f0d400a1600782800f04e0230980ca0e803c1b0988302300580320a83c01009881e1f303416c04016802014000)) (qS 61 (qT 15 13 0x407a41666210c4a508e3068c0b880e10161024a0414060802) (qT 21 27 0x3d01ea341660d04a0083300a25014120df08e008390042c00c0dc0306a0082c0181400c09c0704c33c1c0020d87a0607002c028150c00807a03c0e01a37c081ce0302400805800))) (qT 20 25 0x648841e8880684a008660888c94080050900c08e00872008b00306e0186a00858030500304e0384c0403a018363802c0282a180201981a060104200809004))))))))))))))))))
private noncomputable def s1c3p2 : ugQ.Proof := (qT 17 10 0x30100908e041d0a0d06030281424080e03050102806)
private noncomputable def s1c3p3 : ugQ.Proof := (qS 97 (qS 77 (qS 63 (qT 17 14 0x200fcf09a2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 s1c3p0 (qT 20 27 0x7a07a8309a010900309c0507600872008b0008600185c00858030500304e0384c0684836838028341e8300582e3802c180201e81e0701a01814418104200c9800609004))) (qS 73 (qT 14 7 0x109242690c3822886a217880e) (qS 64 (qS 63 (qS 61 (qS 74 (qS 66 (qS 70 (qT 15 11 0xa230c42407a3068c0b880e1016302820490030802) (qT 18 27 0xf88c0e252207a902003092042430078141d80872022c008600617008580c140304e0e13068480a0db802c60088281c2e068281642048080c1e008e000)) (qT 21 28 0x1244206825318100030923504d004240c80f005076004390062e801160008600042c00c1400609c0384c034240640d83c0640c8301c016068090300440c81e1c40d0240486a01c1500a)) (qS 66 (qS 51 (qT 14 4 0x219a09041b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 15 13 0x28663108625203d508e3068c0b880e10161024a0410030802) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 15 13 0x284a3108625203d508e3068c0b880e10161024a0410030802) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 15 13 0x204a3108625203d508e3068c0b880e10161024a0414060802) (qT 18 28 0x1a128086620253a07a0c248109a042430078021c808b00617008580c140304e0e1306834360bb802c0a0a9802222070701a22059381202038c0062a0085000)))))))))))))) (qT 18 28 0x142108094e81e83092042681090c01e00872022c008600617008580c140304e0e13068481a0d0d82ee00b0282a60088881c1c06888164e048080e30018a802))) (qT 14 4 0x61ea07e210880a)) (qS 65 (qS 61 s1c3p0 (qS 70 (qS 66 (qS 62 (qS 43 (qT 14 8 0x215887c81e909a20c081e203880a) (qS 43 (qT 21 25 0x3d0561543e1962300c1250a09a010480141d8020e4010b00083000c170020b0060500302701c1301a09000836420191c00b005054300200700d214038240086d000) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qT 12 2 0x85688c) (qS 43 (qT 12 2 0x85680a) (qS 43 (qT 13 4 0x42b223213480e) (qS 43 (qT 12 2 0x85682e) (qS 43 (qT 13 5 0x105643e2231068814) (qS 43 (qT 22 27 0x350561e81eb3c08000c248c409a004240050760021c8018ba0022c0008600021600305000c1380384c01a120340361080c81e8300e00b01802007a0786e81a1880381e00a02401036800) (qS 43 (qT 13 5 0x85643e223106902e) (qT 21 27 0x18158cf0f82888c7a03d01824a14134020900283b0041c802160010600182e0041600c09c0704c068240020d9080643d0303801600a0a8600403d01e0700d214038240086d000))))))))))) (qT 17 7 0xa1f05108208c8040020e84034100a)) (qT 22 27 0x368841e81e832882cf020003092310268010900021c8018ba0022c0008600021600305000c1380384c01a120340361080c81e8300e00b00282a0600801e81e1ba0686200e07802809004)) (qS 31 (qT 22 26 0x1080f86208c1e81e832882cf020003092004240008720022c0008600061700085800c1400304e00e130068480d00d81e8300e00b00282a0600801e81e1ba0680080c02401036800) (qT 22 26 0x880f83088c1e81ea3408000c248010900021c8008b00021800185c0021600305000c1380384c01a1201083808e0d81e8300e00b00282a0600801e81e1360680080c02401026000)))) (qS 70 (qT 15 8 0x9118a20841d2834605c40294042806) (qS 61 s1c3p0 (qS 31 (qS 51 (qT 14 4 0x219a09041b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a882) (qS 37 (qT 12 2 0x84a800) (qS 37 (qS 79 (qT 22 26 0x1942783684a0021984203e1e81e86208ccf020003092004240008720022c00185c0021600305000c1380384c01a1203403607a0c03802c0d40a81802007a0786e81a00203009004) (qT 23 27 0x43027801c3316403e6ac0f51702000a8490070902fe11c00e1c801c5800a85c0070b00541400a82701884c05b0901860e83dc1a0d58303100581d20a0540100d581e1790342fe0403500403f004)) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qT 23 27 0x821280143314a03e4c40f41a82300a0415f408001e1240142406a84700287200516001e1700142c00f05001e09c0461301b41d00c8341310604600b00641507802013103c3860683540802d004)))))))))))))) (qT 12 2 0x83e882)))))) s1c3p2))) (qS 64 (qS 74 (qS 66 (qS 61 (qS 70 (qT 15 11 0xa23203d18843068c0b880e1016302820490030802) (qS 30 (qT 22 27 0x4203c18823035094cf0200010903d01e00309c0141d8008720022c0008600061700085800c1400304e00e130068480d00d81e8300e00b0620240600881e81e1ba0680080c02401036800) (qT 12 2 0x83c894))) (qT 22 26 0x1e81e834894cf0200c40c2624240c509c0141d80087207a2e8008b01881a04405c00c1400304e00e13006848002118340361080c81e8300e00b01802007a0786e81a02401036000)) (qT 21 28 0x12442068253181006a0c26a8481901e0da138050760043905a2e8011603506800430080170010b0030500182700e1300d090190360f0190320c0700581a0240c0110320787103409012)) (qS 70 (qS 61 (qT 15 11 0x101e944618943068c0b880e101610246021c030802) (qS 50 (qT 14 4 0x21910c28240868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 14 7 0x86422310c2824109c21a085c) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 13 3 0x219111902e) (qT 22 27 0x360641e81e84d88c0102533c08057c30abf090220270008720022c0af8681101703605a00c1400304e00e130068480da118340361080c81e8300e00b00282a0600801e81e1ba06809004))))))) (qS 61 (qS 51 (qT 14 4 0x21990c28240868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 13 4 0x433223211c810) (qS 51 (qT 13 6 0x10cd08e8172041018800) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 20 27 0x2704a018666e07a2988c3c08003090900780909c01872018b00485c01858090500904e0a84c1384804836a802c0782a480220981c1c81a09816328120180c0400617802) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 15 13 0x384a80f462528471834605c407080b08125020a030c040802) (qT 19 27 0x3412808335007a2f1180a2501048600780c138041c808580305c020b01814030270704c0106dc00b02815300221003838068400b228120201818018840117800)))))))))))))) (qS 31 (qS 79 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 13 4 0x425223211c810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 22 25 0x3604a1902784203e1e81e86208ccf020001090004270008720022c00085c00c1400304e00e130068480021183403607a0c03802c0d20a81802007a0786e81a00603009004) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qS 42 (qT 12 2 0x854800) (qS 42 (qT 22 25 0x3605401a1286409e1080f87a07a1882333c0800042400109c0021c8008b00021700305000c1380384c0021183403607a0c03802c0d20a81802007a0786e81a00603009004) (qS 42 (qT 12 2 0x854806) (qS 42 (qT 12 2 0x85483e) (qS 42 (qT 16 10 0x854109e207a108c808008360830082a081e101a) (qS 42 (qT 22 24 0x2621502084a5280f82908cbf0200050900142703f08e00a1c8028b000a1700f05003c1381184c00a1181383a0280d91802c0320a87802020a0681f8100b4010ac800) (qS 42 (qT 12 2 0x85488c) (qS 42 (qT 13 4 0x42a423902080c) (qS 42 (qT 13 4 0x42a223211c810) (qS 42 (qT 12 2 0x85480c) (qS 42 (qT 20 26 0x678540d04a8403ef407a5c88c02894020900609c01072010b0010600305c01058060500604e0704c008363d0307002c0502a300203d01e0e01a0100c120046d000) (qS 42 (qT 16 7 0x854109e088c80800836082a101a) (qS 42 (qT 12 2 0x85482e) (qS 42 (qT 15 3 0x2152040081a) (qS 42 (qT 22 25 0x3205401a1284203e1e81e86208ccf020001090004270008720022c00085c00c1400304e00e130008460d00d81e8300e00b00282a0600801e81e1ba0680180c02401036000) (qS 42 (qT 13 3 0x215213c82a) (qT 21 26 0x60a80684a2101f1e81e8351195c080008480042704a11c0087200458002170060a00384c004230280e80406c1e8301c01600a0a8300401e81e1940d04a0401200804000))))))))))))))))))))))))) (qS 76 (qT 23 26 0x1f84c10909e34907cd581ea4604000709000e1385b423801c390038b00070b80541400a82701884c05b09000e1183041d0768341ab0606200b0398140a80201ab03c30a0685b408029808) (qS 41 (qT 12 2 0x852898) (qS 41 (qT 12 4 0x852808806804) (qS 41 (qT 14 9 0x1852226207a223083020788126023806) (qS 41 (qT 21 24 0x5b8291be2617e13d8c03e030480182728211c030720185800c170240a01204e0a82609c1200608c2a83a29c1a5400b0a1050900201500d282040a9018a5804) (qS 41 (qT 12 2 0x85288c) (qS 41 (qT 13 4 0x429423902080c) (qS 41 (qT 19 25 0x620526c1318027a101f7a07a02120042700439008b0010b80c14018270384c0d09002119701a1e830b905ce00b16c14180203d03c1c0680c063f004) (qS 41 (qT 17 9 0x28528040102381074201a10080403050102806) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 15 3 0x214a040081a) (qS 41 (qT 13 3 0x214a13c828) (qS 41 (qT 16 9 0x2852908e083a2834302e4810380c28082806) (qT 23 26 0xc42910909e2cb07cd581ea4604000709000e1385b423801c390038b00070b80541400a82702d84800708c1820e83b41a0d58303100581cc0a0540100d581e1850342da0403440403f004))))))))))))))) (qT 22 26 0x880f87a07a0c2232340800042400309c0021c8008b00021800185c0021600305000c1380384c01a1201083808e0d81e8300e00b00282a0600801e81e1360680080c02401026000))))) s1c3p2))
private noncomputable def s1c3p4 : ugQ.Proof := (qS 71 (qS 78 (qS 77 (qS 61 (qT 15 13 0x407aa13460d1817101c202c6050409281050186021c030802) (qT 21 28 0x7a03d390268221380a076008390222f0021600106e00435012188090b4060500302701c1301a0900584633c1c0020d87a0607002c180100f40781c03403014390081d80323400c12004)) (qT 14 7 0x109a427208a41b886a217880e)) (qS 60 (qT 16 14 0x8078508e1834302e4026101c1016181408122810280c180838060802) (qS 72 (qS 77 (qS 73 (qT 15 11 0xc24b04818bc60dc61a841c0834205c20504042806) (qS 63 (qT 17 14 0x200fcf09a2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 s1c3p0 (qT 21 28 0x7a03d01424a0a1340a076008390042c0020dc0086a0083000a170020b0060500302701c1301a0906d0380281a0f40c01605c7002c180100f40781c03403014414082100326000c12004)))) (qS 64 s1c3p1 s1c3p2)) s1c3p3))) (qS 73 (qT 14 7 0x1092423a08a41b886a217880e) (qS 72 (qS 60 (qT 20 28 0x740780f0904308e0f07601872018b00906e0486a0186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350122180e1b80a0e0061a0021f800) (qS 61 (qT 19 28 0xa00f5801e050483508e0a0ec041c808580606e060d404180082c060500c09c1c130682400836e00580a0a980110801c1c0342005914091a80e2d01418018840117800) (qS 64 (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 26 0x1e01f2e04428101b81e8284800872011600c1b80c3500860010b00c14018270384c0d090060d8dc183802c0505460080dc0f0981a03024080303c0205800) (qT 23 27 0x1160f80fc224800801e80f4028240880470010720021600181b8018350010600020b00181400302700704c01a0901220d84201903d0300e00580140a81801003d01e13c0342200380900204d800))))) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 22 26 0x2a028b800860a0240280760101c8040b00601b80c06a010180040580601401804e070130340480200e8148380a80d0540263000801501c05405822014212048540060f200832000) (qT 21 27 0x2a02885012028076020390102c0300dc0c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000)))))) (qS 97 (qS 60 (qT 20 28 0x74078090c34308e0f08a0f07601872018b00486a0186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350122180e1b80a0e0061a0021f800) (qS 68 (qT 19 28 0x78111801e03061dd08e14114141d80839010b0060d404180082c060500c09c1c13068240083618061c00b01415300221803c38069b4092e80e5501492023d40324802) (qS 63 (qT 24 29 0x80807e1f08884200780420c30fc08e06e08a03707600b07200b0b002106a00b06000b05804205004204e04d04c08f0482020420058362540324d002c01b82a2100220fd81c09a01a0fd8160d601207e00e0100022f3000) (qS 61 s1c3p0 (qS 64 (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 26 0x1e01f2e04428101b81e818618508a010e4022c00c3500860010b00c14018270384c0d090060d8dc183802c0505460080dc0f0981a03024080303c0205800) (qT 23 27 0x1160f80fc224800801e80f401830c8804700a08a0020e40042c0018350010600020b00181400302700704c01a0901220d84201903d0300e00580140a81801003d01e13c0342200380900204d800))))) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 22 26 0x2a028b8008606030c2808a0a01d8040720102c00c06a010180040580601401804e070130340480200e8148380a80d0540263000801501c05405822014212048540060f200832000) (qT 21 27 0x2a0288301862808a1403b0101c8081600c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000)))))))) (qS 68 (qS 60 (qT 20 28 0x7407803090090923a08e0f07601872048ba018b00186001858090500904e0a84c13848030340782ea802c3a026480200e81c1501a0e816350121d00e1700a0e0061a0021f800) (qT 19 28 0xc00f0f0220104806092ae11c141d80839030ba0216004180082c060500c09c1c13068240083618061c00b01415300221803c38069b4092b80e4f01492023d40324802)) (qS 64 (qS 31 (qS 79 (qT 21 25 0x2809e0f81f5502003d1100109001849128238010e4018ba00458002180010b0030500182700e1300d09015836118190e00b02d0541802018c0d0940381200836800) (qS 62 (qT 19 25 0x2487c4213d080f8f4440109006124042380439008b0010c006170042c030500609c0e13034240f0343d05ce00b07014180200e03402038480236800) (qS 90 (qS 63 (qS 60 (qT 21 28 0x8003c05a1f00a13c1b088028490041c8021600106e00435004180050b801058030280181380e0980d0480041b1c00b00505480026180100800701c03420016108090060301e0041c000) (qT 22 27 0x120078aa01f8018b40f01f01e09e1322200609000c1c8030b0006168120500481381504c09c120048462a8108018340180b95002c2400885b81c0a80685b81618c0489e00a0b40084f800)) (qS 61 s1c3p0 (qT 22 26 0x1d81e82b8b41000faf40802b43095b0900021c8008b015a1a02b85a00c1400304e00e130068480b01180103a0b60d81d8300e00b00282a0600801d81e1960680081202201004800))) (qS 63 (qS 60 (qT 21 28 0x8003c0042d42d0f80509e0d844014248020e4010b0008370021a8050b801058030280181380e0980d0480041b1c00b00505480026180100800701c03420016108090060301e0041c000) (qT 21 28 0x4803c5201f80316a1987c0784f090220061200909200c390122e803160018580482802413815098138482902100c0d00f05ca802c240110ae0702a0342b81618c091300282d0042a000)) (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 61 s1c3p0 (qT 21 26 0x3700f4b58447801f1e0200040e4020b0010370041a8010c40085a060280301381c0981a048014230220d8dc060e002c05015180080dc03c2b01a030090200303c00816000))))))))) (qT 22 25 0x1e83e8902002088800c2400909228c238018720062c001860012170018580241400904e02a1301384808c0d8500322a00b00782a1200805981a0760485180e00a00866000)) (qS 67 (qT 13 3 0x421910082c) (qS 85 (qS 80 (qT 20 24 0x380a0e00860a08a0a07601072010b00606e0306a0106001058060500604e0704c0d0480203a0983807034300200701a050141e8121c0060c80210000) (qT 16 10 0x80a030aa08380834101808141810180c08082806)) (qS 81 (qT 22 27 0x1300a21642aaa00860782281e07600c1c8030b00481b80906a00c180030580481401204e0541302704804e0d0980262400802601c0980580d8141ba0482c80e0820282e0060e200831800) (qT 21 27 0x2a02885011428076020390102c0300dc0c06a02030010160300a01804e0e0260d012010074378380701a0540c3800585402236010054078700340601437c092300184f0044e000))))))))))
private noncomputable def s1c3p5 : ugQ.Proof := (qT 20 21 0x3a0b3f407a3887c0607601072010b0060500604e0704c0d0482f838010363d0307002c0202a300203d01e0e01a0500c120043d800)
private noncomputable def s1c3p6 : ugQ.Proof := (qS 63 (qS 77 (qT 17 14 0x1e135007e2021120d1205c301c180b12050302478101c0612021500c1802) (qS 61 (qS 60 (qT 21 22 0x2e80f0190760143900a2c01e0a00f04e08c26082120480684d02e8c0162e8098f00402e81c1180d0ba0584302863812064061100186d00413000) (qS 64 (qS 74 (qS 66 (qS 70 (qT 15 11 0xa230c42407a3068c0b880e1016302820490030802) (qT 18 22 0x442303894a02030078881e85076021c808b00c140304e0e13068480c0db802c60088281c30068281642048280c1e008e000)) (qT 21 23 0x9221034129900803203c1b42680a0ec008720045800c1400609c0384c034240660d83c0640c8301c016068090300440c81e1c80d0240486d01c1600a)) (qS 66 (qS 37 (qT 12 2 0x84a82e) (qS 37 (qS 71 (qT 15 13 0x508e50946210c4a407a3068c0b880e10161024a0410030802) (qT 20 23 0x5c08e48080900786e07a01872018b0090500904e0a84c1384806036a802c0782a480220981c1e01a09816328122e00e2680a040061780227000)) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a894) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 21 22 0x88094218947803c4c81e8320ec028720145803c1401e09c1184c104240900d09a05d1802c3c0110ba070460342e81631c090320306d00413000) (qT 21 23 0x8212834128f00788f03d064268320ec028720145803c1401e09c1184c0e41a0f80ba300587802214c0e08c0685302c61012064070e8018680041a800))))))))) (qT 21 23 0x6a21034128f00788f03d064268320ec028720145803c1401e09c1184c104240720d07c05d1802c3c0110a60704603429816308090320387400c34002))) (qT 22 22 0x9a0200f00784c81e81907600a1c8028b003c1400f04e046130208480900d11802c1e00882e81c0a80602e81608605063812032030440060da00813000))) (qT 14 4 0x61ea07e210880a))) (qS 68 (qS 61 s1c3p0 (qS 77 (qT 14 10 0x426a07a222083820c081e204080c2022806) (qS 64 (qT 17 12 0x80400426940f42888041d0a0c0503c201a04070602850102806) (qT 21 19 0x4402005d11005076004390022c0060a00304e01c2601a120210683802c0c01006c0602002826812014060d00211800c1d802)))) (qS 66 (qS 77 (qT 16 8 0x909a2884083a2834302e28144810380c) (qS 62 (qS 61 s1c3p0 (qS 43 (qT 14 8 0x215a07a21f109a20c081e203880a) (qS 43 (qS 89 (qT 18 20 0xd02c9e856581f2109a101d80872022c030500c138384c1a120e032040bb802c020a980201c069080e240136800) s1c3p5) (qS 43 (qT 13 4 0x42b426901c80a) (qS 43 (qS 89 (qT 19 21 0x420b25f0ade81e9a03e03076010e4022c018280304e070981a120041b1e83070058040a8c0101e81e0e0340a030480236800) s1c3p5) (qS 43 (qT 12 2 0x85680a) (qS 43 (qS 89 (qT 19 22 0x210592d056f40f4d01f2f84d03076010e4022c018280304e070981a120041b1e83070058040a8c0101e81e0e034be038480236800) s1c3p5) (qS 43 (qT 12 2 0x85682e) (qS 43 (qS 30 (qT 19 22 0x2101e5a056f40f5841f0284d05076010e4022c018280304e070981a121641a1e8307005860080f40f0701a580280a038480236800) (qT 19 21 0x2e83cbe0ade81eb1c3e05076010e4022c018280304e070981a121781a1e8307005860080f40f0701a0501908020480278800)) (qS 43 (qS 64 (qT 22 22 0xd00200350561e81e8c709a0141d8008720022c00305000c1380384c01a120348361080c81e8300e00b01802007a0786f01a18e0381f00a02401036800) (qT 22 21 0x2f80801e81e86387c0141d8008720022c00305000c1380384c01a1202f03407a0c03802c0600801e81e1600602e81400a0304200802401078800)) (qS 43 (qS 31 (qT 19 22 0x2101f2e856f40f5841f0284d00872011600c14018270384c0d090b20d0f4185a02e700580a0a8c0101e81e0e0340a038480236800) (qT 12 2 0x83e856)) (qS 70 (qT 20 22 0x1508c030567a07a3407c8909a0307600872008b00304e0384c0684800836420321e8303802c0102a180201e81e0701a4480e0900436800) (qS 89 (qT 19 21 0x420b25f1180c15bd03d3407c060ec021c804580304e070981a120041b1e83070058040a8c0101e81e0e0340a030480236800) (qT 20 21 0x3a0b306056f407a3887c0607601072010b00604e0704c0d0482f838010363d0307002c0202a300203d01e0e01a0500c120043d800)))))))))))))) (qS 64 (qS 65 (qT 18 8 0x820b0080121f02884020e8203618068100a) (qS 71 (qS 31 (qS 61 (qT 14 8 0x81e908e21f08882070816204080c) (qS 37 (qT 12 2 0x84a82e) (qS 37 (qT 16 8 0x384a908e28822884083a2834302e4810) (qS 37 (qT 12 2 0x84a80c) (qS 37 (qT 12 2 0x84a882) (qS 37 (qT 12 2 0x84a800) (qS 37 (qT 12 2 0x84a884) (qS 37 (qT 12 2 0x84a806) (qS 37 (qT 12 2 0x84a83e) (qT 21 22 0x270956e07a6301f54c238d91046088400c390062c0120a00904e054260d00e8cd0685b8305401601e0a8900405b81e0a80d2a6040920181b004)))))))))) (qT 12 2 0x83e882)) (qS 61 s1c3p0 (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qS 31 (qT 19 21 0x3c03e5c089b81e8c04000872011600c14018270384c0d090080d8dc183802c0505460080dc0f0a01a030240a0303c0205800) (qT 12 2 0x83e882)))))))) (qS 67 (qT 13 3 0x421910082c) (qS 80 (qT 20 19 0x400a0e00860a07601072010b0060500604e0704c0d0480283a0803807034300200801a060141e812160060c8020f000) (qS 81 (qT 22 22 0x5d0289500a08c02181907600a1c8028b003c1400f04e046130208480900d0ba0261e00802e81c0a80602e81608605063812032030440060da00813000) (qS 83 (qT 21 23 0x16829a401441e0760183900c2c0240a01204e0a82609c1202c074198381481a0900c2a0058900221200f0a80684c02849812168080400302700419000) (qT 19 20 0x2414c281d80839010b00c0a01813838260d04802074260e0081a7002c6004038068f4090900e0c01470018640115000)))))))) (qS 75 (qT 18 19 0x1d09680211e888141d80872022c030500c138384c1a1216838020d0202ee00b180201c068280c600189004) (qS 65 (qS 64 (qS 77 (qT 13 4 0x84d225902080c) (qT 21 20 0x284d56020028104240963c44207a220010e4008b00182800c13807098068480b01b0e00b005054180201900d00a0388401009004)) (qS 67 (qT 13 3 0x421910082c) (qS 81 (qT 20 21 0x300a2e0086100840a07601072010b0060500604e0704c0d0480a8380603418026300200601c0601605014218120500c2c0060f802) (qT 20 22 0x480a22a0841407602072020b00c0500c04e0e04c1a0480203a208380203409030e002c240223c0200901e1c01a388120600c5c00614802)))) (qS 70 (qT 15 8 0x9118a20841d2834605c40294042806) (qS 64 (qS 79 (qT 21 19 0xa027ab01002688c3c44207a220010e4008b00182800c13807098068480b01b0e00b02d054180201900d00a0308401009004) (qS 71 (qT 20 20 0x9c08e5f09efe0845b88801872018b0090500904e0a84c138481583a29834a802c28028480201501a4e0102a80cc60081b004) (qS 34 (qT 12 2 0x84482e) (qS 34 (qT 15 3 0x2112040081a) (qS 34 (qT 13 4 0x422423901c80a) (qT 19 20 0x1d08814238184f4008421110021c80458030500609c0e13034240083670058040a8c0100701a0e0240a039300402004)))))) (qS 67 (qT 13 3 0x421910082c) (qT 21 19 0x480218621042b0840183900c2c0240a01204e0a82609c1201f07425034080193000b01e054900200c00d16e0481c01025802)))))))))
private noncomputable def shared1Cert3 : ugQ.Proof := (qS 57 (qS 59 (qT 13 3 0x41d9054814) (qS 69 s1c3p4 (qS 67 (qS 90 (qS 71 (qT 15 12 0x411c22d2045206c20d021684230814202040304040806) (qT 21 25 0x2308e06c5a600218d41140a076008390042c0680d81a06806c2d0181400c09c0704c0682403a1181906c0a032980160c00804c0341e81208c0700e0281900415000)) (qS 78 (qS 60 (qT 21 27 0x5701e09e1380508a0c83b00a1c84f178028b00a8310541681e0a00f04e08c260821202f08c22034234174600b15c04c7802015c0e08c0685702c34814310090280307c00c35002) (qT 22 28 0x1801e0c509cf002192808a0281d80107218a2f0010b024c1b04986815a1885685a0181400604e01c1300d04815e1181e8360300c25002c0c00880c01e128068370140620480400c08802006802)) (qS 31 (qS 50 (qT 14 4 0x219208a41b0868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 21 25 0x178640501f0dc2730010cb008a008390042c0ae0d82b8680443106e170110b4060500302701c1301a090098460641b4c00b00a054300201300d07a048190041a000) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 22 23 0x918640c80f80a08a0141c8050b000a1880285a0781401e04e08c1304104801e1180803a05a0d8db02e8c00b01902a3c00804601a2620480400c0fa00882000) (qT 12 2 0x8648b5)))))) (qS 50 (qT 14 4 0x219208a41b0868) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 21 25 0x2086404c1f1742700216b80086580450041c8021605706c15c340ba170020b0060500302701c1301a0900c836050194c00b00a054300201300d07a0481900423800) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 20 24 0x580641083e02072020b00206e0106a008620085a0c0500c04e0e04c1a0480284619036140328002ee002c0a02a600201c01a3d0121c00c1900244800) (qT 12 2 0x8648b5))))))))) (qS 80 (qT 23 24 0x3401415002181e03b00607200c1600181b8018350018620030b40901401202702a04c09c09001e1180601d03403804a0684800801a00d02081416e0242500182580105d800) (qS 78 (qS 81 (qT 23 28 0x580144274271280504600860640ec0141c82745e0050b000a0dc00a1a81443102885a03c0a00781381182604104805b08c1160d0b00130f00200b00381280602c00b0690141890240500303f00306a802) (qT 19 28 0x4014564270503b0107259178042c008370086a2d0c45a16830280604e0e09834120bc23120380106c100c38016100224004010078700d150143902410031b0030a802)) (qS 81 (qT 23 28 0x580144064271280504600860640ec0141c80285800506e0050d40141800642e00505803c0a00781381182604104808b0685800987801005801c0940301600581dc0a0c481200f0181f80183540102d800) (qS 74 (qS 83 (qS 51 (qT 14 4 0x219a08a41b0868) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 19 28 0x270cc802980c4a600a202138281d80839010b0020dc021a8042e060500c09c1c1306824010463c070020d860187002c6004430078700d188122002158018340116800) (qS 51 (qT 24 27 0x1890660c78943d00a2ac00a01c00860020720020b000206e00106a00086200085a00c05000c04e00e04c01a0480028460d003607a03000a02a18802406002207a01e15801800800c108008024004368800) (qS 91 (qT 20 28 0x400b70206602094400a20a09c1407602072020b00206e0106a0505c020580c0500c04e0e04c1a0480183a1f8380203408030e002c600220801e1c01a390125a006150022c000) (qT 22 29 0x1880b6008199c80a6f402880a09c0501d8020720082c00206e0041a80505c0081600c0500301380e04c0681200583a2fa0e00a0341e80c0e002c1800887a01e07006806014390040dc00c7c801824004))))))) (qS 84 (qT 22 28 0xf002a0940a607e250600a20042700a0760041c8008ba0042c00106e0021a8060500181380704c0341200104607a0d8220320300c25002c0c00880c01e128068188121280382400a01a00834800) (qT 22 24 0x8002a00609c0f01d8060720182c00606e00c1a80305c0901402404e0a81304e0480181180a83a0e20e0220346800b1200200d00681c0142dc048a600612c00862000))) (qS 83 (qT 21 29 0x600a611c4a4802881e1381e0760183900c2c0060dc0186a0183001e170060b012050090270541304e0901583a0cc1c0a60d0480615002c48011090078540344981218008026030270041b800) (qS 73 (qS 95 (qS 50 (qT 13 5 0x86484942990bc80e) (qS 50 (qT 12 2 0x86482e) (qS 50 (qT 12 3 0x8648bf85c) (qS 50 (qT 12 2 0x86480a) (qS 50 (qT 22 28 0x128190348bf1a4248600a2940280e00860041c8010b00041b80086a06a1881a85a0181400604e01c1300d04806e1181e8360300c00502a0c00880c01e128060188120100302200801a0083c000) (qT 19 26 0xb432288bfb212440298d04a0107202160041b804350405e2d0b41814030270704c1a0905e118601c00836e0058140a980100e01a3d0242003930030c802)))))) (qS 51 (qT 13 5 0x86684942990bc80e) (qS 51 (qT 12 2 0x86682e) (qS 51 (qT 12 2 0x86680c) (qS 51 (qT 12 3 0x8668be85e) (qS 51 (qT 22 28 0x1281986909218028a500a0380218010720d22f0010b00041b80086a06a1881a85a0181400604e01c1300d04806e1181e8360300c00502a0c00880c01e128060188120100302200801a00886000) (qS 84 (qT 22 29 0x2b00a80242f847092184298600a20041c8010b00041b80086a0481882c85e048168060500181380704c034120130460220e0160360300c1c802c0140a8300220300783901a0620483080e01a0081a000) (qT 22 25 0x3000a80241983b8be1de2502d09c0241c8090b00241b80486a094178090580d81403604e0fc130750480920e8168381720d27002c0b40a9b0020138069128121c200872800)))))))) (qS 84 (qT 21 28 0xd80540142486214c600a2008390042c0020dc0086a0083000a170020b0060500302701c1301a0900583a0181b0880c8180614802c028150c00881803c2901a0c4090620380d0041a000) (qT 22 25 0x3000a80b42484a8941681d80907205a2e8090b00241b80486a024180090580d81403604e0fc130750480920e8168381720d27002c6c00804e01a44a0482500a1c200872800))))))))))) (qS 59 (qT 13 3 0x41d9054814) s1c3p6))
private theorem shared1Check3 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)*e≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f10L:(-1)*a≤0) (f11L:(-1)*z≤0) (f12L:(8)*dq1+(-1)*g≤0) (f13L:(-8)*dq1+g≤0) (f14L:k+(-1)*r+(-4)*u+w+z≤0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f16L:(-1)+(-1)*D≤0) (f17L:(-1)*D+(2)*dq2+(-1)*u≤0) (f18L:(2)*dq2+(-1)*u≤0) (f19L:(-1)+(-2)*dq2+u≤0) (f20L:(-1)*a+(2)*dq3≤0) (f21L:(-1)+a+(-2)*dq3≤0) (f23L:(-1)+dq1+(-2)*dq4≤0) (f24L:(8)+(-1)*g≤0) (f25L:z≤0) (f26L:(-1)*e+v≤0) (f27L:a+(2)*g+(-1)*r+(-1)*w≤0) (f28L:(-1)*a+(-2)*g+r+w≤0) (f29L:(-1)*i+(-2)*r+(4)*v+w≤0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0) (f31L:v≤0 ∨ (1)+(-1)*a≤0) (f32L:v≤0 ∨ (-1)+a≤0) (f33L:(4)*dq5+(-1)*e+u≤0) (f34L:(-3)+(-4)*dq5+e+(-1)*u≤0) (f35L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f36L:(-1)*M+(-1)*i≤0) (f37L:(-1)*cr≤0) (f38L:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (f39L:(-1)*mark≤0) (f40L:(-1)*pure≤0) (f41L:(-1)*out≤0) (f42L:b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0) (f43L:(1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0) (f44L:(-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0) (f45L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f46L:M+a+(-2)*fer+(-1)*sy≤0) (f47L:(2)*dq6+e+(-1)*fer≤0) (f48L:(-2)*dq6+(-1)*e+fer≤0) (f50L:(-1)*sy≤0) (f51L:(-1)+sy≤0) (f52L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f53L:(-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0) (f54L:(2)*dq7+fer+(-1)*r≤0) (f55L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f56L:(-1)*dq7+(2)*dq8≤0) (f57L:(-1)+dq7+(-2)*dq8≤0) (f58L:(-1)+M+(-2)*dq9+(-1)*w≤0) (f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f60L:(-1)*ch+(2)*dq9+w≤0) (f65L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f66L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f67L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f68L:(-11)+w≤0 ∨ (12)+(-1)*w≤0) (f71L:(-1)+dq5+u≤0 ∨ (2)+(-1)*dq5+(-1)*u≤0) (f73L:(-1)+dq1≤0 ∨ (2)+(-1)*dq1≤0) (f74L:(-2)+a≤0 ∨ (3)+(-1)*a≤0) (f75L:i≤0 ∨ (1)+(-1)*i≤0) (f76L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f79L:(-5)+k≤0 ∨ (6)+(-1)*k≤0) (f81L:(-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0) (f83L:(-6)+r≤0 ∨ (7)+(-1)*r≤0) (f84L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f86L:dq8≤0 ∨ (1)+(-1)*dq8≤0) (f88L:dq6≤0 ∨ (1)+(-1)*dq6≤0) (f89L:a≤0 ∨ (1)+(-1)*a≤0) (f90L:(-5)+r≤0 ∨ (6)+(-1)*r≤0) (f91L:b≤0 ∨ (1)+(-1)*b≤0) (f92L:(-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0) (f93L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f94L:(-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0) (f95L:(-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0) (f96L:(-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0) (f97L:(-16)+r≤0 ∨ (17)+(-1)*r≤0) (f101L:(-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0) (f102L:(-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0) (f103L:(-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0) (gecaseL:(1)+(-1)*g≤0) (rnonL:(-1)*r≤0) (badL:(1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq4+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0) (vBitsL:v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) (dq7RemL:(2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0) (dq8RemL:(-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) shared1Table3 shared1Cert3 ⟨⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨f3L,⟨f4L,f5L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,⟨f13L,f14L⟩⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f20L⟩⟩,⟨f21L,⟨f23L,f24L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25L,⟨f26L,f27L⟩⟩,⟨f28L,⟨f29L,f30L⟩⟩⟩,⟨⟨f31L,⟨f32L,f33L⟩⟩,⟨f34L,⟨f35L,f36L⟩⟩⟩⟩,⟨⟨⟨f37L,⟨f38L,f39L⟩⟩,⟨f40L,⟨f41L,f42L⟩⟩⟩,⟨⟨f43L,⟨f44L,f45L⟩⟩,⟨⟨f46L,f47L⟩,⟨f48L,f50L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f51L,⟨f52L,f53L⟩⟩,⟨f54L,⟨f55L,f56L⟩⟩⟩,⟨⟨f57L,⟨f58L,f59L⟩⟩,⟨f60L,⟨f65L,f66L⟩⟩⟩⟩,⟨⟨⟨f67L,⟨f68L,f71L⟩⟩,⟨f73L,⟨f74L,f75L⟩⟩⟩,⟨⟨f76L,⟨f79L,f81L⟩⟩,⟨f83L,⟨f84L,f86L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f88L,⟨f89L,f90L⟩⟩,⟨f91L,⟨f92L,f93L⟩⟩⟩,⟨⟨f94L,⟨f95L,f96L⟩⟩,⟨f97L,⟨f101L,f102L⟩⟩⟩⟩,⟨⟨⟨f103L,⟨gecaseL,rnonL⟩⟩,⟨badL,⟨vBitsL,syBitsL⟩⟩⟩,⟨⟨dq2RemL,⟨dq3RemL,dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,dq8RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem e8SharedRate1
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*D)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*cr+(7)*mark+(6)*pure+(6)*out+(1)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*e≤0 := by clear * - en;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : (-1)*r≤0 := by clear * - rn;omega
  have f10L : (-1)*i+(-1)*k≤0 := by clear * - ki;omega
  have f11L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f12L : (-1)*a≤0 := by clear * - an;omega
  have f14L : (8)*dq1+(-1)*z≤0 := by clear * - zd;omega
  have f15L : (-8)*dq1+z≤0 := by clear * - zd;omega
  have f16L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f17L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f18L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f19L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f21L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f23L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f26L : (-15)+(-16)*dq5+g≤0 := by clear * - ;omega
  have f27L : (-1)*g≤0 := by clear * - g0;omega
  have f28L : g≤0 := by clear * - g0;omega
  have f29L : (-1)*i+(-1)*r+w≤0 := by clear * - wi;omega
  have f32L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f36L : (-1)*out≤0 := by clear * - outn;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f48L : (-1)+M+(-2)*dq10+(-1)*w≤0 := by clear * - ;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have f52L : (1)+dq0≤0 ∨ (-1)*dq0≤0 := by clear * - ;omega
  have f54L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f57L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have f62L : (-1)+k≤0 ∨ (2)+(-1)*k≤0 := by clear * - ;omega
  have f70L : (2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0 := by clear * - ;omega
  have f72L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f73L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f74L : (1)+dq7≤0 ∨ (-1)*dq7≤0 := by clear * - ;omega
  have f77L : k≤0 ∨ (1)+(-1)*k≤0 := by clear * - ;omega
  have f84L : (-2)+dq0+e≤0 ∨ (3)+(-1)*dq0+(-1)*e≤0 := by clear * - ;omega
  have f86L : dq0≤0 ∨ (1)+(-1)*dq0≤0 := by clear * - ;omega
  have f92L : dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0 := by clear * - ;omega
  have f95L : dq3≤0 ∨ (1)+(-1)*dq3≤0 := by clear * - ;omega
  have f97L : (1)+dq10≤0 ∨ (-1)*dq10≤0 := by clear * - ;omega
  have f99L : (-2)+k≤0 ∨ (3)+(-1)*k≤0 := by clear * - ;omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-26)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq10RemL : (-1)*M+(2)*dq10+w≤0 ∧ M+(-2)*dq10+(-1)*w≤0 ∨ (1)+(-1)*M+(2)*dq10+w≤0 ∧ (-1)+M+(-2)*dq10+(-1)*w≤0 := by
   clear * -
   unfold dq10
   omega
  exact @shared1Check0 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f21L f23L f26L f27L f28L f29L f32L f33L f34L f35L f36L f37L f38L f39L f40L f42L f43L f48L f49L f52L f54L f57L f62L f70L f72L f73L f74L f77L f84L f86L f92L f95L f97L f99L badL bBitsL rBitsL dq2RemL dq3RemL dq7LoL dq7HiL dq7RemL dq10RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)+e≤0 := by clear * - eu;omega
  have f6L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f7L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f8L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f9L : (-1)*a≤0 := by clear * - an;omega
  have f10L : (-1)*z≤0 := by clear * - zn;omega
  have f11L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f12L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f13L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f14L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f15L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f16L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f17L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f18L : (4)*dq4+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-3)+(-4)*dq4+u≤0 := by clear * - ;omega
  have f20L : (-1)+dq1+(-2)*dq5≤0 := by clear * - gd;omega
  have f21L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f22L : z≤0 := by clear * - zz;omega
  have f23L : (-1)*e+v≤0 := by
   clear * - f23
   omega -splitDisjunctions
  have f24L : g+(-1)*r≤0 := by clear * - far;omega
  have f25L : (-1)*i+(-2)*r+w≤0 := by clear * - far;omega
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f27L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f31L : (-1)*out≤0 := by clear * - outn;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f43L : (-1)+M+(-2)*dq9+(-1)*w≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f45L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have f49L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f50L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f51L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f53L : (-1)+u≤0 ∨ (2)+(-1)*u≤0 := by clear * - ;omega
  have f54L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f55L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f57L : (-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0 := by clear * - ;omega
  have f58L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f59L : (-9)+k≤0 ∨ (10)+(-1)*k≤0 := by clear * - ;omega
  have f60L : (-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0 := by clear * - ;omega
  have f62L : (-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0 := by clear * - ;omega
  have f63L : (-12)+w≤0 ∨ (13)+(-1)*w≤0 := by clear * - ;omega
  have f64L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f65L : dq5≤0 ∨ (1)+(-1)*dq5≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have enonL : (-1)*e≤0 := by
   clear * - enon
   omega -splitDisjunctions
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq3LoL : (-1)*a+(2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8LoL : (-1)*dq7+(2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  have dq8RemL : (-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  exact @shared1Check1 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f33L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f49L f50L f51L f53L f54L f55L f57L f58L f59L f60L f62L f63L f64L f65L gecaseL enonL cPaidL badL iBitsL bBitsL syBitsL dq3LoL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8LoL dq8RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have gecase: 0<g := by omega
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : (-1)*v≤0 := by clear * - vn;omega
  have f3L : (-1)+i+v≤0 := by clear * - iv;omega
  have f4L : (-1)+e≤0 := by clear * - eu;omega
  have f5L : (-1)*r≤0 := by clear * - rn;omega
  have f6L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f7L : (-1)*a≤0 := by clear * - an;omega
  have f8L : (-1)*z≤0 := by clear * - zn;omega
  have f9L : (8)*dq0+(-1)*g≤0 := by clear * - gd;omega
  have f10L : (-8)*dq0+g≤0 := by clear * - gd;omega
  have f11L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f12L : (-1)+a+(-2)*dq1≤0 := by clear * - ;omega
  have f13L : (-1)+(-2)*dq2+n≤0 := by clear * - ;omega
  have f14L : (-1)+dq0+(-2)*dq3≤0 := by clear * - gd;omega
  have f15L : (1)+(-1)*dq0≤0 := by clear * - ge gd;omega
  have f16L : u≤0 := by clear * - near;omega
  have f17L : a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0 := by clear * - near;omega
  have f18L : (-1)*D+(2)*dq2≤0 := by clear * - near;omega
  have f19L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f23L : (-1)*out≤0 := by clear * - outn;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f26L : (-2)*dq4+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f28L : (-1)+M+(-2)*dq5+(-1)*w≤0 := by clear * - ;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have f31L : (1)+dq1≤0 ∨ (-1)*dq1≤0 := by clear * - ;omega
  have f32L : (1)+dq4≤0 ∨ (-1)*dq4≤0 := by clear * - ;omega
  have f33L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f35L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq1+(224)*dq3+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have dq1LoL : (-1)*a+(2)*dq1≤0 := by
   clear * -
   unfold dq1
   omega
  have dq1RemL : (-1)*a+(2)*dq1≤0 ∧ a+(-2)*dq1≤0 ∨ (1)+(-1)*a+(2)*dq1≤0 ∧ (-1)+a+(-2)*dq1≤0 := by
   clear * -
   unfold dq1
   omega
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  have dq4RemL : (2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact @shared1Check2 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f31L f32L f33L f35L gecaseL cPaidL badL iBitsL dq1LoL dq1RemL dq4HiL dq4RemL
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  have rnon: 0≤r := rn
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*e≤0 := by clear * - en;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f10L : (-1)*a≤0 := by clear * - an;omega
  have f11L : (-1)*z≤0 := by clear * - zn;omega
  have f12L : (8)*dq1+(-1)*g≤0 := by clear * - gd;omega
  have f13L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f14L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f15L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f16L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f17L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f18L : (2)*dq2+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f20L : (-1)*a+(2)*dq3≤0 := by clear * - ;omega
  have f21L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+dq1+(-2)*dq4≤0 := by clear * - gd;omega
  have f24L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f25L : z≤0 := by clear * - zz;omega
  have f26L : (-1)*e+v≤0 := by
   clear * - f26
   omega -splitDisjunctions
  have f27L : a+(2)*g+(-1)*r+(-1)*w≤0 := by clear * - high;omega
  have f28L : (-1)*a+(-2)*g+r+w≤0 := by clear * - high;omega
  have f29L : (-1)*i+(-2)*r+(4)*v+w≤0 := by clear * - high;omega
  have f30L : (-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0 := by clear * - high;omega
  have f31L : v≤0 ∨ (1)+(-1)*a≤0 := by clear * - high ii iv vn;omega
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f33L : (4)*dq5+(-1)*e+u≤0 := by clear * - ;omega
  have f34L : (-3)+(-4)*dq5+e+(-1)*u≤0 := by clear * - ;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f36L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f41L : (-1)*out≤0 := by clear * - outn;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f44L : (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0 := by
   rcases f44 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side10; omega -splitDisjunctions)))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f58L : (-1)+M+(-2)*dq9+(-1)*w≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f60L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have f65L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f66L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f67L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f68L : (-11)+w≤0 ∨ (12)+(-1)*w≤0 := by clear * - ;omega
  have f71L : (-1)+dq5+u≤0 ∨ (2)+(-1)*dq5+(-1)*u≤0 := by clear * - ;omega
  have f73L : (-1)+dq1≤0 ∨ (2)+(-1)*dq1≤0 := by clear * - ;omega
  have f74L : (-2)+a≤0 ∨ (3)+(-1)*a≤0 := by clear * - ;omega
  have f75L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f76L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f79L : (-5)+k≤0 ∨ (6)+(-1)*k≤0 := by clear * - ;omega
  have f81L : (-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0 := by clear * - ;omega
  have f83L : (-6)+r≤0 ∨ (7)+(-1)*r≤0 := by clear * - ;omega
  have f84L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f86L : dq8≤0 ∨ (1)+(-1)*dq8≤0 := by clear * - ;omega
  have f88L : dq6≤0 ∨ (1)+(-1)*dq6≤0 := by clear * - ;omega
  have f89L : a≤0 ∨ (1)+(-1)*a≤0 := by clear * - ;omega
  have f90L : (-5)+r≤0 ∨ (6)+(-1)*r≤0 := by clear * - ;omega
  have f91L : b≤0 ∨ (1)+(-1)*b≤0 := by clear * - ;omega
  have f92L : (-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0 := by clear * - ;omega
  have f93L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f94L : (-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0 := by clear * - ;omega
  have f95L : (-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0 := by clear * - ;omega
  have f96L : (-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0 := by clear * - ;omega
  have f97L : (-16)+r≤0 ∨ (17)+(-1)*r≤0 := by clear * - ;omega
  have f101L : (-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0 := by clear * - ;omega
  have f102L : (-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0 := by clear * - ;omega
  have f103L : (-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have rnonL : (-1)*r≤0 := by
   clear * - rnon
   omega -splitDisjunctions
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq4+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have vBitsL : v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0 := by
   clear * - ii bi bn vn iv
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8RemL : (-1)*dq7+(2)*dq8≤0 ∧ dq7+(-2)*dq8≤0 ∨ (1)+(-1)*dq7+(2)*dq8≤0 ∧ (-1)+dq7+(-2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  exact @shared1Check3 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f33L f34L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f46L f47L f48L f50L f51L f52L f53L f54L f55L f56L f57L f58L f59L f60L f65L f66L f67L f68L f71L f73L f74L f75L f76L f79L f81L f83L f84L f86L f88L f89L f90L f91L f92L f93L f94L f95L f96L f97L f101L f102L f103L gecaseL rnonL badL vBitsL syBitsL dq2RemL dq3RemL dq6LoL dq6HiL dq6RemL dq7RemL dq8RemL

private def sharedFinalTable0 : Lean.RArray ugQ.Formula := (qR 30 (qR 15 (qR 7 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 5 (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))) (qR 6 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0)))))) (qR 11 (qR 9 (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0)))) (qR 10 (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))) (qR 13 (qR 12 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0)))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))))) (qR 22 (qR 18 (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))))) (qR 20 (qR 19 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0)))))) (qR 26 (qR 24 (qR 23 (qF (qL (qM (-1) (qV 7)) (qN 0))) (qF (qL (qV 7) (qN 0)))) (qR 25 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0))) (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))))) (qR 28 (qR 27 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0)))) (qR 29 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qM (-1) (qV 20)) (qN 0)))))))) (qR 45 (qR 37 (qR 33 (qR 31 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qR 32 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))))) (qR 35 (qR 34 (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0)))) (qR 36 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 31))) (qM (-1) (qV 6))) (qN 0)))))) (qR 41 (qR 39 (qR 38 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 31))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0))))) (qR 40 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))))) (qR 43 (qR 42 (qF (qD (qL (qA (qN (-1)) (qV 3)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qN (2)) (qV 31)) (qN 0)) (qL (qA (qN (-1)) (qM (-1) (qV 31))) (qN 0))))) (qR 44 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))))) (qR 53 (qR 49 (qR 47 (qR 46 (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 3)) (qN 0)) (qL (qM (-1) (qV 3)) (qN 0))))) (qR 48 (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 12)) (qN 0)) (qL (qM (-1) (qV 12)) (qN 0)))))) (qR 51 (qR 50 (qF (qD (qL (qA (qN (-3)) (qV 4)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))))) (qR 52 (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0)))) (qF (qD (qL (qV 24) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 24))) (qN 0))))))) (qR 57 (qR 55 (qR 54 (qF (qD (qL (qA (qN (1)) (qV 31)) (qN 0)) (qL (qM (-1) (qV 31)) (qN 0)))) (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (886197960) (qV 12))) (qM (-153185516) (qV 1))) (qM (29009481) (qV 16))) (qM (373373934) (qV 17))) (qM (170960000) (qV 24))) (qM (4225927008) (qV 26))) (qM (-163895825) (qV 5))) (qM (-221549490) (qV 7))) (qM (2405928125) (qV 0))) (qM (1130744506) (qV 3))) (qM (153185516) (qV 18))) (qM (187600720) (qV 20))) (qM (199762774) (qV 19))) (qM (596444673) (qV 4))) (qM (-2199133944) (qV 2))) (qM (-843997431) (qV 6))) (qN 0)))) (qR 56 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0)))))) (qR 59 (qR 58 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)))) (qR 60 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))))))))))
private noncomputable def sharedFinalCert0 : ugQ.Proof := (qS 39 (qT 13 3 0x4139050816) (qS 51 (qS 40 (qT 16 3 0x8050082c082a) (qS 45 (qT 43 26 0x2eaa6bab02d7df143b005069a49d900cc1461490013975535d583b0000000086c01baa64909403754c92120baa9aeac23175535d583e0b2e8f5007417d046ac0e02485b3b01b0b209df7034306511f406448d4b24a0c034d24ec8171a6927640220d3493b203c1a692764068baa9aeac0b0d8c4dc20140c57408e0201389b4220285ac6c3a00408fb974c002) (qS 42 (qT 44 26 0x18ae811c0541389b42205afbe2876005069a49d90066006bca6f04e0000000106c01baa64904a0e11e6d704804e26d0884409c4da1104004e26d0883c0b2e8f5003a0be8235603809216cec03616413bee034092f79ce83230c199b30300d3493b202e04e26d0882834d24ec80220d3493b201e0d3493b201a1b189b8401416b1b0e800811f72e980021ade5797800) (qS 50 (qS 56 (qS 47 (qS 38 (qT 13 4 0x826204101c80a) (qS 53 (qT 45 27 0xda5c8bf41a80715ee120bc264d73be07000d794de0320a30a480016bef8a1d800a0d3493b200660000000103600dd532481283d81bc210900a30a4800440a30a480020028c292000f02cba3d4007417d046ac03809216cec01b0b209df700d029207321064625ac8440300d3493b2017028c292000a0d3493b200441a69276401e0d3493b200d0dfdaca3205001af29bc01c25b3d8b4802) (qT 44 22 0x3754c9206a1389b42204c1b6e075505efbe2876005069a49d900660a30a48004e0000000106c01baa64904a0b2e8f5003a0be8235603809216cec03616413bee03414f8af318300d3493b202e34d24ec80220d3493b201e0d3493b201a28cf9f2e8141204107081009c4da1100c202a5dc20061fae3242802))) (qT 43 27 0x6c626e1017a0c507be0380ec15af606406ea99240b5f7c50ec0141a692764033035dabf704e000000010d803754c9212806ea99242400dd532484403754c9208003754c920f02cba3d401d05f411ab03809216cec06c2c8277dc0d0fe0bd2a418069a49d902e01baa64905069a49d9008834d24ec80f069a49d901a0ec15af601c2a21d0ea0282485b3b00223619594000)) (qT 13 4 0x438419101c80a)) (qT 43 23 0x38479b5c1900dd532482a7df143b005069a49d900cc14614900138113433183a0000000086c01baa649094089a198c1082cba3d401d05f411ab03809216cec06c2c8277dc0d08abecb7018069a49d902e34d24ec80441a69276407834d24ec80d0d8c4dc20140e11e6d70182d6361d002047dcba6001190fdc1e800))))) (qS 40 (qT 16 3 0x8050082c082a) (qT 43 22 0x3ef8a1d8028462564e40660a30a48009c000000021b006ea99242500dd53248480b2e8f5007417d046ac0e02485b3b01b0b209df703401baa6490641a6927640b918959390121a692764020118959390382312b27206083141ef80a09b28a3b8121203acc80201389b4220285e8e6b48010bfc5d61800))))
private theorem sharedFinalCheck0 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:(-1)*r≤0) (f10L:(-1)*i+(-1)*k≤0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f12L:(-1)*a≤0) (f14L:(8)*dq1+(-1)*z≤0) (f15L:(-8)*dq1+z≤0) (f16L:k+(-1)*r+(-4)*u+w+z≤0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f18L:(-1)+(-1)*D≤0) (f19L:(-1)*D+(2)*dq2+(-1)*u≤0) (f21L:(-1)+(-2)*dq2+u≤0) (f22L:(-1)*a+(2)*dq3≤0) (f23L:(-1)+a+(-2)*dq3≤0) (f26L:(-15)+(-16)*dq5+g≤0) (f27L:(-1)*g≤0) (f28L:g≤0) (f29L:(-1)*i+(-1)*r+w≤0) (f32L:(-1)*M+(-1)*i≤0) (f33L:(-1)*cr≤0) (f34L:(-1)*mark≤0) (f35L:(-1)*pure≤0) (f36L:(-1)*out≤0) (f37L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f38L:M+a+(-2)*fer+(-1)*sy≤0) (f39L:(2)*dq7+e+(-1)*fer≤0) (f40L:(-2)*dq7+(-1)*e+fer≤0) (f42L:(-1)*sy≤0) (f43L:(-1)+sy≤0) (f48L:(-1)+M+(-2)*dq10+(-1)*w≤0) (f49L:(-1)*ch+(2)*dq10+w≤0) (f52L:(1)+dq0≤0 ∨ (-1)*dq0≤0) (f54L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f57L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (f62L:(-1)+k≤0 ∨ (2)+(-1)*k≤0) (f70L:(2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0) (f72L:v≤0 ∨ (1)+(-1)*v≤0) (f73L:i≤0 ∨ (1)+(-1)*i≤0) (f74L:(1)+dq7≤0 ∨ (-1)*dq7≤0) (f75L:(1)+k≤0 ∨ (-1)*k≤0) (f77L:k≤0 ∨ (1)+(-1)*k≤0) (f81L:(1)+D≤0 ∨ (-1)*D≤0) (f82L:(-3)+r≤0 ∨ (4)+(-1)*r≤0) (f86L:dq0≤0 ∨ (1)+(-1)*dq0≤0) (f92L:dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0) (f95L:dq3≤0 ∨ (1)+(-1)*dq3≤0) (f97L:(1)+dq10≤0 ∨ (-1)*dq10≤0) (badL:(1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (rBitsL:v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq7LoL:(2)*dq7+(-1)*fer≤0) (dq7HiL:(-1)+(-2)*dq7+fer≤0) (dq7RemL:(2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) sharedFinalTable0 sharedFinalCert0 ⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨⟨f3L,f4L⟩,⟨f6L,f7L⟩⟩⟩,⟨⟨⟨f8L,f9L⟩,⟨f10L,f11L⟩⟩,⟨⟨f12L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨f17L,⟨f18L,f19L⟩⟩,⟨⟨f21L,f22L⟩,⟨f23L,f26L⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,f32L⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,f36L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f37L,⟨f38L,f39L⟩⟩,⟨⟨f40L,f42L⟩,⟨f43L,f48L⟩⟩⟩,⟨⟨⟨f49L,f52L⟩,⟨f54L,f57L⟩⟩,⟨⟨f62L,f70L⟩,⟨f72L,f73L⟩⟩⟩⟩,⟨⟨⟨⟨f74L,f75L⟩,⟨f77L,f81L⟩⟩,⟨⟨f82L,f86L⟩,⟨f92L,f95L⟩⟩⟩,⟨⟨⟨f97L,badL⟩,⟨bBitsL,rBitsL⟩⟩,⟨⟨dq2RemL,dq7LoL⟩,⟨dq7HiL,dq7RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def sharedFinalTable1 : Lean.RArray ugQ.Formula := (qR 38 (qR 19 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 14 (qR 11 (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))) (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qR 13 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))))) (qR 16 (qR 15 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))) (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qR 18 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0)))))))) (qR 28 (qR 23 (qR 21 (qR 20 (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0)))) (qR 22 (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qV 9) (qN 0))))) (qR 25 (qR 24 (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0))) (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0)))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qR 27 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))))))) (qR 33 (qR 30 (qR 29 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0)))) (qR 31 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qR 32 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0)))))) (qR 35 (qR 34 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 36 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 37 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qM (-1) (qV 15)) (qN 0))))))))) (qR 57 (qR 47 (qR 42 (qR 40 (qR 39 (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))) (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0))))))))) (qR 41 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))))) (qR 44 (qR 43 (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0))) (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0))))) (qR 45 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qR 46 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))))))) (qR 52 (qR 49 (qR 48 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))) (qR 50 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qR 51 (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))))) (qR 54 (qR 53 (qF (qD (qL (qA (qN (-9)) (qV 3)) (qN 0)) (qL (qA (qN (10)) (qM (-1) (qV 3))) (qN 0)))) (qF (qD (qL (qA (qA (qN (-2)) (qM (-1) (qV 25))) (qV 10)) (qN 0)) (qL (qA (qA (qN (3)) (qV 25)) (qM (-1) (qV 10))) (qN 0))))) (qR 55 (qF (qD (qL (qA (qN (1)) (qV 12)) (qN 0)) (qL (qM (-1) (qV 12)) (qN 0)))) (qR 56 (qF (qD (qL (qA (qA (qA (qA (qN (-1)) (qM (-1) (qV 27))) (qV 29)) (qM (-1) (qV 5))) (qV 13)) (qN 0)) (qL (qA (qA (qA (qA (qN (2)) (qV 27)) (qM (-1) (qV 29))) (qV 5)) (qM (-1) (qV 13))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))))))) (qR 67 (qR 62 (qR 59 (qR 58 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0))))) (qR 60 (qF (qD (qL (qV 5) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))) (qR 61 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0)))))) (qR 64 (qR 63 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0)))))))))))) (qR 65 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (886197960) (qV 12))) (qM (-153185516) (qV 1))) (qM (29009481) (qV 16))) (qM (373373934) (qV 17))) (qM (170960000) (qV 24))) (qM (4225927008) (qV 26))) (qM (-163895825) (qV 5))) (qM (-221549490) (qV 7))) (qM (2405928125) (qV 0))) (qM (1130744506) (qV 3))) (qM (153185516) (qV 18))) (qM (187600720) (qV 20))) (qM (199762774) (qV 19))) (qM (596444673) (qV 4))) (qM (-2199133944) (qV 2))) (qM (-843997431) (qV 6))) (qN 0))) (qR 66 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))))))) (qR 72 (qR 69 (qR 68 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))) (qR 70 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qR 71 (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))))) (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0)))))) (qR 74 (qR 73 (qF (qD (qL (qA (qN (-23)) (qV 4)) (qN 0)) (qL (qA (qN (24)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-24)) (qV 4)) (qN 0)) (qL (qA (qN (25)) (qM (-1) (qV 4))) (qN 0))))) (qR 75 (qF (qD (qL (qA (qN (-5)) (qV 29)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 29))) (qN 0)))) (qR 76 (qF (qD (qL (qA (qN (-12)) (qV 10)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 23)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 23))) (qN 0)))))))))))
private noncomputable def sFinalc1p0 : ugQ.Proof := (qS 26 (qT 12 3 0x83483082a) (qS 45 (qS 48 (qS 43 (qS 60 (qS 67 (qT 44 28 0x4f3b762c01c3b835544020bce9e588028013665b882a052ff2db0360db2236203a10c5d6f803e11dc350103c0297f96d8427b20075a0482672b3b08501533732987c000000018804ce5676108e9efac19d06e0f48f6c005c7706aa880600297f96d85657454d170780297f96d8862354dc5c0062161d9e50382c4a9f5200223f5182480039fcc2b40100ee0d551014179d3cb10160ee0d551018) (qS 39 (qT 13 5 0x84e83c222906082a) (qS 39 (qT 12 2 0x84e82a) (qS 39 (qT 44 28 0x1f9358df84e0297f96d887428581ab0780297f96d8567706aa880609efac19d06e04e9110a05c4ce5676108e000000018802672b3b085070c021a40480297f96d84010c5d6f803e11dc350103c0db2236203a2161d9e5038013665b882abce9e588028052ff2db0223b8355440204f3b762c01c0ee0d551018179d3cb10160ee0d55101439fcc2b40102354dc5c0062c4a9f5200229250aff800) (qS 39 (qT 12 2 0x84e87c) (qS 39 (qT 45 28 0x27beb067427014bfcb6c21c0a5fe5b60acee0d55100600cf7df2383102748885017000000006100052ff2db054014bfcb6c29033df7c8e1180a5fe5b6080218badf003e11dc350101e06d911b100e885876794070a1678d0e02abce9e5880140297f96d8088ee0d55100409e76ec5801c0ee0d55100c0bce9e5880583b83554402873f98568010082b5787c0511aa6e2e0018b12a7d48004524a15ff000) (qT 12 2 0x84e887))))))) (qS 44 (qT 13 5 0x105841820a901c80a) (qT 44 28 0xdbeb5a20580a5fe5b60780297f96d8567706aa88060052ff2db06e04e9110a05c000000018800297f96d84a0297f96d8460297f96d84010c5d6f803e11dc350103c0db2236203a2161d9e50381f9358df83020c9be9802abce9e588028052ff2db0223b8355440204f3b762c01c0ee0d551018179d3cb10160ee0d55101439fcc2b401006df5ad100c2354dc5c0062c4a9f5200229250aff800))) (qT 44 22 0x297f96d85684dbdcd00600a1903e505c0000000188010c5d6f803e11dc350103c0db2236203a2161d9e503829e800428302db65f6882abce9e5880280297f96d822426dee680204f3b762c01c109b7b9a018179d3cb1016109b7b9a0143ada15d8810113f408700a26ca28ee0062d27f276802268d1192000)) (qS 43 (qT 44 28 0x297f96d8569e76ec580608abecb7005a19efbe4706e04e9110a05c0a5fe5b608e01af67f608a00000001880052ff2db0500297f96d84a0b48772d8480297f96d84010c5d6f803e11dc350103c0db2236203a2161d9e50382142c0d58302279268e02abce9e588028052ff2db0224f3b762c01e0ee0d551018179d3cb10160ee0d55101439fcc2b40102354dc5c0062c4a9f5200229250aff800) (qT 44 22 0x297f96d8569e76ec5806091a9649405a0a1903e505c0000000188010c5d6f803e11dc350103c0db2236203a2161d9e503829e800428302db65f6882abce9e5880280297f96d8224f3b762c01e109b7b9a018179d3cb1016109b7b9a0143ada15d8810113f408700a26ca28ee0062d27f276802268d1192000))) (qS 43 (qS 51 (qT 43 26 0x13be531103300dd5324856a56185800b499cacec20d00dd532483703754c9206203460b5c0b80000000220006ea99242500dd532484601baa649080165d1ea00f82fa08d581e0490b67603a16413bee07052b0c2c00b0033bb9ec153ef8a1d802803754c9204469a49d90070a56185800d07df143b0160d06b4ad0200929ce6c0280f951f04010db703aa800) (qS 44 (qT 13 5 0x105841820a901c80a) (qS 56 (qT 44 28 0x39fcc2b4070665f43f805800dd532485686cb957405a02e1bfcf06e02e1bfcf06201a305ae05c00938cc308e000000008800049c66185000dd532484a00dd5324840059747a803e05f411ab03c0490b67603a0b209df7038312ef4c282e21b2e55d02c0067773d82a3ef8a1d802801baa6490221a69276401c21b2e55d01a07df143b016332fa1fc00c105b1ab98080490b676004537e2aa2000) (qS 53 (qT 14 3 0x206a6168824) (qS 50 (qS 57 (qT 17 12 0x80390819030e038662013040602028081008070402830100802) (qT 44 28 0x86cb95740720d06b4ad06486cb957406a00dd532485639fcc2b403401baa64906e03754c9206201a305ae05c0000000088000dd532484a00dd532484600dd5324840059747a803e05f411ab03c0490b67603a0b209df703821b2e55d02c0067773d82a3ef8a1d802801baa6490221a69276401c21b2e55d01a07df143b01606835a5680e08cdcdf180a418a0f7c0080490b6760044ab05cb0800)) (qS 52 (qT 42 25 0xee0d5510688e34180419304346ec06603754c921581baa64906e0dd532481881a305ae05c000000022000dd532484a03754c921180dd5324840165d1ea00f85f411ab03c1242d9d80e8b209df70383df03d960b8067773d82afbe287600a01baa64902269a49d900707df143b0166127755c0411c6830080c04a7469a0213b926e1002) (qT 43 24 0x295861600d003754c921588e3418041a01baa64906e06ea99240c4068c16b8170000000044000dd532484a01baa64908c03754c921002cba3d401f05f411ab03c09216cec0742c8277dc0e0033bb9ec153ef8a1d802803754c9204469a49d900703ef8a1d80b06835a568100494e7360149df298880200f951f040149dfda7c800))))))) (qS 51 (qT 43 21 0x2af1f2b406601baa6490ad666d6f901694f4002141a035dabf705c00000001100165d1ea00f82fa08d581e0490b67603a16413bee070599b5be40b00a265310153ef8a1d802801baa64904469a49d90070b336b7c80d07df143b0160b4c0e6402016ff00b402808aa85e0010cd9b086000) (qS 56 (qS 44 (qT 13 5 0x105841820a901c80a) (qT 44 22 0x6a681d4d0583ada15d887000dd532485686cb957405a035dabf705c00000000880059747a803e05f411ab03c0490b67603a0b209df7038418a0f7c02e21b2e55d02c0144ca6202a3ef8a1d802800dd53248221a69276401c21b2e55d01a07df143b01635340ea680c1215c10280a0490b67600443230fe8800)) (qS 50 (qS 53 (qT 14 3 0x206a6168824) (qS 57 (qT 17 12 0x80390819030e038662013040602028081008070402830100802) (qT 44 23 0x86cb957407286cb957406a0b4c0e6406400dd53248563ada15d8834035dabf705c00000000880059747a803e05f411ab03c0490b67603a0b209df703821b2e55d02c0144ca6202a3ef8a1d802800dd53248221a69276401c21b2e55d01a07df143b01605a6073200e0b65c75f00a418a0f7c0080490b67600449d3098c000))) (qT 42 20 0x599b5be419074f668d86603754c9215884dbdcd0340d76afdc1700000000880165d1ea00f85f411ab03c1242d9d80e8b209df703815cead3e0b8144ca6202afbe287600a00dd532482269a49d900707df143b0164365caba040b336b7c80c3122f0e2008cd9b086000)))))))
private noncomputable def sharedFinalCert1 : ugQ.Proof := (qS 46 (qT 13 3 0x4171044812) (qS 49 (qS 44 (qT 13 5 0x105841820a901c80a) (qS 58 (qS 26 (qT 12 2 0x83482a) (qS 26 (qT 16 4 0x834807440280816) (qS 26 (qT 12 3 0x83483082a) (qS 45 (qS 48 (qS 43 (qT 45 29 0x52ff2db0567706aa8803027beb06741613ec872460c41e91ed8005c0ec1a4fb04500000000c2000a5fe5b60a80297f96d8520297f96d8260c8bb4a6e1208fd46092088052ff2db04210c5d6f801f08ee1a8080f036c88d8807442c3b3ca038052ff2db01b009b32dc40aaf3a796200507706aa880204f3b762c00e07706aa880605e74f2c402c1dc1aaa201439fcc2b400813df5833a0308d53717000c58953ea4002) (qT 44 27 0x297f96d85684dbdcd006053d00085058524a15ff0620f48f6c005c107c4b4408a000000018800297f96d84c18a8bfbb84823f518248440297f96d84210c5d6f803e11dc350103c0db2236203a2161d9e50380297f96d83603ce5f2602abce9e588028426dee680204f3b762c01c109b7b9a018179d3cb1016109b7b9a0143ada15d881029e8004280c26ca28ee0062d27f276802)) (qS 43 (qT 45 29 0x52ff2db0569e76ec58030455f65b801693df5833a0b09f6439230620f48f6c002e0760d27d822800000006100052ff2db054014bfcb6c29014bfcb6c130645da53709047ea30490440297f96d8210862eb7c00f84770d4040781b6446c403a2161d9e501c0297f96d80d804d996e205579d3cb100284f3b762c00f07706aa880605e74f2c402c1dc1aaa201439fcc2b400813df5833a0308d53717000c58953ea4002) (qT 44 27 0x297f96d8569e76ec5806091a9649405a53d00085058524a15ff0620f48f6c005c107c4b4408a000000018800297f96d84c18a8bfbb84823f518248440297f96d84210c5d6f803e11dc350103c0db2236203a2161d9e50380297f96d83603ce5f2602abce9e5880284f3b762c01e109b7b9a018179d3cb1016109b7b9a0143ada15d881029e8004280c26ca28ee0062d27f276802))) (qS 43 (qT 44 27 0x1baa649056ac4c1ea405a4f7d60ce834d9fe9a0d0620a30a48005c6cff4d0688a0000000108001baa64905400dd532485201baa64904c6a67539904401baa6490420b2e8f5003e0be8235603c09216cec03a16413bee03803754c920362b1307a902c00ceee7b02a7df143b002834d24ec801c2b1307a901a0fbe28760160c29618881009c4da1100a526e98d60080307f49c802) (qT 43 25 0xdd5324856b336b7c80b4a7a0010a0d38a8f65e8310518524005c7151ecbd1140000000220006ea99242636ee501584401baa649084165d1ea00f82fa08d581e0490b67603a16413bee07003754c920d8b336b7c8160144ca6202a7df143b005069a49d90070b336b7c80d07df143b0160b4c0e6402016ff00b4029578f95a004011550bc002)))))) (qS 43 (qT 43 25 0x1baa649056eef39fd00e8d485a184188518524002e1a90b43088a0000000210006ea992415006ea99242901baa64904c2ff1758608806ea992410859747a801f0be8235603c1242d9d80745904efb80e01baa64901b0ee0d5510320d515d0706108d16ef00a1a69276400e08468b778164365caba020271368440281dbbb3e00318917871002) (qT 43 23 0x3754c9215a153c08c03a1b6e07550620a30a4800b836dc0eaa228000000044000dd532484c17f8bac308803754c921082cba3d401f05f411ab03c09216cec0742c8277dc0e006ea99241b084dbdcd03205cb5b5f060769385300a0d3493b200e03b49c2981621b2e55d02016ff00b40280eddd9f0030c48bc38802)))) (qS 55 (qS 44 (qT 13 5 0x105841820a901c80a) (qT 14 7 0x105881b90624150852611880c)) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 58 (qT 16 4 0x8074083440280816) (qS 43 (qS 76 (qT 46 27 0x8468b77809801baa649015bef8a1d8007408a53f6d01880d182d7005c00000001020006ea992405400dd5324814806ea992404a04529fb6811806ea99240400b2e8f5000f82fa08d5803c09216cec00e85904efb803808abecb760c83bbce7ec03003754c92008842345bbc02034d24ec80070108d16ef018042345bbc0508f1220eb81005723a5a80282ff807ce0061aa31b4ee0086db81d54000) (qS 74 (qT 43 27 0x4529fb682515f69c7404c01baa64905619ddcf600e80d182d7017000000008400a5fe5b60540a5fe5b60a406ea99241280dd53248200b2e8f5003e17d046ac0782485b3b00e8b209df701c171d4ffc8320afb4e3a059dde73f600a01baa64901115f69c7401e3db764a803815f69c740687779cfd80b1ef411ce8101389b4220141d0f5ef8020ae9527140122b1df13000) (qT 44 27 0x6ea99240942e5adaf809803754c9205619ddcf6007414bfcb6c062068c16b805c0000000208003754c9204a0a5fe5b604603754c92040165d1ea003e17d046ac03c1242d9d803a2c8277dc0382672b3b08320427c9c602e05cb5b5f02ceef39fb002806ea9924022172d6d7c01e5277301401c05cb5b5f01a1dde73f601640801d0a8100d51983200a2e3d433280236dc0eaa000))) (qT 43 19 0x3754c9215a153c08c03a035dabf705c00000001100165d1ea00f82fa08d581e0490b67603a16413bee0702136f7340c8172d6d7c181da4e14c02801baa64904469a49d900701da4e14c0b10d972ae8100b7f805a014076eecf80186245e1c4010cd9b086000))) sFinalc1p0)))))
private theorem sharedFinalCheck1 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)+e≤0) (f6L:(2)*dq0+e+(-1)*r≤0) (f7L:(-2)*dq0+(-1)*e+r≤0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f9L:(-1)*a≤0) (f10L:(-1)*z≤0) (f11L:(-8)*dq1+g≤0) (f12L:k+(-1)*r+(-4)*u+w+z≤0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f14L:(-1)+(-1)*D≤0) (f15L:(-1)*D+(2)*dq2+(-1)*u≤0) (f16L:(-1)+(-2)*dq2+u≤0) (f17L:(-1)+a+(-2)*dq3≤0) (f18L:(4)*dq4+(-1)*u≤0) (f19L:(-3)+(-4)*dq4+u≤0) (f20L:(-1)+dq1+(-2)*dq5≤0) (f21L:(8)+(-1)*g≤0) (f22L:z≤0) (f23L:(-1)*e+v≤0) (f24L:g+(-1)*r≤0) (f25L:(-1)*i+(-2)*r+w≤0) (f26L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f27L:(-1)*M+(-1)*i≤0) (f28L:(-1)*cr≤0) (f29L:(-1)*mark≤0) (f30L:(-1)*pure≤0) (f31L:(-1)*out≤0) (f32L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f33L:M+a+(-2)*fer+(-1)*sy≤0) (f34L:(-1)*fer+(-1)*i≤0) (f35L:(2)*dq6+e+(-1)*fer≤0) (f36L:(-2)*dq6+(-1)*e+fer≤0) (f37L:(-1)*sy≤0) (f38L:(-1)+sy≤0) (f39L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f40L:(2)*dq7+fer+(-1)*r≤0) (f41L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f42L:(-1)+dq7+(-2)*dq8≤0) (f44L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f49L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f50L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f51L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f53L:(-1)+u≤0 ∨ (2)+(-1)*u≤0) (f54L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f55L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f57L:(-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0) (f58L:v≤0 ∨ (1)+(-1)*v≤0) (f59L:(-9)+k≤0 ∨ (10)+(-1)*k≤0) (f60L:(-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0) (f61L:(1)+D≤0 ∨ (-1)*D≤0) (f62L:(-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0) (f63L:(-12)+w≤0 ∨ (13)+(-1)*w≤0) (f64L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f65L:dq5≤0 ∨ (1)+(-1)*dq5≤0) (f67L:e≤0 ∨ (1)+(-1)*e≤0) (f70L:dq6≤0 ∨ (1)+(-1)*dq6≤0) (gecaseL:(1)+(-1)*g≤0) (enonL:(-1)*e≤0) (cPaidL:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (badL:(1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (bBitsL:b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) (dq8LoL:(-1)*dq7+(2)*dq8≤0) (splitInt0L:(-23)+r≤0 ∨ (24)+(-1)*r≤0) (splitInt2L:(-24)+r≤0 ∨ (25)+(-1)*r≤0) (splitInt3L:(-5)+dq8≤0 ∨ (6)+(-1)*dq8≤0) (splitInt4L:(-12)+u≤0 ∨ (13)+(-1)*u≤0) (splitInt5L:(-5)+dq2≤0 ∨ (6)+(-1)*dq2≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) sharedFinalTable1 sharedFinalCert1 ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,⟨f12L,f13L⟩⟩⟩,⟨⟨f14L,f15L⟩,⟨f16L,⟨f17L,f18L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19L,f20L⟩,⟨f21L,f22L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,⟨f26L,f27L⟩⟩⟩⟩,⟨⟨⟨f28L,f29L⟩,⟨f30L,⟨f31L,f32L⟩⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f44L⟩,⟨f49L,⟨f50L,f51L⟩⟩⟩⟩,⟨⟨⟨f53L,f54L⟩,⟨f55L,⟨f57L,f58L⟩⟩⟩,⟨⟨f59L,f60L⟩,⟨f61L,⟨f62L,f63L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f64L,f65L⟩,⟨f67L,⟨f70L,gecaseL⟩⟩⟩,⟨⟨enonL,cPaidL⟩,⟨badL,⟨iBitsL,bBitsL⟩⟩⟩⟩,⟨⟨⟨syBitsL,dq3RemL⟩,⟨dq6HiL,⟨dq6RemL,dq8LoL⟩⟩⟩,⟨⟨splitInt0L,splitInt2L⟩,⟨splitInt3L,⟨splitInt4L,splitInt5L⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def sharedFinalTable2 : Lean.RArray ugQ.Formula := (qR 19 (qR 9 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qF (qL (qM (-1) (qV 4)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 8 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 14 (qR 11 (qR 10 (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0)))) (qR 12 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qR 13 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0)))))) (qR 16 (qR 15 (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qR 17 (qF (qL (qV 10) (qN 0))) (qR 18 (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))) (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0)))))))) (qR 28 (qR 23 (qR 21 (qR 20 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 17)) (qN 0)))) (qR 22 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0))))) (qR 25 (qR 24 (qF (qL (qM (-1) (qV 20)) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 26 (qF (qL (qA (qA (qM (2) (qV 25)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qR 27 (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qA (qN (-1)) (qV 14)) (qM (-2) (qV 26))) (qM (-1) (qV 6))) (qN 0))))))) (qR 33 (qR 30 (qR 29 (qF (qL (qA (qA (qM (-1) (qV 16)) (qM (2) (qV 26))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (1)) (qV 25)) (qN 0)) (qL (qM (-1) (qV 25)) (qN 0)))) (qR 32 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0))))))) (qR 35 (qR 34 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (886197960) (qV 12))) (qM (-153185516) (qV 1))) (qM (29009481) (qV 16))) (qM (373373934) (qV 17))) (qM (170960000) (qV 22))) (qM (4225927008) (qV 24))) (qM (-163895825) (qV 5))) (qM (-221549490) (qV 7))) (qM (2405928125) (qV 0))) (qM (1130744506) (qV 3))) (qM (153185516) (qV 18))) (qM (187600720) (qV 20))) (qM (199762774) (qV 19))) (qM (596444673) (qV 4))) (qM (-2199133944) (qV 2))) (qM (-843997431) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))) (qR 36 (qF (qD (qB (qL (qV 5) (qN 0)) (qL (qM (-1) (qV 5)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 5)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0))))) (qR 37 (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0)))))))))
private noncomputable def sharedFinalCert2 : ugQ.Proof := (qS 30 (qS 17 (qT 45 27 0x4f3b762c0884098ea6607810263a9984a00000000c2100a5fe5b60e0052ff2db06c10263a998300862eb7c01704770d4040b01b6446c40542161d9e5028014bfcb6c1313cedd8b0090ee807a600415b60d1e001e5e74f2c400e13cedd8b00680f48f6c00301dd00f4c01609e76ec5809077403d3004036e6b1d601c41745fb180c01da4e1540503a9d1c660208266a0a400833c23c4f802) (qS 29 (qT 13 3 0x40e903080e) (qS 31 (qT 46 24 0x6b427a8800f80f48f6c003a092e0359e0880000000184200a5fe5b60e00297f96d836043175be00b811dc350102c036c88d880a82161d9e502800a5fe5b60984f3b762c024109b7b9a008269f3cfa801e2f3a7962007125c06b3c01a0426dee6805835a13d440120426dee680403ada15d880c03a9d1c6602000c2f54300609e3478c40102d27f276802) (qT 44 25 0x9e76ec5803e0f48f6c003a47ea304903c23f5182484a000000018420297f96d8380297f96d83623f5182483010c5d6f802e11dc350102c0db2236202a2161d9e50280297f96d8264f3b762c024426dee680201e72f93001ebce9e58801c109b7b9a01613cedd8b014109b7b9a0103ada15d880c24b80d6780a0ea7471980826ca28ee0042d27f276802)))) (qS 32 (qS 31 (qS 17 (qT 46 25 0x24b80d678220769385500f8000000028420114a7eda0e004529fb683606fd199200b81dc4585702c05b4e41380a837a315d30280114a7eda098840dc4f40243428819b00827e4075c801e4eb6ca4e007092e0359e01a032f336800603428819b0160a1b2a6480483428819b0100c5d36c1e0386e537e3600c061b084aa020719bab6c00415dffb7a00081735c580000) (qT 46 25 0x24b80d678226b427a8800f80000000184200a5fe5b60e00297f96d836043175be00b811dc350102c036c88d880a82161d9e502800a5fe5b60984f3b762c024109b7b9a008269f3cfa801e2f3a7962007125c06b3c01a01e91ed80060109b7b9a0160d684f510048109b7b9a01001e91ed800383ada15d880c03a9d1c6602000c2f54300609e3478c40102d27f276802)) (qT 43 26 0x34d24ec801f17f8bac304027136844078000000041080dd532481c0db703aa8361389b422068271368440c859747a80170be8235602c1242d9d80545904efb80a06db81d541334d24ec8024987f2fe80405132988007bef8a1d800e05185240018261fcbfa02c34d24ec8050987f2fe8080518524000e5675b0b70181ae117cc0294eba13b00222196b6f802)) (qS 17 (qT 45 26 0x279dbb16044052ff2db040056f427381e000000006108052ff2db070056f427383402b7a139c19043175be00b823b86a020580db2236202a10b0ecf281413cedd8b0090e0ab48180415b60d1e001e5e74f2c400e13cedd8b00680f48f6c00301c15690301609e76ec580907055a40c04036e6b1d601c40970c8d00c049c02530040f6f80f0001065c9d25600415562d74800) (qS 29 (qT 13 3 0x40e903080e) (qS 31 (qT 46 23 0x1c8b44eb003e03d23db000e82672b3b0822014bfcb6c1000000000184200a5fe5b60e010c5d6f802e04770d4040b00db2236202a0858767940a04f3b762c0240ee0d5510082859e343801e2f3a7962007133959d8401a03b835544058391689d601203b83554404039fcc2b400c03a9d1c660202354dc5c0040b12a7d4800802b2574f000) (qT 44 24 0x9e76ec5803e0f48f6c003a0ee0d551010bce9e58801c2c4a9f520021e72f93001e0ea7471983439fcc2b400c29250aff8000ea74719832000000018420297f96d8381d4e8e3303c2354dc5c00410c5d6f802e11dc350102c0db2236202a2161d9e50284f3b762c0243b8355440200ee0d551016052ff2db04013cedd8b01417cb6c9700a))))))
private theorem sharedFinalCheck2 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:(-1)*v≤0) (f3L:(-1)+i+v≤0) (f4L:(-1)+e≤0) (f5L:(-1)*r≤0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f7L:(-1)*a≤0) (f8L:(-1)*z≤0) (f9L:(8)*dq0+(-1)*g≤0) (f10L:(-8)*dq0+g≤0) (f11L:k+(-1)*r+(-4)*u+w+z≤0) (f12L:(-1)+a+(-2)*dq1≤0) (f13L:(-1)+(-2)*dq2+n≤0) (f14L:(-1)+dq0+(-2)*dq3≤0) (f15L:(1)+(-1)*dq0≤0) (f16L:u≤0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0) (f18L:(-1)*D+(2)*dq2≤0) (f19L:(-1)*M+(-1)*i≤0) (f20L:(-1)*cr≤0) (f21L:(-1)*mark≤0) (f22L:(-1)*pure≤0) (f23L:(-1)*out≤0) (f24L:(-1)*fer+(-1)*i≤0) (f25L:(2)*dq4+e+(-1)*fer≤0) (f27L:fer+(-1)*r≤0) (f28L:(-1)+M+(-2)*dq5+(-1)*w≤0) (f29L:(-1)*ch+(2)*dq5+w≤0) (f31L:(1)+dq1≤0 ∨ (-1)*dq1≤0) (f32L:(1)+dq4≤0 ∨ (-1)*dq4≤0) (f33L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f35L:(1)+dq5≤0 ∨ (-1)*dq5≤0) (badL:(1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq1+(4225927008)*dq3+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0) (iBitsL:i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0) (eBitsL:e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0) (dq1LoL:(-1)*a+(2)*dq1≤0) (dq4HiL:(-1)+(-2)*dq4+fer≤0) : False := by
 exact ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) sharedFinalTable2 sharedFinalCert2 ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f5L⟩,⟨f6L,⟨f7L,f8L⟩⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,⟨f12L,f13L⟩⟩⟩,⟨⟨f14L,f15L⟩,⟨f16L,⟨f17L,f18L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19L,f20L⟩,⟨f21L,f22L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,⟨f27L,f28L⟩⟩⟩⟩,⟨⟨⟨f29L,f31L⟩,⟨f32L,⟨f33L,f35L⟩⟩⟩,⟨⟨badL,iBitsL⟩,⟨eBitsL,⟨dq1LoL,dq4HiL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def sharedFinalTable3 : Lean.RArray ugQ.Formula := (qR 49 (qR 24 (qR 12 (qR 6 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qM (-1) (qV 5)) (qN 0)))))) (qR 9 (qR 7 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 8 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 11 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 18 (qR 15 (qR 13 (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))))) (qR 16 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 21 (qR 19 (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0))))) (qR 22 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qR 23 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))))))) (qR 36 (qR 30 (qR 27 (qR 25 (qF (qL (qV 9) (qN 0))) (qR 26 (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0))) (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))))) (qR 28 (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0))) (qR 29 (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0)))))) (qR 33 (qR 31 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qR 32 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0)))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))))) (qR 34 (qF (qL (qA (qM (-1) (qV 14)) (qM (-1) (qV 0))) (qN 0))) (qR 35 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))))))) (qR 42 (qR 39 (qR 37 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qR 38 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qM (-1) (qV 20)) (qN 0))))) (qR 40 (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0))))))))))))))) (qR 41 (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))) (qF (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 20))) (qN 0)))))))))))))))) (qR 45 (qR 43 (qF (qL (qA (qA (qA (qM (-1) (qV 14)) (qM (-1) (qV 8))) (qM (2) (qV 13))) (qV 15)) (qN 0))) (qR 44 (qF (qL (qA (qA (qA (qV 14) (qV 8)) (qM (-2) (qV 13))) (qM (-1) (qV 15))) (qN 0))) (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))))) (qR 47 (qR 46 (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))) (qR 48 (qF (qL (qM (-1) (qV 15)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 15)) (qN 0))))))))) (qR 74 (qR 61 (qR 55 (qR 52 (qR 50 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (1)) (qV 5)) (qN 0)) (qD (qL (qA (qM (2) (qV 7)) (qM (-1) (qV 4))) (qN 0)) (qL (qV 15) (qN 0)))))))) (qR 51 (qF (qD (qL (qA (qM (-1) (qV 13)) (qV 4)) (qN 0)) (qD (qL (qV 7) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qA (qA (qN (-1)) (qM (2) (qV 7))) (qV 0)) (qM (-1) (qV 4))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0)))))))) (qF (qL (qA (qA (qM (2) (qV 28)) (qV 13)) (qM (-1) (qV 4))) (qN 0))))) (qR 53 (qF (qL (qA (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qM (-1) (qV 13))) (qV 4)) (qN 0))) (qR 54 (qF (qL (qA (qM (-1) (qV 28)) (qM (2) (qV 29))) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 28)) (qM (-2) (qV 29))) (qN 0)))))) (qR 58 (qR 56 (qF (qD (qL (qA (qA (qA (qA (qA (qA (qV 14) (qM (-1) (qV 8))) (qM (-1) (qV 16))) (qM (2) (qV 29))) (qV 13)) (qM (-1) (qV 7))) (qV 6)) (qN 0)) (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-1) (qV 16))) (qM (-1) (qV 5))) (qM (2) (qV 4))) (qN 0)))) (qR 57 (qF (qD (qL (qA (qN (1)) (qV 28)) (qN 0)) (qL (qM (-1) (qV 28)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 29)) (qN 0)) (qL (qM (-1) (qV 29)) (qN 0)))))) (qR 59 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qR 60 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))))))) (qR 67 (qR 64 (qR 62 (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0)))) (qR 63 (qF (qD (qL (qA (qN (-3)) (qV 27)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 27))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))))) (qR 65 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qR 66 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qV 12) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 12))) (qN 0))))))) (qR 70 (qR 68 (qF (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 3))) (qN 0)))) (qR 69 (qF (qD (qL (qA (qN (-1)) (qV 29)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 29))) (qN 0)))) (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)))))) (qR 72 (qR 71 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 29) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 29))) (qN 0))))) (qR 73 (qF (qD (qL (qV 27) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 27))) (qN 0)))) (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0))))))))) (qR 86 (qR 80 (qR 77 (qR 75 (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0)))) (qR 76 (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0)))))) (qR 78 (qF (qD (qL (qA (qN (1)) (qV 27)) (qN 0)) (qL (qM (-1) (qV 27)) (qN 0)))) (qR 79 (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))) (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0))))))) (qR 83 (qR 81 (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0)))) (qR 82 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-8)) (qV 10)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 10))) (qN 0)))))) (qR 84 (qF (qD (qL (qA (qN (-8)) (qV 21)) (qN 0)) (qL (qA (qN (9)) (qM (-1) (qV 21))) (qN 0)))) (qR 85 (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0)))))))) (qR 92 (qR 89 (qR 87 (qF (qD (qL (qA (qN (-7)) (qV 28)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 28))) (qN 0)))) (qR 88 (qF (qD (qL (qA (qN (-3)) (qV 29)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 29))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0))))) (qR 90 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (886197960) (qV 12))) (qM (-153185516) (qV 1))) (qM (29009481) (qV 16))) (qM (373373934) (qV 17))) (qM (170960000) (qV 24))) (qM (4225927008) (qV 25))) (qM (-163895825) (qV 5))) (qM (-221549490) (qV 7))) (qM (2405928125) (qV 0))) (qM (1130744506) (qV 3))) (qM (153185516) (qV 18))) (qM (187600720) (qV 20))) (qM (199762774) (qV 19))) (qM (596444673) (qV 4))) (qM (-2199133944) (qV 2))) (qM (-843997431) (qV 6))) (qN 0))) (qR 91 (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))) (qF (qD (qB (qL (qV 5) (qN 0)) (qL (qM (-1) (qV 5)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 5)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))))))) (qR 95 (qR 93 (qF (qD (qB (qL (qV 15) (qN 0)) (qL (qM (-1) (qV 15)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 15)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 15))) (qN 0))))) (qR 94 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))))) (qR 97 (qR 96 (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 25))) (qV 7)) (qN 0))) (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)))) (qR 98 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))))))))))))
private noncomputable def sFinalc3p0 : ugQ.Proof := (qT 16 14 0x8076508c1834302e4026101c1016181408122810280c180838060802)
private noncomputable def sFinalc3p1 : ugQ.Proof := (qT 15 13 0x1880516d423203c1834605c407080b18141024a0410030802)
private noncomputable def sFinalc3p2 : ugQ.Proof := (qT 13 4 0x84c225102080c)
private noncomputable def sFinalc3p3 : ugQ.Proof := (qT 12 2 0x86482e)
private noncomputable def sFinalc3p4 : ugQ.Proof := (qT 12 2 0x86480c)
private noncomputable def sFinalc3p5 : ugQ.Proof := (qT 13 6 0x10c908c8172041018800)
private noncomputable def sFinalc3p6 : ugQ.Proof := (qT 12 2 0x84682e)
private noncomputable def sFinalc3p7 : ugQ.Proof := (qT 12 2 0x84680c)
private noncomputable def sFinalc3p8 : ugQ.Proof := (qT 12 2 0x846800)
private noncomputable def sFinalc3p9 : ugQ.Proof := (qT 12 2 0x846806)
private noncomputable def sFinalc3p10 : ugQ.Proof := (qT 15 13 0x20463100624a84640783068c0b880e10161024a0414060802)
private noncomputable def sFinalc3p11 : ugQ.Proof := (qT 14 4 0x219208e41a8866)
private noncomputable def sFinalc3p12 : ugQ.Proof := (qS 71 (qS 70 (qS 59 sFinalc3p0 (qS 74 (qT 15 11 0xa25203c1834605c407080b181410246021c030802) (qS 65 (qS 73 (qS 91 (qS 64 sFinalc3p1 (qT 47 27 0x1a52362822000271368445b02e05459b092b05b8ecd0104164ea50c42506245e1c403b008a53f6d08e00a30a4800e8003754c921b8000000004590052ff2db06c0052ff2db0d0003754c92178006ea99242a0059747a804c00be8235609401242d9d812005904efb82202c4a9f5203603122f0e2060c019b74300b023ee5d3001201a69276402203122f0e203c180336e8606802485b3b00902f4735a4008)) (qS 76 sFinalc3p2 (qT 45 28 0x1e21912404c064fc906e2dc151fbac0125142f6f080821a69276403b02294fdb42380a30a4800e800dd532486e0b58d87403c0000000022c80a5fe5b60d80297f96d868006ea99242f003754c921500b2e8f5009805f411ab04a02485b3b02402c8277dc11011aa6e2e06c00eddd9f03064882cae016069a49d9008801dbbb3e03c19220b2b81a083141ef80907886449003817a39ad2004168c3ac1800))) (qS 69 (qT 15 11 0xa228c4940783068c0b880e101610246021c030802) (qS 64 (qS 50 (qT 45 27 0x33df7c8e190bcf5284b11403b2ab518929e76ec5803b014bfcb6c1ba2483b9e80f0000000030b20297f96d83600a5fe5b61a00a5fe5b60bc052ff2db05410c5d6f802608ee1a80812836c88d8809042c3b3ca044009b32dc41b5e74f2c400b01e91ed800549e76ec580220e795e1380e0bce9e58806839e5784e02c73920e2a8120ea747198061142f6f08018b05b8ecd00453807bb7800) (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x432222a118810) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x423222a118810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qT 12 2 0x846880) (qS 35 sFinalc3p9 (qS 35 sFinalc3p10 (qT 45 27 0x10b0ecf281180a5fe5b60c85e7a942588a9e76ec5803b0cf7df2382380ecaad460e8052ff2db06e8920ee7a03c00000000c2c83e3f62440d80f8fd8910680297f96d82a0862eb7c01304770d4040941b6446c4048009b32dc41b5e74f2c400b0172c96dd0549e76ec580220e795e1380e0bce9e58806839e5784e02c73920e2a8120ea747198061142f6f08018b05b8ecd00453807bb7800)))))))))))))) (qT 45 27 0x14e01eede200bcf5284b11403b2ab518929e76ec5803b0cf7df2382380a5fe5b60dd1241dcf40780000000185907c7ec4881b01f1fb1220d0052ff2db05e0297f96d82a0862eb7c01304770d4040941b6446c40482161d9e5022004d996e20daf3a796200580f48f6c002a4f3b762c011073caf09c0705e74f2c40341cf2bc2701639c907154090753a38cc0308a17b78400c582dc766802)))) (qT 46 27 0x2f3a796200820a89d3f6c2513cedd8b0076067bef91c2401e91ed80074014bfcb6c1b9513a7ecc07800000000c2c8052ff2db06c00a5fe5b61a0052ff2db05e033df7c8e160052ff2db0540862eb7c013023b86a0204a06d911b1012042c3b3ca0440599b5be20d09e76ec580220b2c392740702cb0e49d0160301bc50a0507b7122658120415abc3e03064882cae006180336e860083be33f06800)))) (qS 59 (qT 44 28 0x92b10f180764b2ac11808c19efbe4708e0f48f6c00740297f96d86e000000018b20f8fd89106c07c7ec488680297f96d85e0297f96d85410c5d6f804c11dc350104a0db223620482161d9e5044052ff2db0340b964b6e82ebce9e58802c4958878c0264f3b762c020125621e301c179d3cb101a125621e30163bb768fd0122595608c00e16ee197280a2a3f75800062e05459b00223f51824800) (qT 45 28 0x9e76ec5803b2f3d4a12c23067bef91c11c076556a30740297f96d8374490773d01e0000000061641f1fb12206c07c7ec48834014bfcb6c1780a5fe5b60a8218badf004c11dc350102506d911b1012085876794088013665b8836bce9e58801602e592dba0a93cedd8b00441cf2bc2701c179d3cb100d073caf09c058e7241c550245e7a942580e209602f94051142f6f08018b05b8ecd00453807bb7800))) (qS 70 (qS 59 sFinalc3p0 (qS 73 (qS 65 (qS 64 (qS 69 (qT 15 11 0xa228c4040783068c0b880e1016302820490030802) (qT 45 27 0x6e265eda22a285ede101040a8fdd600921a69276403b006ea99242380a5fe5b612005185240074006ea99243705ac6c3a01e00000000116400dd532485e014bfcb6c2c003754c921500b2e8f5009805f411ab04a02485b3b02402c8277dc11011aa6e2e06c00eddd9f03064882cae016069a49d9008801dbbb3e03c19220b2b81a083141ef80900929ce6c03017a39ad2004168c3ac1800)) (qT 47 28 0x740345f910160b71d9a02081702a2cd8490c48bc3880762b88a22ae11c2c9d4a188240028c292003a000dd532486e04a21e3091800000000022c856a29ac3835056a29ac3866001baa6490bc0d0a68ab2160006ea99242a0059747a804c00be8235609401242d9d812005904efb82202c4a9f5203605e8e6b4806406245e1c40c180336e86016047dcba60024034d24ec804406245e1c407830066dd0c0d00490b676012)) (qT 46 26 0x9d6d949c0209081b89e807602294fdb423819efbe47090065e66d001d004529fb686e3ed33c1c01e0000000028b20114a7eda1780cf7df238580114a7eda1501bf4664804c07711615c12816d3904e0480de8c574c11005ba210383a090a100560d00c11eb2982e2103713d00881dcfcadf01c0773f2b7c0581b8300a881418c9c8b6004844ea3df40061314e4a28008206ad23f000)) (qS 91 (qT 15 13 0x28b63125423203c1834605c407080b081250206021c030802) (qS 64 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 12 2 0x8648b7) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 12 2 0x8468b7) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qT 12 2 0x846880) (qS 35 sFinalc3p9 (qS 35 sFinalc3p10 (qT 43 27 0x2c8277dc11806ea99243205f5e40d89269a49d900ec06ea9924238297f96d8480518524007401baa6490dd0b0428301e000000004590297f96d85801baa6490a8165d1ea01302fa08d58250490b6760480f6114ad0683f222faa0b9f7c50ec0161a692764022142bf1540381f7c50ec06850afc5500b15e46f038120494e736018581eb2480188a9dc46c0106067954000)))))))))))))) (qT 45 28 0x29c03ddbc40104b017ca2de79dbb1600ed460ad40808e5e7a942584801d955a8c1d00a5fe5b60dd1241dcf40780000000185927755dca41a89dd577290cc052ff2db05e2f3d4a12c2c014bfcb6c15043175be009823b86a0204a0db2236202410b0ecf28110026ccb7106d79d3cb1002c05cb25b7415279dbb16008839e5784e0382f3a796201a0e795e1380b1ce4838aa0488a17b78400c582dc766802))))) (qS 73 (qS 59 (qT 45 28 0x73caf09c03b02e592dba2493baaee521180a5fe5b608e0f8fd89104807a47b6001d00a5fe5b60dc0f8fd8910c000000001859014bfcb6c1780a5fe5b60a8218badf004c11dc350102506d911b1012085876794088013665b8836bce9e5880161cf2bc2700993cedd8b00401cf2bc2701c179d3cb100d073caf09c058e7241c550244eeabb9480e18ce16b0c051142f6f08018b05b8ecd00453807bb7800) (qT 45 28 0x9e76ec5803b02e592dba2493baaee521180a5fe5b608e0f8fd89104807a47b6001d00a5fe5b60dd1241dcf407807c7ec4886000000000c2c80a5fe5b60bc052ff2db05410c5d6f802608ee1a80812836c88d8809042c3b3ca044009b32dc41b5e74f2c400b13cedd8b00441cf2bc2701c179d3cb100d073caf09c058e7241c550244eeabb9480e18ce16b0c051142f6f08018b05b8ecd00453807bb7800)) (qS 91 (qS 59 (qT 43 27 0x142bf15401d812539cd85b05f5e40d89203754c9211c14bfcb6c24028c292003a00dd532486e0000000116403754c9217814bfcb6c2c00dd53248540b2e8f5009817d046ac1282485b3b0240b209df70440f6114ad0683f222faa0b9f7c50ec0162857e2a802634d24ec80402857e2a80703ef8a1d80d0a15f8aa0162bc8de07024581eb2480188a9dc46c0106067954000) (qT 45 28 0x9e76ec5803b27755dca423014bfcb6c11c1f1fb12209003b2ab5183a014bfcb6c1ba2483b9e80f00f8fd8910c000000001859014bfcb6c1780a5fe5b60a8218badf004c11dc350102506d911b1012085876794088013665b8836bce9e58801602e592dba0a93cedd8b00441cf2bc2701c179d3cb100d073caf09c058e7241c550244eeabb9480e18ce16b0c051142f6f08018b05b8ecd00453807bb7800)) (qS 59 (qT 45 28 0x73caf09c03b104b017ca2dd3baaee521180a5fe5b608e0f8fd89104801d955a8c1d00a5fe5b60dc000000030b20297f96d82f03e3f62441600a5fe5b60a8218badf004c11dc350102506d911b1012085876794088013665b8836bce9e58801602e592dba0a8e795e13804c9e76ec580200e795e1380e0bce9e58806839e5784e02c73920e2a81227755dca4071142f6f08018b05b8ecd00453807bb7800) (qT 45 28 0x9e76ec5803b104b017ca2dd3baaee521180a5fe5b608e0f8fd89104801d955a8c1d00a5fe5b60dd1241dcf407800000001859014bfcb6c1781f1fb1220b0052ff2db05410c5d6f802608ee1a80812836c88d8809042c3b3ca044009b32dc41b5e74f2c400b0172c96dd0549e76ec580220e795e1380e0bce9e58806839e5784e02c73920e2a81227755dca4071142f6f08018b05b8ecd00453807bb7800))))))
private noncomputable def sFinalc3p13 : ugQ.Proof := (qS 55 (qS 58 (qT 13 3 0x41d1054814) (qS 72 (qS 70 (qS 59 sFinalc3p0 (qS 71 (qT 16 15 0xa08e5090407828c2506c28681834302e101c101618140812180838060802) (qS 74 (qT 15 11 0xa25203c1834605c407080b181410246021c030802) (qS 75 (qS 65 (qS 73 (qS 91 (qS 64 sFinalc3p1 (qT 49 27 0x88292dece20002713684416c0ea8b043d892e7241c55004100490b676025836f26a51e1284365caba007600a30a48003a000dd532481b8000000004164003754c9206c000dd53248340003754c92180001baa6490ac0165d1ea004c00be8235602500490b676012005904efb8088004529fb6842073f9856801b021b2e55d00c1edc4899600581b189b840024034d24ec8011021b2e55d00783db89132c034106283df0008)) (qS 76 sFinalc3p2 (qS 30 (qT 47 27 0x106283df00f06e537e3604c06971112d8b7075b42bb1125ce4838aa020886cb957403b005185240074001baa6490dc006ea992422000000000459001baa64906c001baa6490d00165d1ea013002fa08d582500490b676048016413bee088003754c921081cfe615a01b021b2e55d0307b71226580581b189b8400900d3493b2011021b2e55d01e0f6e244cb0341b94df8d803802485b3b00204245bcc4000) (qT 12 2 0x83c892)))) (qS 69 (qT 15 11 0xa228c4940783068c0b880e101610246021c030802) (qS 50 (qT 13 4 0x432222a1208c2) (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x432222a118810) (qS 50 sFinalc3p5 (qS 77 (qT 14 6 0x426888a82208c241b0868) (qS 64 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x423222a118810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qT 12 2 0x846880) (qS 35 sFinalc3p9 (qS 35 sFinalc3p10 (qT 44 27 0xb964b6e82e2161d9e50460297f96d8641dcd744388a0f8fd89109a000000018b2052ff2db08e9e76ec580760f48f6c00740297f96d86e9893fdb807823f518248002e05459b0022a3f758000606df5ad100c3bb768fd012125621e30164f3b762c022179d3cb101a125621e301c0297f96d85411dc350104a10c5d6f804c0db22362048052ff2db03407c7ec48858bce9e58802c))))))))) (qT 43 27 0x3a221a06200297f96d84d00dd53248641c5c2bed1144ee39c202080dd532484734d24ec807601baa6490dcb0439ba01e000000004590297f96d85801baa6490a8165d1ea01302fa08d58250490b67604816413bee08803460b5c0da46a8aae016028c292002a34d24ec804411a7bf8407048d5155c0d0469efe1016261cd53e0240929ce6c030557cd800030e7db429002)))))))))) (qT 46 25 0x2f3a7962008209e3d59b62500a5fe5b608e4f3b762c01d81e91ed80074014bfcb6c1b9513a7ecc07800000000c2c80297f96d86000a5fe5b6158218badf004c08ee1a8081281b6446c404810b0ecf2811007c7ec488420599b5be20d09e76ec580220b2c392740702cb0e49d01604f3b762c0507b7122658120753a38cc03064882cae006180336e86008341b52be000)) (qT 45 26 0x142b9842312c4892c7aa894052ff2db0474f3b762c01d83d23db000e8052ff2db06e8e34180203c00000000c2c8052ff2db0c00297f96d85610c5d6f802608ee1a80812836c88d8809042c3b3ca04403e3f62442100a5fe5b60d00f397c9805d79d3cb1002c4f3b762c01107df143ac0705e74f2c40341f7c50eb0163a6b6c464090753a38cc030943e0a9400c47ea3049004))))) (qT 14 7 0x108c424208841b0868216880e)) sFinalc3p12)) (qS 58 (qT 13 3 0x41d1054814) (qS 70 (qS 59 sFinalc3p0 (qS 74 (qT 15 11 0xa25203c1834605c407080b181410246021c030802) (qS 76 sFinalc3p2 (qS 91 (qS 64 sFinalc3p1 (qS 73 (qS 65 (qT 47 22 0x2c858d45804102e05459b0920d291b141100016ff00b42d82c9d4a1884a0c48bc38807600a30a4800e8003754c921b8000000004590059747a804c00be8235609401242d9d812005904efb82202d27f27683603122f0e2060c1d45d8c00b023ee5d3001201a69276402203122f0e203c183a8bb1806802485b3b00902f4735a4008) (qT 45 21 0x179d3cb100820e52d166440044fd021c2d832cc8f481289e76ec5807607a47b6003a00a5fe5b61b9582517f00f0000000018b20862eb7c02604770d4041281b6446c40902161d9e504404f3b762c1a13cedd8b00882e6b8ae60381735c57301603a7baac00a0f89ceb1404867fd794000c30751763002)) (qT 15 13 0x1892516d423203c1834605c407080b081250206021c030802))) (qS 64 (qS 35 sFinalc3p6 (qS 35 (qT 12 2 0x8468b7) (qS 35 sFinalc3p7 (qS 35 (qS 67 (qS 65 (qT 17 13 0x10082044302118216e2098203b020d81060802c1012020782034100e) (qT 45 22 0x2f3a796201040827071d0b7196647a404c279dbb1601d81e91ed800e80297f96d86e560945fc03c0000000062c8218badf009811dc350104a06d911b102408587679411013cedd8b0684f3b762c0220b9ae2b980e05cd715cc0580e9eeab00283e273ac50120cb323d20070cffaf28001860ea2ec60041ca5a2cc800)) (qT 42 23 0x9b28a3b88603754c921184fcbc800b755e3e5682634d24ec8076146149001d00dd532486ef5ef67581e000000008b2165d1ea01305f411ab04a1242d9d8120b209df7044051329880bbef8a1d802c69a49d900888c4ac9c81c1f7c50ec0688c4ac9c816418a0f7c048abc7cad00e2f4735a400968c3ac1800)) (qS 35 sFinalc3p8 (qS 35 (qT 12 2 0x846880) (qS 35 sFinalc3p9 (qS 35 (qT 45 22 0xf10c892008d081b89e80760cbccda003a0114a7eda1bac509fb500f0000000028b20dfa332402607711615c1282da7209c09037a315d304414f4002141a1689fd1bc0ba75b65270058840dc4f40221bcee71680e09d6d949c0686f3b9c5a02c2595608c0143807123f809072fb0384030b27528620041658725b800) (qT 44 23 0x2161d9e50461bd4b9b08b75a27f46f0989e76ec58076064aa4bf0740297f96d86e8c963b0c078000000018b210c5d6f804c11dc350104a0db2236204801e72f93036bce9e58802c047f290082a4f3b762c0220f56b13801c179d3cb101a0f56b1380163a37b0a78122d13fa3780e2440942a0062c858d4580228744125000))))))))) (qT 44 23 0x287441250801bd4b9b08b75a27f46f0989e76ec58076064aa4bf0740297f96d86e8c963b0c078000000018b210c5d6f804c11dc350104a0db223620482161d9e504401e72f93036bce9e58802c047f290082a4f3b762c0220f56b13801c179d3cb101a0f56b1380163a37b0a78122d13fa3780e2440942a0062c858d45802)))))) (qS 59 (qT 44 23 0x92b10f180764b2ac11808c0f48f6c00740297f96d86e000000018b210c5d6f804c11dc350104a0db223620482161d9e50440297f96d83408fe520102ebce9e58802c4958878c0264f3b762c020125621e301c179d3cb101a125621e30163bb768fd0122595608c00e1456200500a2a3f75800062e05459b00223f51824800) (qT 44 23 0x9e76ec580765a27f46f08c064aa4bf0740297f96d86e8c963b0c078000000018b210c5d6f804c11dc350104a0db223620482161d9e504401e72f93036bce9e58802c047f290082a4f3b762c0220f56b13801c179d3cb101a0f56b1380163a37b0a78122d13fa3780e1bd4b9b080a2440942a0062c858d4580228744125000)))))
private noncomputable def sFinalc3p14 : ugQ.Proof := (qT 15 8 0x9114a1f841d2834605c40294042806)
private noncomputable def sFinalc3p15 : ugQ.Proof := (qT 13 4 0x420423101c80a)
private noncomputable def sFinalc3p16 : ugQ.Proof := (qS 61 (qS 31 (qS 41 (qT 14 6 0x214887a225207820c081e) (qS 41 (qT 44 25 0x4365caba05283141ef803e302c437087a1389b4220981f5f9608894114a7eda08e02771ce107401baa64906e000000010b20a5fe5b606c052ff2db06801baa64905e01baa6490540b2e8f5004c0be8235604a09216cec04816413bee0440067773d8367df143b002c03dcc3cf82a34d24ec80200fbe287601a09c4da1100e09216cec00486461fd1000) (qS 41 (qT 12 2 0x852894) (qS 41 (qT 45 26 0xd91475a70a483141ef803e39c9071543d04529fb6823804ee39c20e801baa64906e86cb957403c0000000042c814bfcb6c0d8052ff2db06800dd532482f006ea9924150165d1ea00980be8235604a0490b67602405904efb811000ceee7b06c4365caba0303ef8a1d801600f730f3e0a869a49d900404365caba01e07df143b00d0271368440301242d9d800886461fd1000) (qS 41 (qT 12 2 0x85280a) (qS 41 (qT 45 27 0x18b15830a14906283df007c73920e2a87a6c8a3ad384c04529fb6823804ee39c20e801baa64906e86cb957403c0000000042c814bfcb6c0d8052ff2db06800dd532482f006ea9924150165d1ea00980be8235604a0490b67602405904efb811000ceee7b06c4365caba0303ef8a1d801600f730f3e0a869a49d900404365caba01e07df143b00d1b228eb4e0381242d9d800886461fd1000) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 44 27 0x62c560c2852418a0f7c03e6b2bb77687a09c4da1109808a53f6d08e0518524007400dd532486e86cb9574078000000008b2052ff2db06c0297f96d86800dd532485e00dd5324854059747a804c05f411ab04a0490b6760480b209df7044312ef4c283421b2e55d0303ef8a1d802c1a69276402021b2e55d01e07df143b01a2f744e7981404e26d0880e0490b67600443230fe8800) (qS 41 (qT 47 27 0xeedda3f414820c507be01f009c4da110980d6576eed129ce4838aa020804529fb6847005185240074001baa6490dc21b2e55d01e0000000004590052ff2db06c0052ff2db0d0003754c92178006ea99242a0059747a804c00be8235609401242d9d812005904efb822039fcc2b403604365caba060f6e244cb00b00d3493b2010021b2e55d01e0f6e244cb03401389b42203802485b3b002043230fe8800) (qS 41 (qT 44 27 0x32007799852418a0f7c03e6b2bb77687a09c4da1109808a53f6d08e00dd532486e86cb9574078000000008b2052ff2db06c0297f96d86800dd532485e00dd5324854059747a804c05f411ab04a0490b6760480b209df7044312ef4c283421b2e55d03062c560c282e3ef8a1d802c028c292002a1a69276402021b2e55d01e07df143b01a04e26d0880e0490b67600443230fe8800) (qT 45 27 0x2cba3d4014906283df007c73920e2a87a09c4da1104c18b15830a2502294fdb411c02771ce107400dd53248374365caba01e0000000021640a5fe5b606c0297f96d834006ea992417803754c920a80be8235604a0490b67602405904efb811000ceee7b06c4365caba0303ef8a1d801600f730f3e0a869a49d900404365caba01e07df143b00d0271368440381242d9d800886461fd1000))))))))))) (qS 41 (qT 14 6 0x214887a225207820c081e) (qS 41 (qT 46 27 0x3a042bd985205e35308a0f81389b422098c646d4980208114a7eda08e006ea99241b825867b820780000000042c80a5fe5b606c014bfcb6c1a001baa64905e006ea99241500b2e8f5004c02fa08d5812809216cec04805904efb811020c507be038064c147420d809619ee0830829fbb3800b00518524002a0d3493b2008009619ee081e1053f767006809c4da1100e02485b3b001065811813000) (qS 41 (qT 12 2 0x852894) (qS 41 (qT 47 26 0x1f734c71029028c8bbfe03ea59a0cd9010402294fdb4238006ea992437086cb9574078000000001164014bfcb6c1b0014bfcb6c34000dd532485e001baa6490a80165d1ea013002fa08d582500490b676048016413bee0880418a0f7c0e014cd1f6a81b021b2e55d0305aac1aa7805800a30a4800a80d3493b2010021b2e55d01e0b558354f03401389b42203002485b3b002032c08c09800) (qS 41 (qT 12 2 0x85280a) (qS 41 (qT 47 27 0xe810af6614814645dff01f07dcd31c4098a59a0cd9010402294fdb4238006ea992437086cb9574078000000001164014bfcb6c1b0014bfcb6c34000dd532485e001baa6490a80165d1ea013002fa08d582500490b676048016413bee0880418a0f7c0e014cd1f6a81b021b2e55d0305aac1aa7805800a30a4800a80d3493b2010021b2e55d01e0b558354f0340fb9a638803802485b3b002032c08c09800) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 16 4 0x8528082402c081a) (qS 41 (qT 47 27 0xeedda3f4148466c7c8484c029a1a7fa894e7241c55010402294fdb4238028c292003a000dd532486e10d972ae80f00000000022c80297f96d83600297f96d868001baa6490bc003754c9215002cba3d4026005f411ab04a009216cec09002c8277dc1101cfe615a01b0418a0f7c03204365caba060f6e244cb00b00d3493b2010021b2e55d01e0f6e244cb034119b1f21203802485b3b002043230fe8800) (qS 41 (qT 12 2 0x85283e) (qT 46 27 0x59747a805203e265f8a0f829a1a7fa87a23363e42426204ebe35808202294fdb423800dd532486e21b2e55d01e0000000008b2014bfcb6c1b00297f96d868003754c9217800dd5324854017d046ac1280490b67604802c8277dc110105b1ab9836106283df00c821b2e55d030505ba4e100b0028c292002a069a49d9008021b2e55d01e0a0b749c2068466c7c8480e01242d9d801043230fe8800)))))))))))) (qS 67 (qT 18 12 0xa218089480208a078020e82830400b0281e08068100a0a0202806) (qS 31 (qS 63 (qS 64 (qT 19 9 0x2880040fc121eb00410083a0406cc00b0300d0100a) (qT 46 25 0x43230fe888005de16a001f8418a0f7c03e086cb957421809c4da1109809f17b2f225302c4370808202294fdb423800dd532486e0000000022c8052ff2db06c00a5fe5b61a000dd532485e003754c92150059747a804c017d046ac1280490b67604802c8277dc1101849dd570367016af5700b0028c292002a069a49d90080380b57ab81a01389b4220380490b676004)) (qS 70 (qS 69 sFinalc3p14 (qS 50 (qS 56 (qT 13 3 0x41c10d085c) (qS 57 (qT 13 3 0x41c90e086c) (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x423222a118810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x84687e) (qS 35 sFinalc3p8 (qS 35 (qT 47 24 0x1b4ab161508c02294fdb41c8067bef91c3202293262e88a05a124f5611851ec935b00f8543f3d68843640b32328082008a53f6d0dc00000000a2c802294fdb42f004529fb6854037e8cc9009807711615c1280b69c827024037a315d304402ef0b5000740105e38cc0da2d9a5d6601600cbccda002a1081b89e804022d9a5d660680b4249eac08016d3904e004) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x84683e) (qT 48 26 0x37a315d3046008a53f6d07200cf7df23864041e525f508a0dbb3fd4d08c031d7103987e147b24d6c03eaf07e7618082004529fb686e2a1f9eb440780000000028b2004529fb685e004529fb685401bf4664804c01dc4585704a016d3904e048043230fe883a02dbf82068340a87e7ad10306b31a644402c00cbccda002a0840dc4f40200a87e7ad101e0d6634c8881a06dd9fea6810016d3904e004))))))))))) (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x432222a118810) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x423222a118810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x84687e) (qS 35 sFinalc3p8 (qS 35 (qS 78 (qT 47 26 0x392b3fdd04e043230fe8846001baa6490c81c03891fc22820c507be01f73920e2a80820114a7eda11c003754c921b84365caba03c0000000008b200a5fe5b60d800a5fe5b61a0006ea99242a0059747a804c00be8235609401242d9d812005904efb822039fcc2b403604365caba060f6e244cb00b01ddbb47e81501a69276402004365caba03c1edc489960680271368440600490b676004) (qT 44 25 0x42b2217709c35fc5a1584601baa6490646e682d8f08c83141ef803e4365caba086114a7eda08e01baa64906e000000010b20a5fe5b606c052ff2db06801baa6490540b2e8f5004c0be8235604a09216cec04816413bee044100ec12583a1fb60b0d8347df143b002c1c40be7b82834d24ec80200fbe287601a373416c781020db6e8d80c09216cec004)) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x84683e) (qT 48 27 0x37a315d3046004529fb6864041e525f508a0dbb3fd4d08c031d7103987e147b24d6c03eaf07e761808202b3a3d2108e004529fb686e2a1f9eb440780000000028b2019efbe4706c00cf7df23868004529fb685401bf4664804c01dc4585704a016d3904e048043230fe883a02dbf82068340a87e7ad10306b31a644402c00cbccda002a0840dc4f40200a87e7ad101e0d6634c8881a06dd9fea6810016d3904e004))))))))))))))) (qS 32 (qT 12 2 0x84082e) (qS 32 (qT 16 4 0x8408082402c081a) (qS 32 sFinalc3p15 (qT 43 26 0x192917160203868a29003e2771ce101042294fdb423806ea9924377488bb9c0780000000116414bfcb6c1b014bfcb6c3400dd532485e01baa6490a8165d1ea01302fa08d58250490b67604816413bee08803460b5c0d8e91177381848d5155c02c0518524005469a49d90080e91177380f091aa2ab81a0490b6760241389b4220301242d9d8020c402b46800)))))) (qT 17 7 0x20f810f408948041020d90058101a))))
private noncomputable def sFinalc3p17 : ugQ.Proof := (qS 65 (qS 78 (qT 48 26 0xdf7d0c9909ce7241c550082106c2455b8461b5d8ac460980d1277c120b7003754c9208e001baa64906e10d972ae80780000000010b2000dd5324860000dd532485600b2e8f5004c00be8235604a009216cec048016413bee04400297f96d842073f9856803604365caba0307b712265802c074d6d88c82a034d24ec802004365caba01e0f6e244cb01a0daec562300e083141ef8008009216cec004) (qS 75 (qT 46 25 0x2b1011be88602485b3b0258c61ceb79846028c2920027001baa64906e0d3493b200801855b8fb81e120e7fe28068000000010b205904efb81100be8235604a9073ff1400b000dd532486004ef76f6c2df87bd714008202cba3d4013000dd53248561855b8fb81e083141ef8008003754c920d003754c9208e03b056bd80e81855b8fb83000a5fe5b610809216cec048) (qS 39 (qT 12 2 0x84e896) (qS 39 (qT 12 4 0x84e808806804) (qS 39 (qT 12 2 0x84e886) (qS 39 (qT 45 24 0x10d972ae827014614900272842b11701046aa89bc484600e12d7785b815a187fc24003754c9211c00dd532486e00000000459007230848180056861ff0b401c8c21205602cba3d4026017d046ac12809216cec0900b209df704401530a9b421012b1f1ee0e801d6dddb06ce003663402c0d3493b201007001b31a06883141ef80100490b676004) (qS 39 (qT 13 4 0x427426116e80e) (qS 39 (qT 47 26 0x36bb1588c2700518524009ce7241c550104123d6d99e11874d6d88c848001baa64908e001baa6490dc21b2e55d01e03a6b6c464610000000008b2075b42bb10c00eb68576215802cba3d4026005f411ab04a009216cec09002c8277dc1101ddbb47e821039fcc2b403604365caba060f6e244cb00b00d3493b2010021b2e55d01e0f6e244cb03401389b42203020c507be00400490b676004) (qS 39 (qT 45 25 0xdaec562304e6b2dcfd684e41b09156e11806ea992411c01baa64906e86cb957403c0000000042c801baa6490c000dd5324856059747a802602fa08d581281242d9d809016413bee044014bfcb6c2119bcb42ec0d086cb9574060ceb48ff102e3ef8a1d801619855f65a0a069a49d900404365caba01e07df143b00d02713684403106283df001009216cec004) (qS 39 (qT 19 14 0x242760082101200c30810300105a040ac08108041d020366005818068240404806) (qS 39 (qT 12 2 0x84e82e) (qS 39 (qT 16 4 0x84e8082402c081a) (qS 39 (qT 13 3 0x213a138828) (qS 39 (qT 14 8 0x213a090430886021588422020806) (qT 46 25 0x83141ef8008003754c9218013bddbdb0b72f3edfa3611834d24ec802002cba3d4013009216cec04e06156e3ee07809216cec00406156e3ee0c02b1011be8860000000042ca41cffc5002c006ea99241b80ec15af603a00a5fe5b61080a30a48009c003754c9215800dd53248341855b8fb81e04839ff8a01ae1ef5c50020803754c9208e02fa08d5812816413bee044))))))))))))))) (qS 77 (qS 79 (qT 47 24 0x3ef8a1d4013d79d3cb100208452577e9c2303d23db00074014bfcb6c0dc0000000182c8052ff2db0360052ff2db0680052ff2db0c000a5fe5b6158218badf002604770d40404a06d911b100902161d9e50110067bef91c21066965ced03801aa2ba0e0684f3b762c00801f7c50ea00d0058970be81419462c05c0240ea747198030d8531d4e00309368d2a6002) (qS 80 (qT 48 27 0x66965ced00a0a3056a04009e05db46924846065e66d000740114a7eda06e00000000a0b20114a7eda06c008a53f6d068004529fb6860004529fb685606fd1992004c07711615c04a05b4e41380480de8c574c0440159d1e9084209efac19d0344eb6ca4e002c334b2e7680262103713d00200cd2cb9da01c0a89d3f6c0180cd2cb9da01609202e2798141b793528f012061b084aa00c1bf84148c00615c451157002) (qS 82 (qT 43 28 0x4a284ca0149a6927640280366e7e884d17f8bac3046146149000e806ea99241b81b373f4461000000010b203754c920d803754c921a01110ec343002221d86856165d1ea00982fa08d58128490b67602416413bee04407b9879f0845182b5020e0033bb9ec1b03ef8a1e030fbe28760058d3493b200881f7c50f00f0fbe287601a3f76409c024271368440326ad8ba10031699b362002) (qS 83 (qT 46 28 0x7eec8138029a1b2e55d00a40297f96d82681dae9bae0460518524001d003754c9206e014bfcb6c308000000020b200dd532481b001baa64906800dd5324818003754c92056059747a8013017d046ac04a0490b67601202c8277dc04401baa64901080067773d83a397b6da720e086cb95740303ef8a1d800b069a49d9002021b2e55d00781f7c50ec01a3f76409c00411093c81700ca463a72080181242d9d8004) (qS 84 (qT 48 28 0xe7241c5500a81b793528f0a610d972ae80a41c0b4bf7b09a09703bf0f046001baa64906e00e5590870c20000000010b2001baa64906c000dd53248680709bd9710600d204cf3685a0709bd97105600b2e8f5004c00be8235604a009216cec048016413bee044072567fba042073f9856803604365caba0307b712265802c00518524002a034d24ec802004365caba01e0f6e244cb01a0dbc9a94780e083141ef8008009216cec004) (qT 45 24 0xfbe287800542292bbf4e1187a47b6000e80a5fe5b606e000000030590297f96d81b00a5fe5b60d00297f96d860014bfcb6c2b10c5d6f801308ee1a80809436c88d8804842c3b3ca022033df7c8e108cd2cb9da0700d515d07034fbe287500164f3b762c00807df143a8034058970be8146518b0170090ea747198033614c753800c9368d2a6002)))))) (qS 79 (qT 47 25 0x1f7c50ea009e067bef91c13579d3cb10020847ea304902300a5fe5b606407a47b6000e80297f96d81b80000000305900a5fe5b606c00a5fe5b60d0067bef91c160052ff2db02a043175be004c08ee1a8080940db22362012042c3b3ca022003b7373283a0b6e16eab070052ff2db00d09e76ec5801003ef8a1d401a19462c05c024064fbbee8030c207d21f00309368d2a6002) (qS 80 (qT 47 28 0x66965ced0141460ad4080278159d1e9084d039a8c3da8460114a7eda0c80cbccda001d004529fb68370000000050b20114a7eda0d80114a7eda1a00ace8f4842c008a53f6d05406fd199200980ee22c2b812816d3904e02406f462ba604409efac19d0689d6d949c00b0cd2cb9da0131081b89e80200cd2cb9da0381513a7ed8060334b2e7680b03e32e1f48141b793528f02406cec8f120306fe105230030ae2288ab802) (qS 82 (qT 44 28 0x4a284ca00a4d3493b200a0114a7eda09a2ff1758604603754c920641461490007403754c9206e000000020b203754c9206c01baa64906808a53f6d05803754c92054165d1ea004c17d046ac04a1242d9d80482c8277dc04403dcc3cf83a1d2b0f1283806ea992403407df143c030fbe2876002c69a49d9002207df143c01e1f7c50ec01a3f76409c012032aed1600c6c5d00ca0062d3366c4002) (qS 83 (qT 46 28 0x7eec8138029a1b2e55d00a404529fb682681dae9bae04600dd532481901461490007400dd532481b8000000020b200dd532481b001baa64906802294fdb416003754c92054059747a8013017d046ac04a0490b67601202c8277dc04400f730f3e0e8db8dd0e683801baa64900d086cb95740303ef8a1d800b069a49d9002021b2e55d00781f7c50ec01a3f76409c00410103ef8600c9a03c16a80181242d9d8004) (qS 87 (qT 14 7 0x20ae429909041b0868216880e) (qS 84 (qT 48 26 0xb93e2cf980a8008a53f6d0ae06365e38e0a61eb5d68d40a4008a53f6d09a1350eacbb846072d103000b7004529fb686e0000000028b2004529fb685801bf4664804c01dc4585704a016d3904e048037a315d3044004529fb684202a9bc95683a0086a2de983607ad75a35030704cc910402c00cbccda002a0840dc4f402007ad75a3501e0e099922081a016d3904e012031b2f1c700e0ec640c34008) (qT 45 25 0x1f7c50f000a819efbe4704d23f51824811814bfcb6c0c83d23db00074052ff2db0370000000182c814bfcb6c0d8052ff2db0680cf7df2382c0297f96d8150862eb7c00984770d40404a1b6446c40242161d9e50110076e6e650745b70b7558380a5fe5b601a7df143a800b279dbb1600403ef8a1d401a6518b017009064fbbee8033081f487c00c9368d2a6002)))))))))
private noncomputable def sFinalc3p18 : ugQ.Proof := (qT 49 24 0x2f3a795f004f46d7b613002083212c6d7808c01d5564a80b705bb5c88003a007c7ec4881b800000002416401f1fb12206c007c7ec48834001f1fb12218000f8fd8910ac0c94613a004c06b293e06025029166a26012004dcf3ad5084066965ced03a07a90687781a0edb262840080179d3caf80340ddc90c1581412f4a1045009010b9952e001837474efe40040d1b415a0800)
private noncomputable def sFinalc3p19 : ugQ.Proof := (qT 48 27 0x66965ced00a0a3056a04009e0de8c574c046065e66d000740114a7eda06e00000000a0b20114a7eda06c008a53f6d068004529fb6860004529fb685606fd1992004c07711615c04a05b4e41380480159d1e9084209efac19d0344eb6ca4e002c334b2e7680262103713d00200cd2cb9da01c0a89d3f6c0180cd2cb9da01609202e2798141b793528f012061b084aa00c1bf84148c00615c45115700205db46924800)
private noncomputable def sFinalc3p20 : ugQ.Proof := (qS 86 (qT 43 28 0x4a284ca0159a6927640280b209df702301baa64906438ddcdc612028c292001d00dd532483704e9c33f8c20000000216406ea99241b09b3b326434094db03205a03754c920a82cba3d401305f411ab02509216cec04813128a4307416b1b0e80e09558982c1a0d3493b2030fbe28760058d3493b2008869a49d900f0fbe287601a1e6b8ce70286c626e100488fb974c00108c2f44f800) (qS 82 (qT 47 27 0x746c65cb02900a5fe5b60564f3b762c00a02161d9e5008c0881aa4982dc3d23db0003a014bfcb6c06e000000018164052ff2db01b0052ff2db03000a5fe5b605610c5d6f8009823b86a02012836c88d8802401f1fb12204209740e1f20740277b7f4a0e04933a58801a02a0a868d030bce9e58800589e76ec5800881505434680f0bce9e58801a1100ecab40285fd75f45604888e63102c01097a15bca000) (qT 47 27 0x10d972ae80291fbb204e005305904efb80460518524000e801baa64901b800000002059006ea992406c006ea99240d0006ea992418000dd532482b02cba3d4004c05f411ab009409216cec012004529fb682102115839683a2d60f5bcd07010234a8dc0d086cb95740181f7c50ec002c1a69276400404365caba00781f7c50ec00d03b5d375c0143f76409c00207826997dc031cfe71ddd00302485b3b0004)))
private noncomputable def sFinalc3p21 : ugQ.Proof := (qS 35 (qS 31 (qT 12 2 0x83e846) (qS 70 (qT 14 7 0x208ca11887a20e10104030808) (qS 65 (qT 17 9 0x100820846020f810f408b7041b200b02034080e) (qT 45 24 0xfbe287800416c298ea701187a47b6000e80a5fe5b606e000000030590297f96d81b00a5fe5b60d00297f96d860014bfcb6c2b10c5d6f801308ee1a80809436c88d8804842c3b3ca022033df7c8e108cd2cb9da0700d515d07034fbe287500164f3b762c00807df143a8034058970be8146518b0170090ea74719803126d1a54c0048a4aefd3800)))) (qS 31 (qS 65 (qS 40 (qT 12 2 0x850800) (qS 40 (qT 49 26 0xc75c40e60a1e53d67de0082147b24d6c01f01bd18ae98118163abd7fa1301078fc0428b7008a53f6d047002294fdb41b8a87e7ad100f00000000050b2002294fdb43000114a7eda15806fd1992009803b88b0ae04a016d3904e0240033df7c8e1080df7d0c9907401526fb898360a87e7ad1018467e8645800b0032f336800541081b89e80200a87e7ad100f08cfd0c8b00680b1d5ebfd01c02da7209c004) (qS 40 (qT 12 2 0x850806) (qS 40 (qT 12 2 0x85083e) (qS 40 (qT 47 26 0x9f7d00b82870ff2e720082106283df007c05904efb811815c5513784c040ac86818b7006ea992411c006ea99241b8aeaad5a203c0000000010b2001baa6490c0003754c92158059747a802600be8235604a01242d9d809000a5fe5b61080d2b03d6c1d0043aff1b8360aeaad5a2061017aadd000b0028c2920015034d24ec80200aeaad5a203c202f55ba00680ae2a89bc07009216cec004) (qS 40 (qT 48 24 0x150fcf5a2050d7a63cf6008228f649ad803e06f462ba604602b0a568909803d5e60148b70114a7eda08e008a53f6d06e0000000050b2004529fb6860004529fb6856037e8cc9004c03b88b0ae04a02da7209c04800cf7df2384202c58bb9283a01526fb89836932e83a2002c019799b4002a1081b89e80201265d074401a015852b4480e02da7209c0041b4ab1615000) (qS 40 (qT 13 4 0x428426116e80e) (qS 40 (qT 47 26 0x36bb1588c2873920e2a8082083141ef807c02c8277dc1186fbe864c848001baa64908e001baa6490dc21b2e55d01e037df43264610000000008b20709bd9710c00e137b2e215802cba3d4026005f411ab04a009216cec0900e4acff741081cfe615a01b021b2e55d0307b712265805800a30a4800a80d3493b2010021b2e55d01e0f6e244cb03401389b42203002485b3b002009f7d00b800) (qS 40 (qT 12 2 0x8508b7) (qS 40 (qT 12 2 0x85080c) (qS 40 (qT 12 2 0x85087a) (qS 40 (qT 47 26 0x9f7d00b82870ff2e720082106283df007c05904efb811801d5b12084c02cbce66a8b7006ea992411c006ea99241b886cb957403c0000000010b2001baa6490c0003754c92158059747a802600be8235604a01242d9d809000a5fe5b61080d2b03d6c1d0043aff1b836086cb9574061017aadd000b0028c2920015034d24ec8020086cb957403c202f55ba006800ead890407009216cec004) (qS 40 (qT 12 2 0x85082e) (qS 40 (qT 16 4 0x8508082402c081a) (qS 40 (qT 17 9 0x8508041021e8213008b7041b200b02034080e) (qS 40 (qT 49 26 0xb36ca0cf0a17f5d7d158082126ed45ae01f01909636bc1180a8e9ac0c16e0b50355a1090007c7ec48847001f1fb1221b897a5082280f00000000048b20189265c6430016a06ab421680624997190ac0325184e804c01aca4f8182500a459a898120071d96faa08406d762b1183a00cb5ff81c1a04bd2841140c1c63533288058016ed722002a076d9314201004bd28411407838c6a6651034029166a26004) (qT 49 26 0x8a53f6d0c01078fc0428b7058eaf5fe84c467e8645800b02a1f9eb4403c008a53f6d06e147b24d6c01f004529fb682382103713d0040233f4322c01a00cbccda00150163abd7fa0380c75c40e6000543f3d688078002294fdb42b01bd18ae9811bca7acfbc010402da7209c00401dc458570280543f3d6880c002a4df71306c06fbe864c83a0067bef91c2100000000142c805b4e4138090037e8cc9004c))))))))))))))))) (qS 79 sFinalc3p18 (qS 80 sFinalc3p19 (qS 83 sFinalc3p20 (qS 77 (qT 43 26 0x33585d6e84d0fbe28780a62c8277dc08c28c292001d00dd532483733585d6e8c20000000216406ea99241b006ea9924341a1ad8498603435b0930ac2cba3d401305f411ab02509216cec04837aafd2508439e5784e0e0033bb9ec1b7df143b002c69a49d900403ef8a1d8068bfc5d6180a21b2e55d0120fbe287801c07971754031ece776500318917871002) (qS 87 (qT 14 7 0x20ae429909041b0868216880e) (qS 84 (qT 46 27 0x20046c5600a800dd532482b8393e78690a61a692764028016b1b0e803e05904efb81181f0910708b7006ea99241b8000000010b2003754c9218000dd532485602cba3d401300be8235604a02485b3b01200297f96d8420185d5c9a0e8043aff1b836034d24ec80c17e14a66002c0146149000a834d24ec8022034d24ec80782fc294cc01a06c626e100481c9f3c3480e047dcba600081d110d03000) (qT 46 25 0x2f3a796800a81373ceb54268c84b1b5e04603e3f624419035924fbe8b716ed722001d00f8fd89106e0000000242c80f8fd89106c01f1fb1221a026e79d6a85803e3f624415064a309d004c1aca4f818128522cd44c0480cd2cb9da0e87a906877834bce9e57c00b1db64c508020179d3caf80685b70b7558144bd28411404821732a5c00637474efe40087c4dd985800)))))))) (qS 65 (qT 17 9 0x10082041f021e8213008b7041b200b02034080e) (qS 79 sFinalc3p18 (qS 80 sFinalc3p19 (qS 83 sFinalc3p20 (qS 90 (qS 87 (qT 14 7 0x20ae429909041b0868216880e) (qS 84 (qT 47 27 0x11241dcf402a001baa649057016b1b0e80b414dc5323c14c1a69276402800f3a59e041f016413bee04609358e4fc16e006ea99241b800000000859000dd5324860001baa6490ac02cba3d4013005f411ab025009216cec0480052ff2db08408abecb700d8069a49d90182a274fd9802c00a30a4800540d3493b20088069a49d900f0544e9fb301a03631370802414dc5323c03808fb974c00103b85c0c3800) (qT 47 24 0xbce9e5a0015064258daf01180eaab25405b8b76b910007403e3f62440dc0000000482c80f8fd89103600f8fd89106800f8fd8910c001f1fb12215864a309d00260d6527c0c04a148b3513009009b9e75aa108334b2e7681d0f520d0ef034bce9e57c0058edb2628400805e74f2be00d0ddc90c158144bd28411402410b9952e0018dd1d3bf90010d1b415a0800))) (qT 44 27 0x9ab62e840b53ef8a1e00a02c8277dc0460d93792f07403754c9206e000000020b203754c9206c01baa64906800dd532486000dd5324856165d1ea004c17d046ac04a1242d9d804804529fb684228c15a8103800ceee7b03607df143c030fbe2876002c0366e7e882a1f7c50f00224a284ca002007df143c01e1f7c50ec01a3f76409c0121389b42200c2d3366c400233585d6e800))))))))
private noncomputable def sFinalc3p22 : ugQ.Proof := (qS 91 (qS 65 (qS 49 (qT 13 5 0x86245b424112885a) (qS 49 (qT 12 2 0x86282e) (qS 49 (qT 12 2 0x8628b6) (qS 49 (qT 12 2 0x86280a) (qS 49 (qT 45 27 0x36f26a51e18ada66b18d16dc0b4bf7b09000dd53248374365caba01e00000000216401baa64906c006ea9924341c26f65c4181c0b4bf7b0b4709bd971056059747a802602fa08d581281242d9d809016413bee044392b3fdd0211cfe615a00d906283df00644365caba03068379b1d0171f7c50ec00b00a30a48005434d24ec802021b2e55d00f03ef8a1d80681242d9d800813efa017000) (qT 47 26 0x1d6d0aec43173920e2a808217686aa2216c3a6b6c46424036bb1588c4a001baa64908e00a30a4800e8003754c921b84365caba03c0000000008b20e9adb1190b40eb68576215802cba3d4026005f411ab04a009216cec09002c8277dc1101ddbb47e821039fcc2b4036083141ef8064086cb95740c1edc4899601601a69276402004365caba03c1edc4899606802485b3b0020076ba6eb800)))))) (qS 79 (qT 47 24 0x3ef8a1d4013d79d3cb1002081d4e8e3305b03d23db00074014bfcb6c0dc0000000182c8052ff2db0360052ff2db0680052ff2db0c000a5fe5b6158218badf002604770d40404a06d911b100902161d9e50110067bef91c21066965ced03801aa2ba0e0684f3b762c00801f7c50ea00d0058970be81419462c05c0246c298ea7001849b4695300108a4aefd3800) (qS 86 (qT 16 12 0x30ac809e18b630901868185a083808341018081408082806) (qS 80 (qT 48 27 0x66965ced00a0a3056a04009e061b084aa0b6065e66d000740114a7eda06e00000000a0b20114a7eda06c008a53f6d068004529fb6860004529fb685606fd1992004c07711615c04a05b4e41380480de8c574c0440159d1e9084209efac19d0344eb6ca4e002c334b2e7680262103713d00200cd2cb9da01c0a89d3f6c0180cd2cb9da01609202e2798141b793528f0121bf84148c00615c45115700205db46924800) (qS 87 (qT 13 3 0x42b915886c) (qS 81 (qS 92 (qT 43 27 0x888761a2e0af87d8845103754c920aed3493b20140144ca6202b04e26d0885b0a30a48007403754c920dc000000042c8144ca6203302221d86856165d1ea00982fa08d58128490b67602416413bee04407b9879f0848920ee7a0e0033bb9ec1b0d3493b2030fbe28760058d3493b2008869a49d900f0fbe287601a36313708025c9bcf6480188fb974c00117f8bac3000) (qS 77 (qT 14 9 0x209a42d8860416885621088142020806) (qT 43 27 0x14bfcb6c26806ea99245c8f7ed8dd8a203754c9215cd3493b20280f730f3e04f024a739b0b60a30a4800e803754c921b800000004590297f96d85801baa6490a8165d1ea01302fa08d58250490b67604816413bee0884c49fedc0e00dd532481a069a49d90307df143b005869a49d9008834d24ec80f0402506b81a1b189b8402503c499a001847dcba60010bfc5d61800))) (qS 82 (qT 45 26 0x22483b9e81484eeabb948a2052ff2db0574f3b762c02803a9d1c6616c16f52f340740297f96d83700000000c2c8052ff2db0c00297f96d85610c5d6f802608ee1a80812836c88d8809042c3b3ca04403e3f624421004d996e20daf3a7962005803ce5f2602a4f3b762c011073caf09c0705e74f2c40341cf2bc2701639c907154091142f6f08018b05b8ecd0044bb88f6f000) (qS 49 (qT 13 3 0x218a158866) (qS 49 (qT 12 2 0x86282e) (qS 49 (qT 12 2 0x8628b6) (qS 49 (qT 12 2 0x86280a) (qS 49 (qT 47 25 0x17f5d7d15862ca31602e0148052ff2db02b93f30a32285b266cef7c2090014bfcb6c0dc4cd9def843082f3a796205f0000000060b213dc761970c027b8ec32e158218badf002604770d40404a06d911b100902161d9e5011054a1cb40c210675a47f883a1662b712b06cc49e2e7400c8ca31602e01801e91ed8002a279dbb1600406518b01700781b6446c40020779dc08a000) (qS 84 (qT 49 26 0x2febafa2b0150050ab047f06225e94208a052003e3f62442b8099cd663216c1331c396b090016ed722003a001f1fb1221b80000000091640998e1cb585a02855823f82b00c94613a013006b293e06094029166a2604803212c6d78220161cbc31e1080789d3ee907409376a2d7038024718c1b41b04bd2841140c1c635332880580edb26284020097a5082280f0718d4cca20680522cd44c008042c8de47800) (qT 45 24 0xfbe2878005400a5fe5b6188753a38cc16c3d23db00074052ff2db0370000000182c814bfcb6c0d8052ff2db068014bfcb6c2b10c5d6f801308ee1a80809436c88d8804842c3b3ca022033df7c8e108cd2cb9da0700d515d07034fbe287500164f3b762c00807df143a8034058970be8146518b0170096c298ea7001926d1a54c0048a4aefd3800)))))))))))))) (qS 76 sFinalc3p2 (qS 61 (qS 90 (qT 45 26 0x106283df016873920e2a87a675a47f884c17655b79e2dc06ea992411c07a70fbc07400dd53248374365caba01e00000000216400dd5324860006ea99242b02cba3d4013017d046ac09409216cec0480b209df702200a5fe5b610800ceee7b06c4365caba0303ef8a1d80160051329880a869a49d900404365caba01e07df143b00d19d691fe20381242d9d800883ae2663800) (qS 70 (qT 46 27 0x1fbb204e008ca59a0cd902d40d93792f07400dd532481ba1b2e55d00780000000082c803754c9206c006ea99241a000dd5324860003754c92158165d1ea004c05f411ab01281242d9d80480b209df7011004529fb684239c9071540e000ceee7b03621b2e55d00c0fbe2876002c00d9b9fa20a869a49d9002021b2e55d00781f7c50ec01a3f76409c00411162b69200c0490b676001021158396800) (qT 46 27 0x1a0de6c7408c1250aef602d0e7241c5507a0364de4bc1d003754c9206e86cb957401e0000000020b200dd532481b001baa649068003754c9218000dd5324856059747a8013017d046ac04a0490b67601202c8277dc0440114a7eda10800ceee7b0362f39608600c886cb95740303ef8a1d800b00366e7e882a1a692764008086cb957401e07df143b0068d06f363a00e0490b676001108399feb800))) (qS 50 (qT 13 4 0x43242411288c2) (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 12 2 0x8648b7) (qS 50 (qT 14 8 0x219087a82410c221808562108836) (qS 35 sFinalc3p6 (qS 35 (qT 12 2 0x8468b7) (qS 35 sFinalc3p7 (qS 35 (qS 65 (qT 17 9 0x100820423021e8213008b7041b200b02034080e) (qS 79 (qT 49 24 0x2f3a795f004f46d7b6130020803aaac95016e0b76b910007400f8fd89103700000000482c803e3f62440d800f8fd891068003e3f624430001f1fb1221581928c27400980d6527c0c04a0522cd44c024064258daf011004dcf3ad5084066965ced03a07a90687781a0edb262840080179d3caf80340ddc90c1581412f4a1045009010b9952e001837474efe40040d1b415a0800) (qS 80 (qT 48 27 0x66965ced00a0a3056a04009e065e66d000740114a7eda06e00000000a0b20114a7eda06c008a53f6d068004529fb6860004529fb685606fd1992004c07711615c04a05b4e41380480de8c574c0440159d1e9084209efac19d0344eb6ca4e002c334b2e7680262103713d00200cd2cb9da01c0a89d3f6c0180cd2cb9da01609202e2798141b793528f012061b084aa00c1bf84148c00615c45115700205db46924800) (qS 82 (qS 85 (qT 46 28 0xa76b59adc2ab122f0e200a08e68d3e20279f7c50ec00820518524001d003754c9206e0000000082c803754c9206c006ea99241a000dd5324860003754c92158165d1ea004c05f411ab01281242d9d80480b209df7011004529fb684238ecfb0ee0e032896ef38341891787100c11f72e9800241a69276400886245e1c401e11cd1a7c40602ff175860140490b67600494ed6b35b810589819df6032d1b2da5e006) (qT 46 28 0x5182b50202aa2483b9e80a49e76ec5802800a34b7b98461a1a136782dc3d23db000740297f96d81b8000000060b20297f96d81b0052ff2db06800a5fe5b61800297f96d85610c5d6f801304770d40404a0db22362012085876794044033df7c8e108026ccb71036bce9e58800b13cedd8b00220e795e1380705e74f2c401a0e795e138058e7241c5501228c15a8100388a17b7840062c16e3b340089a09184b800)) (qS 83 (qT 47 27 0xfdd90270029a1b2e55d0052028c2920007400dd532480dc0000000102c803754c92036003754c92068003754c920c0006ea9924158165d1ea002602fa08d5804a0490b676009016413bee011004529fb682102115839683a2d60f5bcd07010234a8dc0d086cb95740181f7c50ec002c1a69276400404365caba00781f7c50ec00d03b5d375c0143f76409c00207826997dc031cfe71ddd00302485b3b0004) (qS 84 (qT 49 27 0x52cd066c802a03cbd4906c14c21b2e55d00a4054807a60c23037dadbfe42dc028c292000e8003754c9206e000000001059000dd532481b0003754c920d0000dd53248600006ea99242b0059747a8013002fa08d5809401242d9d8048016413bee02200114a7eda108083141ef80700a668fb5403604365caba0182d560d53c00b00d3493b20040086cb957401e0b558354f00d03cbd4906c03802485b3b00080c6af906f800) (qT 47 24 0xbce9e5a001500755592a02dc5bb5c88003a01f1fb12206e00000002416407c7ec4881b007c7ec48834007c7ec4886000f8fd8910ac325184e801306b293e060250a459a8980483212c6d7808809b9e75aa108334b2e7681d0f520d0ef034bce9e57c0058edb2628400805e74f2be00d0ddc90c158144bd28411402410b9952e0018dd1d3bf90010d1b415a0800))))))) (qS 35 sFinalc3p8 (qS 35 (qS 67 (qT 14 11 0x188642608b781e083020788122039808e018802) sFinalc3p17) (qS 35 sFinalc3p9 sFinalc3p21)))))))))))))))
private noncomputable def sFinalc3p23 : ugQ.Proof := (qT 46 25 0x302c4370808205de16a001f821b2e55d086212b47d9220009c4da1109009f17b2f22500ae474b508e003754c921b8000000008b2012539cd81a8024a739b066003754c9217804e26d08858003754c92150059747a804c017d046ac1280490b67604802c8277dc1101849dd570367016af5700b0028c292002a069a49d90080380b57ab81a106283df00200490b676004)
private noncomputable def sFinalc3p24 : ugQ.Proof := (qT 44 24 0xfbe2876008216413bee04601baa64906424ee6daf08c01dbbb3e052138685b48920a5fe5b609003754c9208e0a30a48007401baa64906e000000010b2052ff2db05801baa6490540b2e8f5004c0be8235604a09216cec04807c21aa483a16fbd24683434d24ec802020c507be012127736d78100787e8c480c17a39ad2002064df04c800)
private noncomputable def sFinalc3p25 : ugQ.Proof := (qT 48 25 0x2f3a795f009e8daf6c26008205b70b75589204dcf3ad509005bb5c88007400f8fd89106e026e79d6a8c00000000090b200f8fd89106c007c7ec4886800f8fd89105e00f8fd891054064a309d004c06b293e0604a0522cd44c0480c84b1b5e0440334b2e7683a07a9068778341db64c50802005e74f2be01a12f4a104501200eaab25400a021732a5c0060dd1d3bf900207c4dd985800)
private noncomputable def sFinalc3p26 : ugQ.Proof := (qT 47 29 0x2a4edca600a00e6a30f6a14d4e01eede027823f51824849019efbe4709003d23db000e8014bfcb6c1b8000000018590052ff2db06c0052ff2db0d0014bfcb6c178067bef91c2c0052ff2db054043175be009808ee1a8081280db22362024042c3b3ca0440a4942bfe0685e74f2c400b0a93b729801309e76ec580200a93b72980381df19f8340602a4edca600b08f678cbd0120735187b5020127fdcba80305a30eb060030740345f9002)
private noncomputable def sFinalc3p27 : ugQ.Proof := (qT 45 28 0x73caf09c050067bef91c2b179ea509614c076556a30740297f96d83700000000c2c80a5fe5b60d80f8fd8910680297f96d82f014bfcb6c15043175be009823b86a0204a0db2236202410b0ecf28110026ccb7106d79d3cb1002c05cb25b74151cf2bc2700993cedd8b00401cf2bc2701c179d3cb100d073caf09c058e7241c550245e7a942580e209602f94051142f6f08018b05b8ecd00453807bb7800)
private noncomputable def sFinalc3p28 : ugQ.Proof := (qT 45 28 0x73caf09c0500297f96d82b93baaee5214c1f1fb12209003b2ab5183a014bfcb6c1b81f1fb122180000000030b20297f96d82f014bfcb6c15043175be009823b86a0204a0db2236202410b0ecf28110026ccb7106d79d3cb1002c05cb25b74151cf2bc2700993cedd8b00401cf2bc2701c179d3cb100d073caf09c058e7241c550244eeabb9480e18ce16b0c051142f6f08018b05b8ecd00453807bb7800)
private noncomputable def sFinalc3p29 : ugQ.Proof := (qT 46 25 0x2f3a796800a816dc2dd562484dcf3ad509016ed722001d00f8fd89106e09b9e75aa300000000090b203e3f62441b007c7ec4886803e3f62441780f8fd8910541928c27401306b293e0604a148b35130120c84b1b5e0440cd2cb9da0e87a906877834bce9e57c00b1db64c508020179d3caf80692f4a104501203aaac95002821732a5c00637474efe40087c4dd985800)
private noncomputable def sFinalc3p30 : ugQ.Proof := (qT 45 25 0xdbc9a947864418a0f7c05a1c26f65c40f803754c9212001baa64906e86cb957403c03ef8a1d82f80000000216401baa64906c006ea992434003754c92160165d1ea00980be8235604a0490b67602405904efb811003754c9208473f9856803621b2e55d018341bcd8e80b80a30a48005434d24ec802021b2e55d00f0239e1bb20301242d9d8009605522cf800)
private noncomputable def sFinalc3p31 : ugQ.Proof := (qT 46 24 0x92546f5e02a026e79d6a8ac0e21babcc2482ddae44007401f1fb1221b8000000048b201f1fb1221b01757c4d986801f1fb12217807c7ec488540c94613a013035949f0304a0a459a89812064258daf04406f3b9c5a0e84816c3840344485347700b0edb262840200890a68ee06897a5082281202e9fe38202810b9952e0061ba3a77f200833585d7a800)
private noncomputable def sFinalc3p32 : ugQ.Proof := (qS 31 (qS 70 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x4324231114810) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x4234231114810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qT 43 25 0x4bd509e984603754c920c9e3204d142321b2e55d0290b8060e789214bfcb6c1200dd532482380dd5324837000000010b20a5fe5b60b006ea992415059747a80260be8235604a1242d9d80905904efb8110291349dc1d20c507be03813bab673069f7c50ec00b028c292001534d24ec80201f7c50ec034f190268a041b5a0f30c0609216cec004) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x84683e) (qS 65 (qT 47 25 0x640b3232808206f462ba608c0114a7eda190237c72f9046147b24d6c03e045264c5d1142a1f9eb441480cf7df23848008a53f6d08e008a53f6d0dc00000000a2c8067bef91c2c004529fb6854037e8cc9009807711615c1280b69c827024017785a8003a0082f1c6606d16cd2eb300b0065e66d00150840dc4f4020116cd2eb303408df1cbe40400b69c8270020da558b0a800) sFinalc3p24)))))))))))))) (qS 78 (qS 65 (qT 46 25 0x302c437080820bbc2d4002705420c0af08c067108afe0f821b2e55d052014bfcb6c24001baa64908e003754c921b8000000008b2003754c921780297f96d858003754c92150059747a804c017d046ac1280490b67604802c8277dc1101849dd5703609f17b2f20c9c05abd5c02c068120e800a81a6927640200e02d5eae0682a10605780e01242d9d801043230fe8800) (qS 79 sFinalc3p25 (qS 83 (qS 80 sFinalc3p26 (qT 45 29 0x13cedd8b00a0379e3978053110544ae00f89086451d12419efbe470900297f96d83700000000c2c80a5fe5b60d80297f96d8680297f96d82f033df7c8e1600a5fe5b60a8218badf004c11dc350102506d911b101208587679408822483b9e83a21ad08c241a09e76ec580c2f3a796200580f48f6c002a4f3b762c01109e76ec580785e74f2c40345149d28c0121bcf1cbc00800d91c52a0306bcb17900040ef0047a800)) (qS 86 (qS 80 sFinalc3p27 (qS 84 (qT 47 28 0x9086451d01504206e27a02800ace8f48456091b426740a6008a53f6d0dc00000000a2c802294fdb43600cf7df23868008a53f6d0bc0114a7eda1500dfa332402601dc4585704a02da7209c0900de8c574c11008432b4b81d004178e330360717874880640840dc4f40c1be7a1ed601600cbccda002a1081b89e80440840dc4f407837cf43dac0d043bd84ca012091b4267401c062f993e60281674fa3e001048aaa087800) (qT 46 24 0x92546f5e02a026e79d6a8ac13dd1744c24807c7ec4886e0000000122c807c7ec4886c05d5f13661a007c7ec4885e01f1fb122150325184e804c0d6527c0c12829166a260481909636bc1101bcee71683a1205b0e100d11214d1dc02c05bb5c8800a8edb262840200890a68ee06897a5082281202e9fe38202810b9952e0061ba3a77f200833585d7a800))) (qS 87 (qT 13 3 0x42b915886c) (qS 80 sFinalc3p28 (qS 84 (qT 47 28 0x9086451d01504206e27a028004529fb6857077c4682d0a6033df7c8e1200114a7eda1b8067bef91c600000000028b2008a53f6d0bc0114a7eda1500dfa332402601dc4585704a02da7209c0900de8c574c11008432b4b81d004178e330360717874880640840dc4f40c1be7a1ed601600cbccda002a1081b89e80440840dc4f407837cf43dac0d043bd84ca012077c4682d01c02f1a17580281674fa3e001048aaa087800) sFinalc3p29))))))) (qS 94 (qS 65 (qT 47 24 0xd2764a1b0104032f336802f406de9f7e046127b720ab03e150fcf5a20a402294fdb424004529fb6847004529fb686e0000000051640114a7eda1600dfa332402601dc4585704a02da7209c0900de8c574c11002294fdb4210169b075b83a010d45bd306c07fecb3040ca425a28d20160840dc4f40201212d146903401b7a7df80380b69c8270020da558b0a800) (qT 46 24 0xbce9e5a0020931b6e84d09c03e3f62442400f8fd89106e01f1fb122300000000090b203e3f62441b007c7ec488681928c27401306b293e0604a148b35130120c84b1b5e04403e3f6244108334b2e7683a1ea41a1de0d2f3a795f002c1ac023f9a0a1db64c508020179d3caf80692f4a104501203aaac95002821732a5c00637474efe40086cbe00f4800)) (qS 32 (qT 12 2 0x84082e) (qS 32 (qS 65 (qT 16 4 0x80820840402c081a) (qT 47 24 0xbce9e5a001043772430562f1397ed49584e01f1fb12206e00000002416407c7ec4881b007c7ec48834007c7ec4886000f8fd8910ac325184e801306b293e060250a459a8980483212c6d7808809b9e75aa108334b2e7681d0f520d0ef034bce9e57c0058edb2628400805e74f2be00d25e94208a01203aaac95001410b9952e0018dd1d3bf90010d1b415a0800)) (qS 32 sFinalc3p15 (qT 43 25 0x24d1d06304004ee39c213956a94b080f9658724f82908a53f6d09003754c920dc000000042c80dd532483600dd532486803754c920bc114a7eda1600dd532482a0b2e8f5004c17d046ac0942485b3b0120b209df70220067773d836fbe287600580f730f3e0a9a6927640100fbe287601a16b4e61b02415c8e96a03011c8310c0148866331800))))))) (qS 90 (qS 70 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x4324231114810) (qS 50 sFinalc3p30 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x4234231114810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qT 43 25 0x4bd509e984603754c920c9e3204d142321b2e55d02906680ea789214bfcb6c1200dd53248238518524003a01baa64906e0000000216414bfcb6c1600dd532482a0b2e8f5004c17d046ac0942485b3b0120b209df70220522693b83a418a0f7c07027756ce60d3ef8a1d801634d24ec80201f7c50ec034f190268a041b5a0f30c0609216cec004) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x8468b4) (qS 65 (qT 46 24 0xc0b10dc202080b209df7046003754c92190418a0f7c0b405de16a000f82a10605788a086cb9574148052ff2db090006ea992423800dd532486e0000000022c80297f96d858003754c92150059747a804c017d046ac1280490b67604806127755c0d9c05abd5c02c00a30a4800a81a6927640200e02d5eae068024a739b00c01242d9d801043230fe8800) sFinalc3p24)))))))))))))) (qS 65 (qT 46 25 0x302c437080821508302bc2301c5c1c2d0b405de16a000f821b2e55d052014bfcb6c24001baa64908e003754c921b80297f96d8c00000000022c800dd532485e003754c92150059747a804c017d046ac1280490b67604802c8277dc1101849dd57036094b7cd3c0c9c05abd5c02c00a30a4800a81a6927640200e02d5eae0682a10605780e01242d9d801043230fe8800) (qS 79 sFinalc3p25 (qS 83 (qS 80 sFinalc3p26 (qT 45 29 0x13cedd8b00a0379e3978053110544ae02d09086451d12419efbe470900297f96d83700000000c2c80a5fe5b60d80297f96d8680297f96d82f033df7c8e1600a5fe5b60a8218badf004c11dc350102506d911b101208587679408822483b9e83a21ad08c241a09e76ec580c2f3a796200580f48f6c002a4f3b762c01109e76ec580785e74f2c40345149d28c0121bcf1cbc00800d91c52a0306bcb17900040ef0047a800)) (qS 86 (qS 80 sFinalc3p27 (qS 84 (qT 46 28 0x8920ee7a02a034d24ec80a00114a7eda2b058a13f6a0a6042195a5c0f800dd532486e0000000022c800dd532486c00a5fe5b61a000dd532485e003754c92150059747a804c017d046ac1280490b67604802c8277dc1101157d96e03602d6361d00c8069a49d9030544e9fb300b0028c292002a069a49d90088069a49d901e0a89d3f660680d8c4dc20120b1427ed40381c155a3880a023ee5d300081f0edd18800) sFinalc3p31)) (qS 87 (qT 13 3 0x42b915886c) (qS 80 sFinalc3p28 (qS 84 (qT 46 28 0x8920ee7a02a034d24ec80a0006ea99242b853714c8f0a6042195a5c0f8052ff2db090003754c921b80297f96d8c00000000022c800dd532485e003754c92150059747a804c017d046ac1280490b67604802c8277dc1101157d96e03602d6361d00c8069a49d9030544e9fb300b0028c292002a069a49d90088069a49d901e0a89d3f660680d8c4dc20120a6e2991e038197d60cb00a023ee5d300081f0edd18800) sFinalc3p29)))))))) (qS 70 (qT 45 27 0x3fe4ea2e42329668336416a0a5fe5b609001baa649047009dc73841d003754c920dd0d972ae807800000000859006ea99241780a5fe5b60b001baa649054059747a802602fa08d581281242d9d809016413bee04439c9071541c0019ddcf60d886cb95740607df143b002c01ee61e7c150d3493b2008086cb957403c0fbe287601a3fe4ea2e4082117aee4a0301242d9d800812b411a6800) (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 12 3 0x8648b5832) (qS 50 sFinalc3p30 (qS 65 (qT 47 27 0x1ce4838aa0208006ea9924320daec562308c053434ff516a0e4acff740f80297f96d848001baa64908e001baa6490dc21b2e55d01e00000000045900297f96d858001baa6490a80165d1ea013002fa08d582500490b676048016413bee0880e7f30ad00d83595dbbb419021b2e55d0307b712265805800a30a4800a80d3493b2010021b2e55d01e0f6e244cb0341b5d8ac4603802485b3b002043230fe8800) (qT 44 25 0xfbe28780082052ff2db064d8531d4e0b519efbe4709017237f1b074052ff2db06e000000030b2052ff2db06c0297f96d8680cf7df23858052ff2db054218badf004c23b86a0204a1b6446c404842c3b3ca044334b2e7683806a8ae83834fbe2875002c03b7373282a9e76ec580201f7c50ea01a6518b0170121056af0f80c49b469530024ba1677b800))))))))))
private noncomputable def sFinalc3p33 : ugQ.Proof := (qT 44 25 0x42b2217709c4365caba086b910790d84601baa64906478c8134508c0a5fe5b609003754c9208e01baa64906e000000010b2052ff2db05801baa6490540b2e8f5004c0be8235604a09216cec04816413bee044100ec12583a1fb60b0d8347df143b002c1c40be7b82834d24ec80200fbe287601a3c6409a281020db6e8d80c83141ef800809216cec004)
private noncomputable def sFinalc3p34 : ugQ.Proof := (qT 46 27 0xead6c7a6850368d1d61a0f842c3b3ca046014bfcb6c192febafa2b08c07c7ec4882400a5fe5b608e014bfcb6c1bb28c580b807800000000c2c80f8fd891058014bfcb6c150218badf004c08ee1a8081281b6446c40481ce4838aa0e8e5edb69c834328c580b80c179d3cb1002c03d23db000a89e76ec58020328c580b80782f3a796201a5fd75f456040a5f8166280c2bc1f9d860201b6446c4004)
private noncomputable def sFinalc3p35 : ugQ.Proof := (qT 46 24 0xbce9e588020842c3b3ca046014bfcb6c19063a4e59908c0e2df577e2481f1fb1220900297f96d82381e91ed80074014bfcb6c1b8000000030b203e3f6244160052ff2db0540862eb7c013023b86a0204a06d911b101201658724e83a10c5eee560d09e76ec5802019462c05c04831d272cc81004b810f460300b266374006126d1a54c0080f325a69800)
private noncomputable def sFinalc3p36 : ugQ.Proof := (qT 47 27 0x1ce4838aa02081c959fee83f0daec562308c00a5fe5b6120006ea9924238006ea992437086cb95740780052ff2db1800000000022c8006ea99242f000dd532485400b2e8f50098017d046ac12802485b3b02400b209df7044073f9856806c106283df00c810d972ae8183db89132c02c005185240054069a49d9008010d972ae80f07b71226581a0daec562301c09c26ba3402802485b3b002043230fe8800)
private noncomputable def sFinalc3p37 : ugQ.Proof := (qT 47 28 0x66965ced0141460ad40802781f1970fa44902b3a3d21090065e66d000e802294fdb41b800000002859008a53f6d06c008a53f6d0d002294fdb41780ace8f4842c008a53f6d05406fd199200980ee22c2b812816d3904e02406f462ba604409efac19d0689d6d949c00b0cd2cb9da0131081b89e80200cd2cb9da0381513a7ed8060334b2e7680b0dbc9a94781203676478901837f08291801857114455c01039a8c3da800)
private noncomputable def sFinalc3p38 : ugQ.Proof := (qS 86 (qS 84 (qT 48 26 0xf533c30300a8019efbe470ac328c580b80a40181f913707e0052ff2db06e0000000030b20052ff2db06c00f8fd8910680052ff2db05e0052ff2db0540218badf004c023b86a0204a01b6446c4048042c3b3ca04402f63d27c83a051f0d18883801d08a2410360417916c60320ca31602e03092371e32802c00f48f6c002a09e76ec580200ca31602e01e1246e3c6501a01b6446c4004053ee717c000) sFinalc3p31) (qS 87 (qT 13 3 0x42b915886c) (qS 84 (qT 50 26 0x9fbc4973a02a0019efbe470ae1f97b7073029004bdec39a87e01373ceb5424000cf7df2386e000000001e2c800cf7df2385e009b9e75aa16000cf7df23854014f74cb601300594d090504a0111eac3a81200a6e9417904401d4b646020e80c3c622d6038016095b8ce0d80c7fe5cec03207e5edc1cc0c17a81aaa1c02c0098d9a3800a818c294edc02007e5edc1cc0782f503554381a0111eac3a80100e163f447000) sFinalc3p29)))
private noncomputable def sFinalc3p39 : ugQ.Proof := (qT 47 27 0x5e74f2be0282f3a79620041060c71fe007e067bef91c1200297f96d81b804bcf8de0600000000060b2014bfcb6c0d8014bfcb6c1a0052ff2db02f01075cc8b058014bfcb6c0a810c5d6f8013023b86a02025036c88d8804810b0ecf280880544e9fb60e82b7a7ee601a01e91ed8002a179d3caf804c4f3b762c0080179d3caf80e02f3a795f0161c39d39bb0241d306e698018558307aac0104d9f2e32000)
private noncomputable def sFinalc3p40 : ugQ.Proof := (qT 47 27 0x33df7c8e02b80efff90781f24951bd780a01977fab220fc052ff2db01b80000000605907c7ec48806c07c7ec4880d0052ff2db01780a5fe5b602a0862eb7c004c11dc350100941b6446c401208587679402205e7a942583a1703722d206811eebbdfc0c824951bd78185e74f2c4002c07a47b600054492a37af0088aa9969520100492a37af01e179d3cb100345bf369212048811e44ba4010910cc693000)
private noncomputable def sFinalc3p41 : ugQ.Proof := (qT 46 24 0xbce9e5a002a098db742687e03e3f62442400f8fd89106e01f1fb122300000000090b203e3f62441b007c7ec488681928c27401306b293e0604a148b35130120c84b1b5e04403e3f6244108334b2e7683a1ea41a1de0d2f3a795f002c0b76b91000a9db64c508020179d3caf80692f4a104501203aaac95002821732a5c00637474efe40086cbe00f4800)
private noncomputable def sFinalc3p42 : ugQ.Proof := (qS 65 (qT 16 4 0x80820840402c081a) (qS 80 sFinalc3p39 (qS 31 (qS 87 sFinalc3p40 (qS 84 (qT 47 27 0xe8d8cb9602a007c7ec4885703ea424d183e3b6c98a101400ef88d05a1f81757c4d9848007c7ec4886e02eaf89b31800000000122c803e3f62442f007c7ec48854064a309d00980d6527c0c128148b3513024064258daf044053714c8f0740d2126a1e0d013bdbba141903b6c98a1030810de8f8805805bb5c8800a876d9314201103b6c98a101e1021bd1f10341e7baef48048286c28d6001046ea8677000) sFinalc3p41)) (qT 12 2 0x83e87e))))
private noncomputable def sFinalc3p43 : ugQ.Proof := (qS 70 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x43242310a4810) (qS 50 sFinalc3p5 (qS 61 (qS 90 (qT 45 26 0x106283df016873920e2a87a00dd532483219d691fe214814bfcb6c12003754c9208e013b8e7083a006ea99241ba1b2e55d00f0000000010b20297f96d82c006ea9924150165d1ea00980be8235604a0490b67602405904efb811000ceee7b06c4365caba0303ef8a1d801600f730f3e0a869a49d900404365caba01e07df143b00d012539cd80301242d9d800886461fd1000) (qT 45 27 0x52cd066c82d403754c920c8ff93a8b908c052ff2db04800dd5324823804ee39c20e801baa64906e86cb957403c0000000042c80a5fe5b60b001baa649054059747a802602fa08d581281242d9d809016413bee04439c9071541c0019ddcf60d886cb95740607df143b002c01ee61e7c150d3493b2008086cb957403c0fbe287601a3fe4ea2e4082117aee4a0301242d9d800812b411a6800)) (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x42342310a4810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qS 67 (qT 14 9 0x1886214a07820c081e2049808e018802) (qS 65 (qS 78 (qT 47 26 0x392b3fdd04e73920e2a80821095a3ec908c003754c9219036bb1588c290052ff2db090003754c9211c003754c921b84365caba03c0000000008b20052ff2db0b0003754c9215002cba3d4026005f411ab04a009216cec09002c8277dc1101cfe615a01b021b2e55d0307b71226580580eedda3f40a80d3493b2010021b2e55d01e0f6e244cb03400929ce6c03020c507be00400490b676004) sFinalc3p33) (qT 46 24 0xbce9e58802080f325a69846014bfcb6c19063a4e59908c0e2df577e2481f1fb1220900297f96d82381e91ed80074014bfcb6c1b8000000030b203e3f6244160052ff2db0540862eb7c013023b86a0204a06d911b1012042c3b3ca04405961c93a0e84317bb95834279dbb1600806518b0170120c749cb3204012e043d180c02c998dd001849b46953002))) (qS 35 sFinalc3p9 (qS 35 (qT 14 7 0x284621ea08c20e10104030808) (qS 65 (qS 31 (qS 40 (qT 12 2 0x850800) (qS 40 (qT 48 27 0x31d71039850147b24d6c03eead6c7a68082037a315d3046004529fb68640cdc47b6608c087abd645852019efbe47090008a53f6d08e004529fb686e2a1f9eb440780000000028b200cf7df23858004529fb685401bf4664804c01dc4585704a016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a066e23db3010016d3904e004) (qS 40 (qT 12 2 0x850806) (qS 40 (qT 12 2 0x85083e) (qS 40 (qT 49 27 0xc75c40e614028f649ad807d12b607d4808201bd18ae982300114a7eda1901eb4777281180a593466805200cf7df23848002294fdb4238008a53f6d0dc369562c2a0780000000014590033df7c8e160008a53f6d0a801bf4664804c00ee22c2b825005b4e4138120086461fd1074004178e3303606d2ac58541827422d9f700b0019799b400540840dc4f402006d2ac58540f04e845b3ee0680f5a3bb94020016d3904e004) (qS 40 (qT 47 25 0xa87e7ad105028f649ad807d902cc8ca02081bd18ae9823004529fb686408df1cbe411808a4c98ba1480cf7df23848008a53f6d08e008a53f6d0dc00000000a2c8067bef91c2c004529fb6854037e8cc9009807711615c1280b69c827024017785a8003a0082f1c6606d16cd2eb300b0065e66d00150840dc4f4020116cd2eb303408df1cbe40400b69c8270020da558b0a800) (qS 40 (qT 12 2 0x850852) (qS 40 (qT 13 4 0x428423102080c) (qS 40 (qT 13 4 0x42842310a4810) (qS 40 (qT 12 2 0x85080c) (qS 40 (qT 12 2 0x85087a) (qS 40 (qT 49 27 0xc75c40e614028f649ad807d12b607d4808201bd18ae982300114a7eda1901eb477728118073bc362e85200cf7df23848002294fdb4238008a53f6d0dc2a1f9eb440780000000014590033df7c8e160008a53f6d0a801bf4664804c00ee22c2b825005b4e4138120086461fd1074004178e330360543f3d6881827422d9f700b0019799b400540840dc4f40200543f3d6880f04e845b3ee0680f5a3bb94020016d3904e004) (qS 40 (qT 12 2 0x85082e) (qS 40 (qT 16 4 0x8508082402c081a) (qS 40 (qT 17 7 0x21420104087a0429020d90058101a) (qS 40 sFinalc3p34 (qT 48 27 0x1dc45857050147b24d6c03eead6c7a68082037a315d3046004529fb68640cdc47b6608c087abd645852019efbe47090008a53f6d08e004529fb686e2a1f9eb440780000000028b200cf7df23858004529fb685401bf4664804c016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a066e23db3010016d3904e004031d71039800))))))))))))))))) (qT 17 7 0x20fa0104087a0429020d90058101a)) sFinalc3p35))))))))))))))) (qS 32 (qT 12 2 0x84082e) (qS 32 (qS 63 (qS 65 sFinalc3p36 (qS 79 sFinalc3p25 (qS 82 (qS 80 sFinalc3p37 (qT 48 28 0x4206e27a00a03bcc991c40a412f3e378009e9d6d949c00820a47485b4092056747a420900114a7eda06e00000000a0b20114a7eda06c008a53f6d0680114a7eda05e02b3a3d210580114a7eda05406fd1992004c07711615c04a05b4e41380480de8c574c04401b3b23c483a094164ce8034032f3368002a2103713d002206b249f7d01c025e7c6f001806b249f7d0161868f45608120fb73dfd200612b41042880207e35fc6a000)) sFinalc3p38))) sFinalc3p42) (qS 32 sFinalc3p15 (qS 31 (qT 44 27 0x55aa52c203e5182b50204008a53f6d09002771ce107401baa64906eb2c3927c078000000010b201baa64906c00dd532486801baa64905e04529fb685801baa6490540b2e8f5004c0be8235604a09216cec04816413bee0440067773d8362cb0e49f0307df143b002c03dcc3cf82a34d24ec80202cb0e49f01e0fbe287601a0b5a730d81205723a5a80c023906218021bd57e92800) (qS 90 (qT 44 27 0x55aa52c20b45182b50204008a53f6d09002771ce107401baa64906eb2c3927c078000000010b201baa64906c00dd532486801baa64905e04529fb685801baa6490540b2e8f5004c0be8235604a09216cec04816413bee0440067773d8362cb0e49f0307df143b002c03dcc3cf82a34d24ec80202cb0e49f01e0fbe287601a0b5a730d81205723a5a80c023906218021bd57e92800) (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 12 3 0x8648b5832) (qS 50 sFinalc3p30 (qS 65 (qT 47 27 0x1ce4838aa0208006ea992432029a1a7fa8b5072567fba07c36bb1588c2300297f96d848001baa64908e001baa6490dc21b2e55d01e00000000045900297f96d858001baa6490a80165d1ea013002fa08d582500490b676048016413bee0880e7f30ad00d83595dbbb419021b2e55d0307b712265805800a30a4800a80d3493b2010021b2e55d01e0f6e244cb0341b5d8ac4603802485b3b002043230fe8800) (qT 44 24 0xfbe2876008201baa64906404df85fb0b51658724e8400b79ed6a08c0402506b8920a5fe5b609003754c9208e0a30a48007401baa64906e000000010b2052ff2db05801baa6490540b2e8f5004c0be8235604a09216cec04816413bee04407779cfd83401280f7f03234d24ec802021b2e55d01205bcf6b500e1891787100213f66a57800)))))))))))))
private noncomputable def sFinalc3p44 : ugQ.Proof := (qS 35 (qS 67 (qT 14 14 0x6218852424208e81e106a219885820c081e2049808e018802) (qS 65 (qS 78 (qT 47 27 0x1c959fee82739c907154041084ad1f64846001baa6490c81acaeddda148700e247f0481b793528f08e001baa6490dc21b2e55d01e0000000004590daec562306a0daec56230cc1c03891fc160006ea99242a0059747a804c00be8235609401242d9d812005904efb822039fcc2b403604365caba060f6e244cb00b01ddbb47e81501a69276402004365caba03c1edc4899606820c507be00400490b676004) (qT 46 26 0x14614900272405d7d280820277099ca21852d1dcda046003754c9219011a6da36052014bfcb6c24001baa64908e003754c921b85f5afbaa0780000000022c80297f96d858003754c92150059747a804c017d046ac1280490b67604802c8277dc11009f8a6e883a006ea99240d017d6beea83057c9d81b00b01a69276402005f5afbaa0782be4ec0d81a106283df00200490b676004)) (qS 79 (qT 48 25 0x2f3a795f009e8daf6c26008207c4dd98584600f8fd891064035924fbe85205b70b75589204dcf3ad509005bb5c88007400f8fd89106e0000000090b200f8fd89106c007c7ec48868026e79d6a85800f8fd891054064a309d004c06b293e0604a0522cd44c0480c84b1b5e0440334b2e7683a07a9068778341db64c50802005e74f2be01a12f4a1045012021732a5c0060dd1d3bf9002) (qS 80 (qT 47 28 0x66965ced0141460ad40802781cd461ed423008a53f6d0640af58fa691240ace8f48424004529fb68370000000050b20114a7eda0d80114a7eda1a00ace8f4842c008a53f6d05406fd199200980ee22c2b812816d3904e02406f462ba604409efac19d0689d6d949c00b00cbccda001519a5973b40262103713d004019a5973b40702a274fdb00c066965ced0161b793528f02406cec8f120306fe105230030ae2288ab802) (qS 82 (qT 45 28 0x379e39780524f3b762c028059a5e02d08c052ff2db0640b2b6e48c2906c5d00ca24833df7c8e1201e91ed800740297f96d83700000000c2c80a5fe5b60d80297f96d868067bef91c2c014bfcb6c15043175be009823b86a0204a0db2236202410b0ecf2811026ad8ba1074031db65003812bb92f441a02f3a79680c2f3a796200589e76ec5802205e74f2d00f0bce9e588068be62c1d402443cd1a26002) (qS 83 (qT 48 28 0x9ea7a18600a6a87e7ad100a40114a7eda06427d53a07c092056747a420900114a7eda06e00000000a0b20114a7eda06c008a53f6d06802b3a3d210580114a7eda05406fd1992004c07711615c04a05b4e41380480de8c574c04413880080b83a0da34758683826cf567b00342a1f9eb440304eb6ca4e002c032f3368002a2103713d00202a1f9eb4401e09d6d949c01a4f53d0c300102bab343a200c1b5f75f9600805b4e4138004) (qS 86 (qT 45 25 0x19efbe470ac24951bd78530da36fe421180a5fe5b60c8243949cb8521052b3bc449014bfcb6c1b800000006164052ff2db06c07c7ec48834014bfcb6c15043175be009823b86a0204a0db2236202410b0ecf281101cf2bc270741bbc566e834bce9e58801603d23db000a93cedd8b00402f3a796201a328c580b809092546f5e038164cc6e800c49b46953002) (qS 87 (qT 13 3 0x42b915886c) (qS 84 (qT 46 27 0x2402d86c80a8006ea99242b810c468990a61891787102903dcfbc25846003754c92190177b65af852014bfcb6c24000dd532486e0000000022c80297f96d858003754c92150059747a804c017d046ac1280490b67604802c8277dc11008b1d27f03a003460b5c0d81891787103057c3d94f00b0028c292002a069a49d900801891787101e0af87b29e0680490b67601202188d1320382f4735a4008) (qT 46 25 0x2f3a796800a81f13766161180f8fd8910640d6493efa1485b70b7558921373ceb542405bb5c88007403e3f62441b8000000090b203e3f62441b007c7ec4886809b9e75aa1600f8fd8910541928c27401306b293e0604a148b35130120c84b1b5e0440cd2cb9da0e87a906877834bce9e57c00b1db64c508020179d3caf80692f4a1045012085cca970018dd1d3bf9002)))))))))) (qS 35 sFinalc3p9 (qS 35 (qS 31 (qT 12 2 0x83e846) (qS 70 (qT 14 7 0x208ca11887a20e10104030808) (qS 65 (qT 17 9 0x100820846020f810f40852041b200b02034080e) (qT 44 25 0xfbe28780082d8531d4e046052ff2db06419efbe4709017237f1b074052ff2db06e000000030b2052ff2db06c0297f96d8680cf7df23858052ff2db054218badf004c23b86a0204a1b6446c404842c3b3ca044334b2e7683806a8ae83834fbe2875002c03b7373282a9e76ec580201f7c50ea01a6518b0170121056af0f80c49b469530024ba1677b800)))) (qS 65 (qS 31 (qS 40 (qT 12 2 0x850800) (qS 40 (qT 48 27 0x31d71039850147b24d6c03eead6c7a68082037a315d3046004529fb6864087abd64585205b82ef6c09008bcba1b708e004529fb686e2a1f9eb440780000000028b204193312506a020c9989286602dc177b6058004529fb685401bf4664804c01dc4585704a016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a016d3904e004) (qS 40 (qT 12 2 0x850806) (qS 40 (qT 12 2 0x85083e) (qS 40 (qT 49 27 0xc75c40e614028f649ad807d12b607d4808201bd18ae982300114a7eda19014b268cd00a406f728f83090059d570f284700114a7eda1b86d2ac58540f00000000028b202ac1689e03500ab05a27819806f728f830b0004529fb685400dfa3324026007711615c12802da7209c090043230fe883a0020bc71981b0369562c2a0c13a116cfb805800cbccda002a04206e27a0100369562c2a07827422d9f7034016d3904e004) (qS 40 (qT 45 24 0x10d972ae828106283df00fa842b11701040b209df70460061b38703201b6ab4bc1480990850212001baa64908e006ea9924370000000022c804c842810b000c3670e05402cba3d4026017d046ac12809216cec0900019ec1684202563e3dc1d003adbbb60d9c006cc68058028c292002a0d3493b201007001b31a06809216cec0082baab568800) (qS 40 (qT 14 7 0x8502149090823906a2198858) (qS 40 (qT 48 26 0x20c99892850147b24d6c03eead6c7a68082037a315d3046004529fb6864066e23db3052019efbe47090008a53f6d08e004529fb686e2a1f9eb440780000000028b200cf7df23858004529fb685401bf4664804c01dc4585704a016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a016d3904e004031d71039800) (qS 40 (qT 12 2 0x850852) (qS 40 (qT 12 2 0x85080c) (qS 40 (qT 12 2 0x85087a) (qS 40 (qT 48 26 0x20c99892850106283df003ed619e694008202c8277dc046003754c9206405f6c07fd052014bfcb6c090006ea992408e003754c9206e21b2e55d00780000000020b200a5fe5b6058003754c920540165d1ea004c017d046ac04a01242d9d80480344aeb3483a003460b5c036086cb95740307acb1bc0002c00a30a48002a069a49d90020086cb957401e0f596378001a01242d9d800400715a79b800) (qS 40 (qT 12 2 0x85082e) (qS 40 (qT 16 4 0x8508082402c081a) (qS 40 (qT 17 12 0x4284020810f4085208480823820d40866042c020d90058101a) (qS 40 (qT 49 26 0x419331250a024dda8b5c03ebfaebe8ac04101909636bc11800f8fd8910c80c64e45b005201757c4d9848003e3f624423800f8fd8910dc4bd284114078000000002459005d5f136616000f8fd8910a80325184e804c01aca4f8182500a459a8981200daec56230740196bff03834097a5082281838c6a665100b002ddae4400540edb26284020097a5082280f0718d4cca20680522cd44c008038ecb7d5000) (qT 48 27 0x1dc45857050147b24d6c03eead6c7a68082037a315d3046004529fb6864087abd64585205b82ef6c09008bcba1b708e004529fb686e2a1f9eb440780000000028b204193312506a020c9989286602dc177b6058004529fb685401bf4664804c016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a016d3904e004031d71039800))))))))))))))))) (qT 17 12 0x41f4020810f4085208480823820d40866042c020d90058101a)) (qS 80 (qT 47 27 0x5e74f2be0282f3a79620041085876794046014bfcb6c0c8025e7c6f0148211a9930049033df7c8e09007a47b6000e80297f96d81b80000000305900a5fe5b606c00a5fe5b60d0067bef91c160052ff2db02a043175be004c08ee1a8080940db2236201200a89d3f6c1d056f4fdcc034179d3caf804c4f3b762c0080179d3caf80e02f3a795f0161c39d39bb0241d306e698018558307aac0104d9f2e32000) (qS 83 (qT 43 29 0x251426500a6d3493b201405904efb81180dd53248320f35c673892114a7eda12028c292001d00dd5324837000000010b203754c920d803754c921a02294fdb42c01baa649054165d1ea00982fa08d58128490b6760240989452183a0b58d8740704aac4c160d069a49d90187df143b002c69a49d9004434d24ec80787df143b00d1b189b840122514265002013a70cfe0308fb974c00108c2f44f800) (qT 45 26 0x5e74f2d014c42c3b3ca0460297f96d832090e5272e148414acef112419efbe470900297f96d83700000000c2c80a5fe5b60d80297f96d868067bef91c2c014bfcb6c15043175be009823b86a0204a0db22362024039e5784e0e83778acdd06979d3cb1002c07a47b60015279dbb1600805e74f2c40346518b0170120bce9e5a00702c998dd00189368d2a6004368dbf90800)))))))
private noncomputable def sFinalc3p45 : ugQ.Proof := (qS 70 (qS 61 (qS 31 (qT 45 26 0x106283df007c73920e2a87a33ad23fc445004ee39c214814bfcb6c12003754c9208e00dd53248374365caba01e00000000216401baa64905e0297f96d82c006ea9924150165d1ea00980be8235604a0490b67602405904efb811000ceee7b06c4365caba0303ef8a1d80160146149000a869a49d900404365caba01e07df143b00d012539cd80301242d9d800886461fd1000) (qT 12 2 0x83e852)) (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x4324231114810) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 13 4 0x4234231114810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846852) (qS 35 sFinalc3p8 (qS 35 (qS 67 (qT 14 9 0x1886222a07820c081e2049808e018802) (qS 65 (qS 78 (qT 47 26 0x392b3fdd04e73920e2a80821095a3ec908c003754c9219036bb1588c450052ff2db090003754c9211c003754c921b84365caba03c0000000008b20052ff2db0b0003754c9215002cba3d4026005f411ab04a009216cec09002c8277dc1101cfe615a01b021b2e55d0307b71226580580eedda3f40a80d3493b2010021b2e55d01e0f6e244cb03400929ce6c03020c507be00400490b676004) sFinalc3p33) (qT 46 24 0xbce9e58802080f325a69846014bfcb6c19063a4e59908c12003327e1481f1fb1220900297f96d8238052ff2db06e00000000c2c80f8fd891058014bfcb6c150218badf004c08ee1a8081281b6446c404810b0ecf281101658724e83a10c5eee560d00f48f6c002a279dbb1600806518b0170120c749cb3204012e043d180c02c998dd001849b46953002))) (qS 35 sFinalc3p9 (qS 35 (qT 14 7 0x284621ea08c20e10104030808) (qS 65 (qS 31 (qS 40 (qT 12 2 0x850800) (qS 40 (qT 48 27 0x31d71039850147b24d6c03eead6c7a68082037a315d3046004529fb68640cdc47b6608c087abd64588a019efbe47090008a53f6d08e004529fb686e2a1f9eb440780000000028b200cf7df23858004529fb685401bf4664804c01dc4585704a016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a066e23db3010016d3904e004) (qS 40 (qT 12 2 0x850806) (qS 40 (qT 12 2 0x85083e) (qS 40 (qT 49 27 0xc75c40e614028f649ad807d12b607d4808201bd18ae982300114a7eda1901eb4777281180a593466808a00cf7df23848002294fdb4238008a53f6d0dc369562c2a0780000000014590033df7c8e160008a53f6d0a801bf4664804c00ee22c2b825005b4e4138120086461fd1074004178e3303606d2ac58541827422d9f700b0019799b400540840dc4f402006d2ac58540f04e845b3ee0680f5a3bb94020016d3904e004) (qS 40 (qT 47 25 0xebe4458b0503958cd8c807d8a492ea2020826f228e08230060d45ff8640fe0ac0f011808a4c98ba1481227d1fe84800c1a8bff08e00c1a8bff0dc00000000e2c80913e8ff42c0060d45ff85404e45eb300980a6b1eeb41280ffa7e9d024027c5ecbc83a039b1249b0693357b28b00b008ea8ff00150b8e013bc02013357b28b0340fe0ac0f00400ffa7e9d00210f17cfad000) (qS 40 (qT 12 2 0x85088a) (qS 40 (qT 13 4 0x428423102080c) (qS 40 (qT 13 4 0x4284231114810) (qS 40 (qT 12 2 0x85080c) (qS 40 (qT 12 2 0x85087a) (qS 40 (qT 49 27 0xc75c40e614028f649ad807d12b607d4808201bd18ae982300114a7eda1901eb477728118073bc362e88a00cf7df23848002294fdb4238008a53f6d0dc2a1f9eb440780000000014590033df7c8e160008a53f6d0a801bf4664804c00ee22c2b825005b4e4138120086461fd1074004178e330360543f3d6881827422d9f700b0019799b400540840dc4f40200543f3d6880f04e845b3ee0680f5a3bb94020016d3904e004) (qS 40 (qT 12 2 0x85082e) (qS 40 (qT 16 4 0x8508082402c081a) (qS 40 (qT 17 7 0x21420104087a0445020d90058101a) (qS 40 sFinalc3p34 (qT 48 27 0x1dc45857050147b24d6c03eead6c7a68082037a315d3046004529fb68640cdc47b6608c087abd64588a019efbe47090008a53f6d08e004529fb686e2a1f9eb440780000000028b200cf7df23858004529fb685401bf4664804c016d3904e0480392b3fdd03a004178e330360a87e7ad103089191666c02c00cbccda002a0840dc4f40200a87e7ad101e112322ccd81a066e23db3010016d3904e004031d71039800))))))))))))))))) (qT 12 2 0x83e852)) (qT 46 24 0xbce9e588020842c3b3ca046014bfcb6c19063a4e59908c12003327e1481f1fb1220900297f96d8238052ff2db06e00000000c2c80f8fd891058014bfcb6c150218badf004c08ee1a8081281b6446c404805961c93a0e84317bb9583403d23db000a89e76ec5802019462c05c04831d272cc81004b810f460300b266374006126d1a54c0080f325a69800)))))))))))))))) (qS 32 (qT 12 2 0x84082e) (qS 32 (qS 63 (qS 65 sFinalc3p36 (qS 85 (qT 46 25 0x5e74f2be0aabce9e58802084800cc9f852067bef91c240052ff2db06e00000000c2c8052ff2db06c00a5fe5b61a0052ff2db05e033df7c8e160052ff2db0540862eb7c013023b86a0204a06d911b1012042c3b3ca04405961c93a0e84317bb9583403d23db000a89e76ec5802019462c05c0482f3a795f01004b810f460300b266374006126d1a54c0080f325a69800) (qS 79 (qT 45 25 0x1658724e809e334b2e768553ef8a1d80208170652b40fc01baa64909000dd5324837003754c923000000000216401baa64906c006ea99243402cba3d4013017d046ac09409216cec0480b209df7022006ea99241081dc1aaa206c0518524002a1a6927640100b2c392740684365caba024334b2e7680e14c32a32c0500eddd9f00183122f0e20042894365d000) (qS 80 (qT 47 28 0x66965ced0141460ad40802782bd63e9a42902b3a3d210900114a7eda0dc0000000142c804529fb6836004529fb68680114a7eda0bc056747a4216004529fb682a037e8cc9004c07711615c0940b69c827012037a315d302204f7d60ce8344eb6ca4e0058065e66d000a8cd2cb9da0131081b89e80200cd2cb9da0381513a7ed8060334b2e7680b0dbc9a94781203676478901837f08291801857114455c01039a8c3da800) (qS 84 (qT 49 28 0xb964bf900054318529db802802ca66d7580a41035d6ec6090019efbe4703700000000782c8067bef91c0d8019efbe47068019efbe4702f0206badd8c160067bef91c0a814f74cb6004c0b29a120a0250447ab0ea01205374a0bc80880fccebd0683a02a5302f7c1c04d06305200d02ac7546e406418c294edc030d2c48f3d00160263668e000a8c614a76e004418c294edc01e1a5891e7a00d0cb388e5e0048435eeeba0004202cc1aae000) (qT 46 25 0x2f3a796800a82252e6e561484dcf3ad509003e3f62441b826e79d6a8c00000000242c80f8fd89106c01f1fb1221a00f8fd89105e03e3f624415064a309d004c1aca4f818128522cd44c0483212c6d78110334b2e7683a1ea41a1de0d2f3a795f002c0b76b91000a9db64c508020179d3caf80692f4a104501203aaac95002821732a5c00637474efe40087c4dd985800)))))) sFinalc3p42) (qS 32 sFinalc3p15 (qS 31 (qT 44 27 0x55aa52c203e5182b502040013b8e7085208a53f6d09001baa64906eb2c3927c078000000010b201baa64906c00dd532486801baa64905e04529fb685801baa6490540b2e8f5004c0be8235604a09216cec04816413bee0440067773d8362cb0e49f0307df143b002c0518524002a34d24ec80202cb0e49f01e0fbe287601a0b5a730d81205723a5a80c023906218021bd57e92800) (qT 12 2 0x83e852))))))
private noncomputable def sFinalc3p46 : ugQ.Proof := (qS 65 (qS 61 (qS 31 (qT 44 27 0x494e73606a0490b6760040490b6760480b209df704443230fe88003ef8a1d802c00dd532485486cb957407805f411ab04a0ae474b508e00dd532486e1a69276402007df143b01a418a0f7c03e03dcc3cf82e3bb768fd07a000000008b204e26d0885821b2e55d01e2f744e7989405185240074059747a805200dd532485e21b2e55d03009c4da11090024a739b06601baa649034) (qT 46 27 0x1215c10283e21ea418b81a80490b67600401242d9d81200b209df704410c8c3fa2001416e938402c003754c9215086cb9574078017d046ac129110cb2a508e003754c921b81a692764020813af8d60208282dd27081a0a6869fea1e8000000008b2119b1f21216021b2e55d01e0146149001d0105b1ab98360165d1ea014800dd532485e086cb95740c08cd8f90909010f520c5c198418a0f7c032)) (qS 64 (qS 63 (qT 19 9 0x207e05100121eb00410083a0406cc00b0300d0100a) (qS 70 (qS 31 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 16 8 0x3864908c287e2880083a2834302e4810) (qS 50 sFinalc3p5 (qS 35 sFinalc3p6 (qS 35 (qT 16 8 0x3846908c287e2880083a2834302e4810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x84687e) (qS 35 sFinalc3p8 (qS 35 (qT 12 2 0x846880) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x84683e) (qT 46 27 0x42c3b3ca046014bfcb6c191893c5ce803ebfaebe8ac230ead6c7a687e2bc1f9d86200218badf005207c7ec4882400a5fe5b608e014bfcb6c1bb28c580b807800000000c2c80f8fd891058014bfcb6c15023b86a0204a06d911b1012073920e2a83a397b6da720d0ca31602e0305e74f2c400b00f48f6c002a279dbb160080ca31602e01e0bce9e5880697f5d7d15810297e0598a0301b6446c4004)))))))))))))) (qT 12 2 0x83e87e)) (qS 32 (qT 12 2 0x84082e) (qS 32 (qT 16 4 0x8408082402c081a) (qS 32 sFinalc3p15 (qS 31 (qT 44 26 0x6d5bf88e03e6051bca18405ec697300820b2e8f5005201baa64909001baa64906ee226de14078000000010b201baa64906c00dd532486800dd53248580be8235604a09216cec04816413bee04401baa649042035dabf70363889b785030ad548f4802c0518524002a34d24ec80203889b78501e15aa91e901a056e099a81208e786ec80c03b36351804195da9b1800) (qT 12 2 0x83e87e))))))) (qS 63 (qT 47 27 0xe4acff741f842568fb244073920e2a808200b2e8f500a40271368442403595dbbb44a00ae474b508e001baa6490dc21b2e55d01e00000000045900494e73606a00494e7360cc003754c921780271368442c000dd532485400be8235609401242d9d812005904efb822039fcc2b403604365caba060f6e244cb00b00146149001501a69276402004365caba03c1edc4899606820c507be00400490b676004) (qS 67 (qT 16 12 0x6086107ec078083a10343030301e1812100a7008d0061802) (qS 69 sFinalc3p14 (qS 70 (qT 47 25 0x46f8e5f208c045264c5d1142a1f9eb442191103ec3b440640b32328082037e8cc900a4067bef91c24004529fb6847004529fb686e0000000051640114a7eda178067bef91c2c004529fb685403b88b0ae09405b4e41381201bd18ae9822017785a8003a0082f1c6606d16cd2eb300b0065e66d00150840dc4f4020116cd2eb303408df1cbe4040a3d926b6004016d3904e004) (qS 32 (qT 12 2 0x84082e) (qS 32 (qT 16 4 0x8408082402c081a) (qS 32 sFinalc3p15 (qT 43 27 0xade471ec101ee7de12c4013b8e7080820b2e8f500a41242d9d824003e16bf84700dd532486ec48bc3880f0000000022c804f9e32836004f9e3286801baa6490bc09216cec16006ea99242a05f411ab04a09216cec0902c8277dc110068c16b81b1891787103091aa2ab80580a30a4800a8d3493b20101891787101e123545570341242d9d804814d08e6c062f4735a4008)))))))))) (qS 79 (qT 48 25 0x2f3a795f009e8daf6c260082064a309d005205b70b75589204dcf3ad509005bb5c88007400f8fd89106e026e79d6a8c00000000090b200f8fd89106c007c7ec4886800f8fd89105e00f8fd89105406b293e0604a0522cd44c0480c84b1b5e0440334b2e7683a07a9068778341db64c50802005e74f2be01a12f4a104501200eaab25400a021732a5c0060dd1d3bf900207c4dd985800) (qS 83 (qS 80 (qT 47 29 0x2a4edca600a00e6a30f6a14d4e01eede027810c5d6f8029047ea3049092033df7c8e12007a47b6001d00297f96d8370000000030b200a5fe5b60d800a5fe5b61a00297f96d82f00cf7df2385800a5fe5b60a808ee1a8081280db22362024042c3b3ca0440a4942bfe0685e74f2c400b0a93b729801309e76ec580200a93b72980381df19f8340602a4edca600b08f678cbd0120735187b5020127fdcba80305a30eb060030740345f9002) (qT 43 29 0x69a49d900a04a284ca014c2cba3d40148a270c59c4908a53f6d09003754c920dc000000042c80dd532483600dd532486803754c920bc114a7eda1600dd532482a0be8235604a1242d9d80905904efb81104c4a290c1d05ac6c3a0382556260b06834d24ec80c3ef8a1d80160518524002a69a49d9004434d24ec80787df143b00d1b189b840122514265002013a70cfe0308fb974c00108c2f44f800)) (qS 86 (qS 82 (qT 45 27 0x1cf2bc27029033df7c8e158bcf5284b0a610c5d6f802901d955a8c1d00a5fe5b60dc000000030b20297f96d83603e3f62441a00a5fe5b60bc052ff2db05411dc350102506d911b1012085876794088013665b8836bce9e58801602e592dba0a93cedd8b00401cf2bc2701c179d3cb100d073caf09c058e7241c550245e7a942580e209602f94051142f6f08018b05b8ecd00453807bb7800) (qS 84 (qT 49 26 0x2932a2684015046f13a9240a4019efbe47056010c5d6f80148014bfcb6c0dc0000000060b20052ff2db036007c7ec4881a0014bfcb6c0bc00a5fe5b6054023b86a0202500db22362012010b0ecf2808804eb2997f03a037ce9ee241c00274888500d80c5902d3006411bc4ea490306a0281818016007a47b6000a8279dbb16004011bc4ea4901e0d405030300d00f13bac2604800b0cbb030040ae664e12000) (qT 46 24 0x92546f5e02a026e79d6a8ac0c94613a01483886eaf30920b76b91001d007c7ec4886e0000000122c807c7ec4886c05d5f13661a007c7ec4885e01f1fb12215035949f0304a0a459a89812064258daf04406f3b9c5a0e84816c3840344485347700b0edb262840200890a68ee06897a5082281202e9fe38202810b9952e0061ba3a77f200833585d7a800))) (qS 87 (qT 13 3 0x42b915886c) (qS 82 (qT 45 27 0x1cf2bc27029014bfcb6c15c9dd577290a610c5d6f802907c7ec4882400ecaad460e8052ff2db06e07c7ec4886000000000c2c80a5fe5b60bc052ff2db05411dc350102506d911b1012085876794088013665b8836bce9e58801602e592dba0a93cedd8b00401cf2bc2701c179d3cb100d073caf09c058e7241c550244eeabb9480e18ce16b0c051142f6f08018b05b8ecd00453807bb7800) (qS 84 (qT 49 26 0x269aa8fac01503f294e49c0a400a5fe5b6057010c5d6f8014807c7ec48812000a5fe5b606e00000000305900297f96d817803e3f62440b000a5fe5b6054023b86a0202500db22362012010b0ecf2808804982a6a403a02d6eb92c41c00274888500d80ef0fc4080640fca5392703064d28ea68016007a47b6000a8279dbb1600400fca5392701e0c9a51d4d00d012f7b0e6a04802a2c6c250040ae664e12000) (qT 46 25 0x2f3a796800a81928c27401485b70b7558921373ceb542405bb5c88007403e3f62441b826e79d6a8c00000000242c80f8fd89106c01f1fb1221a00f8fd89105e03e3f62441506b293e0604a148b35130120c84b1b5e0440cd2cb9da0e87a906877834bce9e57c00b1db64c508020179d3caf80692f4a104501203aaac95002821732a5c00637474efe40087c4dd985800))))))))
private noncomputable def sFinalc3p47 : ugQ.Proof := (qS 41 (qS 64 (qS 65 (qT 18 11 0x200820a200285202250a078020e82830400b0281e08068100a) (qT 45 23 0x7df143b00208180626621002136f7330520d5ec8c2049052ff2db02400dd5324811c1461490007401baa6490370263c89043000000000416403754c9205e006861ba82c00dd532481502cba3d4009817d046ac04a09216cec0240b209df7011012b8f0ad07421a82aa803434d24ec801015005194e04893b9b6bc00c41be6c7b802)) (qS 67 (qS 65 (qT 18 12 0x80208288602250a078020e82830400b0281e08068100a0a0202806) (qT 45 23 0x7df143b00208426dee6610c112e6f430920a5fe5b604801baa649023828c292000e803754c9206e0000000105900dd5324817814bfcb6c0b003754c920540b2e8f5002605f411ab01282485b3b00902c8277dc044024a739b01d0395acd860e0303210ce06869a49d900202a00a329c09009cfc3c00210b5733a800c41be6c7b802)) (qS 63 (qS 65 sFinalc3p23 (qT 45 23 0x7df143b00208426dee660a4112e6f430920a5fe5b604801baa649023828c292000e803754c9206e0000000105900dd5324817814bfcb6c0b003754c920540b2e8f5002605f411ab01282485b3b00902c8277dc044024a739b01d0395acd860e0303210ce06869a49d900202a00a329c09009cfc3c00210b5733a800c41be6c7b802)) (qS 69 sFinalc3p14 (qS 70 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x4324231114810) (qS 50 (qT 13 6 0x10c908c44040b902080c) (qS 65 (qS 78 (qT 17 11 0x42720104108a0429081e0106c08304016020a8103c101a) (qT 44 25 0x42b2217709c01baa64906478c8134508c4365caba086b910790d8800a5fe5b609003754c9208e01baa64906e000000010b2052ff2db05801baa6490540b2e8f5004c0be8235604a09216cec04816413bee044100ec12583a1fb60b0d8347df143b002c1c40be7b82834d24ec80200fbe287601a3c6409a281020db6e8d80c83141ef800809216cec004)) (qT 46 24 0xbce9e5880208052ff2db06418e9396642304800cc9f87e03cc969a62001f1fb1220900297f96d8238052ff2db06e00000000c2c80f8fd891058014bfcb6c150218badf004c08ee1a8081281b6446c404810b0ecf281101658724e83a10c5eee560d00f48f6c002a279dbb1600806518b0170120c749cb3204012e043d180c02c998dd001849b46953002))))))) (qS 65 (qS 32 (qT 12 2 0x84082e) (qS 32 (qT 16 4 0x8408082402c081a) (qS 32 sFinalc3p15 (qT 45 27 0x1a52362821002771ce101043dcfbc2585202485b3b048001f0b5fc23801baa6490dd5984d25a078000000004590027cf1941b0009f3c650d000dd532485e01242d9d82c003754c921500b2e8f5009805f411ab04a02485b3b02402c8277dc11001a305ae06c56613496830246a8aae01600a30a4800a834d24ec80405661349681e048d5155c0d01242d9d80480534239b0182f4735a4008)))) (qT 44 24 0xfbe2876008212c0e16387e0fbe287505208a53f6d09001baa64906e0434045d8c0000000010b201baa64906c00dd532486801baa64905e001e9b5905801baa6490540b2e8f5004c0be8235604a09216cec04816413bee04404d31f5c03a111ddbb58340518524002a34d24ec80202991f997812056dfcd580828a1c43b80620708cab802))))))) (qS 41 (qS 69 (qT 43 24 0x78c813451150d972ae81485c03073c490a5fe5b609006ea992411c06ea99241b8297f96d860000000010b203754c920bc06ea992415059747a80260be8235604a1242d9d80905904efb8110291349dc1d20c507be03813bab673069f7c50ec00b028c292001534d24ec80201f7c50ec03401ffe198028490b6760024bd509e9800) sFinalc3p32) (qS 41 (qT 12 2 0x852894) (qS 41 sFinalc3p43 (qS 41 (qT 12 2 0x85280a) (qS 41 (qS 50 sFinalc3p11 (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qT 12 2 0x864852) (qS 50 (qT 47 24 0x272fda92b0c804529fb681b8000000050590114a7eda06c0114a7eda0d00114a7eda18002294fdb42b06fd1992004c0ee22c2b809416d3904e01206f462ba60220159d1e9084202c51ff1f074097ed5d720d8eb3c26810174eb6ca4e002c065e66d00054840dc4f400804eb6ca4e00d150fcf5a201206abd0b16018094aa83600187ad75a3500125c2956b3800) (qS 61 (qS 90 (qT 45 27 0x20c507be02d0e7241c550f401baa6490643162b06142936451d69c24341bcd8e811c02771ce107400dd53248374365caba01e000000002164ceb48ff106a33ad23fc4331b228eb4e16003754c920a80b2e8f5004c05f411ab02502485b3b01202c8277dc0880067773d83621b2e55d0181f7c50ec00b007b9879f05434d24ec802021b2e55d00f03ef8a1d80681242d9d800886461fd1000) (qT 46 26 0x25d0387c82d47fc9d45c87a00dd5324819014bfcb6c09001baa649023804ee39c207400dd532481ba1b2e55d00780000000082c80a5fe5b605800dd53248150165d1ea004c05f411ab01281242d9d80480b209df70110675a47f88380033bb9ec0d886cb95740303ef8a1d800b007b9879f02a1a692764008086cb957401e07df143b00680929ce6c00c0490b6760010a531f7a9800)) (qS 35 sFinalc3p6 (qS 35 (qT 12 2 0x846852) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 sFinalc3p44))))))))))) (qS 41 (qT 12 2 0x85282e) (qS 41 (qS 69 (qS 65 (qT 16 4 0x80820852402c081a) (qT 46 23 0x2f3a796200820c749cb3222838b7d5df89207c7ec4882400a5fe5b608e07a47b6001d0052ff2db06e03e3f6244300000000030b2014bfcb6c178052ff2db0540862eb7c013023b86a0204a06d911b1012042c3b3ca04405961c93a0e84317bb95834279dbb1600806518b01701203d8959a80280b266374006126d1a54c0080f325a69800)) (qS 70 (qS 50 sFinalc3p11 (qS 50 (qT 12 2 0x864852) (qS 50 sFinalc3p4 (qS 50 (qT 13 4 0x4324231114810) (qS 50 (qT 13 6 0x10c908c8292041018800) (qS 35 (qT 12 2 0x846852) (qS 35 (qT 13 4 0x4234231114810) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x846892) (qS 35 sFinalc3p8 (qS 35 (qS 65 (qT 16 4 0x80820852402c081a) (qT 46 24 0xbce9e58802080f325a69846014bfcb6c19063a4e59908c12003327e2481f1fb1220900297f96d8238052ff2db06e00000000c2c80f8fd891058014bfcb6c150218badf004c08ee1a8081281b6446c404810b0ecf281101658724e83a10c5eee560d00f48f6c002a279dbb1600806518b0170120c749cb3204012e043d180c02c998dd001849b46953002)) (qS 35 sFinalc3p9 (qS 35 (qT 14 9 0x2846c231052224883820d18106030808) (qS 65 (qT 16 4 0x80820852402c081a) sFinalc3p35)))))))))))))) (qS 63 (qS 65 sFinalc3p36 (qS 79 sFinalc3p25 (qS 82 (qS 80 sFinalc3p37 (qT 48 28 0x4206e27a00a03bcc991c40a412f3e378009e9d6d949c0082071814f34092056747a42090065e66d000740114a7eda06e00000000a0b20114a7eda06c008a53f6d0680114a7eda05e02b3a3d210580114a7eda05406fd1992004c07711615c04a05b4e41380480de8c574c04401b3b23c483a094164ce80342103713d002206b249f7d01c025e7c6f001806b249f7d0161868f45608120fb73dfd200612b41042880207e35fc6a000)) sFinalc3p38))) (qS 65 (qT 16 4 0x80820852402c081a) (qS 80 sFinalc3p39 (qS 31 (qS 87 sFinalc3p40 (qS 84 (qT 47 27 0xe8d8cb9602a007c7ec488570274c5ff803e3b6c98a101400ef88d05a1f81757c4d9848007c7ec4886e00000000916401f1fb1221780babe26cc2c007c7ec48854064a309d00980d6527c0c128148b3513024064258daf044053714c8f0740d2126a1e0d01f699e0e01903b6c98a1030810de8f8805805bb5c8800a876d9314201103b6c98a101e1021bd1f10341e7baef48048286c28d6001046ea8677000) sFinalc3p41)) (qT 12 2 0x83e87e))))))) (qS 41 (qT 12 2 0x852892) (qS 41 (qS 69 (qS 64 (qT 15 7 0xa20244528521074a0d1817100a) (qS 67 (qS 65 (qT 18 12 0x80208288602250a078020e82830400b0281e08068100a0a0202806) (qT 46 23 0x2f3a7962008203cc969a620031d272cc88a12003327e1481f1fb1220900297f96d8238052ff2db06e03e3f6244300000000030b2014bfcb6c178052ff2db0540862eb7c013023b86a0204a06d911b1012042c3b3ca04405961c93a0e84317bb9583403d23db000a89e76ec5802019462c05c0480f62566a00a02c998dd001849b46953002)) (qS 63 (qS 65 sFinalc3p23 (qT 44 23 0xfbe287600823122f0e2086359525f088041be6c7b88a189ed7f48520a5fe5b609003754c9208e01baa64906e052ff2db0c0000000010b201baa64905e01baa6490540b2e8f5004c0be8235604a09216cec04816413bee04407c21aa483a17a39ad203816fbd2468340518524002a34d24ec802009216cec01205bf5b3800a)) (qT 15 8 0x50fd222841d2834605c40294042806)))) sFinalc3p45) sFinalc3p46))))))))))
private noncomputable def sFinalc3p48 : ugQ.Proof := (qT 47 19 0x54150d08027a36bdb09804103886eaf309205bb5c8800e801f1fb1221b8000000024590325184e804c06b293e060940a459a8981203212c6d782201bcee71683a0809dae770683b6c98a100801505434200d097a50822812007c01930014042e654b801837474efe401033585d7a800)
private noncomputable def sFinalc3p49 : ugQ.Proof := (qT 46 22 0x6f3b9c5a0282d13fa37809e09655823024819799b400740114a7eda1b8000000028b206fd199201301dc4585704a05b4e413812037a315d30440a7a0010a0d13adb293802c379dce2d0098840dc4f40200de7738b407032cc8f480180de7738b4058700e247f012072fb038403078864490006164ea50c40081658725b800)
private noncomputable def sFinalc3p50 : ugQ.Proof := (qT 45 19 0x7334be3c02a09ee8ba2612407c7ec4886e000000024590c94613a01306b293e0609429166a260483212c6d782206f3b9c5a0e8809dae770695054342002c0b76b9100153b6c98a1008054150d0803497a5082281201f0064c005042e654b8018dd1d3bf900433585d7a800)
private noncomputable def sFinalc3p51 : ugQ.Proof := (qS 31 (qS 65 (qS 63 (qS 64 (qT 19 9 0x2880040fd80208243d0083a0406cc00b0300d0100a) (qT 47 22 0x219187f44400392b3fdd07ee8dec29e0104106283df00f805bfc02d04c06a4e6452094001baa6490dc21b2e55d01e0000000004590059747a804c00be8235609401242d9d812005904efb82203ada15d883604365caba060f89ceb1400b00146149001501a69276402004365caba03c1f139d62806802dfe01680700490b676004)) (qS 70 (qS 35 sFinalc3p6 (qS 35 (qT 16 9 0x3846908c287e083a2834302e481028082806) (qS 35 sFinalc3p7 (qS 35 (qT 12 2 0x84687e) (qS 35 sFinalc3p8 (qS 35 (qS 78 (qS 91 (qT 16 9 0x38b6908c287e083a2834302e481028082806) (qT 47 22 0x3527322905b872567fba09c086461fd108dd1bd853c020820c507be01f0e01c48fe098001baa6490dc21b2e55d01e0000000004590059747a804c00be8235609401242d9d812005904efb82203ada15d883604365caba060f89ceb1400b01ddbb47e81501a69276402004365caba03c1f139d6280683807123f80700490b676004)) (qT 45 22 0x1de52ceba139779590cd08c3578757401f00a5fe5b61bb28c580b80f0000000018b20862eb7c02604770d4041281b6446c40902161d9e50441d1bd853c1d1ca20c6f00d0ca31602e060bce9e58802c37f81c2741413cedd8b0080ca31602e03c179d3cb101a5de564334081626a9e7a030b35a87180100db22362004)) (qS 35 sFinalc3p9 (qS 35 (qT 12 2 0x84683e) (qS 40 (qT 12 2 0x850800) (qS 40 (qS 69 sFinalc3p14 (qT 48 22 0x8359368f08a031d71039850037a315d30460ab2f7db208cef29675d0082147b24d6c03e004529fb686e2a1f9eb440780000000028b201bf4664804c01dc4585704a016d3904e0480392b3fdd03a0086a2de98360a87e7ad10308b426642002c00cbccda002a0840dc4f40200a87e7ad101e11684cc8401a05597bed9010016d3904e004)) (qS 40 (qT 12 2 0x850806) (qS 40 (qT 12 2 0x85083e) (qS 40 (qS 69 sFinalc3p14 (qT 49 22 0x142814d63114031d7103985001bd18ae9823034c3af7802322e114f160104147b24d6c03e002294fdb4370da558b0a81e000000000516401bf4664804c00ee22c2b825005b4e4138120086461fd10740086a2de983606d2ac58541827cc8196400b0019799b400540840dc4f402006d2ac58540f04f99032c80680d30ebde0020016d3904e004)) (qS 40 (qT 43 20 0x4365caba0a02c8277dc119ce6081a8461164f85187e83141ef807c03754c921b80000000459059747a804c0be823560941242d9d812041621e1c1d0fb622560347df143b00580a30a4800a8d3493b201007df143b01a39cc1035020493503020302485b3b0021a45bd17000) (qS 40 (qT 15 8 0x90a0a1f841d2834605c40294042806) (qS 40 (qT 13 4 0x428423102080c) (qS 40 (qT 16 9 0x3850908c287e083a2834302e481028082806) (qS 40 (qT 12 2 0x85080c) (qS 40 (qT 12 2 0x85087a) (qS 40 (qT 47 22 0x20d64da3c2800b209df70460ad8d9120119917ca9fc020804eaa22001f000dd532486e10d972ae80f00000000022c802cba3d4026005f411ab04a009216cec0900624648ea0e800d76afdc1b021b2e55d0306c3e3eba005800a30a4800a80d3493b2010021b2e55d01e0d87c7d740340ad8d91200401bda659e00400490b676004) (qS 40 (qT 12 2 0x85082e) (qS 40 (qT 16 4 0x8508082402c081a) (qS 40 (qT 12 2 0x85087e) (qS 40 (qT 45 22 0xef29675d0a02161d9e5046bbcac8668461abc3aba00f8052ff2db0dd9462c05c07800000000c59043175be013023b86a020940db223620481d1bd853c1d1ca20c6f00d0ca31602e060bce9e58802c03d23db001513cedd8b0080ca31602e03c179d3cb101a5de564334081626a9e7a030b35a87180100db22362004) (qS 69 sFinalc3p14 (qT 48 22 0x3d92863e88a01dc45857050037a315d30460d30ebde008c031d7103987eb35a87180082147b24d6c03e004529fb686e2a1f9eb440780000000028b201bf4664804c016d3904e048043230fe883a0296ce2500340a87e7ad10306d5af61f802c00cbccda002a0840dc4f40200a87e7ad101e0dab5ec3f01a069875ef0010016d3904e004)))))))))))))))))))))))))) (qS 32 (qT 12 2 0x84082e) (qS 32 (qT 16 4 0x8408082402c081a) (qS 32 sFinalc3p15 (qT 43 21 0x32522e2c040431c32a0104e1a28a400f806ea9924377488bb9c07800000001164165d1ea01302fa08d58250490b67604816413bee08806bb57ee0d8e9117738184fbfae8002c0518524005469a49d90080e91177380f09f7f5d001a0490b67602416ff00b40301242d9d8020c402b46800)))))) (qS 79 sFinalc3p48 (qS 80 sFinalc3p49 (qS 83 (qT 44 23 0x326e469d0a69e76ec580a0220a895c03e1ea665c28920f48f6c00740297f96d86e000000018b210c5d6f804c11dc350104a0db223620482161d9e50441192c76183a213e5f3003413cedd8b030bce9e58802c4f3b762c02213cedd8b01e179d3cb101a28a4e9460121937234e8100750d51280c1af2c5e4002054eb262000) (qS 84 (qT 47 23 0x13257091402a048da133a0531081b89e80a0008a53f6d0dc00000000a2c80dfa332402601dc4585704a02da7209c0900de8c574c11008432b4b81d0086a2de98360717874880640840dc4f40c1cfc49db001600cbccda002a1081b89e80440840dc4f407839f893b600d043bd84ca012091b4267401c051af150c0281674fa3e001048aaa087800) sFinalc3p50))))) (qS 65 (qT 17 7 0x40208107c087a044a020d90058101a) (qS 79 sFinalc3p48 (qS 80 sFinalc3p49 (qS 91 (qS 83 (qT 42 23 0x10cf6cdf0a61151ac662db4d24ec80a0214d4cb6248518524007403754c921b800000008b2165d1ea01305f411ab04a1242d9d8120b209df704413a617060e82d6361d03824c299480d069a49d9030fbe287600b1a6927640221a6927640787df143b01a36313708048867b66f81023ee5d300083a90a34000) (qS 84 (qT 46 23 0x23258ec300a816284fda829834d24ec80a0042195a5c0f800dd532486e0000000022c8059747a804c017d046ac1280490b67604802c8277dc11012352c9283602d6361d00c8069a49d9030560945fc00b0028c292002a069a49d90088069a49d901e0ac128bf80680d8c4dc20120b1427ed40381b38071400a023ee5d300081f0edd18800) sFinalc3p50)) (qS 83 (qT 42 23 0x10cf6cdf0a6d3493b20280853532d892146149001d00dd532486e000000022c859747a804c17d046ac128490b6760482c8277dc1104e985c183a0b58d8740e0930a6520341a6927640c3ef8a1d802c69a49d9008869a49d901e1f7c50ec068d8c4dc2012219ed9be0404546b1980c23ee5d300083a90a34000) (qS 84 (qT 45 23 0x75e48a2402a08f37f57814c1e0e3d310b71a692764050036c081e80f801baa6490dc000000008b202cba3d4026017d046ac12809216cec0900b209df7044016b1b0e81c03d7bd9d60d80d3493b20612ac1b62002c01461490015069a49d900880d3493b203c255836c401a06c626e100908f37f57803811f72e980041c38a6fb800) (qT 45 19 0x7334be3c02a007c0193016e3886eaf309216ed722003a01f1fb1221b800000009164325184e804c1aca4f818250a459a898120c84b1b5e0881bcee71683a20276b9dc1a54150d0800b1db64c5080402a0a868401a4bd28411409042e654b8018dd1d3bf900433585d7a800))))))))
private noncomputable def sFinalc3p52 : ugQ.Proof := (qS 73 (qS 91 (qS 65 (qT 47 21 0x746f614f008208e939f5216c0eedda3f42483807123f84a005185240074001baa6490dc21b2e55d01e0000000004590059747a804c00be8235609401242d9d812005904efb82203ada15d8836083141ef8064086cb95740c1f139d62801601a69276402004365caba03c1f139d62806802485b3b002043230fe8800) (qS 79 (qT 45 19 0x1c070458027af3a79620104113f40870b607a47b6003a00a5fe5b61b80000000316410c5d6f804c08ee1a80825036c88d8812042c3b3ca0881bcee7168380172d6d7c1a13cedd8b00801c070458034004db44201419462c05c091d33b385001849b4695300423a763e2800) (qS 80 (qT 46 22 0x6f3b9c5a0282d13fa37809e072fb03842d819799b400740114a7eda1b8000000028b206fd199201301dc4585704a05b4e413812037a315d30440a7a0010a0d13adb293802c379dce2d0098840dc4f40200de7738b407032cc8f480180de7738b40582595608c0141c03891fc04878864490006164ea50c40081658725b800) (qS 82 (qT 44 22 0x433db37c0a4d3493b200a016ff00b40b605fee1560921461490007403754c9206e000000020b2165d1ea004c17d046ac04a1242d9d80482c8277dc0442d13fa37838028994c40360999ba85030fbe2876002c69a49d900220999ba8501e1f7c50ec01a3e98ed77812a88b60cc0062c56139f80235f056dc000) (qS 84 (qT 47 21 0x7d31daef00a8328c580b8148044fd021c2d8218c0b3c04900f48f6c00740052ff2db0dc0000000062c80862eb7c026011dc350104a01b6446c40900858767941103807123f81c040801d0a8360ca31602e061299e2f4000b0279dbb1601006518b01701e1299e2f400343ee698e2001806d911b10020595b0b3a800) (qT 44 19 0x999ba8500a80f48f6c00740297f96d86e000000018b210c5d6f804c11dc350104a0db223620482161d9e5044089fa04383a01f0064c0381424ee36834701c116002c4f3b762c0200e03822c01a118cf4c9014328c580b8120d534aea00624da34a98021268235b800)))))) (qS 76 sFinalc3p2 (qS 30 (qS 61 (qT 44 22 0x3a37b0a787a418a0f7c03c6bace7af0983016b3aa8b7017fb8558920518524007400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704400a2653103621b2e55d0303ef8a1d802c1a69276402021b2e55d01e07df143b01a35d673d780e0490b67600443230fe8800) (qS 65 (qT 17 9 0x10082043d04260116e0892041b200b02034080e) (qS 79 (qT 47 19 0x54150d08027a36bdb098041003e00c980b705bb5c8800e801f1fb1221b8000000024590325184e804c06b293e060940a459a8981203212c6d782201bcee71683a0809dae770683b6c98a100801505434200d03886eaf301412f4a1045024042e654b801837474efe401033585d7a800) (qS 80 (qT 46 22 0x6f3b9c5a0282d13fa37809e065e66d001d004529fb686e00000000a2c81bf4664804c07711615c12816d3904e0480de8c574c11029e800428344eb6ca4e00b0de7738b40262103713d0080379dce2d01c0cb323d20060379dce2d016096558230050700e247f012072fb038403078864490006164ea50c40081658725b800) (qS 83 (qS 82 (qT 46 22 0x326e469d029279dbb1600a003d22b9282dc3d23db000740297f96d81b8000000060b210c5d6f801304770d40404a0db223620120858767940440a88b60cc0e808d3660d838132a3c8680d01ccd2f8f030bce9e58800b13cedd8b002207334be3c0785e74f2c401a109243190050bbcac86681221408eb7a0084d8b542e000) (qT 44 22 0x86cb95740a47d31daef0a60518524007400dd532486e000000008b2059747a804c05f411ab04a0490b6760480b209df70440475afa083a2cd6a1c60380848fa1003421b2e55d0303ef8a1d802c1a69276402021b2e55d01e07df143b01a076ba6eb8143e98ed778103b6d4e6380c71d0779c0060490b676004)) (qS 84 (qT 46 23 0x23258ec300a816284fda829834d24ec80a002d6361d00f02690df880b704c49fedc24805185240074003754c921b8000000008b20165d1ea013005f411ab04a01242d9d81200b209df7044048d4b24a0d8069a49d9030560945fc00b01a69276402201a6927640782b04a2fe01a0363137080482c509fb500e023ee5d300081f0edd18800) (qT 45 19 0x7334be3c02a007c0193016e2ddae44007403e3f6244370000000122c864a309d009835949f0304a148b35130241909636bc110379dce2d074404ed73b834a82a1a100163b6c98a1008054150d080343886eaf30144bd28411409042e654b8018dd1d3bf900433585d7a800))))))) (qT 12 2 0x83c892)))) (qS 76 sFinalc3p2 (qS 61 (qS 31 (qS 41 (qT 14 6 0x214887a225207820c081e) (qS 41 (qT 43 20 0x4365caba0a506283df00f8c4265a543d0b7f805a0981cc79c9b128086386541d006ea992437000000008b20b2e8f5009817d046ac1282485b3b0240b209df70440144ca6206cfbe287600b00bfdc2ac151a6927640200fbe287603416ff00b40382485b3b00243230fe8800) (qS 41 (qT 12 2 0x852894) (qS 41 (qT 44 21 0x35d673d7852418a0f7c03e3a37b0a787a0218e19507400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704400a2653103621b2e55d0303ef8a1d802c017fb85582a1a69276402021b2e55d01e07df143b01a05bfc02d00c0490b67600443230fe8800) (qS 41 (qT 12 2 0x85280a) (qS 41 (qT 44 22 0x3016b3aa852418a0f7c03e3a37b0a787a6bace7af0980218e19507400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704400a2653103621b2e55d0303ef8a1d802c017fb85582a1a69276402021b2e55d01e07df143b01a35d673d780e0490b67600443230fe8800) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 44 21 0x6bace7af052418a0f7c03e700e247f07a3456bb820920518524007400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704435340ea683421b2e55d0303ef8a1d802c1a69276402021b2e55d01e07df143b01a05bfc02d00c0490b67600443230fe8800) (qS 41 (qT 12 2 0x852892) (qS 41 (qT 44 22 0x31232475052418a0f7c03e6a4e645207a0b7f805a09800dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df70442f744e7983421b2e55d030602d675502e3ef8a1d802c028c292002a1a69276402021b2e55d01e07df143b01a05bfc02d00e0490b67600443230fe8800) (qT 44 22 0x59747a8052418a0f7c03e3a37b0a787a0b7f805a0983016b3aa8940218e19507400dd532486e86cb9574078000000008b205f411ab04a0490b6760480b209df704400a2653103621b2e55d0303ef8a1d802c017fb85582a1a69276402021b2e55d01e07df143b01a05bfc02d00e0490b67600443230fe8800))))))))))) (qS 69 (qS 41 (qT 14 6 0x214887a225207820c081e) (qS 41 (qT 44 20 0x21b2e55d0523326412e88a1884cb4a87a8e939f520980218e19507400dd532486e000000008b2059747a804c05f411ab04a0490b6760480b209df704400a26531036418a0f7c0323ef8a1d802c017fb85582a1a69276402007df143b01a4749cfa900e0490b67600443230fe8800) (qS 41 (qT 12 2 0x852894) (qS 41 (qT 12 2 0x85288a) (qS 41 (qT 12 2 0x85280a) (qS 41 (qT 13 4 0x429222a13080e) (qS 41 (qT 12 2 0x85282e) (qS 41 (qT 13 5 0x105244521e9124834) (qS 41 (qT 12 2 0x852892) (qS 41 (qT 12 2 0x85283e) (qT 44 22 0x59747a805211735bd188a3a37b0a787a8e939f520980218e19507400dd532486e86cb9574078000000008b205f411ab04a0490b6760480b209df704400a26531036418a0f7c03221b2e55d0303ef8a1d802c017fb85582a1a69276402021b2e55d01e07df143b01a4749cfa900e0490b67600443230fe8800))))))))))) (qS 90 (qT 44 21 0x418a0f7c0b435d673d788a3a37b0a787a0218e19507400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704400a2653103621b2e55d0303ef8a1d802c017fb85582a1a69276402021b2e55d01e07df143b01a05bfc02d00c0490b67600443230fe8800) (qT 45 21 0x5445b0660b51f4c76bbc3d010c70ca81d003754c920dd0d972ae80780000000085902cba3d4013017d046ac09409216cec0480b209df70220d759cf5e0e0028994c406c4365caba0303ef8a1d801600bfdc2ac0a869a49d900404365caba01e07df143b00d02dfe01680301242d9d8008506fabf9800)))) sFinalc3p51)))
private noncomputable def sharedFinalCert3 : ugQ.Proof := (qS 60 (qS 68 sFinalc3p13 (qS 55 (qS 58 (qT 13 3 0x41d1054814) (qS 49 (qT 14 4 0x218a08841a8866) (qS 49 (qT 12 2 0x86282e) (qS 49 (qS 77 (qS 70 (qS 59 sFinalc3p0 (qT 45 28 0x9e76ec5803b244331a4c2683d23db000e8052ff2db06ea3056a040444490773d01e0910cc693184000000030b24eeabb9483513baaee521989ca111b90c04e5088dc85610c5d6f802608ee1a80812836c88d8809042c3b3ca04429c03ddbc21004d996e20daf3a796200589e76ec580220e795e1380e0bce9e58806839e5784e02c47ea304901439c907154090753a38cc0308a17b78400c582dc766802)) (qT 45 27 0x27755dca42325dc47b781341e91ed800740297f96d8370297f96d8220e795e1380f065d4f17c8c20000000185913942237218063385ac30b44e5088dc85610c5d6f802608ee1a80812836c88d8809042c3b3ca04429c03ddbc21004d996e20daf3a796200589e76ec580200e795e1380e0bce9e58806839e5784e02c47ea304901439c9071540913baaee520388a17b78400c582dc766802)) (qS 59 (qT 45 28 0x73caf09c03b2f3d4a12c26882580be50c4076556a30740297f96d8375182b5020220000000061649dd5772906a27755dca433014bfcb6c178bcf5284b0b0052ff2db05410c5d6f802608ee1a80812836c88d8809042c3b3ca044009b32dc41b5e74f2c400b0172c96dd05473caf09c0264f3b762c010073caf09c0705e74f2c40341cf2bc2701639c907154091142f6f08018b05b8ecd00453807bb7800) (qT 45 28 0x9e76ec5803b2f3d4a12c26882580be50c4076556a30740297f96d8375182b50202222483b9e80f0000000030b24eeabb9483513baaee521980a5fe5b60bc5e7a94258580297f96d82a0862eb7c01304770d4040941b6446c40482161d9e5022004d996e20daf3a796200580b964b6e82a4f3b762c011073caf09c0705e74f2c40341cf2bc2701639c907154091142f6f08018b05b8ecd00453807bb7800))) (qS 49 (qT 12 2 0x86280a) (qS 49 (qT 43 25 0x20aecba386203754c920dc0dd53248220e3272f203c000000010b201baa6490c003754c9215859747a80260be8235604a1242d9d80905904efb811014bfcb6c21043aff1b836736d0f1605df7c50ec00b028c292001534d24ec80200e3272f20383ef8a1d806838c9cbc80b253f82198121389b42201847a7a5b8018e0f0a96c011d110d03000) (qS 50 (qT 14 4 0x219208841a8866) (qS 50 sFinalc3p3 (qS 50 sFinalc3p4 (qS 50 (qS 70 (qT 15 12 0x41184190431408840d4419842b0842102840404040806) (qS 59 (qT 45 27 0xbce9e588068943e0a9400c4892c7aa80e4892c7aa8463ef8a1d601d8e9adb1190241f7c50eb01c0db2236202407a47b6001d00a5fe5b60dc0a5fe5b60884f3b762c01000000000c2c80f397c9805c0297f96d856014bfcb6c315e74f2c400b0568872ef0147df143ac026014bfcb6c1a01f1fb1221088fd4609200042c3b3ca04411dc35010250862eb7c01303ef8a1d602c597291c8802) (qT 45 28 0x9e76ec5803b23a6fea442300cccb1270c41e91ed800740297f96d8370a34b7b982222483b9e80f0000000030b2079cbe4c03501e72f9301980cccb1270ac218badf004c11dc350102506d911b10120858767940880b964b6e842009b32dc41b5e74f2c400b13cedd8b00441cf2bc2701c179d3cb100d073caf09c058e7241c55024474dfd4880e14ffb78ac051142f6f08018b05b8ecd00447ea3049000))) (qS 50 (qT 43 25 0x20aecba386401baa6490c406ea99241b81baa6490441c64e5e40780000000216403754c9215859747a80260be8235604a1242d9d80905904efb811014bfcb6c21043aff1b836736d0f1605df7c50ec00b028c292001534d24ec80200e3272f20383ef8a1d806838c9cbc80b253f82198121389b42201847a7a5b8018e0f0a96c013dbfd8a6800) (qT 12 2 0x864862)))))))))))) (qS 58 (qT 13 3 0x41d1054814) (qS 49 (qT 14 4 0x218a08841a8866) (qS 49 (qT 12 2 0x86282e) (qS 49 (qS 70 (qS 59 sFinalc3p0 (qT 45 28 0x4f3b762c03b11ea440942301e91ed800e80297f96d86ea1d1049404423258ec301e000000003164a1d1049406a287441250330a1d1049418050e8824a0ac10c5d6f804c08ee1a80825036c88d8812042c3b3ca0882874412504200f397c981b2f3a796200b09e76ec580440f56b13801c0bce9e5880d03d5ac4e005847ea30490283a37b0a781211ea44094080d44f22660304881285400c2c858d45802)) (qS 59 (qT 44 23 0x7ab589c00765a27f46f08c1bd4b9b0862064aa4bf0740297f96d86e000000018b210c5d6f804c11dc350104a0db223620482161d9e504401e72f93036bce9e58802c047f290082a3d5ac4e00264f3b762c0200f56b13801c179d3cb101a0f56b1380163a37b0a78122d13fa3780e2440942a0062c858d4580228744125000) (qT 44 23 0x9e76ec580765a27f46f08c1bd4b9b0862064aa4bf0740297f96d86e8c963b0c078000000018b210c5d6f804c11dc350104a0db223620482161d9e504401e72f93036bce9e58802c047f290082a4f3b762c0220f56b13801c179d3cb101a0f56b1380163a37b0a78122d13fa3780e2440942a0062c858d4580228744125000))) (qS 49 (qT 12 2 0x86280a) (qS 49 (qT 45 19 0x13dd1744c18808a53f6d0dc000000028b20dfa332402607711615c1282da7209c09037a315d3044034f73e8c1d021a8b7a60d8f3e165ee05d3adb293802c065e66d00152103713d00804eb6ca4e034543f3d6881207c0789f0060252aa0d80187ad75a3500448aaa087800) (qS 59 (qT 45 27 0x426dee6801d853d000850c41e91ed800740297f96d83753d00085022000000006164a7a0010a06a29e800428330a7a0010a15843175be009823b86a0204a0db2236202410b0ecf2811053d00085084079cbe4c02ebce9e5880162136f73400993cedd8b00402136f73401c179d3cb100d084dbdcd005849701acf02875b42bb1012113f4087006136514770018b49fc9da004233222e1800) (qT 45 27 0x4f3b762c01d85a27f46f0c41e91ed800740297f96d8375a27f46f02223258ec300f0000000030b25a27f46f0351689fd1bc1985a27f46f0ac218badf004c11dc350102506d911b10120858767940882d13fa3784201e72f9301b5e74f2c400b13cedd8b00441ead627001c179d3cb100d07ab589c0058482b506d028746f614f012113f408700612204a150018b216351600423d48812800)))))))))) (qS 55 (qS 58 (qT 13 3 0x41d1054814) (qS 71 (qS 65 (qS 74 (qT 44 26 0x595b0b3a89408a53f6d08e0518524007400dd532486e86cb9574078000000008b2052ff2db06c0297f96d86800dd532485e00dd5324854059747a804c05f411ab04a0490b6760480b209df704443230fe883809264d3483421b2e55d03012b411a682e3ef8a1d802c1a69276402021b2e55d01e07df143b01a076ba6eb81404e26d0880ccb0230260060490b676004) (qS 76 sFinalc3p2 sFinalc3p16)) (qS 80 (qT 48 26 0x22429a3b80a0bce9e58800820cf7df23808e07a47b600074014bfcb6c06e00000000c0b207c7ec48806c03e3f6244068014bfcb6c05e014bfcb6c0540862eb7c004c08ee1a80804a06d911b1004810b0ecf280440371f2efe83a0c7d9b9df03411214d1dc026279dbb16002004485347701c04485347701609e5a23070141b6a55a97812006fbdacf00c0b5a3f6be006149143f878020814e9e1d000) (qT 45 27 0x30c6cfca02808a53f6d011c28c2920007403754c920370000000102c852ff2db00d814bfcb6c06803754c9202f01baa649015059747a800982fa08d5804a1242d9d802416413bee01102713684407423dd77bf83812bac5a701a0618d9f940c3ef8a1d80058618d9f9402238ddcdc60100618d9f940787df143b003417a059060143d4cf0c0c091b633a490018ac285ba300448429206000))) (qS 74 (qT 45 25 0x297f96d842580f0e83c4a02fa08d58128146149000e883ae26638380490b676024003754c92158165d1ea009803754c9208e0000000085903ed283ee0d01389b4220198ba47a960060b209df702203b5d375c0521b2e55d00f000dd532486021b2e55d0181f7c50ec00b003754c920dc34d24ec802007df143b00d02485b3b0010407060e405c4365caba01e) (qS 72 sFinalc3p22 (qS 73 (qS 65 (qT 47 27 0x1ce4838aa02081ddbb47e84908cd8f909090053434ff512844432ca94238028c292003a000dd532486e10d972ae80f00000000022c843d48317035043d48317066001baa6490bc119b1f212160006ea99242a0059747a804c00be8235609401242d9d812005904efb822039fcc2b4036083141ef8064086cb95740c1edc4899601601a69276402004365caba03c1edc4899606802485b3b002043230fe8800) (qS 79 (qT 47 25 0x1f7c50ea009ebce9e58801040cf7df2382401e91ed8003a00a5fe5b606e00000000c1640297f96d81b00297f96d83400a5fe5b605e033df7c8e0b00297f96d8150218badf002604770d40404a06d911b100902161d9e50110082b5787c1d035924fbe83805bfd764c0684f3b762c00801f7c50ea00d0193eefba01419462c05c0243b258178801849b469530010769570d8000) (qS 80 (qT 47 28 0x66965ced0141460ad4080278159d1e90848032f336800740114a7eda0dc0000000142c804529fb6836004529fb68680114a7eda0bc056747a4216004529fb682a037e8cc9004c07711615c0940b69c827012037a315d302204f7d60ce8344eb6ca4e005866965ced0098840dc4f4010066965ced01c0a89d3f6c03019a5973b40581f1970fa40a0dbc9a94781203676478901837f08291801857114455c01039a8c3da800) (qS 81 (qT 44 28 0x251426500a2d3493b200a0114a7eda0901461490007403754c9206e000000020b203754c9206c01baa64906803754c9205e08a53f6d05803754c92054165d1ea004c17d046ac04a1242d9d80482c8277dc04405723a5a83a3439c82d8380a15863a0341a692764030fbe2876002c69a49d900221a69276401e1f7c50ec01a032aed1601436313708012a383bee600623ee5d300022cc68870000) (qS 86 (qS 84 (qT 46 28 0xe4de7b2402a043495b058a21a69276402802078933409202294fdb42400a30a480074006ea99241b8000000010b2006ea99241b000dd5324868006ea992417804529fb6858006ea99241500b2e8f5004c02fa08d5812809216cec04805904efb811005ac6c3a0380740d1a880d80d3493b203091eb8e7e00b034d24ec8022034d24ec807848f5c73f01a06c626e1004805723a5a80c047dcba6000838714df7000) (qT 45 24 0xc31b3f28054067bef91c2b03d23db000e8052ff2db06e00000001859014bfcb6c1b01f1fb1220d0052ff2db05e0297f96d82a0862eb7c01304770d4040941b6446c40482161d9e502203a9d1c660e8174ff1c10702849dc6d0345b5c45f4016279dbb1600802dae22fa0341de9f6b7014328c580b8090e7191bd80189368d2a60042a003992000)) (qS 87 (qT 13 3 0x42b915886c) (qS 84 (qT 46 28 0x8920ee7a02a001baa6490ae14dc5323c2b034d24ec80a004c49fedc24858a13f6a0900146149001d000dd532486e0705568e2300000000008b20a6e2991e19800dd532485e040ed15f216000dd53248540165d1ea013005f411ab04a01242d9d81200b209df70440455f65b80d80b58d87403201a6927640c1513a7ecc02c069a49d90088069a49d901e0a89d3f660680d8c4dc2012023ee5d300081f0edd18800) (qT 45 25 0x1f7c50f000a819efbe470480f48f6c001d014bfcb6c0dc000000060b2052ff2db036014bfcb6c1a014bfcb6c0bc19efbe47058052ff2db02a10c5d6f801308ee1a80809436c88d8804842c3b3ca0220415abc3e0e86b249f7d0702dfebb26034fbe287500164f3b762c00807df143a8034193eefba0146518b0170093b258178801926d1a54c004769570d8000)))))))) sFinalc3p47))))) (qS 58 (qT 13 3 0x41d1054814) (qS 74 (qT 44 21 0x595b0b3a8940518524007400dd532486e86cb9574078000000008b2059747a804c05f411ab04a0490b6760480b209df704443230fe88380848fa1003421b2e55d03011d6be8202e3ef8a1d802c1a69276402021b2e55d01e07df143b01a076ba6eb81405bfc02d00ccb0230260060490b676004) sFinalc3p52))))
private theorem sharedFinalCheck3 {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i≤0) (f1L:(-1)*b≤0) (f2L:b+(-1)*i≤0) (f3L:(-1)*v≤0) (f4L:(-1)+i+v≤0) (f5L:(-1)*e≤0) (f6L:(-1)+e≤0) (f7L:(2)*dq0+e+(-1)*r≤0) (f8L:(-2)*dq0+(-1)*e+r≤0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w≤0) (f10L:(-1)*a≤0) (f11L:(-1)*z≤0) (f12L:(8)*dq1+(-1)*g≤0) (f13L:(-8)*dq1+g≤0) (f14L:k+(-1)*r+(-4)*u+w+z≤0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0) (f16L:(-1)+(-1)*D≤0) (f17L:(-1)*D+(2)*dq2+(-1)*u≤0) (f18L:(2)*dq2+(-1)*u≤0) (f19L:(-1)+(-2)*dq2+u≤0) (f20L:(-1)*a+(2)*dq3≤0) (f21L:(-1)+a+(-2)*dq3≤0) (f23L:(-1)+dq1+(-2)*dq4≤0) (f24L:(8)+(-1)*g≤0) (f25L:z≤0) (f26L:(-1)*e+v≤0) (f27L:a+(2)*g+(-1)*r+(-1)*w≤0) (f28L:(-1)*a+(-2)*g+r+w≤0) (f29L:(-1)*i+(-2)*r+(4)*v+w≤0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0) (f31L:v≤0 ∨ (1)+(-1)*a≤0) (f32L:v≤0 ∨ (-1)+a≤0) (f35L:(-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0) (f36L:(-1)*M+(-1)*i≤0) (f37L:(-1)*cr≤0) (f38L:g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0) (f39L:(-1)*mark≤0) (f40L:(-1)*pure≤0) (f41L:(-1)*out≤0) (f42L:b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0) (f43L:(1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0) (f44L:(-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0) (f45L:(-1)*M+(-1)*a+(2)*fer+sy≤0) (f46L:M+a+(-2)*fer+(-1)*sy≤0) (f47L:(2)*dq6+e+(-1)*fer≤0) (f48L:(-2)*dq6+(-1)*e+fer≤0) (f49L:fer+(-1)*r≤0) (f50L:(-1)*sy≤0) (f51L:(-1)+sy≤0) (f52L:(-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0) (f53L:(-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0) (f54L:(2)*dq7+fer+(-1)*r≤0) (f55L:(-1)+(-2)*dq7+(-1)*fer+r≤0) (f56L:(-1)*dq7+(2)*dq8≤0) (f57L:(-1)+dq7+(-2)*dq8≤0) (f59L:M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0) (f62L:(1)+dq7≤0 ∨ (-1)*dq7≤0) (f63L:(1)+dq8≤0 ∨ (-1)*dq8≤0) (f65L:(1)+dq3≤0 ∨ (-1)*dq3≤0) (f66L:dq2≤0 ∨ (1)+(-1)*dq2≤0) (f67L:(-2)+u≤0 ∨ (3)+(-1)*u≤0) (f68L:(-11)+w≤0 ∨ (12)+(-1)*w≤0) (f72L:(-3)+dq6≤0 ∨ (4)+(-1)*dq6≤0) (f74L:(-2)+a≤0 ∨ (3)+(-1)*a≤0) (f75L:i≤0 ∨ (1)+(-1)*i≤0) (f76L:dq4≤0 ∨ (1)+(-1)*dq4≤0) (f78L:D≤0 ∨ (1)+(-1)*D≤0) (f79L:(-5)+k≤0 ∨ (6)+(-1)*k≤0) (f81L:(-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0) (f83L:(-6)+r≤0 ∨ (7)+(-1)*r≤0) (f84L:(-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0) (f86L:dq8≤0 ∨ (1)+(-1)*dq8≤0) (f88L:dq6≤0 ∨ (1)+(-1)*dq6≤0) (f89L:a≤0 ∨ (1)+(-1)*a≤0) (f90L:(-5)+r≤0 ∨ (6)+(-1)*r≤0) (f91L:b≤0 ∨ (1)+(-1)*b≤0) (f92L:(-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0) (f93L:(1)+dq6≤0 ∨ (-1)*dq6≤0) (f94L:(-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0) (f95L:(-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0) (f96L:(-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0) (f97L:(-16)+r≤0 ∨ (17)+(-1)*r≤0) (f99L:(-8)+u≤0 ∨ (9)+(-1)*u≤0) (f101L:(-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0) (f102L:(-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0) (f103L:(-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0) (f104L:(-7)+dq7≤0 ∨ (8)+(-1)*dq7≤0) (f105L:(-3)+dq8≤0 ∨ (4)+(-1)*dq8≤0) (gecaseL:(1)+(-1)*g≤0) (badL:(1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq4+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0) (vBitsL:v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0) (eBitsL:e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0) (syBitsL:sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0) (dq2RemL:(2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0) (dq3RemL:(-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0) (dq4HiL:(-15)+(-16)*dq4+g≤0) (dq6LoL:(2)*dq6+(-1)*fer≤0) (dq6HiL:(-1)+(-2)*dq6+fer≤0) (dq6RemL:(2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0) : False := by
 exact ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) sharedFinalTable3 sharedFinalCert3 ⟨⟨⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨f3L,⟨f4L,f5L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,⟨f13L,f14L⟩⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f20L⟩⟩,⟨f21L,⟨f23L,f24L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f25L,⟨f26L,f27L⟩⟩,⟨f28L,⟨f29L,f30L⟩⟩⟩,⟨⟨f31L,⟨f32L,f35L⟩⟩,⟨f36L,⟨f37L,f38L⟩⟩⟩⟩,⟨⟨⟨f39L,⟨f40L,f41L⟩⟩,⟨f42L,⟨f43L,f44L⟩⟩⟩,⟨⟨f45L,⟨f46L,f47L⟩⟩,⟨⟨f48L,f49L⟩,⟨f50L,f51L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f52L,⟨f53L,f54L⟩⟩,⟨f55L,⟨f56L,f57L⟩⟩⟩,⟨⟨f59L,⟨f62L,f63L⟩⟩,⟨f65L,⟨f66L,f67L⟩⟩⟩⟩,⟨⟨⟨f68L,⟨f72L,f74L⟩⟩,⟨f75L,⟨f76L,f78L⟩⟩⟩,⟨⟨f79L,⟨f81L,f83L⟩⟩,⟨⟨f84L,f86L⟩,⟨f88L,f89L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f90L,⟨f91L,f92L⟩⟩,⟨f93L,⟨f94L,f95L⟩⟩⟩,⟨⟨f96L,⟨f97L,f99L⟩⟩,⟨f101L,⟨f102L,f103L⟩⟩⟩⟩,⟨⟨⟨f104L,⟨f105L,gecaseL⟩⟩,⟨badL,⟨vBitsL,eBitsL⟩⟩⟩,⟨⟨syBitsL,⟨dq2RemL,dq3RemL⟩⟩,⟨⟨dq4HiL,dq6LoL⟩,⟨dq6HiL,dq6RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem e8SharedRateFinal
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*r+(-163895825)*e+(-843997431)*w+(-221549490)*g+(85480000)*(a-a%2)+(221549490)*(4*D)+(264120438)*(g-g%16)+(373373934)*cr+(153185516)*mark+(199762774)*pure+(187600720)*out+(29009481)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : (-1)*r≤0 := by clear * - rn;omega
  have f10L : (-1)*i+(-1)*k≤0 := by clear * - ki;omega
  have f11L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f12L : (-1)*a≤0 := by clear * - an;omega
  have f14L : (8)*dq1+(-1)*z≤0 := by clear * - zd;omega
  have f15L : (-8)*dq1+z≤0 := by clear * - zd;omega
  have f16L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f17L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f18L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f19L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f21L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f22L : (-1)*a+(2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f26L : (-15)+(-16)*dq5+g≤0 := by clear * - ;omega
  have f27L : (-1)*g≤0 := by clear * - g0;omega
  have f28L : g≤0 := by clear * - g0;omega
  have f29L : (-1)*i+(-1)*r+w≤0 := by clear * - wi;omega
  have f32L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f36L : (-1)*out≤0 := by clear * - outn;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f48L : (-1)+M+(-2)*dq10+(-1)*w≤0 := by clear * - ;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have f52L : (1)+dq0≤0 ∨ (-1)*dq0≤0 := by clear * - ;omega
  have f54L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f57L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have f62L : (-1)+k≤0 ∨ (2)+(-1)*k≤0 := by clear * - ;omega
  have f70L : (2)+dq10≤0 ∨ (-1)+(-1)*dq10≤0 := by clear * - ;omega
  have f72L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f73L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f74L : (1)+dq7≤0 ∨ (-1)*dq7≤0 := by clear * - ;omega
  have f75L : (1)+k≤0 ∨ (-1)*k≤0 := by clear * - ;omega
  have f77L : k≤0 ∨ (1)+(-1)*k≤0 := by clear * - ;omega
  have f81L : (1)+D≤0 ∨ (-1)*D≤0 := by clear * - ;omega
  have f82L : (-3)+r≤0 ∨ (4)+(-1)*r≤0 := by clear * - ;omega
  have f86L : dq0≤0 ∨ (1)+(-1)*dq0≤0 := by clear * - ;omega
  have f92L : dq1+(-1)*dq2≤0 ∨ (1)+(-1)*dq1+dq2≤0 := by clear * - ;omega
  have f95L : dq3≤0 ∨ (1)+(-1)*dq3≤0 := by clear * - ;omega
  have f97L : (1)+dq10≤0 ∨ (-1)*dq10≤0 := by clear * - ;omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  exact @sharedFinalCheck0 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11 f0L f1L f2L f3L f4L f6L f7L f8L f9L f10L f11L f12L f14L f15L f16L f17L f18L f19L f21L f22L f23L f26L f27L f28L f29L f32L f33L f34L f35L f36L f37L f38L f39L f40L f42L f43L f48L f49L f52L f54L f57L f62L f70L f72L f73L f74L f75L f77L f81L f82L f86L f92L f95L f97L badL bBitsL rBitsL dq2RemL dq7LoL dq7HiL dq7RemL
 ·skip
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)+e≤0 := by clear * - eu;omega
  have f6L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f7L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f8L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f9L : (-1)*a≤0 := by clear * - an;omega
  have f10L : (-1)*z≤0 := by clear * - zn;omega
  have f11L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f12L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f13L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f14L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f15L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f16L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f17L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f18L : (4)*dq4+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-3)+(-4)*dq4+u≤0 := by clear * - ;omega
  have f20L : (-1)+dq1+(-2)*dq5≤0 := by clear * - gd;omega
  have f21L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f22L : z≤0 := by clear * - zz;omega
  have f23L : (-1)*e+v≤0 := by
   clear * - f23
   omega -splitDisjunctions
  have f24L : g+(-1)*r≤0 := by clear * - far;omega
  have f25L : (-1)*i+(-2)*r+w≤0 := by clear * - far;omega
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f27L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f31L : (-1)*out≤0 := by clear * - outn;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f34L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f49L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f50L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f51L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f53L : (-1)+u≤0 ∨ (2)+(-1)*u≤0 := by clear * - ;omega
  have f54L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f55L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f57L : (-4)+dq0≤0 ∨ (5)+(-1)*dq0≤0 := by clear * - ;omega
  have f58L : v≤0 ∨ (1)+(-1)*v≤0 := by clear * - ;omega
  have f59L : (-9)+k≤0 ∨ (10)+(-1)*k≤0 := by clear * - ;omega
  have f60L : (-2)+(-1)*dq4+u≤0 ∨ (3)+dq4+(-1)*u≤0 := by clear * - ;omega
  have f61L : (1)+D≤0 ∨ (-1)*D≤0 := by clear * - ;omega
  have f62L : (-1)+(-1)*dq6+dq8+(-1)*e+fer≤0 ∨ (2)+dq6+(-1)*dq8+e+(-1)*fer≤0 := by clear * - ;omega
  have f63L : (-12)+w≤0 ∨ (13)+(-1)*w≤0 := by clear * - ;omega
  have f64L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f65L : dq5≤0 ∨ (1)+(-1)*dq5≤0 := by clear * - ;omega
  have f67L : e≤0 ∨ (1)+(-1)*e≤0 := by clear * - ;omega
  have f70L : dq6≤0 ∨ (1)+(-1)*dq6≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have enonL : (-1)*e≤0 := by
   clear * - enon
   omega -splitDisjunctions
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have bBitsL : b≤0 ∧ (-1)*b≤0 ∨ (-1)+b≤0 ∧ (1)+(-1)*b≤0 := by
   clear * - ii bi bn vn iv
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq8LoL : (-1)*dq7+(2)*dq8≤0 := by
   clear * -
   unfold dq8
   omega
  have splitInt0L : (-23)+r≤0 ∨ (24)+(-1)*r≤0 := by
   clear * -
   omega
  have splitInt2L : (-24)+r≤0 ∨ (25)+(-1)*r≤0 := by
   clear * -
   omega
  have splitInt3L : (-5)+dq8≤0 ∨ (6)+(-1)*dq8≤0 := by
   clear * -
   omega
  have splitInt4L : (-12)+u≤0 ∨ (13)+(-1)*u≤0 := by
   clear * -
   omega
  have splitInt5L : (-5)+dq2≤0 ∨ (6)+(-1)*dq2≤0 := by
   clear * -
   omega
  exact @sharedFinalCheck1 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f33L f34L f35L f36L f37L f38L f39L f40L f41L f42L f44L f49L f50L f51L f53L f54L f55L f57L f58L f59L f60L f61L f62L f63L f64L f65L f67L f70L gecaseL enonL cPaidL badL iBitsL bBitsL syBitsL dq3RemL dq6HiL dq6RemL dq8LoL splitInt0L splitInt2L splitInt3L splitInt4L splitInt5L
 ·skip
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : (-1)*v≤0 := by clear * - vn;omega
  have f3L : (-1)+i+v≤0 := by clear * - iv;omega
  have f4L : (-1)+e≤0 := by clear * - eu;omega
  have f5L : (-1)*r≤0 := by clear * - rn;omega
  have f6L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f7L : (-1)*a≤0 := by clear * - an;omega
  have f8L : (-1)*z≤0 := by clear * - zn;omega
  have f9L : (8)*dq0+(-1)*g≤0 := by clear * - gd;omega
  have f10L : (-8)*dq0+g≤0 := by clear * - gd;omega
  have f11L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f12L : (-1)+a+(-2)*dq1≤0 := by clear * - ;omega
  have f13L : (-1)+(-2)*dq2+n≤0 := by clear * - ;omega
  have f14L : (-1)+dq0+(-2)*dq3≤0 := by clear * - gd;omega
  have f15L : (1)+(-1)*dq0≤0 := by clear * - ge gd;omega
  have f16L : u≤0 := by clear * - near;omega
  have f17L : a+(2)*g+(-4)*n+(-1)*r+(-1)*w≤0 ∨ (2)*g+(-1)*i+(-8)*n+(-1)*r≤0 := by clear * - near;omega
  have f18L : (-1)*D+(2)*dq2≤0 := by clear * - near;omega
  have f19L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f23L : (-1)*out≤0 := by clear * - outn;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f28L : (-1)+M+(-2)*dq5+(-1)*w≤0 := by clear * - ;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have f31L : (1)+dq1≤0 ∨ (-1)*dq1≤0 := by clear * - ;omega
  have f32L : (1)+dq4≤0 ∨ (-1)*dq4≤0 := by clear * - ;omega
  have f33L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f35L : (1)+dq5≤0 ∨ (-1)*dq5≤0 := by clear * - ;omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq1+(4225927008)*dq3+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have iBitsL : i≤0 ∧ (-1)*i≤0 ∨ (-1)+i≤0 ∧ (1)+(-1)*i≤0 := by
   clear * - ii bi bn vn iv
   omega
  have eBitsL : e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0 := by
   clear * - en eu
   omega
  have dq1LoL : (-1)*a+(2)*dq1≤0 := by
   clear * -
   unfold dq1
   omega
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact @sharedFinalCheck2 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f22L f23L f24L f25L f27L f28L f29L f31L f32L f33L f35L badL iBitsL eBitsL dq1LoL dq4HiL
 ·skip
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f0L : (-1)*i≤0 := by clear * - ii;omega
  have f1L : (-1)*b≤0 := by clear * - bn;omega
  have f2L : b+(-1)*i≤0 := by clear * - bi;omega
  have f3L : (-1)*v≤0 := by clear * - vn;omega
  have f4L : (-1)+i+v≤0 := by clear * - iv;omega
  have f5L : (-1)*e≤0 := by clear * - en;omega
  have f6L : (-1)+e≤0 := by clear * - eu;omega
  have f7L : (2)*dq0+e+(-1)*r≤0 := by clear * - er;omega
  have f8L : (-2)*dq0+(-1)*e+r≤0 := by clear * - er;omega
  have f9L : b+(-3)*i+(-2)*k+(4)*v+w≤0 := by clear * - so;omega
  have f10L : (-1)*a≤0 := by clear * - an;omega
  have f11L : (-1)*z≤0 := by clear * - zn;omega
  have f12L : (8)*dq1+(-1)*g≤0 := by clear * - gd;omega
  have f13L : (-8)*dq1+g≤0 := by clear * - gd;omega
  have f14L : k+(-1)*r+(-4)*u+w+z≤0 := by clear * - ord;omega
  have f15L : (-1)*k+r+(4)*u+(-1)*w+(-1)*z≤0 := by clear * - ord;omega
  have f16L : (-1)+(-1)*D≤0 := by clear * - lo;omega
  have f17L : (-1)*D+(2)*dq2+(-1)*u≤0 := by clear * - lo;omega
  have f18L : (2)*dq2+(-1)*u≤0 := by clear * - ;omega
  have f19L : (-1)+(-2)*dq2+u≤0 := by clear * - ;omega
  have f20L : (-1)*a+(2)*dq3≤0 := by clear * - ;omega
  have f21L : (-1)+a+(-2)*dq3≤0 := by clear * - ;omega
  have f23L : (-1)+dq1+(-2)*dq4≤0 := by clear * - gd;omega
  have f24L : (8)+(-1)*g≤0 := by clear * - ge gd;omega
  have f25L : z≤0 := by clear * - zz;omega
  have f26L : (-1)*e+v≤0 := by
   clear * - f26
   omega -splitDisjunctions
  have f27L : a+(2)*g+(-1)*r+(-1)*w≤0 := by clear * - high;omega
  have f28L : (-1)*a+(-2)*g+r+w≤0 := by clear * - high;omega
  have f29L : (-1)*i+(-2)*r+(4)*v+w≤0 := by clear * - high;omega
  have f30L : (-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w≤0 := by clear * - high;omega
  have f31L : v≤0 ∨ (1)+(-1)*a≤0 := by clear * - high ii iv vn;omega
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f36L : (-1)*M+(-1)*i≤0 := by clear * - mr;omega
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f41L : (-1)*out≤0 := by clear * - outn;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f44L : (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0 := by
   rcases f44 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side10; omega -splitDisjunctions)))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f49L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f62L : (1)+dq7≤0 ∨ (-1)*dq7≤0 := by clear * - ;omega
  have f63L : (1)+dq8≤0 ∨ (-1)*dq8≤0 := by clear * - ;omega
  have f65L : (1)+dq3≤0 ∨ (-1)*dq3≤0 := by clear * - ;omega
  have f66L : dq2≤0 ∨ (1)+(-1)*dq2≤0 := by clear * - ;omega
  have f67L : (-2)+u≤0 ∨ (3)+(-1)*u≤0 := by clear * - ;omega
  have f68L : (-11)+w≤0 ∨ (12)+(-1)*w≤0 := by clear * - ;omega
  have f72L : (-3)+dq6≤0 ∨ (4)+(-1)*dq6≤0 := by clear * - ;omega
  have f74L : (-2)+a≤0 ∨ (3)+(-1)*a≤0 := by clear * - ;omega
  have f75L : i≤0 ∨ (1)+(-1)*i≤0 := by clear * - ;omega
  have f76L : dq4≤0 ∨ (1)+(-1)*dq4≤0 := by clear * - ;omega
  have f78L : D≤0 ∨ (1)+(-1)*D≤0 := by clear * - ;omega
  have f79L : (-5)+k≤0 ∨ (6)+(-1)*k≤0 := by clear * - ;omega
  have f81L : (-1)+dq8≤0 ∨ (2)+(-1)*dq8≤0 := by clear * - ;omega
  have f83L : (-6)+r≤0 ∨ (7)+(-1)*r≤0 := by clear * - ;omega
  have f84L : (-3)+dq0≤0 ∨ (4)+(-1)*dq0≤0 := by clear * - ;omega
  have f86L : dq8≤0 ∨ (1)+(-1)*dq8≤0 := by clear * - ;omega
  have f88L : dq6≤0 ∨ (1)+(-1)*dq6≤0 := by clear * - ;omega
  have f89L : a≤0 ∨ (1)+(-1)*a≤0 := by clear * - ;omega
  have f90L : (-5)+r≤0 ∨ (6)+(-1)*r≤0 := by clear * - ;omega
  have f91L : b≤0 ∨ (1)+(-1)*b≤0 := by clear * - ;omega
  have f92L : (-2)+dq0≤0 ∨ (3)+(-1)*dq0≤0 := by clear * - ;omega
  have f93L : (1)+dq6≤0 ∨ (-1)*dq6≤0 := by clear * - ;omega
  have f94L : (-1)+dq3≤0 ∨ (2)+(-1)*dq3≤0 := by clear * - ;omega
  have f95L : (-2)+dq1≤0 ∨ (3)+(-1)*dq1≤0 := by clear * - ;omega
  have f96L : (-3)+dq2≤0 ∨ (4)+(-1)*dq2≤0 := by clear * - ;omega
  have f97L : (-16)+r≤0 ∨ (17)+(-1)*r≤0 := by clear * - ;omega
  have f99L : (-8)+u≤0 ∨ (9)+(-1)*u≤0 := by clear * - ;omega
  have f101L : (-8)+dq0≤0 ∨ (9)+(-1)*dq0≤0 := by clear * - ;omega
  have f102L : (-1)+dq4≤0 ∨ (2)+(-1)*dq4≤0 := by clear * - ;omega
  have f103L : (-7)+dq0≤0 ∨ (8)+(-1)*dq0≤0 := by clear * - ;omega
  have f104L : (-7)+dq7≤0 ∨ (8)+(-1)*dq7≤0 := by clear * - ;omega
  have f105L : (-3)+dq8≤0 ∨ (4)+(-1)*dq8≤0 := by clear * - ;omega
  have gecaseL : (1)+(-1)*g≤0 := by
   clear * - gecase
   omega -splitDisjunctions
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq4+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have vBitsL : v≤0 ∧ (-1)*v≤0 ∨ (-1)+v≤0 ∧ (1)+(-1)*v≤0 := by
   clear * - ii bi bn vn iv
   omega
  have eBitsL : e≤0 ∧ (-1)*e≤0 ∨ (-1)+e≤0 ∧ (1)+(-1)*e≤0 := by
   clear * - en eu
   omega
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq2RemL : (2)*dq2+(-1)*u≤0 ∧ (-2)*dq2+u≤0 ∨ (1)+(2)*dq2+(-1)*u≤0 ∧ (-1)+(-2)*dq2+u≤0 := by
   clear * -
   unfold dq2
   omega
  have dq3RemL : (-1)*a+(2)*dq3≤0 ∧ a+(-2)*dq3≤0 ∨ (1)+(-1)*a+(2)*dq3≤0 ∧ (-1)+a+(-2)*dq3≤0 := by
   clear * -
   unfold dq3
   omega
  have dq4HiL : (-15)+(-16)*dq4+g≤0 := by
   clear * -
   unfold dq4
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  exact @sharedFinalCheck3 i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 f0L f1L f2L f3L f4L f5L f6L f7L f8L f9L f10L f11L f12L f13L f14L f15L f16L f17L f18L f19L f20L f21L f23L f24L f25L f26L f27L f28L f29L f30L f31L f32L f35L f36L f37L f38L f39L f40L f41L f42L f43L f44L f45L f46L f47L f48L f49L f50L f51L f52L f53L f54L f55L f56L f57L f59L f62L f63L f65L f66L f67L f68L f72L f74L f75L f76L f78L f79L f81L f83L f84L f86L f88L f89L f90L f91L f92L f93L f94L f95L f96L f97L f99L f101L f102L f103L f104L f105L gecaseL badL vBitsL eBitsL syBitsL dq2RemL dq3RemL dq4HiL dq6LoL dq6HiL dq6RemL

end

set_option maxHeartbeats 9500000 in
theorem sum_e8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)) f⁻¹).roots.toFinset ∪ terminalSupport (ext (planeMap B.den)) ∪ terminalSupport l ∪ terminalSupport Λ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S ((((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤4 by decide) (log_sum f fn df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left))
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have nn (x:L):0≤u4H D x:=by unfold u4H;split <;> decide
 have tag (x:L):=uAXn data input x (hp x)
 have mn (x:L):0≤mark71 D x:=by unfold mark71;split <;> decide
 have alt:((0≤14*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-4*yDegree (terminalCoordinates A B r)-10*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-qDegree (terminalCoordinates A B r)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-10*(terminalCoordinates A B r) 5-23*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+4*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+2*yDegree (terminalCoordinates A B r)) ∨ (59920≤yDegree (terminalCoordinates A B r) ∧ (0≤15*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-21*yDegree (terminalCoordinates A B r)-7*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+26*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-26*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+2*yDegree (terminalCoordinates A B r)+4*(terminalCoordinates A B r) 20)) ∨ (yDegree (terminalCoordinates A B r)≤59920 ∧ ((0≤4*((terminalCoordinates A B r) 10/2)+8*uDegree (terminalCoordinates A B r)-6*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-qDegree (terminalCoordinates A B r)+12*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-11*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*yDegree (terminalCoordinates A B r)-3*(terminalCoordinates A B r) 9) ∨ ((0≤31262*((terminalCoordinates A B r) 10/2)+16234*uDegree (terminalCoordinates A B r)-15905*yDegree (terminalCoordinates A B r)-23567*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6077*qDegree (terminalCoordinates A B r)+67175*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-4356*(terminalCoordinates A B r) 5-62481*(terminalCoordinates A B r) 6+2735*(terminalCoordinates A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+11640*yDegree (terminalCoordinates A B r)+8791*(terminalCoordinates A B r) 20+3687*(terminalCoordinates A B r) 22+6722*(terminalCoordinates A B r) 24+1201*(terminalCoordinates A B r) 25+1636*(terminalCoordinates A B r) 9 ∧ 0≤31262*((terminalCoordinates A B r) 10/2)+16234*uDegree (terminalCoordinates A B r)-15905*yDegree (terminalCoordinates A B r)-23567*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6077*qDegree (terminalCoordinates A B r)+67175*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-4356*(terminalCoordinates A B r) 5-62481*(terminalCoordinates A B r) 6+2735*(terminalCoordinates A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+11640*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+8791*(terminalCoordinates A B r) 20+3687*(terminalCoordinates A B r) 22+6722*(terminalCoordinates A B r) 24+1201*(terminalCoordinates A B r) 25+1636*(terminalCoordinates A B r) 9 ∧ 0≤(1000009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-387640)*((terminalCoordinates A B r) 5)+(-360789)*((terminalCoordinates A B r) 6)+(370936)*((terminalCoordinates A B r) 10/2)+(121473)*(uDegree (terminalCoordinates A B r))+(-43360)*(yDegree (terminalCoordinates A B r))+(-312004)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-101)*(qDegree (terminalCoordinates A B r))+(44984)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(103)*(0)+(121310)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(396578)*((terminalCoordinates A B r) 20)+(316209)*((terminalCoordinates A B r) 22)+(13869)*((terminalCoordinates A B r) 25)+(10455)*((terminalCoordinates A B r) 9) ∧ 0≤(10009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-6585)*((terminalCoordinates A B r) 5)+(-9998)*((terminalCoordinates A B r) 6)+(5827)*((terminalCoordinates A B r) 10/2)+(2478)*(uDegree (terminalCoordinates A B r))+(4881)*(yDegree (terminalCoordinates A B r))+(-4177)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-801)*(qDegree (terminalCoordinates A B r))+(67)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(803)*(0)+(1265)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(3146)*(min ((terminalCoordinates A B r) 22) (((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))/4)) ∧ 0≤(10009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(2)*((terminalCoordinates A B r) 5)+(9640)*((terminalCoordinates A B r) 6)+(1879)*((terminalCoordinates A B r) 10/2)+(1883)*(uDegree (terminalCoordinates A B r))+(-2499)*(yDegree (terminalCoordinates A B r))+(-1875)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-623)*(qDegree (terminalCoordinates A B r))+(625)*(0)+(938)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(3750)*((terminalCoordinates A B r) 20)+(10000)*((terminalCoordinates A B r) 24)+(3750)*((terminalCoordinates A B r) 25) ∧ 0≤(100009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-367)*((terminalCoordinates A B r) 5)+(-93929)*((terminalCoordinates A B r) 6)+(49647)*((terminalCoordinates A B r) 10/2)+(24851)*(uDegree (terminalCoordinates A B r))+(-7194)*(yDegree (terminalCoordinates A B r))+(-38486)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-8028)*(qDegree (terminalCoordinates A B r))+(6822)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(8030)*(0)+(12798)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(23780)*((terminalCoordinates A B r) 20)+(175)*((terminalCoordinates A B r) 24)+(7546)*((terminalCoordinates A B r) 25)+(1734)*((terminalCoordinates A B r) 9) ∧ e8Joint (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧ e8GlobalPrice (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧ e8SharedPrice (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)) ∧ (0≤14*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-11*yDegree (terminalCoordinates A B r)-13*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-8*(terminalCoordinates A B r) 5-17*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+18*yDegree (terminalCoordinates A B r)+11*(terminalCoordinates A B r) 20+4*(terminalCoordinates A B r) 22+9*(terminalCoordinates A B r) 25 ∧ 0≤14*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-11*yDegree (terminalCoordinates A B r)-13*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-8*(terminalCoordinates A B r) 5-17*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+18*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+11*(terminalCoordinates A B r) 20+4*(terminalCoordinates A B r) 22+9*(terminalCoordinates A B r) 25))))) := by
  have zd:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have jy:=(uDCN input J e Jn en gPow dPow S).1
  rcases inverse74 A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·left
   apply ac.pe8c1 dn zd jy
   have pt (x:L) := xe8c174 (hp x) (uqy data input x (hp x)) (tw4 x) (tag x).node (tag x).width
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  by_cases hi:59920≤yDegree (terminalCoordinates A B r)
  ·left
   refine ⟨hi,?_⟩
   apply ac.pe8d dn zd jy (uAsh (A:=A) (B:=B) (r:=r) S)
   have pt (x:L) := xe8d74 (hp x) (uqy data input x (hp x)) (uBOC data input x) (uBBw data input x) (hua x).2.2 (nn x) (uACD data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  refine ⟨le_of_not_ge hi,?_⟩
  have jf:=(uCAS input J e Jn en gPow dPow S).resolve_left hi
  have lc:terminalSupport l⊆S:=(Finset.subset_union_right.trans Finset.subset_union_left)
  have nddeg:=ucP.udu
  have nz0:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nz0
  have ql:((∑x∈S,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  let mark4 (x:L):ℤ :=
   e8MarkPaid (uem D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let purePaid (x:L):ℤ :=
   e8PurePaid (ucY D x) (udQ D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let outerPaid (x:L):ℤ :=
   e8OuterPaid (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B))))
    (ord x (ext (planeMap (D.gj 2))))
  have siteBudget (x:L) := e8SiteBudget (hp x)
  have mark4non (x:L):0≤mark4 x := (siteBudget x).1
  have purePaidNon (x:L):0≤purePaid x := (siteBudget x).2.1
  have outerPaidNon (x:L):0≤outerPaid x := (siteBudget x).2.2.1
  have mark4le (x:L):mark4 x≤mark71 D x := by
   unfold mark4 e8MarkPaid
   split
   ·rename_i h
    rcases h with ⟨hb,hk,hr,hw,hg,ha⟩
    exact uAGU data input x hb hk hr hw hg ha
   ·unfold mark71
    split <;> decide
  have purePaidLe (x:L):purePaid x≤pure72 D x := by
   unfold purePaid e8PurePaid
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact uAHU data input x hk hr he hw hg ha hi hv
   ·unfold pure72
    split <;> decide
  have outerPaidLe (x:L):outerPaid x≤out72 D x := by
   unfold outerPaid e8OuterPaid
   split
   ·rename_i h
    rcases h with ⟨hk,hr,he,hg,ha⟩
    exact uAGz data input x hk hr he hg ha
   ·unfold out72
    split <;> decide
  have purePaidCr (x:L):purePaid x≤u4H D x := by
   unfold purePaid e8PurePaid
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact uACD data input x (by omega) he (by omega) hi hv
   ·unfold u4H
    split <;> decide
  have markCap : ((∑x∈S,mark4 x:ℤ):ℚ)≤terminalCoordinates A B r 22 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => mark4le x))
    (uCWr (A:=A) (B:=B) (r:=r) S)
  have pureCap : ((∑x∈S,purePaid x:ℤ):ℚ)≤terminalCoordinates A B r 24 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => purePaidLe x))
    (uDAh (A:=A) (B:=B) (r:=r) S)
  have outerCap : ((∑x∈S,outerPaid x:ℤ):ℚ)≤terminalCoordinates A B r 25 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => outerPaidLe x))
    (uCdN (A:=A) (B:=B) (r:=r) S)
  have pureCrCap : ((∑x∈S,purePaid x:ℤ):ℚ)≤terminalCoordinates A B r 20 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => purePaidCr x))
    (uAsh (A:=A) (B:=B) (r:=r) S)
  have mnon : 0≤∑x∈S,mark4 x := Finset.sum_nonneg fun x _ => mark4non x
  have pnon : 0≤∑x∈S,purePaid x := Finset.sum_nonneg fun x _ => purePaidNon x
  have onon : 0≤∑x∈S,outerPaid x := Finset.sum_nonneg fun x _ => outerPaidNon x
  have leadBudget : (4:ℚ)*(∑x∈S,mark4 x:ℤ)+2*(∑x∈S,purePaid x:ℤ)≤
      terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ) := by
   have ph (x:L) : 4*mark4 x+2*purePaid x ≤
       ord x (ext (planeMap (D.gj 2)))-ord x (ext (planeMap (D.gj 2)))%2 :=
    (siteBudget x).2.2.2.1
   have hh:=Finset.sum_le_sum (s:=S) fun x _ => ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have ha:=ac.ia
   have hz:=ac.iz
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2))):ℤ):ℚ)=terminalCoordinates A B r 8 at ha
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2)))%2:ℤ):ℚ)=
     ((uby.denominator (D.gj 2)).natDegree:ℚ) at hz
   push_cast at hq ha hz ⊢
   linarith only [hq,ha,hz]
  have mark4cap : ((∑x∈S,mark4 x:ℤ):ℚ) ≤
      min (terminalCoordinates A B r 22)
        ((terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ))/4) :=
   le_min markCap (by
    have pn : (0:ℚ) ≤ ((∑x∈S,purePaid x:ℤ):ℚ) := by exact_mod_cast pnon
    linarith only [leadBudget,pn])
  have resultBudget : ((∑x∈S,mark4 x:ℤ):ℚ)+2*(∑x∈S,purePaid x:ℤ)+3*(∑x∈S,outerPaid x:ℤ)≤
      e8JointBudget (terminalCoordinates A B r) := by
   have ph (x:L) : 4*udQ D x-3*ucY D x+uem D x+mark4 x+2*purePaid x+3*outerPaid x ≤
       2*ord x (ext A.terminalK)-
         (ord x (ext (planeMap (A.secondG B)))-ord x (ext R)) :=
    (siteBudget x).2.2.2.2
   have hh:=Finset.sum_le_sum (s:=S) fun x _ => ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have si:=ac.ii
   have sb:=ac.ib
   have sv:=ac.iv
   have sk:=ac.ik
   have sw:=ac.iw
   have sg:=ac.ig
   change ((∑x∈S,ucY D x:ℤ):ℚ)≤_ at si
   change ((∑x∈S,uem D x:ℤ):ℚ)=_ at sb
   change ((∑x∈S,udQ D x:ℤ):ℚ)=_ at sv
   change 2*((∑x∈S,ord x (ext A.terminalK):ℤ):ℚ)=_ at sk
   change ((∑x∈S,ord x (ext R):ℤ):ℚ)=_ at sw
   change ((∑x∈S,ord x (ext (planeMap (A.secondG B))):ℤ):ℚ)=_ at sg
   push_cast at hq si sb sv sk sw sg ⊢
   unfold e8JointBudget
   linarith only [hq,si,sb,sv,sk,sw,sg]
  let paidCr (x:L):ℤ :=
   if 0<ord x (ext (planeMap (A.secondG B))) ∧ ord x (ext (A.terminalY B))=1 ∧
      0<ord x (ext (planeMap (D.gj 2))) ∧ ucY D x=0 ∧ udQ D x=0 then 1 else 0
  have paidNon (x:L):0≤paidCr x := by unfold paidCr;split <;> decide
  have paidReady (x:L)
    (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
    (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
    1≤paidCr x:=by unfold paidCr;rw[if_pos ⟨hg,he,ha,hi,hv⟩]
  have paidCap:((∑x∈S,paidCr x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
   apply le_trans (Int.cast_le.mpr (Finset.sum_le_sum ?_)) (uAsh (A:=A) (B:=B) (r:=r) S)
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    exact uACD data input x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
   ·exact nn x
  have paidOverlap:((∑x∈S,paidCr x:ℤ):ℚ)≤(ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ):=by
   apply Int.cast_le.mpr
   unfold ucG.Mass
   apply Finset.sum_le_sum
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    rw[if_pos hx.1]
    exact hx.2.1.ge
   ·split
    ·exact (hp x).st.en
    ·omega
  have ptCt (x:L) :
   let k:=ord x (ext A.terminalK)
   let e:=ord x (ext (A.terminalY B))
   let r:=2*ord x (ext (A.terminalD B))+e
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let a:=ord x (ext (planeMap (D.gj 2)))
   let z:=ord x (ext (planeMap B.den))
   let i:=ucY D x
   let b:=uem D x
   let v:=udQ D x
   let δ:=ord x (rationalDerivative f/f)
   let M:=ord x l
   let ch:=ord x Λ+M
   let cr:=u4H D x
   let paid:=paidCr x
   let mark:=mark4 x
   let pure:=purePaid x
   let out:=outerPaid x
   (rationalDerivative v₀=0 → 0≤4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*δ)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M) ∧
   (rationalDerivative v₀≠0 → 0≤31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*δ)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch ∧ 0 ≤ (1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(a-a%2)+(103)*(4*δ)+(121310)*(g-g%16)+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ∧ 0 ≤ (10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(a-a%2)+(803)*(4*δ)+(1265)*(g-g%16)+(3146)*(mark4 x) ∧ 0 ≤ (10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*δ)+(938)*(g-g%16)+(3750)*cr+(10000)*pure+(3750)*out ∧ 0 ≤ (100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(a-a%2)+(8030)*(4*δ)+(12798)*(g-g%16)+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ∧ 0≤(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*δ)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure ∧ 0≤(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*δ)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*paid+(7)*mark+(13)*pure+(2)*ch ∧ 0≤(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*δ)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*paid+(7)*mark+(6)*pure+(6)*out+(1)*ch ∧ 0≤(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*r+(-163895825)*e+(-843997431)*w+(-221549490)*g+(85480000)*(a-a%2)+(221549490)*(4*δ)+(264120438)*(g-g%16)+(373373934)*paid+(153185516)*mark+(199762774)*pure+(187600720)*out+(29009481)*ch):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   let N:=data.pointNumbers x m
   have ft:=hp x
   have mid:=uqy data input x ft
   have me:ord x l=N.middle:=u38 data input x m
   have mm:=uA8z data input x
   have low:-ucY D x≤N.firstCoefficient:=by rw[atx.site_values.2.1];exact pr.uiX
   have fo:N.leading+N.middle=2*N.firstCoefficient+N.initialSource:=pr.first_factor
   have fr:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have sr:N.finalSource=0 ∨ N.finalSource=1:=pr.second_source_simple
   have ds:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   have cn:0≤N.crossPolynomial:=pr.cross_polynomial_nonneg
   have par:N.firstCoefficient%2=N.finalSource:=by clear * - fr sr;omega
   have hi:N.firstCoefficient≤2*N.terminalDenominator+N.finalSource:=by clear * - fr ds cn;omega
   have si:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have s0:0≤N.initialSource:=by omega
   have s1:N.initialSource≤1:=by omega
   have fe:=contactFeeE874 data input x e dPow hf pr ft.gd ft.zd
   have sx:=contactSourceE874 data x atx pr
   dsimp only at sx
   rw[←atx.site_values.2.1] at sx
   dsimp only
   rw[me]
   constructor
   ·intro dn0
    obtain ⟨a0,b0⟩:=fe.1 dn0
    exact xe8df74 ft mid mm fo low par hi s0 s1 a0 b0
   intro dn0
   obtain ⟨a0,b0⟩:=fe.2 dn0
   change min _ _≤ord x Λ+ord x l at a0
   rw[me] at a0
   change _≤ord x Λ+ord x l at b0
   rw[me] at b0
   have vm:udQ D x=1 → N.leading=1 ∧ 2≤N.middle:=by
    rw[atx.site_values.2.2]
    intro he
    have hk:kind=.three:=by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·exact xe8dn74 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact R75x189 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x191 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x192 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x193 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact e8Rate0 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRate0 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRate1 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRateFinal ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
  by_cases dlog:rationalDerivative v₀=0
  ·left
   apply ac.pe8df dn jy ql
   have pt (x:L) := (ptCt x).1 dlog
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  constructor
  ·have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S Finset.subset_union_right
   change (∑x∈S,ord x Λ)≤0 at hΛ
   have qln:((∑x∈S,ord x Λ+∑x∈S,ord x l:ℤ):ℚ)≤terminalCoordinates A B r 9:=by
    rw[←ql]
    exact_mod_cast (show (∑x∈S,ord x Λ)+(∑x∈S,ord x l)≤(∑x∈S,ord x l) by omega)
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·apply (ac.pe8dn dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).1
    have pt (x:L) := ((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply (ac.pe8dn dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).2
    have pt (x:L) := ((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn189 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn191 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) mark4cap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn192 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn193 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.e8PayJoint dn zd (uAsh (A:=A) (B:=B) (r:=r) S) qln jf mnon pnon onon
      pureCrCap leadBudget resultBudget
    have pt (x:L) :=
      add_nonneg (mul_nonneg (show (0:ℤ)≤2 by decide) ((ptCt x).2 dlog).1)
        (mul_nonneg (show (0:ℤ)≤3 by decide) ((ptCt x).2 dlog).2.2.1)
    have pay:=Finset.sum_le_sum (s:=S) fun x _ => pt x
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1 <;> ring
   ·apply ac.pe8GlobalPrice dn (uAsh (A:=A) (B:=B) (r:=r) S) mnon markCap pureCap outerCap qln jf
    have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1 <;> ring
   ·apply ac.pe8SharedPrice dn paidCap mnon paidOverlap jy qln jf leadBudget resultBudget markCap pureCap outerCap
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
  ·
   apply ac.pe8do jy jf (uAsh (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
   have pt (x:L) := xe8do74 (hp x) (uqy data input x (hp x)) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node (tag x).width (nn x) (uACD data input x) (mn x) (show 0≤out72 D x by unfold out72;split <;> decide) (uAGz data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
 apply ac.e8lo63 alt dn (uAsh (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S)
  (uDAh (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
  (by change 0≤((uo7 D).card:ℚ);positivity)
  (by change 0≤((uiU.spots D).card:ℚ);positivity)
  (by
    change ((u2S D).card:ℚ)≤D.n1
    let one := Finset.univ.filter fun i : BinaryIRSProfile.Index => D.k i=1
    have sub : u2S D ⊆ one := by
     intro i hi
     change i∈Finset.univ.filter (fun i => D.k i=1)
     apply Finset.mem_filter.mpr
     unfold u2S at hi
     exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    unfold ubN.n1
    exact_mod_cast Finset.card_le_card sub)
 ·have pt (x:L):=uCHE (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHF (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHG (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHH (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHI (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem sum_d8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (hf:rho data=f^(8)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 3 J x
  0≤3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 3 J Jn x
  have hz:=uk9 3 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:uf0 3 J x=n.secondNumerator-n.secondNumerator%16 :=
   charge_at 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=u6G data input atSite pr
  have es:=evenSite (c:=uf0 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact pd80 st es.an es.cn td wi
  exact pd81 st es.an (by clear * - gg;omega) dg hc td wm wv wp
 apply ac.d8
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
section
set_option maxHeartbeats 2800000 in
private theorem uAaZ {H g c:ℤ} (hp:0<H) (mo:g%H=0)
    (cost:c=H*(g/H-(g/H)%2)) (upper:g≤H∨2*H≤g) :
    (g≤2*H ∨ 3*H≤g) ∧ (g≤3*H ∨ 4*H≤g) ∧ (g≤H ∨ 3*H≤g ∨ g≤c) := by
 have dv:=Int.dvd_iff_emod_eq_zero.mpr mo
 have gt3 : g≤2*H ∨ 3*H≤g := by
  by_cases le:g≤2*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-2*H by omega) (dvd_sub dv (dvd_mul_left _ 2))
  omega
 refine ⟨gt3,?_,?_⟩
 ·by_cases le:g≤3*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-3*H by omega) (dvd_sub dv (dvd_mul_left _ 3))
  omega
 ·rcases upper with le|ge
  ·exact Or.inl le
  obtain le|gt:=gt3
  ·have eq:=le_antisymm le ge
   rw [eq,Int.mul_ediv_cancel _ hp.ne'] at cost
   norm_num at cost
   omega
  ·exact Or.inr (Or.inl gt)
private theorem uDzJ {p g d:ℤ} (pd:d∣p) (gd:d∣g) :
    (p≤g ∨ g+d≤p) ∧ (p≤g+d ∨ g+2*d≤p) := by
 constructor
 ·by_cases pl:p≤g
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-g by omega) (dvd_sub pd gd)
  omega
 ·by_cases pl:p≤g+d
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-(g+d) by omega) (dvd_sub pd (dvd_add gd (dvd_refl _)))
  omega
set_option maxHeartbeats 4300000 in
theorem uD2G (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j7:6≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let y₀:=ext (A.terminalY B)
 let M:=y₀*f
 let G:=ext (planeMap (A.secondG B))
 let h:ℤ:=2^j
 have hb:64≤h:=show (2:ℤ)^6≤2^j from pow_le_pow_right₀ (by decide) j7
 have fn:f≠0:=u3X.nz df
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have mn:M≠0:=mul_ne_zero yn fn
 have mo (x:L):ord x M=ord x y₀+ord x f:=ord_mul x yn fn
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have charges (x:L):
    0≤uf0 j J x∧ord x G-h≤uf0 j J x∧
    (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact t.2.2.2
 let base:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 by_cases dz:rationalDerivative M=0
 ·let S:=base
  have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
  have dn:=log_sum f fn df S Finset.subset_union_right
  have pt (x:L):=uAoz (hp x) (by omega) (uqy data input x (hp x)) (by
   have ht:=tw x
   have ev:ord x M%2≠1:=fun ho=>(uq2 x mn ho).1 dz
   rw[mo] at ev
   change (ord x y₀+ord x f)%4≤1 at ht
   change (ord x y₀+ord x f)%4=0
   omega)
  apply ac.uACq dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 have aux (x:L) :
   (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
   (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 j J x):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
 have hdv16:16∣h:=show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)
 have hdv64:64∣h:=show (2:ℤ)^6∣2^j from pow_dvd_pow _ j7
 let cut:ℕ:=j-1
 have lowcut:j-2≤cut:=by unfold cut;omega
 have highcut:cut≤j-1:=le_rfl
 rcases u84 (rationalDerivative M) cut with ⟨R₁,form⟩|⟨l,lj,R₁,dr,form⟩
 ·let S:=base ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=u3X.sum_first mn dz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₁≠0:=by intro z;apply dz;rw[form,z,zero_pow (by positivity)]
  have yr (x:L): -((ord x y₀+ord x f)%2)≤ord x (rationalDerivative M)-ord x M:=by
   rw[←mo];have b:=ugV x mn dz;omega
  have hd:2*(2:ℤ)^cut=h:=by
   rw[mul_comm,←pow_succ,show j-1+1=j by omega]
  have rising (x:L) (_:ord x G=h) (large:h+2≤ord x y₀+ord x f) :
    3*h≤2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f):=by
   have dv:(2:ℤ)^cut∣ord x (rationalDerivative M):=by
    rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_mul_right _ _
   have gt:(2:ℤ)^cut∣h:=by rw[←hd];exact dvd_mul_left _ _
   have lo:=ugV x mn dz
   rw[mo] at lo ⊢
   have step:=Int.le_of_dvd (show 0<ord x (rationalDerivative M)-h by omega) (dvd_sub dv gt)
   omega
  have pt (x:L):=uAoy (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (yr x) (rising x)
  apply ac.uACp dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 ·let S:=(base ∪ terminalSupport (ext (planeMap B.den))) ∪ (terminalSupport (rationalDerivative R₁) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (by intro x hx;dsimp only [S,base];simp[hx])
  have dn:=log_sum f fn df S (by intro x hx;dsimp only [S,base];simp[hx])
  have yn₁:=u3X.sum_power mn dz dr l form S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^l
  let X₁:=ext (planeMap e)
  let U₁:=(X₁^(2^(j-l)))^2
  have dy:rationalDerivative y₀=(U₁^2)^(2^l):=by
   have der₂ (p:K[X]):(p^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
   have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
   have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
    simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
   change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
   rw[uh8,ufU,dy₀,dPow,map_pow,map_pow,map_pow,map_pow]
   change (X₁^(2^j))^4=(((X₁^(2^(j-l)))^2)^2)^(2^l)
   simp only[←pow_mul]
   congr 1
   calc
    _ = (2^(j-l)*2^l)*4:=by rw[←pow_add,show j-l+l=j by omega]
    _ = _:=by ring
  let tax (x:L):=(2:ℤ)^l*ord x (rationalDerivative R₁)-ord x M
  have yl (x:L): -d-(ord x y₀+ord x f)%2≤tax x:=by
   have b:=u3X.uAcw x mn dz dr l form
   unfold tax;rw[←mo];omega
  have ny (x:L) (u0:ord x f=0) (_:0<ord x (f+1)) :
    ord x (f+1)-d-(ord x (f+1)+ord x y₀)%2≤tax x:=by
   have b:=u3X.near_bound x yn df dr l form dy
   unfold tax;rw[mo,u0,add_comm (ord x (f+1)) (ord x y₀)];omega
  have zy (x:L) (_:ord x G=0) :
    let m:=ord x y₀+ord x f-ord x (ext (planeMap B.den))
    (0≤m → -m≤tax x) ∧ (m<0 → m-2≤tax x):=by
   have dv:2*(2:ℤ)^l∣(2:ℤ)^j:=by
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have t:=u3X.small_zero x mn dz dr l form _ (dvd_trans dv (hp x).zd)
   dsimp only[tax];rw[←mo];exact t
  have ep:1≤d:=show 0<(2:ℤ)^l by positivity
  have rnd (x:L):let p:=ord x y₀+ord x f+tax x;
                 (p≤ord x G ∨ ord x G+2*d≤p) ∧ (p≤ord x G+2*d ∨ ord x G+4*d≤p):=by
   have dv:2*d∣(2:ℤ)^j:=by
    unfold d
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have ds:2∣ord x (rationalDerivative R₁):=by
    have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
    rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
   have dd:2*d∣ord x y₀+ord x f+tax x:=by
    unfold tax
    rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
    exact mul_dvd_mul_left _ ds
   have rr:=uDzJ dd (show 2*d∣ord x G from dvd_trans dv (hp x).gd)
   dsimp only
   clear * - rr
   omega
  by_cases edge:l+2=j
  ·have hh:4*d=h:=by
    change (2:ℤ)^2*2^l=2^j
    rw[←pow_add,show 2+l=j by omega]
   have rnew (x:L):let p:=ord x y₀+ord x f+tax x;
                  (p≤ord x G-2*d ∨ ord x G≤p) ∧ (p≤ord x G+4*d ∨ ord x G+6*d≤p):=by
    have dv:2*d∣(2:ℤ)^j:=by
     unfold d
     rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
    have ds:2∣ord x (rationalDerivative R₁):=by
     have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
     rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
    have dd:2*d∣ord x y₀+ord x f+tax x:=by
     unfold tax
     rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
     exact mul_dvd_mul_left _ ds
    have gg:2*d∣ord x G:=dvd_trans dv (hp x).gd
    have rn:=(uDzJ dd (dvd_sub gg (dvd_refl (2*d)))).1
    have rp:=(uDzJ dd (dvd_add gg (dvd_mul_of_dvd_right (dvd_refl (2*d)) (2:ℤ)))).1
    dsimp only
    clear * - rn rp
    omega
   have xf:=denSum74 A B r S (Finset.subset_union_right.trans Finset.subset_union_left)
   have alt:((0≤167*((terminalCoordinates A B r) 10/2)+248*uDegree (terminalCoordinates A B r)-104*yDegree (terminalCoordinates A B r)-83*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-167*qDegree (terminalCoordinates A B r)+452*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+70*(terminalCoordinates A B r) 5-503*(terminalCoordinates A B r) 6+15*(terminalCoordinates A B r) 8-15*((uby.denominator (D.gj 2)).natDegree:ℚ)+144*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+69*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+23*0)):=by
    have d16:16∣d:=by clear * - hh hdv64;omega
    have d16p:16≤d:=by clear * - hh hb;omega
    have pt (x:L):=xzh74 (hp x) j7 (tw x)
      (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
      (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
    unfold tax at pt
    apply ac.pzh dn xf yn₁
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
   have d16:16∣d:=by clear * - hh hdv64;omega
   have d16p:16≤d:=by clear * - hh hb;omega
   have gap:d=16 ∨ d=32 ∨ 64≤d:=by
    rcases (show l≤3 ∨ l=4 ∨ l=5 ∨ 6≤l by omega) with h0|h0|h0|h0
    ·have hp:d≤8:=show (2:ℤ)^l≤2^3 from pow_le_pow_right₀ (by decide) h0
     omega
    ·left;unfold d;rw[h0];decide
    ·right;left;unfold d;rw[h0];decide
    ·right;right;exact show (2:ℤ)^6≤2^l from pow_le_pow_right₀ (by decide) h0
   have pt (x:L):=R75x126 (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
      (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
      (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
   unfold tax at pt
   apply ac.uAQK alt dn yn₁
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
  have es:8*d=h ∨ 16*d≤h:=by
   by_cases hj:l+3=j
   ·left
    change (2:ℤ)^3*2^l=2^j
    rw[←pow_add,show 3+l=j by omega]
   right
   change (2:ℤ)^4*2^l≤2^j
   rw[←pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have pt (x:L):=uBSs (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 ep es (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
  unfold tax at pt
  apply ac.uAQI dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
set_option maxHeartbeats 5600000 in
theorem uCSV (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) 
  (zr:∀ x:L, (ord x (ext (A.terminalY B))+ord x f)%2=0 ∨
     (ord x (ext (A.terminalY B))+ord x f-1)%8=0)
  (pick:Z5.uAQw (ext (A.terminalY B)) f) : uADN (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 obtain ⟨L₀,deg,yl,ny⟩:=pick
 let S₀:=S ∪ terminalSupport L₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀
    (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S₀,ord x L₀)≤0:=by
  rw[ucW _ S₀ Finset.subset_union_right]
  exact deg
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L):=
  uCST (hp x) (tw x) (zr x)
    (y:=ord x L₀) (by have hx:=yl x;rw[mo] at hx;exact hx)
    (fun hu hn hg => ⟨Z5.near_D df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩)
    (uAXn data input x (hw x)).node (uqy data input x (hp x))
 apply uCSS ac dn dy
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay


private theorem uDF0 {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp zh:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (dy:y≤0)
  (pa:721*(db:ℤ)+373*dp ≤ 443*k+294*(2*t+e)-115*e-128*(g-w)-311*g+900*i-328*b-891*v+179*d+132*y)
  (pb:0 ≤ 1729*k+1271*(2*t+e)-1226*e-813*(g-w)-887*g+6000*i-2073*b-6000*v+45*d+842*y)
  (pc:0 ≤ 1828*k+1172*(2*t+e)-455*e-514*(g-w)-1272*g+6000*i-2179*b-6000*v+717*d+555*y)
  (pd:8700*(db:ℤ)+4850*dp ≤ 3002*k+1925*(2*t+e)-751*e-847*(g-w)-2088*g+6000*i-956*b-5999*v+1174*d+914*y)
  (pe:0 ≤ 2125*k+2119*(2*t+e)-2114*e-1311*(g-w)-1064*g+3474*i-25*b-1509*v+5*d+1060*y)
  (pf:0 ≤ 4*k+(2*t+e)-e-(g-w)-2*g+12*i-4*b-8*v+2*y+2*sp)
  (hsp:(sp:ℚ)=x 23) (dz:zh≤0)
  (pg:106*(db:ℤ)+62*dp-49*dt ≤ 38*k+24*(2*t+e)-10*e-6*(g-w)-32*g+75*i-75*v+13*d+5*y+15*zh ∨
    908*(db:ℤ)+481*dp+41*dt ≤ 359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y ∧
      (uADN x ∨ uAn7 x db dp dt)):
  uARB x z db dp dt:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pa:=Int.cast_le (R:=ℚ).mpr pa
 have pb:=Int.cast_le (R:=ℚ).mpr pb
 have pc:=Int.cast_le (R:=ℚ).mpr pc
 have pd:=Int.cast_le (R:=ℚ).mpr pd
 have pe:=Int.cast_le (R:=ℚ).mpr pe
 have pf:=Int.cast_le (R:=ℚ).mpr pf
 push_cast at dn dy pa pb pc pd pe pf
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pa,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pb,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pc,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pd,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pe,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pf,dy,hsp]
 ·have dz:=Int.cast_le (R:=ℚ).mpr dz
  push_cast at dz
  rcases pg with pg|⟨pg,fork⟩
  ·left
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,iv,ik,ir,ie,iw,ig,pg,dn,dy,dz]
  ·right
   refine ⟨?_,fork⟩
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pg,dn,dy]

private theorem uAk1 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 5600000 in
theorem uCDD (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:rationalDerivative (ux6 A B)≠0)
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have tw' (x:L):ord x (y₀*f)%4≤1:=by rw[mo];exact tw x
 have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 5 J x=g-g%64:=by
  have t:=uk9 5 J Jn x
  dsimp only at t
  rw[←gPow] at t
  have ce:=t.2.2.1
  have g0:=t.2.1
  clear * - ce g0
  dsimp only
  norm_num at ce g0 ⊢
  omega
 rcases Z5.uDij76 sp df tw' with ⟨R₀,form⟩|⟨T₀,deg,alt⟩
 ·let M:=y₀*f
  have mn:M≠0:=mul_ne_zero sp.nz fn
  by_cases dz:rationalDerivative M=0
  ·have ac:=account data input 5 J e Jn en gPow dPow df₂ S Finset.subset_union_left
   have dn:=log_sum f fn df S Finset.subset_union_right
   have pt (x:L):=uAoz (hp x) (by decide) (uqy data input x (hp x)) (by
    have ht:=tw x
    have ev:ord x (y₀*f)%2≠1:=fun ho=>(uq2 x mn ho).1 dz
    rw[mo] at ev
    change (ord x y₀+ord x f)%4≤1 at ht
    change (ord x y₀+ord x f)%4=0
    omega)
   left;apply ac.uACq dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  let S₅:=S ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₅
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S₅ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dy:=u3X.sum_first mn dz S₅
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₀≠0:=by intro z;apply dz;rw[show M=y₀*f from rfl,form,z,zero_pow (by positivity)]
  let G:=ext (planeMap (A.secondG B))
  let h:ℤ:=32
  have charges (x:L):
     0≤uf0 5 J x∧ord x G-h≤uf0 5 J x∧
     (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact t.2.2.2
  have aux (x:L) :
    (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
    (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 5 J x) := by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
  have hdv16:16∣h:=by decide
  have hb:16≤h:=by decide
  have pt (x:L):=uAoy (hp x) (by decide) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (y:=ord x (rationalDerivative M)-ord x M)
   (by
    change -((ord x y₀+ord x f)%2)≤_
    rw[←mo];have lo:=ugV x mn dz
    change ord x M-ord x M%2 ≤ ord x (rationalDerivative M) at lo
    change -((ord x M)%2)≤_
    omega)
   (by
    intro _ hi
    have dv:(16:ℤ)∣ord x (rationalDerivative M):=by
     rw[show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have lo:=ugV x mn dz
    change 34≤ord x y₀+ord x f at hi
    change 96≤2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f)
    have mm:ord x M=ord x y₀+ord x f:=mo x
    clear * - dv lo hi mm
    omega)
  left;apply ac.uACp dn dy
  have pay:=Finset.sum_le_sum (s:=S₅) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 let S' := S ∪ terminalSupport T₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S'
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S' (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S',ord x T₀)≤0:=by
  rw[ucW _ S' Finset.subset_union_right]
  exact deg
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 rcases alt with ⟨⟨yl,ny⟩,big,aux,auxdeg,round,roundN,pick⟩|⟨⟨yl,ny⟩,fork76⟩
 ·right
  intro cut pole root tn cn pn moved
  right;left
  let S₂:=((S' ∪ terminalSupport aux) ∪ terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut))) ∪ terminalSupport (ext (planeMap pole))
  have le:S'⊆S₂:=Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have ac₂:=account data input 5 J e Jn en gPow dPow df₂ S₂
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans le))
  have dn₂:=log_sum f fn df S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans le))
  have dy₂:(∑ x∈S₂,ord x T₀)≤0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans le)]
   exact deg
  have dz₂:(∑ x∈S₂,ord x aux)≤0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
   exact auxdeg
  have ts:=uAk1 tn S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uAk1 cn S₂ (Finset.subset_union_right.trans Finset.subset_union_left)
  have ps:=uAk1 pn S₂ Finset.subset_union_right
  have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    let y:=ord x T₀
    let zh:=ord x aux
    721*ord x (ext (planeMap cut))+373*ord x (ext (planeMap pole)) ≤
      443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*d+132*y ∧
    0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*d+842*y ∧
    0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*d+555*y ∧
    8700*ord x (ext (planeMap cut))+4850*ord x (ext (planeMap pole)) ≤
      3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*d+914*y ∧
    0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*d+1060*y ∧
    0 ≤ 4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*upo A B x ∧
    (big=false → 106*ord x (ext (planeMap cut))+62*ord x (ext (planeMap pole))-49*ord x (ext (planeMap root)) ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*d+5*y+15*zh) ∧
    (big=true → 908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root)) ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(uAXn data input x (hw x)).node
   rw[ai,av] at ft
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero → uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have low:=yl x
   rw[mo] at low
   have hm:=moved data x m kind site pr
   have mid:=uqy data input x (hp x)
   rw[ai,av] at mid
   have pt0:=uDF3 pr hm ft bz nn (tw x) low
   have pt1:=pt0 (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node
   have pt2:=uDF6 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (uAk2 data x df hf pr)
   have zr:=round x
   rw[mo] at zr
   have pt3:=uDF7 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (uAk2 data x df hf pr)
      (big:=big) (zh:=ord x aux) zr (fun hu hn hg=>roundN x (near x hu hn hg))
   refine ⟨pt1.1,pt1.2.1,pt1.2.2,pt2.1,pt2.2,?_,pt3⟩
   unfold upo
   rw[ai,av]
   exact uDF5 ft (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
     ny x (near x hu hn hg) _ (hp x).gd⟩) node
  have pa:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).1)
  have pb:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.1)
  have pc:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.1)
  have pd:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.1)
  have pe:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.1)
  have pf:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.1)
  have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₂:=by
   intro x hx
   apply le
   simp only [S',S,basicSites,Finset.mem_union,hx,true_or]
  have paid:=uACI A B S₂ sg
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pa pb pc pd pe pf
  rw[paid] at pf
  refine uDF0 ac₂ dn₂ dy₂ pa pb pc pd pe pf rfl dz₂ ?_
  cases hb:big
  ·left
   have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.1 hb)
   simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
  ·right
   constructor
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.2 hb)
    simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
   rcases pick hb with light|h3
   ·left
    apply uCSV data input J e Jn en gPow dPow df₂ f df hf tw _ light
    intro x
    have zr:=round x
    rw[mo,hb] at zr
    simpa only[Z5.usl,if_true] using zr
   right
   by_cases dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0
   ·left
    exact uCT2 data input J e Jn en gPow dPow df₂ f df hf h3 cut pole root tn cn pn moved dlog
   have dz:=not_ne_iff.mp dlog
   right
   by_cases db₀:rationalDerivative (uuL A B)≠0
   ·left
    exact uCEP data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz db₀
   right
   exact uCEI data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz (not_ne_iff.mp db₀)
 ·let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
  let v₀:=l*ext data.direction
  let Λ:=rationalDerivative v₀/v₀
  let χ:=rationalDerivative (ux6 A B)
  let J₃:=J^4
  let e₃:=e^4
  have gp:A.secondG B=J₃^(2^3):=by rw[gPow];unfold J₃;rw[←pow_mul];rfl
  have dp:B.den=e₃^(2^3):=by rw[dPow];unfold e₃;rw[←pow_mul];rfl
  let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ terminalSupport T₀
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have fn:=Z5.nz df
  have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nn
  have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S₀ lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  left;apply Bill.z5PayYes73
  rcases fork76 with ⟨lowAt,_⟩|⟨mod8At,_⟩
  ·left
   have pt (x:L) :
     let k:=ord x (ext A.terminalK)
     let y:=ord x (ext (A.terminalY B))
     let t:=2*ord x (ext (A.terminalD B))+y
     let g:=ord x (ext (planeMap (A.secondG B)))
     let w:=g-ord x (ext R)
     let i:=ucY D x
     let v:=udQ D x
     let d:=ord x (rationalDerivative f/f)
     0≤28*i-54*v+14*k+32*t-16*y-28*g+14*d-ord x l+14*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=uAV2 data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=uZ5low76 ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
      (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee (tw x)
       (show (if 8≤(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4≤(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)≤ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
       (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
       (lowAt x)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)≤0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
  ·right
   have pt (x:L) :
     let k:=ord x (ext A.terminalK)
     let y:=ord x (ext (A.terminalY B))
     let t:=2*ord x (ext (A.terminalD B))+y
     let g:=ord x (ext (planeMap (A.secondG B)))
     let w:=g-ord x (ext R)
     let i:=ucY D x
     let v:=udQ D x
     let d:=ord x (rationalDerivative f/f)
     0≤14*i-33*v+7*k+24*t-11*y-4*w-13*g+7*d-3*(ord x l)+6*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=uAV2 data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=uZ5high76 ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
      (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee (tw x)
       (show (if 8≤(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4≤(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)≤ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
       (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
       (by have hy8:=mod8At x;rw[mo] at hy8;exact hy8)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)≤0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
private theorem highPay_far {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml : -i ≤ m) (tl : -i ≤ t) (rt : t + 2 * xx0 = r) (xx : 0 ≤ xx0) (yn₀ : 0 ≤ yn) (yn₁ : yn ≤ 1) (factor : a + m = 2 * t + yn) (special : 0 < g → e = 0 → a = 0 → r < 2 * g → k < r → (r - k) % 2 = 1 → 2 ≤ m) (par : (m - w) % 2 = 0) (tw : -((e + u) % 4) ≤ feeY) (nw : u = 0 → 4 * ((e + n) / 4) ≤ e + feeY) (old : 0 ≤ 29200 * i - 36542 * v + 16200 * k + 16200 * r - 7400 * e - 2800 * w - 15425 * g + 4400 * D - 2200 * m + 11800 * feeY) (an : 0 ≤ a) (zn : 0 ≤ z) (lo : -(u % 2) ≤ D) (ii : 0 ≤ i) (bi : b ≤ i) (bn : 0 ≤ b) (vn : 0 ≤ v) (iv : i + v ≤ 1) (en : 0 ≤ e) (eu : e ≤ 1) (er : (r - e) % 2 = 0) (rn : 0 ≤ r) (ki : -i ≤ k) (so : 4 * v - 3 * i + b ≤ 2 * k - w) (gd : 16 ∣ g) (zd : 16 ∣ z) (ms : a + 2 * g - 2 * w ≤ k ∨ r - 2 * w ≤ 2 * k) (mt : g = 0 → v = 1 → k = 1 - 2 * w ∨ 2 + r - 2 * w ≤ 2 * k) (mz : g = 0 → r = 1 → w = 1 → False) (ma : w ≤ r + i ∨ 2 * w + e ≤ r + 2 * g + 2 * i ∨ 10 * w + 4 * e ≤ 8 * r + 8 * g + 10 * i + 4) (ord : u = z + k - r + w) (qh : H % 2 = 0) (qlo : -xx0 - 1 ≤ H) (qodd : 0 < xx0 → xx0 < g → xx0 % 2 = 1 → H = -xx0 - 1) (qrel : D + u = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ D + u ≤ H + g ∨ H + g = D + u ∧ D + u ≤ z + a + 2 * g - w - r + 4 * xx0 - e - yn ∨ H + g = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ z + a + 2 * g - w - r + 4 * xx0 - e - yn ≤ D + u) (ge : 4 ≤ g) (zz : z = 0) (ve : v = 1 → e = 1) (far : g ≤ r ∧ (2 * g ≤ w + r ∨ 2 * g ≤ r + i) ∧ (5 * g ≤ 4 * r ∨ 2 * g ≤ w + r) ∧ (w ≤ r + i ∨ w = 2 * g + a - r) ∧ w ≤ 2 * r + i) : 0≤300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY := by
 by_contra! bad
 let dq0:ℤ := (-1*e+r)/2
 have dq0Lo: 2*dq0+e-1*r≤0 := by unfold dq0; omega
 have dq0Hi: -1-2*dq0-1*e+r≤0 := by unfold dq0; omega
 let dq1:ℤ := (g)/16
 have dq1Lo: 16*dq1-1*g≤0 := by unfold dq1; omega
 have dq1Hi: -15-16*dq1+g≤0 := by unfold dq1; omega
 let dq2:ℤ := (z)/16
 have dq2Lo: 16*dq2-1*z≤0 := by unfold dq2; omega
 have dq2Hi: -15-16*dq2+z≤0 := by unfold dq2; omega
 let dq3:ℤ := (u)/2
 have dq3Lo: 2*dq3-1*u≤0 := by unfold dq3; omega
 have dq3Hi: -1-2*dq3+u≤0 := by unfold dq3; omega
 let dq4:ℤ := (-1*k+r)/2
 have dq4Lo: 2*dq4+k-1*r≤0 := by unfold dq4; omega
 have dq4Hi: -1-2*dq4-1*k+r≤0 := by unfold dq4; omega
 let dq5:ℤ := (m-1*w)/2
 have dq5Lo: 2*dq5-1*m+w≤0 := by unfold dq5; omega
 have dq5Hi: -1-2*dq5+m-1*w≤0 := by unfold dq5; omega
 let dq6:ℤ := (e+u)/4
 have dq6Lo: 4*dq6-1*e-1*u≤0 := by unfold dq6; omega
 have dq6Hi: -3-4*dq6+e+u≤0 := by unfold dq6; omega
 let dq7:ℤ := (e+n)/4
 have dq7Lo: 4*dq7-1*e-1*n≤0 := by unfold dq7; omega
 have dq7Hi: -3-4*dq7+e+n≤0 := by unfold dq7; omega
 let dq8:ℤ := (H)/2
 have dq8Lo: -1*H+2*dq8≤0 := by unfold dq8; omega
 have dq8Hi: -1+H-2*dq8≤0 := by unfold dq8; omega
 let dq9:ℤ := (xx0)/2
 have dq9Lo: 2*dq9-1*xx0≤0 := by unfold dq9; omega
 have dq9Hi: -1-2*dq9+xx0≤0 := by unfold dq9; omega
 obtain ⟨far0,far1,far2,far3,far4⟩:=far
 have oldv : -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w≤0 := by omega
 have badv : 1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w≤0 := by omega
 have iiv : -1*i≤0 := by clear * - ii; omega
 have bnv : -1*b≤0 := by clear * - bn; omega
 have ivv : -1+i+v≤0 := by clear * - iv; omega
 have euv : -1+e≤0 := by clear * - eu; omega
 have sov : b-3*i-2*k+4*v+w≤0 := by clear * - so; omega
 have ordv : -1*k+r+u-1*w-1*z≤0 ∧ k-1*r-1*u+w+z≤0 := by clear * - ord; omega
 have lov : -1*D+2*dq3-1*u≤0 := by clear * - lo; omega
 have rtv : -1*r+t+2*xx0≤0 ∧ r-1*t-2*xx0≤0 := by clear * - rt; omega
 have factorv : a+m-2*t-1*yn≤0 ∧ -1*a-1*m+2*t+yn≤0 := by clear * - factor; omega
 have twv : 4*dq6-1*e-1*feeY-1*u≤0 := by clear * - tw; omega
 have far0v : g-1*r≤0 := by clear * - far0; omega
 have anv : -1*a≤0 := by clear * - an; omega
 have tlv : -1*i-1*t≤0 := by clear * - tl; omega
 have yn₁v : -1+yn≤0 := by clear * - yn₁; omega
 have qlov : -1-1*H-1*xx0≤0 := by clear * - qlo; omega
 have zzv : z≤0 ∧ -1*z≤0 := by clear * - zz; omega
 have biv : b-1*i≤0 := by clear * - bi; omega
 have vnv : -1*v≤0 := by clear * - vn; omega
 have env : -1*e≤0 := by clear * - en; omega
 have erv : -2*dq0-1*e+r≤0 ∧ 2*dq0+e-1*r≤0 := by clear * - er; omega
 have rnv : -1*r≤0 := by clear * - rn; omega
 have kiv : -1*i-1*k≤0 := by clear * - ki; omega
 have znv : -1*z≤0 := by clear * - zn; omega
 have gdv : -16*dq1+g≤0 ∧ 16*dq1-1*g≤0 := by clear * - gd; omega
 have zdv : -16*dq2+z≤0 ∧ 16*dq2-1*z≤0 := by clear * - zd; omega
 have mlv : -1*i-1*m≤0 := by clear * - ml; omega
 have xxv : -1*xx0≤0 := by clear * - xx; omega
 have yn₀v : -1*yn≤0 := by clear * - yn₀; omega
 have parv : -2*dq5+m-1*w≤0 ∧ 2*dq5-1*m+w≤0 := by clear * - par; omega
 have qhv : H-2*dq8≤0 ∧ -1*H+2*dq8≤0 := by clear * - qh; omega
 have gev : 4-1*g≤0 := by clear * - ge; omega
 have far4v : -1*i-2*r+w≤0 := by clear * - far4; omega
 have qrelX : D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn ∧ D+u-H-g≤0 ∨ D+u-H-g≤0 ∧ 0≤D+u-H-g ∧ D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∨ H-a-g+w+r-4*xx0+e+yn-z≤0 ∧ 0≤H-a-g+w+r-4*xx0+e+yn-z ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn := by clear * - qrel; omega
 have geX : 16≤g := by clear * - ge gd; omega
 have veX : v≤e := by clear * - ve vn ii iv en; omega
 have msX : a+2*g-2*w≤k ∨ r-2*w≤2*k := by clear * - ms; omega
 have maX : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4 := by clear * - ma; omega
 have nwX : u≤ -1 ∨ 1≤u ∨ 4*dq7≤e+feeY := by clear * - nw; omega
 have qoddX : xx0≤0 ∨ g≤xx0 ∨ xx0≤2*dq9 ∨ H+xx0+1≤0 := by clear * - qodd; omega
 have specialX : 1≤e ∨ 1≤a ∨ 2*g≤r ∨ r≤k ∨ r-k≤2*dq4 ∨ 2≤m := by clear * - en an ge special; omega
 have far1X : 2*g≤w+r ∨ 2*g≤r+i := by clear * - far1; omega
 have far2X : 5*g≤4*r ∨ 2*g≤w+r := by clear * - far2; omega
 have far3X : w≤r+i ∨ w≤2*g+a-r ∧ 2*g+a-r≤w := by clear * - far3; omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 42 (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 19))) (_m 1 (_v 5))) (_v 4)) (_n 0)))) (_B 3 (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 20))) (_v 7)) (_n 0))) (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0)))))) (_B 7 (_B 6 (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 21))) (_v 9)) (_n 0))) (_L (_le (_s (_m 2 (_v 22)) (_m 1 (_v 10))) (_n 0)))) (_B 8 (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 22))) (_v 10)) (_n 0))) (_B 9 (_L (_le (_s (_a (_m 2 (_v 23)) (_v 3)) (_m 1 (_v 4))) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 23))) (_m 1 (_v 3))) (_v 4)) (_n 0))))))) (_B 15 (_B 12 (_B 11 (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))) (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 (_v 24))) (_v 13)) (_m 1 (_v 6))) (_n 0)))) (_B 13 (_L (_le (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 10))) (_n 0))) (_B 14 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 25))) (_v 5)) (_v 10)) (_n 0))) (_L (_le (_s (_s (_m 4 (_v 26)) (_m 1 (_v 5))) (_m 1 (_v 11))) (_n 0)))))) (_B 18 (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 26))) (_v 5)) (_v 11)) (_n 0))) (_B 17 (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_L (_le (_s (_a (_g (_n 1)) (_v 17)) (_m 2 (_v 27))) (_n 0))))) (_B 19 (_L (_le (_s (_m 2 (_v 28)) (_m 1 (_v 15))) (_n 0))) (_B 20 (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 28))) (_v 15)) (_n 0))) (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) (_v 12)) (_m 7400 (_v 5))) (_m 11800 (_v 18))) (_m 15425 (_v 7))) (_m 29200 (_v 0))) (_m 16200 (_v 3))) (_m 2200 (_v 13))) (_m 16200 (_v 4))) (_m 36542 (_v 2))) (_m 2800 (_v 6))) (_n 0)))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 (_v 12))) (_m 58 (_v 5))) (_m 109 (_v 18))) (_m 154 (_v 7))) (_m 300 (_v 0))) (_m 160 (_v 3))) (_m 7 (_v 13))) (_m 123 (_v 4))) (_m 375 (_v 2))) (_m 13 (_v 6))) (_n 0))) (_L (_le (_m (-1) (_v 0)) (_n 0)))) (_B 24 (_L (_le (_m (-1) (_v 1)) (_n 0))) (_B 25 (_L (_le (_a (_a (_g (_n 1)) (_v 0)) (_v 2)) (_n 0))) (_L (_le (_a (_g (_n 1)) (_v 5)) (_n 0)))))) (_B 28 (_B 27 (_L (_le (_a (_a (_s (_s (_v 1) (_m 3 (_v 0))) (_m 2 (_v 3))) (_m 4 (_v 2))) (_v 6)) (_n 0))) (_L (_le (_s (_s (_a (_a (_m (-1) (_v 3)) (_v 4)) (_v 10)) (_m 1 (_v 6))) (_m 1 (_v 9))) (_n 0)))) (_B 29 (_L (_le (_a (_a (_s (_s (_v 3) (_m 1 (_v 4))) (_m 1 (_v 10))) (_v 6)) (_v 9)) (_n 0))) (_B 30 (_L (_le (_s (_a (_m (-1) (_v 12)) (_m 2 (_v 22))) (_m 1 (_v 10))) (_n 0))) (_L (_le (_a (_a (_m (-1) (_v 4)) (_v 14)) (_m 2 (_v 15))) (_n 0))))))) (_B 36 (_B 33 (_B 32 (_L (_le (_s (_s (_v 4) (_m 1 (_v 14))) (_m 2 (_v 15))) (_n 0))) (_L (_le (_s (_s (_a (_v 8) (_v 13)) (_m 2 (_v 14))) (_m 1 (_v 16))) (_n 0)))) (_B 34 (_L (_le (_a (_a (_s (_m (-1) (_v 8)) (_m 1 (_v 13))) (_m 2 (_v 14))) (_v 16)) (_n 0))) (_B 35 (_L (_le (_s (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 18))) (_m 1 (_v 10))) (_n 0))) (_L (_le (_s (_v 7) (_m 1 (_v 4))) (_n 0)))))) (_B 39 (_B 37 (_L (_le (_m (-1) (_v 8)) (_n 0))) (_B 38 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 14))) (_n 0))) (_L (_le (_a (_g (_n 1)) (_v 16)) (_n 0))))) (_B 40 (_L (_le (_s (_s (_g (_n 1)) (_m 1 (_v 17))) (_m 1 (_v 15))) (_n 0))) (_B 41 (_L (_le (_v 9) (_n 0))) (_L (_le (_m (-1) (_v 9)) (_n 0))))))))) (_B 63 (_B 52 (_B 47 (_B 44 (_B 43 (_L (_le (_s (_v 1) (_m 1 (_v 0))) (_n 0))) (_L (_le (_m (-1) (_v 2)) (_n 0)))) (_B 45 (_L (_le (_m (-1) (_v 5)) (_n 0))) (_B 46 (_L (_le (_a (_s (_m (-2) (_v 19)) (_m 1 (_v 5))) (_v 4)) (_n 0))) (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0)))))) (_B 49 (_B 48 (_L (_le (_m (-1) (_v 4)) (_n 0))) (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 3))) (_n 0)))) (_B 50 (_L (_le (_m (-1) (_v 9)) (_n 0))) (_B 51 (_L (_le (_a (_m (-16) (_v 20)) (_v 7)) (_n 0))) (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))))))) (_B 57 (_B 54 (_B 53 (_L (_le (_a (_m (-16) (_v 21)) (_v 9)) (_n 0))) (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0)))) (_B 55 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 13))) (_n 0))) (_B 56 (_L (_le (_m (-1) (_v 15)) (_n 0))) (_L (_le (_m (-1) (_v 16)) (_n 0)))))) (_B 60 (_B 58 (_L (_le (_s (_a (_m (-2) (_v 24)) (_v 13)) (_m 1 (_v 6))) (_n 0))) (_B 59 (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))) (_L (_le (_s (_v 17) (_m 2 (_v 27))) (_n 0))))) (_B 61 (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_B 62 (_L (_le (_s (_n 4) (_m 1 (_v 7))) (_n 0))) (_L (_le (_a (_s (_m (-1) (_v 0)) (_m 2 (_v 4))) (_v 6)) (_n 0)))))))) (_B 74 (_B 68 (_B 65 (_B 64 (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)) (_bo (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16))) (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)))) (_al (_bo (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)) (_bo (_le (_n 0) (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7))) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9)) (_n 0)) (_bo (_le (_n 0) (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9))) (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)))))))) (_L (_le (_n 16) (_v 7)))) (_B 66 (_L (_le (_v 2) (_v 5))) (_B 67 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 7))) (_m 2 (_v 6))) (_v 3)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 3))))) (_L (_al (_le (_v 6) (_a (_v 4) (_v 0))) (_al (_le (_a (_m 2 (_v 6)) (_v 5)) (_a (_a (_v 4) (_m 2 (_v 7))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 6)) (_m 4 (_v 5))) (_a (_a (_a (_m 8 (_v 4)) (_m 8 (_v 7))) (_m 10 (_v 0))) (_n 4))))))))) (_B 71 (_B 69 (_L (_al (_le (_v 10) (_g (_n 1))) (_al (_le (_n 1) (_v 10)) (_le (_m 4 (_v 26)) (_a (_v 5) (_v 18)))))) (_B 70 (_L (_al (_le (_v 15) (_n 0)) (_al (_le (_v 7) (_v 15)) (_al (_le (_v 15) (_m 2 (_v 28))) (_le (_a (_a (_v 17) (_v 15)) (_n 1)) (_n 0)))))) (_L (_al (_le (_n 1) (_v 5)) (_al (_le (_n 1) (_v 8)) (_al (_le (_m 2 (_v 7)) (_v 4)) (_al (_le (_v 4) (_v 3)) (_al (_le (_s (_v 4) (_v 3)) (_m 2 (_v 23))) (_le (_n 2) (_v 13)))))))))) (_B 72 (_L (_al (_le (_m 2 (_v 7)) (_a (_v 6) (_v 4))) (_le (_m 2 (_v 7)) (_a (_v 4) (_v 0))))) (_B 73 (_L (_al (_le (_m 5 (_v 7)) (_m 4 (_v 4))) (_le (_m 2 (_v 7)) (_a (_v 6) (_v 4))))) (_L (_al (_le (_v 6) (_a (_v 4) (_v 0))) (_bo (_le (_v 6) (_s (_a (_m 2 (_v 7)) (_v 8)) (_v 4))) (_le (_s (_a (_m 2 (_v 7)) (_v 8)) (_v 4)) (_v 6))))))))) (_B 79 (_B 76 (_B 75 (_L _0) (_L _0)) (_B 77 (_L _0) (_B 78 (_L _0) (_L _0)))) (_B 82 (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))) (_B 83 (_L _0) (_B 84 (_L _0) (_L _0)))))))) (_J 66 (_J 63 (_J 72 (_V 17 0x35db80f28057f083c8029f630f0015fc203a2035db80e841aedc039f0218b80e740d76e039b03cbe00e680d99403990e2db20e600f2f803971a5e020e595180295a914057f080e340862e0387) (_C 19 7 (_V 5 0x24c0140012d01230119) (_C 5 0 (_V 14 0xa3df83cd01aedc0f20059d983c18f430b02dcd02a30266100e8804f7e039d01d2040e68074810397017da40e58226029507140266100e3404f7e0387) (_C 3 8 (_V 17 0x22dbe0f3bf1a82cc013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f4f334e3b48073f32236d2207200e1e3a1d071c3a1a33193a177e1601156d0d3a07) (_C 19 8 (_C 22 3 (_V 13 0x4510a50074f03480640052d0229021c011a0519031801170207) (_J 73 (_C 20 1 (_V 20 0x7e002d201520b440f802cc01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10520250012d012301190102)) (_C 20 1 (_V 20 0x7e002d301520b440f802cc01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10530250012d012301190102)))) (_V 18 0x3250014e54482b41073f6d2207200e1e3a1d071c531a45195317331601156d0d3a071900))))))) (_J 63 (_J 72 (_V 21 0x864a6d48d9408628862715261925152401470a8854810c784c76186eb46ab86406c4298ad1703150a580c54051c28d1307) (_V 21 0x1c4a194824401c281c270726072470236d2207200e1e171d1c1b421a3a196f184217d51601156d0d1707)) (_V 21 0x2d60b2c0abc2c002a40afc0a902a802a40a9ea49aa49027842a3073d0a89dc83b87a34740b5829b03e50a68103029909530a600f9429711900a5844541cf428d8d07))) (_J 63 (_J 72 (_V 17 0x35db80f28057f083c8029f630f0015fc203a2035db80e841aedc039f0218b80e740d76e039b03cbe00e680d99403990e2db20e600f2f803971a5e020e595180295a914057f080e340862e0387) (_C 0 0 (_J 73 (_C 5 0 (_V 14 0xa3df83cd5b9a0b240829d83c80167660f063d0c2c00266100e8804f7e039d01d2040e6807481039701220a0e58226029507140266100e3404f7e0387) (_C 19 7 (_V 5 0x24e0140012d01230119) (_C 3 8 (_V 17 0x22dbe0f3ff1a82ce013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f50334f19495448073f6d2207200e1e3a1d071c3a1a33193a17651601156d0d3a07) (_C 12 (-1) (_C 19 8 (_C 22 3 (_V 13 0x4530a520450034c03480640052d0229021c011a051901170207) (_C 20 1 (_V 20 0x7e002d401520b4c0f802ce01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10540252012d012301190102))) (_V 18 0x3252014f5448073f6d2207200e1e3a1d071c531a1a192b1853175e1601156d0d3a071900)) (_V 17 0x7451624ea94802400e3fda220e201c1e0e1ca71a35195218a717b5160215da0d3100)))))) (_C 5 0 (_V 14 0xa3df83ce01aedc0f20059d983c18f430b02dcd02a30266100e8804f7e039d01d2040e68074810397017da40e58226029507140266100e3404f7e0387) (_C 19 7 (_V 5 0x24f0140012d01230119) (_C 3 8 (_V 17 0x22dbe0f43f1a82cf013df80f282a0c2c8b5600b0222e02a2013df80e8409efc039f013df80e6c056cec39a0a830a64056cec3974d0f0a5867202953a1488b80a35f8d4280) (_C 2 0 (_V 17 0x8f5133503b48073f32236d2207200e1e3a1d071c3a1a33193a177e1601156d0d3a07) (_C 19 8 (_C 22 3 (_V 13 0x4530a520451034c03480640052d0229021c011a051901170207) (_C 20 1 (_V 20 0x7e002d401520b4c0f802cf01570b0454fc07e02b2a92801470a885480a87ab876506e9869d862985c0820296031501470a34141c07c0280) (_V 6 0x10540252012d012301190102))) (_V 18 0x325201505448073f6d2207200e1e3a1d071c531a1a192b1853175e1601156d0d3a071900))))))) (_V 17 0x1a5e020f300d76e03ca013fa10f0015fc203a3057f080e880d76e03a106bb700e7c0862e039d035db80e6c0f2f8039a0366500e6438b6c839803cbe00e5d5180295a914057f080e340862e0387))) (_J 63 (_J 72 (_V 21 0x864a6d48d9408628862715261925152401470a8854810c784c76186eb46ab86406c4298ad1703150a580c54051c28d1307) (_V 21 0x1c4a194824401c281c270726072470236d2207200e1e171d1c1b421a3a196f184217d51601156d0d1707)) (_V 21 0x2d60b2c0abc2c002a40afc0a902a802a40a9ea49aa49027842a3073d0a89dc83b87a34740b5829b03e50a68103029909530a600f9429711900a5844541cf428d8d07)))) 74 ⟨⟨⟨⟨⟨⟨dq0Lo,dq0Hi⟩,⟨dq1Lo,⟨dq1Hi,dq2Lo⟩⟩⟩,⟨⟨dq2Hi,dq3Lo⟩,⟨dq3Hi,⟨dq4Lo,dq4Hi⟩⟩⟩⟩,⟨⟨⟨dq5Lo,dq5Hi⟩,⟨dq6Lo,⟨dq6Hi,dq7Lo⟩⟩⟩,⟨⟨dq7Hi,⟨dq8Lo,dq8Hi⟩⟩,⟨dq9Lo,⟨dq9Hi,oldv⟩⟩⟩⟩⟩,⟨⟨⟨⟨badv,iiv⟩,⟨bnv,⟨ivv,euv⟩⟩⟩,⟨⟨sov,ordv.1⟩,⟨ordv.2,⟨lov,rtv.1⟩⟩⟩⟩,⟨⟨⟨rtv.2,factorv.1⟩,⟨factorv.2,⟨twv,far0v⟩⟩⟩,⟨⟨anv,⟨tlv,yn₁v⟩⟩,⟨qlov,⟨zzv.1,zzv.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨biv,vnv⟩,⟨env,⟨erv.1,erv.2⟩⟩⟩,⟨⟨rnv,kiv⟩,⟨znv,⟨gdv.1,gdv.2⟩⟩⟩⟩,⟨⟨⟨zdv.1,zdv.2⟩,⟨mlv,⟨xxv,yn₀v⟩⟩⟩,⟨⟨parv.1,⟨parv.2,qhv.1⟩⟩,⟨qhv.2,⟨gev,far4v⟩⟩⟩⟩⟩,⟨⟨⟨⟨qrelX,geX⟩,⟨veX,⟨msX,maX⟩⟩⟩,⟨⟨nwX,⟨qoddX,specialX⟩⟩,⟨far1X,⟨far2X,far3X⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem highPay_near {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml : -i ≤ m) (tl : -i ≤ t) (rt : t + 2 * xx0 = r) (xx : 0 ≤ xx0) (yn₀ : 0 ≤ yn) (yn₁ : yn ≤ 1) (factor : a + m = 2 * t + yn) (special : 0 < g → e = 0 → a = 0 → r < 2 * g → k < r → (r - k) % 2 = 1 → 2 ≤ m) (par : (m - w) % 2 = 0) (tw : -((e + u) % 4) ≤ feeY) (nw : u = 0 → 4 * ((e + n) / 4) ≤ e + feeY) (old : 0 ≤ 29200 * i - 36542 * v + 16200 * k + 16200 * r - 7400 * e - 2800 * w - 15425 * g + 4400 * D - 2200 * m + 11800 * feeY) (an : 0 ≤ a) (zn : 0 ≤ z) (lo : -(u % 2) ≤ D) (ii : 0 ≤ i) (bi : b ≤ i) (bn : 0 ≤ b) (vn : 0 ≤ v) (iv : i + v ≤ 1) (en : 0 ≤ e) (eu : e ≤ 1) (er : (r - e) % 2 = 0) (rn : 0 ≤ r) (ki : -i ≤ k) (so : 4 * v - 3 * i + b ≤ 2 * k - w) (gd : 16 ∣ g) (zd : 16 ∣ z) (ms : a + 2 * g - 2 * w ≤ k ∨ r - 2 * w ≤ 2 * k) (mt : g = 0 → v = 1 → k = 1 - 2 * w ∨ 2 + r - 2 * w ≤ 2 * k) (mz : g = 0 → r = 1 → w = 1 → False) (ma : w ≤ r + i ∨ 2 * w + e ≤ r + 2 * g + 2 * i ∨ 10 * w + 4 * e ≤ 8 * r + 8 * g + 10 * i + 4) (ord : u = z + k - r + w) (qh : H % 2 = 0) (qlo : -xx0 - 1 ≤ H) (qodd : 0 < xx0 → xx0 < g → xx0 % 2 = 1 → H = -xx0 - 1) (qrel : D + u = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ D + u ≤ H + g ∨ H + g = D + u ∧ D + u ≤ z + a + 2 * g - w - r + 4 * xx0 - e - yn ∨ H + g = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ z + a + 2 * g - w - r + 4 * xx0 - e - yn ≤ D + u) (ge : 4 ≤ g) (zz : z = 0) (ve : v = 1 → e = 1) (near : k = r - w ∧ g ≤ r + i + D ∧ (v = 1 → 2 ≤ r) ∧ u = 0 ∧ 0 < n ∧ (a + 2 * g ≤ n + r + w ∨ 2 * g ≤ 2 * n + i + r)) : 0≤300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY := by
 by_contra! bad
 let dq0:ℤ := (-1*e+r)/2
 have dq0Lo: 2*dq0+e-1*r≤0 := by unfold dq0; omega
 have dq0Hi: -1-2*dq0-1*e+r≤0 := by unfold dq0; omega
 let dq1:ℤ := (g)/16
 have dq1Lo: 16*dq1-1*g≤0 := by unfold dq1; omega
 have dq1Hi: -15-16*dq1+g≤0 := by unfold dq1; omega
 let dq2:ℤ := (z)/16
 have dq2Lo: 16*dq2-1*z≤0 := by unfold dq2; omega
 have dq2Hi: -15-16*dq2+z≤0 := by unfold dq2; omega
 let dq3:ℤ := (u)/2
 have dq3Lo: 2*dq3-1*u≤0 := by unfold dq3; omega
 have dq3Hi: -1-2*dq3+u≤0 := by unfold dq3; omega
 let dq4:ℤ := (-1*k+r)/2
 have dq4Lo: 2*dq4+k-1*r≤0 := by unfold dq4; omega
 have dq4Hi: -1-2*dq4-1*k+r≤0 := by unfold dq4; omega
 let dq5:ℤ := (m-1*w)/2
 have dq5Lo: 2*dq5-1*m+w≤0 := by unfold dq5; omega
 have dq5Hi: -1-2*dq5+m-1*w≤0 := by unfold dq5; omega
 let dq6:ℤ := (e+u)/4
 have dq6Lo: 4*dq6-1*e-1*u≤0 := by unfold dq6; omega
 have dq6Hi: -3-4*dq6+e+u≤0 := by unfold dq6; omega
 let dq7:ℤ := (e+n)/4
 have dq7Lo: 4*dq7-1*e-1*n≤0 := by unfold dq7; omega
 have dq7Hi: -3-4*dq7+e+n≤0 := by unfold dq7; omega
 let dq8:ℤ := (H)/2
 have dq8Lo: -1*H+2*dq8≤0 := by unfold dq8; omega
 have dq8Hi: -1+H-2*dq8≤0 := by unfold dq8; omega
 let dq9:ℤ := (xx0)/2
 have dq9Lo: 2*dq9-1*xx0≤0 := by unfold dq9; omega
 have dq9Hi: -1-2*dq9+xx0≤0 := by unfold dq9; omega
 obtain ⟨near0,near1,near2,near3,near4,near5⟩:=near
 have oldv : -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w≤0 := by omega
 have badv : 1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w≤0 := by omega
 have iiv : -1*i≤0 := by clear * - ii; omega
 have bnv : -1*b≤0 := by clear * - bn; omega
 have ivv : -1+i+v≤0 := by clear * - iv; omega
 have euv : -1+e≤0 := by clear * - eu; omega
 have sov : b-3*i-2*k+4*v+w≤0 := by clear * - so; omega
 have anv : -1*a≤0 := by clear * - an; omega
 have ordv : -1*k+r+u-1*w-1*z≤0 ∧ k-1*r-1*u+w+z≤0 := by clear * - ord; omega
 have rtv : -1*r+t+2*xx0≤0 ∧ r-1*t-2*xx0≤0 := by clear * - rt; omega
 have xxv : -1*xx0≤0 := by clear * - xx; omega
 have yn₁v : -1+yn≤0 := by clear * - yn₁; omega
 have factorv : a+m-2*t-1*yn≤0 ∧ -1*a-1*m+2*t+yn≤0 := by clear * - factor; omega
 have twv : 4*dq6-1*e-1*feeY-1*u≤0 := by clear * - tw; omega
 have near0v : k-1*r+w≤0 ∧ -1*k+r-1*w≤0 := by clear * - near0; omega
 have biv : b-1*i≤0 := by clear * - bi; omega
 have vnv : -1*v≤0 := by clear * - vn; omega
 have env : -1*e≤0 := by clear * - en; omega
 have erv : -2*dq0-1*e+r≤0 ∧ 2*dq0+e-1*r≤0 := by clear * - er; omega
 have rnv : -1*r≤0 := by clear * - rn; omega
 have kiv : -1*i-1*k≤0 := by clear * - ki; omega
 have znv : -1*z≤0 := by clear * - zn; omega
 have gdv : -16*dq1+g≤0 ∧ 16*dq1-1*g≤0 := by clear * - gd; omega
 have zdv : -16*dq2+z≤0 ∧ 16*dq2-1*z≤0 := by clear * - zd; omega
 have lov : -1*D+2*dq3-1*u≤0 := by clear * - lo; omega
 have mlv : -1*i-1*m≤0 := by clear * - ml; omega
 have tlv : -1*i-1*t≤0 := by clear * - tl; omega
 have yn₀v : -1*yn≤0 := by clear * - yn₀; omega
 have parv : -2*dq5+m-1*w≤0 ∧ 2*dq5-1*m+w≤0 := by clear * - par; omega
 have nwv : 1+u≤0 ∨ 1-1*u≤0 ∨ 4*dq7-1*e-1*feeY≤0 := by clear * - nw; omega
 have qhv : H-2*dq8≤0 ∧ -1*H+2*dq8≤0 := by clear * - qh; omega
 have qlov : -1-1*H-1*xx0≤0 := by clear * - qlo; omega
 have gev : 4-1*g≤0 := by clear * - ge; omega
 have zzv : z≤0 ∧ -1*z≤0 := by clear * - zz; omega
 have near1v : -1*D+g-1*i-1*r≤0 := by clear * - near1; omega
 have near3v : u≤0 ∧ -1*u≤0 := by clear * - near3; omega
 have near4v : 1-1*n≤0 := by clear * - near4; omega
 have near5v : a+2*g-1*n-1*r-1*w≤0 ∨ 2*g-1*i-2*n-1*r≤0 := by clear * - near5; omega
 have qrelX : D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn ∧ D+u-H-g≤0 ∨ D+u-H-g≤0 ∧ 0≤D+u-H-g ∧ D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∨ H-a-g+w+r-4*xx0+e+yn-z≤0 ∧ 0≤H-a-g+w+r-4*xx0+e+yn-z ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn := by clear * - qrel; omega
 have geX : 16≤g := by clear * - ge gd; omega
 have veX : v≤e := by clear * - ve vn ii iv en; omega
 have msX : a+2*g-2*w≤k ∨ r-2*w≤2*k := by clear * - ms; omega
 have maX : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4 := by clear * - ma; omega
 have nwX : u≤ -1 ∨ 1≤u ∨ 4*dq7≤e+feeY := by clear * - nw; omega
 have qoddX : xx0≤0 ∨ g≤xx0 ∨ xx0≤2*dq9 ∨ H+xx0+1≤0 := by clear * - qodd; omega
 have specialX : 1≤e ∨ 1≤a ∨ 2*g≤r ∨ r≤k ∨ r-k≤2*dq4 ∨ 2≤m := by clear * - en an ge special; omega
 have near2X : 2*v≤r := by clear * - vn ii iv rn near2; omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 49 (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0))) (_B 2 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 19))) (_m 1 (_v 5))) (_v 4)) (_n 0))) (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 20))) (_v 7)) (_n 0))) (_B 5 (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0))) (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 21))) (_v 9)) (_n 0)))))) (_B 9 (_B 7 (_L (_le (_s (_m 2 (_v 22)) (_m 1 (_v 10))) (_n 0))) (_B 8 (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 22))) (_v 10)) (_n 0))) (_L (_le (_s (_a (_m 2 (_v 23)) (_v 3)) (_m 1 (_v 4))) (_n 0))))) (_B 10 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 23))) (_m 1 (_v 3))) (_v 4)) (_n 0))) (_B 11 (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))) (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 (_v 24))) (_v 13)) (_m 1 (_v 6))) (_n 0))))))) (_B 18 (_B 15 (_B 13 (_L (_le (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 10))) (_n 0))) (_B 14 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 25))) (_v 5)) (_v 10)) (_n 0))) (_L (_le (_s (_s (_m 4 (_v 26)) (_m 1 (_v 5))) (_m 1 (_v 11))) (_n 0))))) (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 26))) (_v 5)) (_v 11)) (_n 0))) (_B 17 (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_L (_le (_s (_a (_g (_n 1)) (_v 17)) (_m 2 (_v 27))) (_n 0)))))) (_B 21 (_B 19 (_L (_le (_s (_m 2 (_v 28)) (_m 1 (_v 15))) (_n 0))) (_B 20 (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 28))) (_v 15)) (_n 0))) (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) (_v 12)) (_m 7400 (_v 5))) (_m 11800 (_v 18))) (_m 15425 (_v 7))) (_m 29200 (_v 0))) (_m 16200 (_v 3))) (_m 2200 (_v 13))) (_m 16200 (_v 4))) (_m 36542 (_v 2))) (_m 2800 (_v 6))) (_n 0))))) (_B 22 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 (_v 12))) (_m 58 (_v 5))) (_m 109 (_v 18))) (_m 154 (_v 7))) (_m 300 (_v 0))) (_m 160 (_v 3))) (_m 7 (_v 13))) (_m 123 (_v 4))) (_m 375 (_v 2))) (_m 13 (_v 6))) (_n 0))) (_B 23 (_L (_le (_m (-1) (_v 0)) (_n 0))) (_L (_le (_m (-1) (_v 1)) (_n 0)))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_a (_a (_g (_n 1)) (_v 0)) (_v 2)) (_n 0))) (_B 26 (_L (_le (_a (_g (_n 1)) (_v 5)) (_n 0))) (_L (_le (_a (_a (_s (_s (_v 1) (_m 3 (_v 0))) (_m 2 (_v 3))) (_m 4 (_v 2))) (_v 6)) (_n 0))))) (_B 28 (_L (_le (_m (-1) (_v 8)) (_n 0))) (_B 29 (_L (_le (_s (_s (_a (_a (_m (-1) (_v 3)) (_v 4)) (_v 10)) (_m 1 (_v 6))) (_m 1 (_v 9))) (_n 0))) (_L (_le (_a (_a (_s (_s (_v 3) (_m 1 (_v 4))) (_m 1 (_v 10))) (_v 6)) (_v 9)) (_n 0)))))) (_B 33 (_B 31 (_L (_le (_a (_a (_m (-1) (_v 4)) (_v 14)) (_m 2 (_v 15))) (_n 0))) (_B 32 (_L (_le (_s (_s (_v 4) (_m 1 (_v 14))) (_m 2 (_v 15))) (_n 0))) (_L (_le (_m (-1) (_v 15)) (_n 0))))) (_B 34 (_L (_le (_a (_g (_n 1)) (_v 16)) (_n 0))) (_B 35 (_L (_le (_s (_s (_a (_v 8) (_v 13)) (_m 2 (_v 14))) (_m 1 (_v 16))) (_n 0))) (_L (_le (_a (_a (_s (_m (-1) (_v 8)) (_m 1 (_v 13))) (_m 2 (_v 14))) (_v 16)) (_n 0))))))) (_B 42 (_B 39 (_B 37 (_L (_le (_s (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 18))) (_m 1 (_v 10))) (_n 0))) (_B 38 (_L (_le (_a (_s (_v 3) (_m 1 (_v 4))) (_v 6)) (_n 0))) (_L (_le (_s (_a (_m (-1) (_v 3)) (_v 4)) (_m 1 (_v 6))) (_n 0))))) (_B 40 (_L (_le (_s (_v 1) (_m 1 (_v 0))) (_n 0))) (_B 41 (_L (_le (_m (-1) (_v 2)) (_n 0))) (_L (_le (_m (-1) (_v 5)) (_n 0)))))) (_B 45 (_B 43 (_L (_le (_a (_s (_m (-2) (_v 19)) (_m 1 (_v 5))) (_v 4)) (_n 0))) (_B 44 (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0))) (_L (_le (_m (-1) (_v 4)) (_n 0))))) (_B 47 (_B 46 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 3))) (_n 0))) (_L (_le (_m (-1) (_v 9)) (_n 0)))) (_B 48 (_L (_le (_a (_m (-16) (_v 20)) (_v 7)) (_n 0))) (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))))))))) (_B 73 (_B 61 (_B 55 (_B 52 (_B 50 (_L (_le (_a (_m (-16) (_v 21)) (_v 9)) (_n 0))) (_B 51 (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0))) (_L (_le (_s (_a (_m (-1) (_v 12)) (_m 2 (_v 22))) (_m 1 (_v 10))) (_n 0))))) (_B 53 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 13))) (_n 0))) (_B 54 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 14))) (_n 0))) (_L (_le (_m (-1) (_v 16)) (_n 0)))))) (_B 58 (_B 56 (_L (_le (_s (_a (_m (-2) (_v 24)) (_v 13)) (_m 1 (_v 6))) (_n 0))) (_B 57 (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))) (_L (_al (_le (_a (_n 1) (_v 10)) (_n 0)) (_al (_le (_s (_n 1) (_m 1 (_v 10))) (_n 0)) (_le (_s (_s (_m 4 (_v 26)) (_m 1 (_v 5))) (_m 1 (_v 18))) (_n 0))))))) (_B 59 (_L (_le (_s (_v 17) (_m 2 (_v 27))) (_n 0))) (_B 60 (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_L (_le (_s (_s (_g (_n 1)) (_m 1 (_v 17))) (_m 1 (_v 15))) (_n 0))))))) (_B 67 (_B 64 (_B 62 (_L (_le (_s (_n 4) (_m 1 (_v 7))) (_n 0))) (_B 63 (_L (_le (_v 9) (_n 0))) (_L (_le (_m (-1) (_v 9)) (_n 0))))) (_B 65 (_L (_le (_s (_s (_a (_m (-1) (_v 12)) (_v 7)) (_m 1 (_v 0))) (_m 1 (_v 4))) (_n 0))) (_B 66 (_L (_le (_v 10) (_n 0))) (_L (_le (_m (-1) (_v 10)) (_n 0)))))) (_B 70 (_B 68 (_L (_le (_s (_n 1) (_m 1 (_v 11))) (_n 0))) (_B 69 (_L (_al (_le (_s (_s (_s (_a (_v 8) (_m 2 (_v 7))) (_m 1 (_v 11))) (_m 1 (_v 4))) (_m 1 (_v 6))) (_n 0)) (_le (_s (_s (_s (_m 2 (_v 7)) (_m 1 (_v 0))) (_m 2 (_v 11))) (_m 1 (_v 4))) (_n 0)))) (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)) (_bo (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16))) (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)))) (_al (_bo (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)) (_bo (_le (_n 0) (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7))) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9)) (_n 0)) (_bo (_le (_n 0) (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9))) (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)))))))))) (_B 71 (_L (_le (_n 16) (_v 7))) (_B 72 (_L (_le (_v 2) (_v 5))) (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 7))) (_m 2 (_v 6))) (_v 3)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 3)))))))))) (_B 85 (_B 79 (_B 76 (_B 74 (_L (_al (_le (_v 6) (_a (_v 4) (_v 0))) (_al (_le (_a (_m 2 (_v 6)) (_v 5)) (_a (_a (_v 4) (_m 2 (_v 7))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 6)) (_m 4 (_v 5))) (_a (_a (_a (_m 8 (_v 4)) (_m 8 (_v 7))) (_m 10 (_v 0))) (_n 4)))))) (_B 75 (_L (_al (_le (_v 10) (_g (_n 1))) (_al (_le (_n 1) (_v 10)) (_le (_m 4 (_v 26)) (_a (_v 5) (_v 18)))))) (_L (_al (_le (_v 15) (_n 0)) (_al (_le (_v 7) (_v 15)) (_al (_le (_v 15) (_m 2 (_v 28))) (_le (_a (_a (_v 17) (_v 15)) (_n 1)) (_n 0)))))))) (_B 77 (_L (_al (_le (_n 1) (_v 5)) (_al (_le (_n 1) (_v 8)) (_al (_le (_m 2 (_v 7)) (_v 4)) (_al (_le (_v 4) (_v 3)) (_al (_le (_s (_v 4) (_v 3)) (_m 2 (_v 23))) (_le (_n 2) (_v 13)))))))) (_B 78 (_L (_le (_m 2 (_v 2)) (_v 4))) (_L _0)))) (_B 82 (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))) (_B 83 (_L _0) (_B 84 (_L _0) (_L _0))))) (_B 91 (_B 88 (_B 86 (_L _0) (_B 87 (_L _0) (_L _0))) (_B 89 (_L _0) (_B 90 (_L _0) (_L _0)))) (_B 94 (_B 92 (_L _0) (_B 93 (_L _0) (_L _0))) (_B 96 (_B 95 (_L _0) (_L _0)) (_B 97 (_L _0) (_L _0)))))))) (_J 68 (_J 74 (_Z 66 74) (_J 74 (_Z 65 74) (_V 16 0x998403cad4d60b1ecf9c2c6021cc80f1125202c3013df80ecd25202a5021cc80e6c07daa039a01fcee0e6407daa0397010fb80e58226029507140266100e3c04f7e0387))) (_J 74 (_Z 66 74) (_J 74 (_Z 65 74) (_J 69 (_V 20 0x347602ce0121600f2b65c42c690b00b1242c02c190b00ab934c02a384a80a84084a803a09a600a7d04a029c84a80a6f642029a0121600e640632a8398d9080a5c099bc839609d80a54445004858038f) (_J 69 (_C 22 (-1) (_V 3 0x25001420107) (_C 25 (-1) (_V 4 0x45101420129010d) (_C 23 (-1) (_C 26 3 (_V 20 0x32c02d302b40b49993b69280ae02c703380b18080c2c46641663c17351a250e220e21331e0e1b36187416021504060a3c0568289) (_C 20 1 (_V 14 0x91ec403d40998400f4c1e39803d20457bb0f340998403ca013df80f00091ec43af74650ab08ca02a5038e280e6416d6e039608980a541c500f1cc0389) (_C 5 0 (_V 19 0xd455c05402b40b48051c2cdda4a60476d4466401a250e220e2138201c1e0e1b01850a580857683c05682890c02) (_C 19 (-1) (_V 4 0x256012c012a0119) (_C 2 0 (_V 20 0x2ee0b5c0a382d6d355c05402b40b4b6929b5119900689438883884e0807078386c06142960215da0f015a0a243008051c280) (_C 19 0 (_V 5 0x2580257014d012a0119) (_V 22 0xcb02d8c05402b40b49993b692804882c76d446641663c17351a250e220e21331e0e1b01cc0a600e802960215da0f015a0a2430080658280))))))) (_C 24 0 (_C 26 3 (_C 19 0 (_V 9 0x255085402460144012a012901280118020f) (_C 6 0 (_V 18 0x5a02d60cb00b50714d993b69280bb82c703380b18080c2c46641663c0e37333501400a98cc78d86488580854101828f) (_C 23 0 (_C 27 (-1) (_J 76 (_C 19 1 (_V 21 0x6580b640ad02d726100b51993817902ccda4a09900b1814bc2c46641663c1735032c0aa8689438883884cc78386c0bb829802150a5e0a3c0568289) (_V 21 0xcb02d902b40b5d993b692804882c70c466d446641663c17351a250e220e21331e0e1b01cc0a600e802960215da0f015a0a240658280)) (_J 76 (_C 24 (-1) (_V 22 0xeae0b6450582d706580b573138cd3006d02ca02440b1c611b6913310730f01d5c2b7076e0ad01e2c2a533223321661e03980a60105406d028f0a0b0a240cb0280) (_C 2 0 (_V 23 0x5dc0b680b982d90ae00b600a082d703a00b533138063c2cc01b40b2804002c6014e0b1330f818f02bc05700ae9cc98063c2a2018f0a840c7829ecc1c03620a5810540a7028f01730a280504289) (_C 19 1 (_V 12 0x85b095a0356105404460244042a0225011a05180117040f) (_V 22 0x19602db2e59053a0b5f3138cd3006d02ca05dc0b1c611b6913310730f07494cc88cc8598780e6029903d60a58105406d028f170a029d0a240cb0280)))) (_J 76 (_V 16 0x2d00b5c714c07242ccda4a03380b19b51038dd98cca095d0640bb829804d90a580857683c05a02896607) (_J 76 (_V 3 0x156014c0125) (_J 76 (_V 4 0x2570156014c0125) (_V 6 0x2570253014c013701250109)))))) (_V 19 0x665801680b5cc15419902d40e53334e6d4a01770b1c067c2c601030b10cd041cdc5094a4580454cc40081828fb4091800)) (_C 27 (-2) (_V 21 0x8380b6004c82ce028e0b289118051c2c401320b0415382bc041c0ae8094c2b5010c0a98a888a8840a9c29e2a1b015a0a68057029903620a60056829702c20a5818540a3828f) (_C 23 1 (_C 20 1 (_C 19 1 (_C 0 0 (_V 13 0x55c085b0657105404460244042a04280126011a0117040f0308) (_C 26 2 (_V 9 0x85d025b02460144012a012901280118020f) (_V 20 0x6fd1003dd145c920f71a87cc03da0773d00f6053aac03d503b9e80f381cc8c03ca1a900b1170c02c1035db80ef81a87cc3af035db80e700f1cc039a0af1a20e600f1cc039719c80a5454500ee7a039035200a3c29d560380))) (_V 20 0x16682db05940b6025982d7c45302ca0b3817d82ca544602fb0b100b282c1623703c10a98136429a5f19011e0a6013642970e1502ca0a4017d828f04b30a200b34280)) (_V 24 0x5fc02daf4595e5805e40b50314ccd39b52804ac2c7f3443341043c0637142901220121021e011b131a131701152f1001e60a3de82405fc282)) (_V 18 0x1bdb403d9027bf00f6004f7e03ce0266100f28797c2c60133080f1004f7e03c102809a0ea00921803a6026b880e6804a0603990181f00e6009ae2039708980a541c5004f7e03900266100e3c0deda0388)))))) (_C 19 (-1) (_V 4 0x255012c012a0119) (_C 20 1 (_C 2 0 (_V 16 0x875706700b5b815406d02d40e536d4a33400737672f28263c1a37193c17451601157000) (_V 15 0x595706700b5806d02d40e53704d6d4a33400737672f28263c1aa7193c1745160115)) (_C 26 7 (_C 19 0 (_V 10 0x258085720560144012a012901280118020f0202) (_C 23 0 (_V 21 0x2b40b6432c02d733800b59993b69280ae02c702030b11990598f05cd4689438883884cc78386cd861d0580854101828f015a0a240ce0282) (_C 0 0 (_V 23 0x3ed680d882d901f00b5c25002d6cc4e01b40b2804602c4cc3ecc3c2e3577261c221c21661ecc1c1c1b01770a69b06405dc297041502300a3c06c42889402) (_V 23 0x41e0b6810702d802400b5804c82ce028e0b2ac91c051c2c42641010c0af804c82bc45352a222a21991e010c0a70a86c056829a02b00a6005682970615028e0a3c90080838280)))) (_C 20 2 (_V 16 0xce00b600da02d7b2551c53874dda4a66400e37ce2f5026781af51978178a1602155900) (_C 26 11 (_V 22 0x99402d99e800b60114c0b282ce05f60b2819a02c707c50b100b282c102ca0af008de94d409c02a66022602101650a79806c0ca029a017a0a600ca02970e150f8a0a3c27a0282) (_C 20 3 (_V 16 0xce00b680da02d9b2551c53874dda4a66400e37ce2f5026781af51978178a1602155900) (_C 2 0 (_V 17 0x4382dbc05ae6551c53da4a6d4466400e375026781a011978171d160215da0f0c027300) (_C 19 0 (_V 5 0x25c025b014d012a0119) (_V 22 0x14c0b730168714d993b6928c91db510590540f998f038dcccd4cc794071e06b7061e05c04b02960215da0f0c02a600)))))))))) (_C 4 0 (_V 11 0x254025302520126012201210420021e011b010a0108) (_C 28 0 (_J 75 (_C 27 (-1) (_V 4 0x256014b013c013a) (_C 19 0 (_C 2 0 (_C 20 1 (_V 18 0xd5ac03d906be420f601776403d703bab00f581330803d305b3600f480775603ce01dd580f04d5ac2af02eec80ea812dc203a60111700e6415cd403962e180a55b4500775603900266100e280b66c0388) (_C 23 0 (_C 26 7 (_V 19 0x62b100f6c6217403d9010c0e0f600cf6203d770f80b5b9f802d460b80b4ce1f02ce247c0b2b5e802c4387c0b04067b103aa5cf80a9810902950914387c0a4006bd0038f305c0a28062174382) (_C 20 2 (_V 21 0x4d402dc051c0b6c06c42d801320b5807342d4994e01470b2a650404d42af86261522152154202a1e151bad1a01f50a66b45c05f429603159910) (_C 26 11 (_V 23 0x7ac0b747c402dc015a0b6805dc2d803620b5d995806482d4334e6d4a012c0b10cd0406c42aa0d25072207211c200e1e071b0115331002580a3eb42407c4282) (_V 22 0x905d03620b6009902d602650b5004c82ce028e0b2804d42c42641010c0af8a888a886a0815078043029c2a1b015a0a680600299015a0a5c0714296061501320a4009a828f)))) (_V 20 0x1bf3783da5fda0b600b64683d702673c0f5805b1d03d301339e0f380502083caa0410b1004ce783c1016c8d0ea80b78543a6018a3d0e6805e5c4399018a3d0e5c48a8295241401339e0e4005020838fb63a0a280df9bc388))) (_V 5 0x2580257014d012a0119)) (_C 0 0 (_C 24 3 (_C 23 0 (_C 2 0 (_V 18 0x1401f83db078e600f6826b8803d7027bf00f5804f7e03ce0266100f280ebbe03c71e5f0b1804cc203c4013df80f048ca02a505c0a80e5822602950714013df80e4009984038f03c7300e24135c40380) (_C 26 3 (_V 18 0x7240b70616c05a02da0e596656334e6d4a018f0b1c073c2c6011b0b10cd041cdc509444580454cc4008d828fb409) (_C 3 2 (_V 9 0x35d055b0358025701470126011a01170100) (_V 18 0x5a02dd305c1c59ce57cc56664eda4a674466410e372825191902ee0a60137c29602156610ce0f6700)))) (_V 19 0xaf1a20f680617843d801fd540f5c13df803d6027bf00f381330803ca3cbe0b180998403c4027bf00f041045ac3a60457bb0e680546183990457bb0e5c44c02950e14027bf00e4013308038f0578d10e23faa8280)) (_V 23 0x3b56a0f640cd1403d6019a280f3806ad603cad5ac0b100668a03be0145960e9b9ef42a2e7bd0a840e7bd03a001cf7a0e780668a039ce7bd0a6ccb8429a11300a641fab9039832e10a5c35ecd439618380a54c0500668a039001ab580e3c076ad438a)) (_V 19 0x28eac0f6269f82d7cd140b59e5f02d3668a0b39ab582ca48f30b1cd5ac2c4668a0b0645402a620080a6805921c39820080a5c18382950c14668a0a41ab5828f3cbe0a2934fc280)))) (_J 75 (_V 4 0x255014b01460113) (_J 75 (_C 27 (-1) (_V 5 0x2560255014b013c013a) (_C 19 0 (_C 2 0 (_C 20 1 (_V 18 0xd5ac03d906be420f601776403d703bab00f581330803d305b3600f480775603ce01dd580f04d5ac2af02eec80ea812dc203a60111700e6415cd403962e180a55b4500775603900266100e280b66c0388) (_C 23 0 (_C 26 7 (_V 19 0x62b100f6c6217403d9010c0e0f600cf6203d770f80b5b9f802d460b80b4ce1f02ce247c0b2b5e802c4387c0b04067b103aa5cf80a9810902950914387c0a4006bd0038f305c0a28062174382) (_C 20 2 (_V 22 0x4d402dc051c0b6c06c42d801320b5807342d4994e01470b284d0618f804d42af1522152154202a1e861c151bad1a01f50a66b45c05f429603159910) (_C 26 11 (_V 23 0x7ac0b747c402dc015a0b6805dc2d803620b5d995806482d4334e6d4a012c0b10cd0406c42aa0d25072207211c200e1e071b0115331002580a3eb42407c4282) (_V 21 0x905d03620b6009902d602650b5004c82ce028e0b2804d42c401320b0404302a62a222a21a820541e2a1b015a0a680600299015a0a5c0714296061501320a4009a828f)))) (_V 20 0x1bf3783da5fda0b600b64683d702673c0f5805b1d03d301339e0f380502083caa0410b1004ce783c1016c8d0ea80b78543a6018a3d0e6805e5c4399018a3d0e5c48a8295241401339e0e4005020838fb63a0a280df9bc388))) (_V 5 0x2580257014d012a0119)) (_C 0 0 (_C 24 3 (_C 23 0 (_C 2 0 (_V 18 0x1401f83db078e600f6826b8803d7027bf00f5804f7e03ce0266100f280ebbe03c71e5f0b1804cc203c4013df80f048ca02a505c0a80e5822602950714013df80e4009984038f03c7300e24135c40380) (_C 26 3 (_V 18 0x7240b70616c05a02da0e596656334e6d4a018f0b1c073c2c6011b0b10cd041cdc509444580454cc4008d828fb409) (_C 3 2 (_V 9 0x35d055b0358025701470126011a01170100) (_V 18 0x1680b74c1707167395f3159993b69280bb82c7674466410e37282503070a6407c429602156610ce0f6700)))) (_V 19 0xaf1a20f680617843d801fd540f5c13df803d6027bf00f381330803ca3cbe0b180998403c4027bf00f041045ac3a60457bb0e680546183990457bb0e5c44c02950e14027bf00e4013308038f0578d10e23faa8280)) (_V 22 0xed5a83d90334500f580668a03ce01ab580f2b56b02c4019a280f040b7ef83a6e7bd0a8b9ef42a1039ef40e80073de839ee7bd0a6ccb8429a11300a641fab9039832e10a5c35ecd439618380a54c0500668a039001ab580e3c076ad438a)) (_V 19 0x28eac0f6269f82d7cd140b59e5f02d3668a0b39ab582ca48f30b1cd5ac2c4668a0b0645402a620080a6805921c39820080a5c18382950c14668a0a41ab5828f3cbe0a2934fc280)))) (_C 0 0 (_C 27 (-1) (_C 2 0 (_V 22 0x79c0b6044a02d704a60b4c06602ce03680b28c11806d02c401980b0428b02bc08940ae80bc82a6028b0a880a2c2a105160a780a2c29b01070a68074029901070a5c125c296081503680a3c094c28a) (_C 3 3 (_C 24 2 (_C 26 2 (_V 23 0x3240b6c09687558d954cd39b52a3d1f3d1a6d101d04b0f8ccf004dc188818843078b070186ce868e85c04546c4c04d828f) (_C 3 2 (_V 15 0x45c0458085703560253043c043a022601220121021e011b011a0117010a) (_C 8 2 (_C 19 1 (_C 24 1 (_C 26 3 (_V 9 0x860025e01580156014702460144012a020f) (_C 20 1 (_V 21 0x19c02e101b40b8004342dc2e55c052334e6d4a3341333c672f0d25072207210e1e071ba71901770a600a8c296011517136008) (_V 20 0x30184717c07242dccc55c252664eda4a6d446641663c0e372825741902ee0a60136429602156613da0f61080c02))) (_V 14 0x25f025e01590857043c043a012a012601220121021e011b0119010a)) (_C 20 1 (_V 20 0x80c02df07740b7822102db465a01a10b6407f82d5ff4e02210b29dd1ffd07fcf08cdc080c2af01530a9806dc29a01b70a5edc581457fc4c0ee8280) (_V 21 0x3c00b7c27302de8c5a01fb0b640ff02d501fe0b3811082ca02a20b1c08842c401fe0b0407f82bc463702390a980c0429a03010a5e5058285407f829304420a3cf0081398280))) (_V 22 0x19d7404042dc305b026c0b5ec94d993b69280bb82c7674427413f3e019c0af004d82ba67226721ce1e3f1c036e0a6407c42960215ce0f590a)))) (_V 23 0x10e82da03ce0b6440c02d78f56cc4e01b40b28611b691330f823902bc08180ae80a502a602390a8808e42a104720a7b307008e429b01770a6ba06405dc297041501b40a3c087428a)) (_V 21 0x6b42d95c55a652664eda4a0c466d446641663c1a250e220e211c1e0e1b741902ee0a60136429602152e13da0f5308))) (_V 4 0x257014b01200110)) (_V 21 0xd7b350f580ed5a83d3019a280f3806ad603cad5ac0b100668a03c1019a280ef00b7ef83a6e7bd0a8b9ef42a10204cc0e80073de839ee7bd0a6ccb8429a11300a641fab9039832e10a5c60e0295301401ab580e3c076ad438a))))) (_V 22 0x11280b5412982d301980b380da02ca304601b40b1006602c101980af00bc82a6028b0a880a2c2a105160a780a2c29b01070a680740299079c0a60041c2970c330a582054225029203680a3c094c28a))))))) (_V 21 0x4ada80f3c0d3b803ca03d1b70f1ac3802c501a7700f100961403c1b0e00af0069dc03ae03d0900e8cb0e02a107a1200e7c09556039c2c380a6c0b4e6039a029e000e642d959839802d3980e5c4e127839655280a56dc500d3b8038f)))))) 78 ⟨⟨⟨⟨⟨⟨dq0Lo,⟨dq0Hi,dq1Lo⟩⟩,⟨dq1Hi,⟨dq2Lo,dq2Hi⟩⟩⟩,⟨⟨dq3Lo,⟨dq3Hi,dq4Lo⟩⟩,⟨dq4Hi,⟨dq5Lo,dq5Hi⟩⟩⟩⟩,⟨⟨⟨dq6Lo,⟨dq6Hi,dq7Lo⟩⟩,⟨dq7Hi,⟨dq8Lo,dq8Hi⟩⟩⟩,⟨⟨dq9Lo,⟨dq9Hi,oldv⟩⟩,⟨badv,⟨iiv,bnv⟩⟩⟩⟩⟩,⟨⟨⟨⟨ivv,⟨euv,sov⟩⟩,⟨anv,⟨ordv.1,ordv.2⟩⟩⟩,⟨⟨rtv.1,⟨rtv.2,xxv⟩⟩,⟨yn₁v,⟨factorv.1,factorv.2⟩⟩⟩⟩,⟨⟨⟨twv,⟨near0v.1,near0v.2⟩⟩,⟨biv,⟨vnv,env⟩⟩⟩,⟨⟨erv.1,⟨erv.2,rnv⟩⟩,⟨⟨kiv,znv⟩,⟨gdv.1,gdv.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨zdv.1,⟨zdv.2,lov⟩⟩,⟨mlv,⟨tlv,yn₀v⟩⟩⟩,⟨⟨parv.1,⟨parv.2,nwv⟩⟩,⟨qhv.1,⟨qhv.2,qlov⟩⟩⟩⟩,⟨⟨⟨gev,⟨zzv.1,zzv.2⟩⟩,⟨near1v,⟨near3v.1,near3v.2⟩⟩⟩,⟨⟨near4v,⟨near5v,qrelX⟩⟩,⟨geX,⟨veX,msX⟩⟩⟩⟩⟩,⟨⟨⟨⟨maX,⟨nwX,qoddX⟩⟩,⟨specialX,⟨near2X,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem highPay_high {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ} (ml : -i ≤ m) (tl : -i ≤ t) (rt : t + 2 * xx0 = r) (xx : 0 ≤ xx0) (yn₀ : 0 ≤ yn) (yn₁ : yn ≤ 1) (factor : a + m = 2 * t + yn) (special : 0 < g → e = 0 → a = 0 → r < 2 * g → k < r → (r - k) % 2 = 1 → 2 ≤ m) (par : (m - w) % 2 = 0) (tw : -((e + u) % 4) ≤ feeY) (nw : u = 0 → 4 * ((e + n) / 4) ≤ e + feeY) (old : 0 ≤ 29200 * i - 36542 * v + 16200 * k + 16200 * r - 7400 * e - 2800 * w - 15425 * g + 4400 * D - 2200 * m + 11800 * feeY) (an : 0 ≤ a) (zn : 0 ≤ z) (lo : -(u % 2) ≤ D) (ii : 0 ≤ i) (bi : b ≤ i) (bn : 0 ≤ b) (vn : 0 ≤ v) (iv : i + v ≤ 1) (en : 0 ≤ e) (eu : e ≤ 1) (er : (r - e) % 2 = 0) (rn : 0 ≤ r) (ki : -i ≤ k) (so : 4 * v - 3 * i + b ≤ 2 * k - w) (gd : 16 ∣ g) (zd : 16 ∣ z) (ms : a + 2 * g - 2 * w ≤ k ∨ r - 2 * w ≤ 2 * k) (mt : g = 0 → v = 1 → k = 1 - 2 * w ∨ 2 + r - 2 * w ≤ 2 * k) (mz : g = 0 → r = 1 → w = 1 → False) (ma : w ≤ r + i ∨ 2 * w + e ≤ r + 2 * g + 2 * i ∨ 10 * w + 4 * e ≤ 8 * r + 8 * g + 10 * i + 4) (ord : u = z + k - r + w) (qh : H % 2 = 0) (qlo : -xx0 - 1 ≤ H) (qodd : 0 < xx0 → xx0 < g → xx0 % 2 = 1 → H = -xx0 - 1) (qrel : D + u = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ D + u ≤ H + g ∨ H + g = D + u ∧ D + u ≤ z + a + 2 * g - w - r + 4 * xx0 - e - yn ∨ H + g = z + a + 2 * g - w - r + 4 * xx0 - e - yn ∧ z + a + 2 * g - w - r + 4 * xx0 - e - yn ≤ D + u) (ge : 4 ≤ g) (zz : z = 0) (ve : v = 1 → e = 1) (high : w = 2 * g + a - r ∧ w ≤ 2 * r + i - 4 * v ∧ 5 * w ≤ 4 * g + 4 * r - 2 * e + 5 * i + 2 ∧ (v = 1 → a = 1)) : 0≤300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY := by
 by_contra! bad
 let dq0:ℤ := (-1*e+r)/2
 have dq0Lo: 2*dq0+e-1*r≤0 := by unfold dq0; omega
 have dq0Hi: -1-2*dq0-1*e+r≤0 := by unfold dq0; omega
 let dq1:ℤ := (g)/16
 have dq1Lo: 16*dq1-1*g≤0 := by unfold dq1; omega
 have dq1Hi: -15-16*dq1+g≤0 := by unfold dq1; omega
 let dq2:ℤ := (z)/16
 have dq2Lo: 16*dq2-1*z≤0 := by unfold dq2; omega
 have dq2Hi: -15-16*dq2+z≤0 := by unfold dq2; omega
 let dq3:ℤ := (u)/2
 have dq3Lo: 2*dq3-1*u≤0 := by unfold dq3; omega
 have dq3Hi: -1-2*dq3+u≤0 := by unfold dq3; omega
 let dq4:ℤ := (-1*k+r)/2
 have dq4Lo: 2*dq4+k-1*r≤0 := by unfold dq4; omega
 have dq4Hi: -1-2*dq4-1*k+r≤0 := by unfold dq4; omega
 let dq5:ℤ := (m-1*w)/2
 have dq5Lo: 2*dq5-1*m+w≤0 := by unfold dq5; omega
 have dq5Hi: -1-2*dq5+m-1*w≤0 := by unfold dq5; omega
 let dq6:ℤ := (e+u)/4
 have dq6Lo: 4*dq6-1*e-1*u≤0 := by unfold dq6; omega
 have dq6Hi: -3-4*dq6+e+u≤0 := by unfold dq6; omega
 let dq7:ℤ := (e+n)/4
 have dq7Lo: 4*dq7-1*e-1*n≤0 := by unfold dq7; omega
 have dq7Hi: -3-4*dq7+e+n≤0 := by unfold dq7; omega
 let dq8:ℤ := (H)/2
 have dq8Lo: -1*H+2*dq8≤0 := by unfold dq8; omega
 have dq8Hi: -1+H-2*dq8≤0 := by unfold dq8; omega
 let dq9:ℤ := (xx0)/2
 have dq9Lo: 2*dq9-1*xx0≤0 := by unfold dq9; omega
 have dq9Hi: -1-2*dq9+xx0≤0 := by unfold dq9; omega
 obtain ⟨high0,high1,high2,high3⟩:=high
 have badv : 1+51*D-58*e+109*feeY-154*g+300*i+160*k-7*m+123*r-375*v-13*w≤0 := by omega
 have iiv : -1*i≤0 := by clear * - ii; omega
 have bnv : -1*b≤0 := by clear * - bn; omega
 have ivv : -1+i+v≤0 := by clear * - iv; omega
 have euv : -1+e≤0 := by clear * - eu; omega
 have sov : b-3*i-2*k+4*v+w≤0 := by clear * - so; omega
 have anv : -1*a≤0 := by clear * - an; omega
 have ordv : -1*k+r+u-1*w-1*z≤0 ∧ k-1*r-1*u+w+z≤0 := by clear * - ord; omega
 have lov : -1*D+2*dq3-1*u≤0 := by clear * - lo; omega
 have rtv : -1*r+t+2*xx0≤0 ∧ r-1*t-2*xx0≤0 := by clear * - rt; omega
 have factorv : a+m-2*t-1*yn≤0 ∧ -1*a-1*m+2*t+yn≤0 := by clear * - factor; omega
 have twv : 4*dq6-1*e-1*feeY-1*u≤0 := by clear * - tw; omega
 have high0v : -1*a-2*g+r+w≤0 ∧ a+2*g-1*r-1*w≤0 := by clear * - high0; omega
 have high1v : -1*i-2*r+4*v+w≤0 := by clear * - high1; omega
 have oldv : -4400*D+7400*e-11800*feeY+15425*g-29200*i-16200*k+2200*m-16200*r+36542*v+2800*w≤0 := by omega
 have xxv : -1*xx0≤0 := by clear * - xx; omega
 have yn₁v : -1+yn≤0 := by clear * - yn₁; omega
 have qlov : -1-1*H-1*xx0≤0 := by clear * - qlo; omega
 have zzv : z≤0 ∧ -1*z≤0 := by clear * - zz; omega
 have biv : b-1*i≤0 := by clear * - bi; omega
 have vnv : -1*v≤0 := by clear * - vn; omega
 have env : -1*e≤0 := by clear * - en; omega
 have erv : -2*dq0-1*e+r≤0 ∧ 2*dq0+e-1*r≤0 := by clear * - er; omega
 have rnv : -1*r≤0 := by clear * - rn; omega
 have kiv : -1*i-1*k≤0 := by clear * - ki; omega
 have znv : -1*z≤0 := by clear * - zn; omega
 have gdv : -16*dq1+g≤0 ∧ 16*dq1-1*g≤0 := by clear * - gd; omega
 have zdv : -16*dq2+z≤0 ∧ 16*dq2-1*z≤0 := by clear * - zd; omega
 have mlv : -1*i-1*m≤0 := by clear * - ml; omega
 have tlv : -1*i-1*t≤0 := by clear * - tl; omega
 have yn₀v : -1*yn≤0 := by clear * - yn₀; omega
 have parv : -2*dq5+m-1*w≤0 ∧ 2*dq5-1*m+w≤0 := by clear * - par; omega
 have qhv : H-2*dq8≤0 ∧ -1*H+2*dq8≤0 := by clear * - qh; omega
 have gev : 4-1*g≤0 := by clear * - ge; omega
 have high2v : -2+2*e-4*g-5*i-4*r+5*w≤0 := by clear * - high2; omega
 have high3v : v≤0 ∨ 2-1*v≤0 ∨ -1+a≤0 ∧ 1-1*a≤0 := by clear * - high3; omega
 have vev : v≤0 ∨ 2-1*v≤0 ∨ -1+e≤0 ∧ 1-1*e≤0 := by clear * - ve; omega
 have qrelX : D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn ∧ D+u-H-g≤0 ∨ D+u-H-g≤0 ∧ 0≤D+u-H-g ∧ D+u-z-a-2*g+w+r-4*xx0+e+yn≤0 ∨ H-a-g+w+r-4*xx0+e+yn-z≤0 ∧ 0≤H-a-g+w+r-4*xx0+e+yn-z ∧ 0≤D+u-z-a-2*g+w+r-4*xx0+e+yn := by clear * - qrel; omega
 have geX : 16≤g := by clear * - ge gd; omega
 have veX : v≤e := by clear * - ve vn ii iv en; omega
 have msX : a+2*g-2*w≤k ∨ r-2*w≤2*k := by clear * - ms; omega
 have maX : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4 := by clear * - ma; omega
 have nwX : u≤ -1 ∨ 1≤u ∨ 4*dq7≤e+feeY := by clear * - nw; omega
 have qoddX : xx0≤0 ∨ g≤xx0 ∨ xx0≤2*dq9 ∨ H+xx0+1≤0 := by clear * - qodd; omega
 have specialX : 1≤e ∨ 1≤a ∨ 2*g≤r ∨ r≤k ∨ r-k≤2*dq4 ∨ 2≤m := by clear * - en an ge special; omega
 exact _go 120 (_B 14 (_B 7 (_B 3 (_B 1 (_L i) (_B 2 (_L b) (_L v))) (_B 5 (_B 4 (_L k) (_L r)) (_B 6 (_L e) (_L w)))) (_B 10 (_B 8 (_L g) (_B 9 (_L a) (_L z))) (_B 12 (_B 11 (_L u) (_L n)) (_B 13 (_L D) (_L m))))) (_B 21 (_B 17 (_B 15 (_L t) (_B 16 (_L xx0) (_L yn))) (_B 19 (_B 18 (_L H) (_L feeY)) (_B 20 (_L dq0) (_L dq1)))) (_B 25 (_B 23 (_B 22 (_L dq2) (_L dq3)) (_B 24 (_L dq4) (_L dq5))) (_B 27 (_B 26 (_L dq6) (_L dq7)) (_B 28 (_L dq8) (_L dq9)))))) (_B 47 (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0))) (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 19))) (_m 1 (_v 5))) (_v 4)) (_n 0)))) (_B 3 (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))) (_B 4 (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 20))) (_v 7)) (_n 0))) (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0)))))) (_B 8 (_B 6 (_L (_le (_a (_s (_g (_n 15)) (_m 16 (_v 21))) (_v 9)) (_n 0))) (_B 7 (_L (_le (_s (_m 2 (_v 22)) (_m 1 (_v 10))) (_n 0))) (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 22))) (_v 10)) (_n 0))))) (_B 9 (_L (_le (_s (_a (_m 2 (_v 23)) (_v 3)) (_m 1 (_v 4))) (_n 0))) (_B 10 (_L (_le (_a (_s (_s (_g (_n 1)) (_m 2 (_v 23))) (_m 1 (_v 3))) (_v 4)) (_n 0))) (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))))))) (_B 17 (_B 14 (_B 12 (_L (_le (_s (_a (_s (_g (_n 1)) (_m 2 (_v 24))) (_v 13)) (_m 1 (_v 6))) (_n 0))) (_B 13 (_L (_le (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 10))) (_n 0))) (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 25))) (_v 5)) (_v 10)) (_n 0))))) (_B 15 (_L (_le (_s (_s (_m 4 (_v 26)) (_m 1 (_v 5))) (_m 1 (_v 11))) (_n 0))) (_B 16 (_L (_le (_a (_a (_s (_g (_n 3)) (_m 4 (_v 26))) (_v 5)) (_v 11)) (_n 0))) (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0)))))) (_B 20 (_B 18 (_L (_le (_s (_a (_g (_n 1)) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_B 19 (_L (_le (_s (_m 2 (_v 28)) (_m 1 (_v 15))) (_n 0))) (_L (_le (_a (_s (_g (_n 1)) (_m 2 (_v 28))) (_v 15)) (_n 0))))) (_B 21 (_L (_le (_s (_s (_a (_s (_a (_a (_s (_a (_s (_a (_n 1) (_m 51 (_v 12))) (_m 58 (_v 5))) (_m 109 (_v 18))) (_m 154 (_v 7))) (_m 300 (_v 0))) (_m 160 (_v 3))) (_m 7 (_v 13))) (_m 123 (_v 4))) (_m 375 (_v 2))) (_m 13 (_v 6))) (_n 0))) (_B 22 (_L (_le (_m (-1) (_v 0)) (_n 0))) (_L (_le (_m (-1) (_v 1)) (_n 0)))))))) (_B 35 (_B 29 (_B 26 (_B 24 (_L (_le (_a (_a (_g (_n 1)) (_v 0)) (_v 2)) (_n 0))) (_B 25 (_L (_le (_a (_g (_n 1)) (_v 5)) (_n 0))) (_L (_le (_a (_a (_s (_s (_v 1) (_m 3 (_v 0))) (_m 2 (_v 3))) (_m 4 (_v 2))) (_v 6)) (_n 0))))) (_B 27 (_L (_le (_m (-1) (_v 8)) (_n 0))) (_B 28 (_L (_le (_s (_s (_a (_a (_m (-1) (_v 3)) (_v 4)) (_v 10)) (_m 1 (_v 6))) (_m 1 (_v 9))) (_n 0))) (_L (_le (_a (_a (_s (_s (_v 3) (_m 1 (_v 4))) (_m 1 (_v 10))) (_v 6)) (_v 9)) (_n 0)))))) (_B 32 (_B 30 (_L (_le (_s (_a (_m (-1) (_v 12)) (_m 2 (_v 22))) (_m 1 (_v 10))) (_n 0))) (_B 31 (_L (_le (_a (_a (_m (-1) (_v 4)) (_v 14)) (_m 2 (_v 15))) (_n 0))) (_L (_le (_s (_s (_v 4) (_m 1 (_v 14))) (_m 2 (_v 15))) (_n 0))))) (_B 33 (_L (_le (_s (_s (_a (_v 8) (_v 13)) (_m 2 (_v 14))) (_m 1 (_v 16))) (_n 0))) (_B 34 (_L (_le (_a (_a (_s (_m (-1) (_v 8)) (_m 1 (_v 13))) (_m 2 (_v 14))) (_v 16)) (_n 0))) (_L (_le (_s (_s (_s (_m 4 (_v 25)) (_m 1 (_v 5))) (_m 1 (_v 18))) (_m 1 (_v 10))) (_n 0))))))) (_B 41 (_B 38 (_B 36 (_L (_le (_a (_a (_s (_m (-1) (_v 8)) (_m 2 (_v 7))) (_v 4)) (_v 6)) (_n 0))) (_B 37 (_L (_le (_s (_s (_a (_v 8) (_m 2 (_v 7))) (_m 1 (_v 4))) (_m 1 (_v 6))) (_n 0))) (_L (_le (_a (_a (_s (_m (-1) (_v 0)) (_m 2 (_v 4))) (_m 4 (_v 2))) (_v 6)) (_n 0))))) (_B 39 (_L (_le (_a (_a (_s (_a (_s (_s (_a (_s (_a (_m (-4400) (_v 12)) (_m 7400 (_v 5))) (_m 11800 (_v 18))) (_m 15425 (_v 7))) (_m 29200 (_v 0))) (_m 16200 (_v 3))) (_m 2200 (_v 13))) (_m 16200 (_v 4))) (_m 36542 (_v 2))) (_m 2800 (_v 6))) (_n 0))) (_B 40 (_L (_le (_m (-1) (_v 15)) (_n 0))) (_L (_le (_a (_g (_n 1)) (_v 16)) (_n 0)))))) (_B 44 (_B 42 (_L (_le (_s (_s (_g (_n 1)) (_m 1 (_v 17))) (_m 1 (_v 15))) (_n 0))) (_B 43 (_L (_le (_v 9) (_n 0))) (_L (_le (_m (-1) (_v 9)) (_n 0))))) (_B 45 (_L (_le (_s (_v 1) (_m 1 (_v 0))) (_n 0))) (_B 46 (_L (_le (_m (-1) (_v 2)) (_n 0))) (_L (_le (_m (-1) (_v 5)) (_n 0))))))))) (_B 70 (_B 58 (_B 52 (_B 49 (_B 48 (_L (_le (_a (_s (_m (-2) (_v 19)) (_m 1 (_v 5))) (_v 4)) (_n 0))) (_L (_le (_s (_a (_m 2 (_v 19)) (_v 5)) (_m 1 (_v 4))) (_n 0)))) (_B 50 (_L (_le (_m (-1) (_v 4)) (_n 0))) (_B 51 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 3))) (_n 0))) (_L (_le (_m (-1) (_v 9)) (_n 0)))))) (_B 55 (_B 53 (_L (_le (_a (_m (-16) (_v 20)) (_v 7)) (_n 0))) (_B 54 (_L (_le (_s (_m 16 (_v 20)) (_m 1 (_v 7))) (_n 0))) (_L (_le (_a (_m (-16) (_v 21)) (_v 9)) (_n 0))))) (_B 56 (_L (_le (_s (_m 16 (_v 21)) (_m 1 (_v 9))) (_n 0))) (_B 57 (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 13))) (_n 0))) (_L (_le (_s (_m (-1) (_v 0)) (_m 1 (_v 14))) (_n 0))))))) (_B 64 (_B 61 (_B 59 (_L (_le (_m (-1) (_v 16)) (_n 0))) (_B 60 (_L (_le (_s (_a (_m (-2) (_v 24)) (_v 13)) (_m 1 (_v 6))) (_n 0))) (_L (_le (_a (_s (_m 2 (_v 24)) (_m 1 (_v 13))) (_v 6)) (_n 0))))) (_B 62 (_L (_le (_s (_v 17) (_m 2 (_v 27))) (_n 0))) (_B 63 (_L (_le (_a (_m (-1) (_v 17)) (_m 2 (_v 27))) (_n 0))) (_L (_le (_s (_n 4) (_m 1 (_v 7))) (_n 0)))))) (_B 67 (_B 65 (_L (_le (_a (_s (_s (_s (_a (_g (_n 2)) (_m 2 (_v 5))) (_m 4 (_v 7))) (_m 5 (_v 0))) (_m 4 (_v 4))) (_m 5 (_v 6))) (_n 0))) (_B 66 (_L (_al (_le (_v 2) (_n 0)) (_al (_le (_s (_n 2) (_m 1 (_v 2))) (_n 0)) (_bo (_le (_a (_g (_n 1)) (_v 8)) (_n 0)) (_le (_s (_n 1) (_m 1 (_v 8))) (_n 0)))))) (_L (_al (_le (_v 2) (_n 0)) (_al (_le (_s (_n 2) (_m 1 (_v 2))) (_n 0)) (_bo (_le (_a (_g (_n 1)) (_v 5)) (_n 0)) (_le (_s (_n 1) (_m 1 (_v 5))) (_n 0)))))))) (_B 68 (_L (_al (_bo (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)) (_bo (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16))) (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)))) (_al (_bo (_le (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7)) (_n 0)) (_bo (_le (_n 0) (_s (_s (_a (_v 12) (_v 10)) (_v 17)) (_v 7))) (_le (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_n 0)))) (_bo (_le (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9)) (_n 0)) (_bo (_le (_n 0) (_s (_a (_a (_s (_a (_a (_s (_s (_v 17) (_v 8)) (_v 7)) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)) (_v 9))) (_le (_n 0) (_a (_a (_s (_a (_a (_s (_s (_s (_a (_v 12) (_v 10)) (_v 9)) (_v 8)) (_m 2 (_v 7))) (_v 6)) (_v 4)) (_m 4 (_v 15))) (_v 5)) (_v 16)))))))) (_B 69 (_L (_le (_n 16) (_v 7))) (_L (_le (_v 2) (_v 5)))))))) (_B 82 (_B 76 (_B 73 (_B 71 (_L (_al (_le (_s (_a (_v 8) (_m 2 (_v 7))) (_m 2 (_v 6))) (_v 3)) (_le (_s (_v 4) (_m 2 (_v 6))) (_m 2 (_v 3))))) (_B 72 (_L (_al (_le (_v 6) (_a (_v 4) (_v 0))) (_al (_le (_a (_m 2 (_v 6)) (_v 5)) (_a (_a (_v 4) (_m 2 (_v 7))) (_m 2 (_v 0)))) (_le (_a (_m 10 (_v 6)) (_m 4 (_v 5))) (_a (_a (_a (_m 8 (_v 4)) (_m 8 (_v 7))) (_m 10 (_v 0))) (_n 4)))))) (_L (_al (_le (_v 10) (_g (_n 1))) (_al (_le (_n 1) (_v 10)) (_le (_m 4 (_v 26)) (_a (_v 5) (_v 18)))))))) (_B 74 (_L (_al (_le (_v 15) (_n 0)) (_al (_le (_v 7) (_v 15)) (_al (_le (_v 15) (_m 2 (_v 28))) (_le (_a (_a (_v 17) (_v 15)) (_n 1)) (_n 0)))))) (_B 75 (_L (_al (_le (_n 1) (_v 5)) (_al (_le (_n 1) (_v 8)) (_al (_le (_m 2 (_v 7)) (_v 4)) (_al (_le (_v 4) (_v 3)) (_al (_le (_s (_v 4) (_v 3)) (_m 2 (_v 23))) (_le (_n 2) (_v 13)))))))) (_L _0)))) (_B 79 (_B 77 (_L _0) (_B 78 (_L _0) (_L _0))) (_B 80 (_L _0) (_B 81 (_L _0) (_L _0))))) (_B 88 (_B 85 (_B 83 (_L _0) (_B 84 (_L _0) (_L _0))) (_B 86 (_L _0) (_B 87 (_L _0) (_L _0)))) (_B 91 (_B 89 (_L _0) (_B 90 (_L _0) (_L _0))) (_B 92 (_L _0) (_B 93 (_L _0) (_L _0)))))))) (_J 65 (_J 67 (_C 25 1 (_V 18 0xafe103cd0151fd0f2c3f482c57d960b100d10143c1afe10aacf89abf842a20151fd0e840a8fe839f0fd20a76887029bb7ca0a66df2829602d65e0e546f54294015fc20e343f48287) (_C 23 (-1) (_V 19 0x51c0b38d112b90c09f42c1993a01320ae5e89406bc2a401470a885480057029e01470a76b870045829a01d80a540c50051c28d028e0a24051c287) (_C 4 10 (_V 7 0x34f0244052d01250124011a0117) (_C 22 4 (_V 19 0x4a40b4022102cd984423436b41312b01f00a9008842a22320461e01220a75507007c029a01ba0a640c8029801ba0a5ab85414500dd0287) (_C 12 1 (_C 23 3 (_C 24 1 (_C 25 2 (_V 20 0xd302d474536c50254bb8443a3b4b2d9d2b011e0a90051c2a225214a1f741d781c011e0a6804b0299012c0a580c50086828d3e07) (_C 22 6 (_V 19 0x4a40b5422102d4984423436b41312b01f00a9008842a22320461e01220a75507007c029a01ba0a640c8029801ba0a5ab85414500dd0287) (_C 28 1 (_V 9 0x85602550143013a012e012a0124011d0413) (_C 3 8 (_V 19 0x54c2d77455a6440743037d0ab4e8aa9c91b4881c803878e874cc6e9c6b8064cc6005d0297e01601146d0d) (_C 6 18 (_V 18 0x6e82d8014e0b5406002c4074301770b069ca804502a46d2207200e1e3a1da01b01140a68cc6004b029501146d0d6d06) (_C 20 1 (_C 19 6 (_C 25 3 (_V 8 0x45b025a01580157012f012b011c010d) (_C 28 2 (_J 73 (_V 8 0x25504490143013a012e012a0124011d) (_J 73 (_V 17 0x6d51a04b06100b2410702c401770b05b8e698e005342a8014d0a8db48ab480072029ea01bda18181501146d0d) (_J 73 (_V 21 0x4a402dc08840b6c25202c9984402750b0dad0409482ba02210aa811082a402210a888c8118780dd029d541c01f00a6806e8299ce1801ba0a5ab85414500dd0287) (_V 22 0x51c0b6c07902da225701700b3005c02c971435c3af22f4b2d292b02100a90051c2a215202a1e027a0a76687006d029a012c0a6409d8298012c0a580c5009e8287)))) (_V 20 0x1fe02dc15a00b64f53d992c04e82c1010c0ae414e005682b479287923da22132001320a79986db4676861b45808500ff0292da0d))) (_V 22 0x3e00b687e002d905480b5a512eb914047c2c101f80ad2a4a2a48c051c2a215202a1e051d941ba619a61601920a540c500a9029201470a34141c07c0280)) (_V 19 0x6800b64a90cc904c49408b02a4028e0a88a8815078057029d2a1c022c0a6807d429901320a6007d4296f8150614028e0a3405702876802))))))) (_V 21 0x6653805280503a43c341402a87246d223a20741e6d1d061b871a2d192d16a51501146d0d330a40092d07)) (_V 20 0x4c521a500743092d0d2a54246d2207200e1e3a1d061b541a6019331860160c1501146d0d26082d07)) (_V 18 0x23b0b467111c10c043c2c1313a623903730a900f542a23f20e01e701c03420a680c20299019a0a600c2029601120a5424500f5428d)))))) (_J 67 (_C 19 6 (_C 25 3 (_C 22 6 (_V 14 0x44f0a4d0644052f072d022b0324021c031a01190518031701160207) (_V 20 0x1d13c05b02ce744d074c64443a2f192d212b86246d2207200e1e3a1d281c861a6419121864160114c80d)) (_C 23 1 (_C 20 1 (_J 74 (_C 19 5 (_C 25 4 (_V 14 0x8520a510644052f072d022b0324021c031a0119031803170116020d) (_C 28 2 (_V 21 0x4a402d308840b4809d42cc98446b4102520ae808842aa04420a9008842a22320461e03740a75507007c029a01ba0a67386006e8296ae15051409480a4c0dd0287) (_V 22 0x29102d303680b48ad802d0021f0b04043c2b9b33802b60ad368ab04a3048f688b04800a4429e661dda1b3319014e0a600c5ccc58085014882926607))) (_V 20 0x3e00b447e002d002a40b385532b92807342c101f80ad2a4a8051c2a215202a1eae1d941ba619a61601920a540c527836b81c07c0280)) (_J 74 (_C 19 5 (_C 25 4 (_V 14 0x8520a51034a0644052f072d022b0324021c0119031803170116020d) (_V 21 0x8840b480d802d116000b408d300a782ca050f0b07550005802b401b00abc08842aa029e0a9008842a22320461e01220a7407f829b911903260a62445814500488287)) (_V 21 0x19c0b4427002d0d44e154cae4ae5419c34352aae2401470a885480a87ab874806f8067805b90540c50044828dae07ce00)) (_J 74 (_V 5 0x24d014a0244012f0118) (_J 74 (_C 19 5 (_C 28 2 (_V 13 0x8520251014c014a0244013a012f0224011d011c011a04130107) (_V 21 0x4b80b48c1442a002d0064ca64a01770b0404b02b9a834182f012801236d220720013a0a78e47418713060045009702926d0d3907)) (_V 19 0x2260b4429802d0074ca74ae0459741a63401246d2207200e1e3a1d071c011a012c0a540451b434e81c044c280)) (_J 74 (_C 22 8 (_V 19 0x3000b440dd02cf01b40b381d3006e82ca01800b1005dc2c101130aac04502a46d2207200e1e3a1d011a0a70045029aa018012c0a54045006e8287) (_C 15 4 (_V 8 0x4520251014c013a012e012a0124011d) (_C 19 5 (_C 25 4 (_V 11 0x4540253024f014a0244012f012b0124011c011a010d) (_C 28 2 (_V 21 0x4a402d508840b5009d42cc98446b4102520ae808842aa04420a9008842a22320461e03740a75507007c029a01ba0a67386006e8296ae15051409480a4c0dd0287) (_V 22 0x29102d503680b50ad802d0021f0b04043c2b9b33802b60ad368ab04a3048f688b04800a4429e661dda1b3319014e0a600c5ccc58085014882926607))) (_C 23 0 (_V 20 0x5382d402260b4c29802d0074ca74ae0459741a63401246d2207200e1e3a1d071c011a012c0a540451b434e81c044c280) (_V 23 0xa382d4022c0b4d514804c82d11f800b4006802ce194101f80ad004042aa1528152301470a885480a87a6474040429b01130a64044c2964b150314df0d01470a200458280))))) (_C 24 (-6) (_C 28 2 (_J 73 (_V 9 0x14c014b05490144013a012e012a01290124) (_J 73 (_V 4 0x252014901440113) (_J 73 (_V 22 0x3c802d27451051c0b3806fc2cc07900b26e110e8ec07902ba4b2d01470aa80c082a401470a889485287c096029d781c011e0a6804b02993618012c0a580c500960287) (_V 23 0xee5102560b3c06d02ce01c00b24311007002c3773b703a192d01530aac04cc2a46d227021e01f01f30a74054c29cc31a6419a71864160114012b0a2407cc287)))) (_V 22 0x52202d256c00b401b402ce02750b2811102c1056c0ad006d02aa02910aa006082a301b40a880a442a005220a7b307406d029b010f0a6998640a702986616037e0a5410502910292cc07)) (_V 19 0xc05101340b3c06d02ce674c01770b05b4aad091b4899c83387a6874186ed069006004b02950114600a9a099a07))))))) (_V 10 0x6050124d0140092f052d0524051a071805170602)) (_V 21 0xa302cf01b40b3806002cd074cc02f029d0ab5b4a95091b4881c803878e875986d506b0064058029801140a5f0058045005182883a07))) (_C 25 2 (_V 21 0x3800b3a312c04902c46b41542b8c29232801cd0a9008842a22320461e731d541c01f00a6806e8299421801ba0a5ab85414500c0428d7307) (_C 20 1 (_V 20 0x1f800b3c0a902ce03e00b345532b914047c2c101f80ad2a4a8051c2a215202a1eae1d941ba619a61601920a540c527836b81c07c0280) (_V 19 0x6800b3ca930c904c49408b02a4028e0a88a8815078057029d2a1c022c0a6807d429901320a6007d4296f8150614028e0a3405702876802)))) (_C 4 10 (_V 7 0x34d0244052d01250124011a0117) (_C 20 1 (_C 19 6 (_C 28 2 (_J 73 (_V 8 0x54901440143013a012e012a01290124) (_J 73 (_V 18 0x664c04760b240c702c4fd4101490ae414e1e4a1e48f68884c8005bc29e661b6d19da183d176d160214da0d) (_J 73 (_C 0 0 (_C 22 7 (_V 14 0x45203510a4f0644052f042d022b0324021c031a0119051801160207) (_C 25 3 (_V 15 0x1453065203510a4f0644052f042d022b0324021c031a01190116050d0306) (_C 3 9 (_V 17 0x13a2900f502661003d3027bf00f485a00a03d1088e870f107a56a83ad03a4080ea81c981828603a40266100e8804f7e039d03a4080e6c18286039a09d1480e640e38a039809d1480e582260294) (_C 22 8 (_V 17 0x755580f5413a2903d40998400f4c50b0403ce08af760f04050b043b401449c0eac1c980485d03a40266100e8804f7e039d01449c0e700485d039a038e280e601bcec039508980a5013a290387) (_C 19 5 (_C 22 9 (_V 14 0x4570a5603510644052f042d022b0324021c031a0119051801160207) (_C 25 4 (_V 7 0x45802570256014d012f010d0106) (_C 8 0 (_V 16 0xf1cc03d90998400f6009efc03d7b140900f382745203cd08af760f042c50243b403a4080ea81c980f1cc03a30266100e8804f7e039d03a4080e6c0e38a039806f3b00e542260294) (_V 8 0x5591256055106440140092f05240718)))) (_C 3 10 (_V 18 0x58a0483d7111d0e0f5813df803d51330800f4c4d52ec3d10172370eb86bc4e03ad0748100ea838980e16a43a404cc200e8809efc039d0748100e6c0e16a439a0b14090e642c502439611300a50223a1c380) (_V 16 0xd76e03d704cc200f58e16a403ce013df80f141b93783c10385a90ed01c980998403a2013df80e748ca029923280a581a28e039508980a5009984038d013df80e1c099840380))))))) (_C 19 5 (_C 25 4 (_V 14 0x8530a520644052f072d022b0324021c031a0119031803170116020d) (_V 21 0x220a4203d376dbbc0f4406514f404d00a1ffe0f3728a7a03c99782020f04076a0c3c0328a7a0ee88829083aa095c0a98ca29e83a4220a420e88ca29e83a16514f40e7ce3a87839d220a420e6c71d43c3990775600e6071d43c39604452a0e50e3a878387)) (_C 22 6 (_V 14 0x4530a4f0644052f072d022b0324021c031a01190518031701160207) (_C 25 3 (_C 24 (-4) (_V 19 0x2a5504240b5004c82d30c51b64fea44153b5b2f3b2d702b015c0a90051c2a2991d701c015c0a6804a029901280a580c50094028d) (_V 18 0x16120b5470802d3238c0b445e882cf2c1b0b042f442af0e100aa808981db02a4039d0a8829cc29d0e100a6c1db029a04fb0a6384500e7428d0b090a280e74286)) (_V 18 0x35db803d4151fd00f482616003d1a90fb00f380ee7a03c50737ba0f042a43ec3b4035db80ea854981cc8c03a203b9e80e740d76e039b03c7300e640f1cc039619c80a500f51e038d03b9e80e1c2a3fa0380))))) (_C 27 (-3) (_V 21 0x190cb20f4419fd203cf046c850f2c0c0e483c10c86590ef40cfe903af046c850eac2067503a90206750ea1b49804b3843a30266100e8413308039f01dd580e77665029aeeac0a64173b44398eeac0a580a9d303952e180a50077560387) (_V 21 0x2107780f4419fd203cf0f21700f24173b443c401624c0f0c0c0e483c103c85c0ee80cfe903af01624c0ea9b4981287c03a40266100e8413308039f01dd580e77665029aeeac0a67bab029602a74c0e54b8602941083bc0e40077560387))))) (_V 20 0x1fe02d015a00b38f535993004e82c1010c0ae414e005682b479287923da22132001320a79986db4676861b45808500ff0292da0d)) (_C 25 2 (_V 20 0x54c0b43fd30691406002c4e84351416b2be8293a2801b60a9008842a22320461e541c01f00a6806e829901ba0a5ab85414500dd028d) (_V 23 0xb900b404d802cf98400b380ee82c5544305470b0426102b403380aa950a454a0548c198c2a26920d21e02fd0a740b9029b033e0a640cf829607da0a543c500dfc28d02fd0a1c26c0280))) (_V 16 0x3da5403ce0159620f04549adcd02a505c3c80e901cc8c03a203b9e80e74170f2039a05760c0e640de12039805760c0e580f06e039519c80a501cc8c038d03b9e80e1fda54282))))) (_J 65 (_V 3 0x14501410118) (_J 67 (_C 3 9 (_V 18 0x314e6d4b32440743512d6d246d2207200e1e3a1d071c6c19331818176c1601146d0d3a07) (_C 23 (-1) (_V 18 0x3ea0b3c04582cb3444154301130a9404582a401470a885480a87ab87454726460645c0a28295031401470a3407d4289ae07) (_C 4 10 (_V 17 0x13f82d0014e0b3809682cb02980b10390ccd0009d82ad01590a9409682a4da220e201c1e741d0e1c0214da0d7407) (_C 0 0 (_C 19 5 (_V 8 0x12520551054b06440140092f05240718) (_C 25 3 (_C 22 6 (_V 19 0x1895007c02cb98442343312b01f00a9008842a22320461e01220a75507006e8299ff186b1701ba0a580464295051402210a34054c287) (_V 19 0x9102d4054c0b4c07c02cb544598442343312b01f00a9008842a22320461e01220a75507006e8299171701ba0a5b145414500dd028d)) (_C 20 1 (_J 66 (_V 21 0x9c00b53514c06702d2ae4b1543e5429c34352aae2401470a885480a87ab874806f8067805b90540c50044828dae07ce00) (_J 66 (_V 3 0x14201170115) (_C 22 9 (_C 19 6 (_C 2 0 (_V 21 0x1030b62255451802d401b40b4c09482d207434f4101460ad1b4a93c8db4881c803878e875986c7464745b54540450e81c04a4280) (_C 25 4 (_V 14 0x85904580a570351034b0644052f022b0324021c011903180116020d) (_V 20 0x3680b6406d02d66252a94b524502440e43a924da220e201c1e741d0e1ca71901610a629c598c54085005382873100))) (_V 21 0x2520b5c51802d401b40b4e25141d0d3d0405182b46d2a4f236d2207200e1e3a1d661b1d197a171d16014f0a540450e81c04a4280)) (_V 20 0x5382d610551f400b500dd02d201770b141d0e990407d02b4a72aa6236d2207200e1e3a1da01b012c0a540451b435b41806e8280)))) (_V 19 0x1a002d4022c0b2ca90cc49408b02a4028e0a88a8815078057029d2a1c01f50a6404c8298321701f50a5804a82950614028e0a3405702876802)))) (_C 20 1 (_V 18 0x29802d202a30b45b1429d38052c1d0e98d00491b4881c803878e8741c70cc6005dc29701146d0d3a07) (_V 19 0x1a002d2012a0b4408b02cb2a433125022c0a900a382a22a20541e015c0a74a87007d429901320a60c85c07d42960614028e0a3405702876802)))))) (_J 67 (_C 28 1 (_V 22 0xdc20b3806342cd01390b3007c02cb6b4501d10b1005a82ba01390aa804e42a9035a0a9008842a22320461e01530a75507006e829901ba0a5ab85414501b8429302210a34054c287) (_C 3 9 (_V 18 0x314f074d6d4b3244512d6d246d2207200e1e3a1d071c6c19331818176c1601146d0d3a07) (_C 5 0 (_C 19 5 (_V 18 0x6300b440d2c2d0a74f074d012d0b2c06c82c403180abc0ce42ad012c0a9404b42a46d2207200e1e3a1d071c01146d0d3a07) (_V 19 0x625187500e4da94b52450244a924da220e201c1e741d0e1ca719a71663150214da0d74073100)) (_C 19 7 (_C 2 0 (_C 19 6 (_C 25 3 (_V 11 0x4540453014f014b0244022f012b0124011c0118010d) (_C 22 8 (_V 19 0x4a40b5422102d46b52234d01f00b2e6110c4ac07c02a402210a888c811878048829d541c01ba0a640c8029801ba0a5ab85414500dd0287) (_C 25 4 (_V 19 0x15302d602440b55ad4951408d3407c02cb9844312b01f00a9008842a22320461e01220a75507006e829901ba0a5ab85414500dd028d) (_C 20 1 (_V 20 0x20002d701b40b58040c2d2074d564b214080346d2a56246d2207200e1e3a1d661b1d195e181d16301501143a07) (_V 10 0x60571253054b0140092f052d0524071805170602))))) (_V 19 0x32532b52014f074d544b54246d2207200e1e3a1d071c53191a185316331501146d0d3a071900)) (_C 19 6 (_C 25 4 (_V 14 0x8540a530752034b0644052f022b0324021c0119031803170116020d) (_C 20 1 (_V 20 0x8000b5406d02d48952074d144b80346d2a632514246d2207200e1e3a1d661b1d19a0181d16721501143a07) (_V 10 0x205506530552014b032f01250124031801170202))) (_C 20 1 (_C 22 6 (_V 14 0x45507520a51034b0644052f022b0324021c01190518031701160207) (_V 21 0x3a15456802d402a60b4c3937b514150405682b4742a0523da220e201c1e741d661b6d194d176d16015e0a5408536834054c280)) (_V 10 0x205405520651014b032f01250124031801170202)))) (_V 21 0x2614421385137f12c04a3ec90051c2a215202a1ead1d141cfa194e187d17fa1601130a540c501048051c28dad074c00))))) (_C 23 (-1) (_V 15 0x15d8300f38170f203cb0159620f17da542c41526062d400e94170f203a40732300e880ee7a039d04d1aa0e603ab74039519c80a501cc8c038d0aec180e240ee7a0387) (_C 19 5 (_C 0 0 (_V 8 0x550124f054b06440140092f05240718) (_C 5 0 (_V 9 0x351064f014b0244032f052d012501240117) (_C 19 4 (_V 9 0x1252054b06440140092f052d052407180517) (_C 20 1 (_C 25 4 (_V 14 0x8540a4f034b0644052f072d022b0324021c0119031803170116020d) (_V 19 0x998400f51d688403d30d6cb80f480ca0d03d10b4a420f4007a8f03c1075a210ed00998403aa072601ea3c0e8c0998403a2013df80e7409984039b9efc0a6418ce183979efc0a582260294013df80e1c1ad970380)) (_V 10 0x6053124f054b0140092f052d0524071805170602))))) (_C 20 1 (_C 22 9 (_C 25 4 (_C 0 0 (_C 23 0 (_V 21 0x45102d416080b4815902cb047c0b141e702c41c4305660aac70a41ca015742a402210a888c81187bfc74160829c02d70a5c22cc295051407a30a342288289ff07) (_C 28 2 (_J 73 (_V 8 0x54901440143013a012e012a01290124) (_J 73 (_V 18 0x1993411d82c9f845031c0b101504054c2b974287923da220e20016f0a79986db464074829842176d160214da0d) (_J 73 (_C 24 (-7) (_V 14 0x25608550454035304490141013b013a042d0121021f011901160208) (_C 27 (-1) (_C 24 (-6) (_V 21 0xc580c5706540c531452024f064c0341063d063b102d0b2b032306210c1f051c04190416050d03080100) (_C 18 (-3) (_C 23 2 (_C 28 1 (_V 9 0xa5b054901440143013a012e012a01290124) (_C 25 3 (_V 20 0x15302dc09100b6ffd3407c02cb984401530aac04882a8ce2402210a888c811879507006e8299ce186b1701ba0a580464295051404880a480dd028d) (_C 2 0 (_V 22 0x11942dd07800b7039e02db995903740b609a002d001820b2c09a02b401e00aa8073c2a84d2301e00a88073c2a0039e0a7a6474078029b028e0a600e102950314073c0a4806e828a9907) (_V 16 0x45d0c5c03590a540353405002410434032a02230322031b0119031801160508)))) (_V 22 0x4682da0f53334d8e4b3443462d342a34290d288124da220e201c1e331d331bcd197318cd160214da0d8d083307)) (_V 21 0x22102d9044c0b50793c1b6c2cb01060b11c10dc0a9c0a470a01afc2a48c2001180a780ff029d07530a64102429807530a5805dc295141402260a200ff02870f00))) (_V 23 0xe2571c5602e00b55992c05c02c93745794471435c3a712ac2246d2215202a1e331d501950163c15011471106d0d0e0a3307))) (_J 66 (_C 25 3 (_V 21 0x5402d601f00b2ed110710dad08e0ac70a41ca007a42a402210a888c81187bfc75507006e8299b21801ba0a5ab854145009d428dff07) (_V 23 0x21077803d60444445013418d5d003cf1941a00f306506803c97d0ed60f083cbae03c10650680ee91111143b407c5d80ea817ec2a608de500e8c841de03a21f92080e84fc904039f29a4f00e74841de039b14d2780e645349e039668fee80e540b540039429a4f00e1cc6ae80380)) (_J 66 (_V 3 0x14201170115) (_C 27 (-3) (_V 10 0xa571050014c053d0134012b0429012801230118) (_V 9 0xa570156044901440143013a012a01240510))))))) (_V 22 0x7400b57e9500bd02d2244fcc4d01500b2ef4afa0a1a09006d02a21c20381e0f1b01770a67946005dc2964b15041403a00a4809c428d7d081200))) (_V 17 0x2e50a0f4c09fc403d0016e680f3c06bb703cb27f10ad01c9806bb703a40266100e8804f7e039d01d2040e65c3902980167660e5c07481039608980a5009984038d013df80e1edcd0280)) (_V 22 0x22102d2047a0b4404602cf019c0b2c3110710c70a41ca006542a402210a888c81187bfc7470700678299029b0a636c5c067829601dd0a5414500cf02878c00)) (_V 22 0x11df00f446cdfc03d00304580f3c0552a03c55843945c0b0406cdfc3b48f500aa960a458a0049a51c82a35e6a0a89b8837078c23829d8ef80a6c0442a0395014a0a5179a828d5e6a0a180608b0380)) (_V 16 0x3da5403d005c3c80f2c549adcd02a505c3c80e901cc8c03a203b9e80e7415d8303990378480e6005658839705760c0e58146c6839519c80a501cc8c038d03b9e80e1fda54282)))))))) 75 ⟨⟨⟨⟨⟨⟨dq0Lo,dq0Hi⟩,⟨dq1Lo,⟨dq1Hi,dq2Lo⟩⟩⟩,⟨⟨dq2Hi,⟨dq3Lo,dq3Hi⟩⟩,⟨dq4Lo,⟨dq4Hi,dq5Lo⟩⟩⟩⟩,⟨⟨⟨dq5Hi,⟨dq6Lo,dq6Hi⟩⟩,⟨dq7Lo,⟨dq7Hi,dq8Lo⟩⟩⟩,⟨⟨dq8Hi,⟨dq9Lo,dq9Hi⟩⟩,⟨badv,⟨iiv,bnv⟩⟩⟩⟩⟩,⟨⟨⟨⟨ivv,⟨euv,sov⟩⟩,⟨anv,⟨ordv.1,ordv.2⟩⟩⟩,⟨⟨lov,⟨rtv.1,rtv.2⟩⟩,⟨factorv.1,⟨factorv.2,twv⟩⟩⟩⟩,⟨⟨⟨high0v.1,⟨high0v.2,high1v⟩⟩,⟨oldv,⟨xxv,yn₁v⟩⟩⟩,⟨⟨qlov,⟨zzv.1,zzv.2⟩⟩,⟨biv,⟨vnv,env⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨erv.1,erv.2⟩,⟨rnv,⟨kiv,znv⟩⟩⟩,⟨⟨gdv.1,⟨gdv.2,zdv.1⟩⟩,⟨zdv.2,⟨mlv,tlv⟩⟩⟩⟩,⟨⟨⟨yn₀v,⟨parv.1,parv.2⟩⟩,⟨qhv.1,⟨qhv.2,gev⟩⟩⟩,⟨⟨high2v,⟨high3v,vev⟩⟩,⟨qrelX,⟨geX,veX⟩⟩⟩⟩⟩,⟨⟨⟨⟨msX,⟨maX,nwX⟩⟩,⟨qoddX,⟨specialX,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uBRs76 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4≤j) (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw: -((e+u)%4)≤feeY) (nw:u=0 → 4*((e+n)/4)≤e+feeY) :
 0≤300*i-375*v+160*k+123*r-58*e-13*w-154*g+51*D-7*m+109*feeY:=by
 have old:=uBRs ft hj mid ml tl rt xx yn₀ yn₁ factor special par pay tw nw
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·by_contra! bad
  have dd : -1≤D:=by clear * - lo; omega
  have fy : -3≤feeY:=by clear * - tw; omega
  have mm : m≤2*r+1:=by clear * - rt xx factor an yn₁; omega
  have rr : r≤8:=by clear * - bad dd fy mm wi ki iv ii vn en eu g0; omega
  have kb : k≤5:=by clear * - bad dd fy mm wi iv ii vn en eu g0 rn; omega
  have kL : -1≤k:=by clear * - ki ii iv vn; omega
  have wb : -5≤w:=by clear * - kb zero; by_cases hw:w<0 <;> omega
  have wU : w≤9:=by clear * - wi rr ii vn iv; omega
  have remU : u%2=(k-r+w)%2:=by clear * - ord zd; omega
  have remY : (e+u)%4=(e+k-r+w)%4:=by clear * - ord zd; omega
  rw[remU] at lo
  rw[remY] at tw
  have val :
      (D+k-r+w=a-w-r+4*xx0-e-yn) ∨
      (D+k-r+w≤a-w-r+4*xx0-e-yn ∧ (D+k-r+w)%2=0) ∨
      (a-w-r+4*xx0-e-yn≤D+k-r+w ∧ (a-w-r+4*xx0-e-yn)%2=0):=by
    rw[g0] at qrel
    rcases qrel with ⟨a1,a2⟩|⟨a1,a2⟩|⟨a1,a2⟩
    ·left;clear * - a1 ord;omega
    ·right;left;clear * - a1 a2 ord qh zd;omega
    ·right;right;clear * - a1 a2 ord qh zd;omega
  have cond : i=0 ∧ v=0 ∨ i=1 ∧ v=0 ∨ i=0 ∧ v=1:=by clear * - ii vn iv;omega
  have mv : v=1 → k=1-2*w ∨ 2+r-2*w≤2*k:=mt g0
  have zr : ¬ (r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have ms : a-2*w≤k ∨ r-2*w≤2*k:=by simpa [g0] using ms
  clear * - bad rr kb kL wb wU val cond mv zr ms lo tw er en eu g0 rn wi zero z3 zl bi bn ki so an ml tl rt xx yn₀ yn₁ factor par old
  rcases cond with ⟨hi,hv⟩ | ⟨hi,hv⟩ | ⟨hi,hv⟩ <;>
    interval_cases r <;> first | (clear val zl; omega) | (clear val; omega) | omega | (interval_cases w <;> first | omega | (interval_cases k <;> omega))
 ·exact highPay_far ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve far
 ·exact highPay_near ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve near
 ·exact highPay_high ml tl rt xx yn₀ yn₁ factor special par tw nw old an zn lo ii bi bn vn iv en eu er rn ki so gd zd ms mt mz ma ord qh qlo qodd qrel ge zz ve high

end
set_option maxHeartbeats 9200000 in
theorem high_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j4:4≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let J₃:=J^(2^(j-3))
 let e₃:=e^(2^(j-3))
 have gp:A.secondG B=J₃^(2^3):=by
  rw[gPow];unfold J₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 have dp:B.den=e₃^(2^3):=by
  rw[dPow];unfold e₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ P.roots.toFinset
 have ac:=account data input j J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  ucj _ _
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  left;apply Bill.hPayNon73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)≤0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤10009*(i)-1408*(uem D x)-8131*(v)+3162*(k)+2835*(t)-1142*(y)-1083*(w)-3021*(g)+3158*(d)+737*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e₃ dp hf pr dlog N.middle le_rfl
   have mm:=uA8z data input x
   rw[ai] at mm
   have vm:kind.threeCredit=1 → N.leading=1 ∧ 2≤N.middle:=by
    intro he
    have hk:kind=.three:=by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   have res:=R75x131 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp fee.1 fee.2 mm vm
   simpa only [sub_eq_add_neg,neg_mul] using res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 ·left;apply Bill.hPayNo73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤800*(i)-1452*(v)+400*(k)+800*(t)-400*(y)-775*(g)+400*(d):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).1 bc
   have res:=uBRq ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd]
 by_cases zero:twist a P=0
 ·have tw (x:L):(ord x (ext (A.terminalY B))+ord x f)%4≤1:=by
   rw[ey];exact (tw_local yn fn x a).1 zero
  obtain jh|jh|jh : j=4∨j=5∨6≤j:=by omega
  ·subst j
   let G:=ext (planeMap (A.secondG B))
   let h:ℤ:=16
   have charges (x:L):
      0≤uf0 4 J x∧ord x G-h≤uf0 4 J x∧
      (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact t.2.2.2
   have aux (x:L) :
     (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
     (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 4 J x) := by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
   have hdv16:16∣h:=by decide
   have hb:16≤h:=by decide
   have pt (x:L):=uBSt (hp x) (by decide) (uqy data input x (hp x)) (tw x)
     (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (by rfl)
   left;apply ac.uAQJ dn
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  ·subst j
   exact uCDD data input J e Jn en gPow dPow df₂ f df hf dlog bc tw
  left;exact uD2G data input j J e Jn en gPow dPow df₂ jh f df hf tw
 ·left;apply Bill.hPayYes73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤300*(i)-375*(v)+160*(k)+123*(t)-58*(y)-13*(w)-154*(g)+51*(d)-7*(ord x l)+109*(twcost a P x):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have res:=uBRs76 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
      (show -((ord x (ext (A.terminalY B))+ord x f)%4)≤twcost a P x by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
      (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero)
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have yg:(∑x∈S₀,twcost a P x)≤0:=tw_sum a P S₀ (by dsimp only[S₀];intro x hx;simp[hx])
  have hh:=Int.cast_le (R:=ℚ).mpr yg
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
end
section
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem hasseDegreeAux (M J Ep source:F[X]) (j i:ℕ)
  (hlin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)
  (hloc:J ^ (2 ^ (j+2))=M*Ep ^ (2 ^ (j+2))+source)
  (lead:(2 ^ (j+2))*Ep.natDegree≤source.natDegree) :
  4*(2 ^ j*(hasseD i J Ep).natDegree)≤4*(2 ^ j*Ep.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ; rw[pow_add]; ring
 have hid:=uAAy M J Ep source (j+2) i hloc
 change (hasseD i J Ep) ^ ℓ=_ at hid
 have hdeg_lhs:((hasseD i J Ep) ^ ℓ).natDegree=ℓ*(hasseD i J Ep).natDegree :=
  natDegree_pow _ _
 have hdeg1:(Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  calc
   (Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (Ep ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*Ep.natDegree+source.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left (ufC.natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i Ep) ^ ℓ*source).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i Ep) ^ ℓ*source).natDegree
    ≤ ((hasseDeriv i Ep) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i Ep).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*Ep.natDegree+source.natDegree :=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le i Ep)) _
 have hdeg_sum :
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree ≤
    ℓ*Ep.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) Ep) ^ ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) Ep).natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_right hM0 _
   _≤ℓ*Ep.natDegree:=by
     rw[zero_add]; exact Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le _ Ep)
 have hdeg3 :
   (Ep ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree ≤
    2*(ℓ*Ep.natDegree):=by
  calc
   _≤(Ep ^ ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree :=
     natDegree_mul_le
   _≤ℓ*Ep.natDegree+ℓ*Ep.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*Ep.natDegree):=by ring
 have htot:((hasseD i J Ep) ^ ℓ).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  change ℓ*Ep.natDegree≤source.natDegree at lead
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (Ep ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i Ep) ^ ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2 ^ j*(hasseD i J Ep).natDegree)=4*2 ^ j*(hasseD i J Ep).natDegree:=by ring
 have hl2:4*(2 ^ j*Ep.natDegree)=4*2 ^ j*Ep.natDegree:=by ring
 omega
private theorem hasseDegreeBound (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (i:ℕ) :
  4*(2 ^ j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add]; rfl
 have hloc:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin:∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hden:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 have Ybound:=uAZZ (C A.eta) B.num B.den (natDegree_C _) B.den_ne
 have lead:4*B.den.natDegree≤Y₁.natDegree:=
  (Nat.mul_le_mul_left 4 (le_max_right _ _)).trans Ybound
 rw[hden,← sd] at lead ⊢
 apply hasseDegreeAux Ndom J e source j i hlin hloc
 rw[hpowEq, mul_comm (2 ^ j) 4, mul_assoc]
 exact lead
private theorem thirdHasseBound (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (root:EL) (rn:root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (sites:Finset L)
  (hR_sub:terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
  (hroot_sub:terminalSupport root ⊆ sites) :
  4*((2 ^ j:ℕ):ℤ) *
   (∑ x∈sites,(ord x (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
    |ord x root|)) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJn:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hrel:=utr root rn
 obtain ⟨hPn,hQn,hcop,hord,_,_,_⟩:=hrel
 have hP_sub:P.roots.toFinset ⊆ sites:=Finset.subset_union_left.trans hroot_sub
 have hQ_sub:Q.roots.toFinset ⊆ sites:=Finset.subset_union_right.trans hroot_sub
 have hsum:=uCNW JL eL P Q hJn hPn hQn hcop hRn sites hR_sub hP_sub hQ_sub
 have hcongr:(∑ x∈sites,(ord x (hasseR JL eL P Q) - |ord x root|)) =
   ∑ x∈sites,(ord x (hasseR JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[hord x]
 rw[hcongr]
 have hcap1:=hasseDegreeBound A B j J e gd ed 1
 have hcap2:=hasseDegreeBound A B j J e gd ed 2
 have hd1:(hasseD 1 JL eL).natDegree=(hasseD 1 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 have hd2:(hasseD 2 JL eL).natDegree=(hasseD 2 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 rw[hd1,hd2] at hsum
 have h4H:(0:ℤ)≤4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hsum h4H
 have hmax:4*((2 ^ j:ℕ):ℤ) *
   max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc]; exact_mod_cast hcap2
  ·rw[max_eq_left h,mul_assoc]; exact_mod_cast hcap1
 exact hmul.trans hmax

end

set_option maxHeartbeats 4500000 in
theorem third_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^1)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=((((basicSites A B ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)).roots.toFinset) ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤2 by decide)
  (log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 have dz:=denSum74 A B r S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 by_cases mz:m=0
 ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
      (div:ord x f%4=0):2≤ord x (rationalDerivative f/f):=by
   obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
   obtain ⟨wn,wo⟩:=lr df
   have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
   have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
   rw[wo,ofr]
   rw[ofr] at div
   exact ufC.uCEE x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
    pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
  rcases uBT4 input J e Jn en gPow dPow df₂ S with high|fee
  ·have nn (x:L):0≤u4H D x:=by unfold u4H;split <;> decide
   have evD (x:L) (zero:ord x f=0):ord x (rationalDerivative f / f)%2=0:=by
    have nn:rationalOdd f≠0:=by
     intro z
     apply df
     rw[rationalDerivative,z,zero_pow (by decide)]
    rw[ord_div x df fn,zero,sub_zero,rationalDerivative,ord_pow x nn]
    norm_num
    <;>omega
   have pt (x:L):=uCHL (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz) (evD x) (rise x) (nn x) (uACD data input x)
   have kap:=ac.ik
   have rr:terminalCoordinates A B r 10+6≤2*terminalCoordinates A B r 1 ∨ 2*terminalCoordinates A B r 1≤terminalCoordinates A B r 10+4:=by
    rw[←kap]
    change _≤2*(((D.W_F:ℤ)-5242874:ℤ):ℚ) ∨ 2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)≤_
    exact_mod_cast (show 2*(∑x∈S,ord x (ext A.terminalK))+6≤2*((D.W_F:ℤ)-5242874) ∨ 2*((D.W_F:ℤ)-5242874)≤2*(∑x∈S,ord x (ext A.terminalK))+4 by omega)
   apply ac.uAQF dn ⟨high,rr⟩ (uAsh (A:=A) (B:=B) (r:=r) S)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  ·have pt (x:L):=uCHM (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2≤ord x (rationalDerivative f/f) ∧ (4≤ord x (f+1) → 6≤ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) eh gh).2 nn
    clear * - a0;omega
   have jy:=(uDCN input J e Jn en gPow dPow S).1
   have alt:((0≤12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*yDegree (terminalCoordinates A B r) ∧ 0≤12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*((2097152+33*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96))):=by
    apply ac.pz3 dn dz jy fee
    have pt (x:L):=xz374 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   apply ac.uAQG alt dn fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 have cp:=thirdHasseBound A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
    2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
     -1≤ord x m-|ord x f|:=by
  obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
  have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
  rw[ofr] at hu ⊢
  exact ufC.uCNX x
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
 rcases uCAS75 input J e Jn en gPow dPow S with ⟨high,h75⟩|fee
 ·have pt (x:L):=uCHJ (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3hi63 dn ym high h75
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·obtain ⟨dFee,cFee⟩:=uDCN input J e Jn en gPow dPow S
  have pt (x:L):=uCHK (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  have alt:((0≤287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*yDegree (terminalCoordinates A B r)+35*0 ∧ 0≤287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+35*0 ∧ 0≤(1000009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-240617)*((terminalCoordinates A B r) 5)+(-711393)*((terminalCoordinates A B r) 6)+(341864)*((terminalCoordinates A B r) 10/2)+(257976)*(uDegree (terminalCoordinates A B r))+(-176328)*(yDegree (terminalCoordinates A B r))+(-169881)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-200290)*(qDegree (terminalCoordinates A B r))+(106962)*(0)+(54635)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(204005)*((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ))+(192951)*((2*((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)+yDegree (terminalCoordinates A B r))/32)+(41946)*(0)) ∨ (0≤10009*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-2284)*(terminalCoordinates A B r) 5+(-7241)*(terminalCoordinates A B r) 6+2794*((terminalCoordinates A B r) 10/2)+3303*uDegree (terminalCoordinates A B r)+(-4907)*yDegree (terminalCoordinates A B r)+(-2284)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-1622)*qDegree (terminalCoordinates A B r)+1096*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6537*yDegree (terminalCoordinates A B r)+2807*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32))):=by
   rcases inverse74 A B f df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
   ·right
    apply ac.pu3b dn ym dFee
    have pt (x:L):=R75x171 (hp x) (uBOC data input x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·left
    refine ⟨?_,?_,?_⟩
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).1
     have pt (x:L):=xu3a74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).2
     have pt (x:L):=xu3a74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    have vm (x:L):udQ D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
     obtain ⟨kind,atx⟩:=ujT D input.cap x
     obtain ⟨m0,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
     rw[atx.site_values.2.2]
     intro he
     exact pr.three_leading (by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢)
    apply ac.pu3a75 dn dz ym dFee fee tcap
    have pt (x:L):=R75x167 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uBN3 (hp x) (u26 data input x)) (vm x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  apply ac.u3lo63 alt dn ym fee dFee cFee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) :
  (Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r) ∨
    (4≤j∧∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j≤1
 ·left;exact .inl (small_all data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left;left
  by_cases z:rationalDerivative (rho data)=0
  ·exact small_all data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(uh9 _).mp z⟩)
  exact sum_f2 data input J e Jn en gPow dPow df₂ _ z (by simp)
 have j3:3≤j:=by omega
 rcases uDHu data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left;left
  by_cases der:rationalDerivative f=0
  ·obtain ⟨g,hg⟩:=(uh9 _).mp der
   exact sum_d8 data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,←pow_mul])
  exact sum_e8 data input J e Jn en gPow dPow df₂ f der hf
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;left;exact sum_f3 data input J e Jn en gPow dPow df₂ f fd hf
  exact high_all data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact sum_ll data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 left;exact third_all data input J e Jn en gPow dPow df₂ f fd hf
