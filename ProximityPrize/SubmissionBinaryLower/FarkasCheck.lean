import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option linter.all false
/-! Reflexive Farkas certificates for linear integer arithmetic (speed only).

A `linarith only [h₁, …, hₙ]` leaf over `ℤ` is replaced by a plain term `FQ.fN k i ⟨h₁, …, hₙ, trivial⟩`.
The relations are linear trees over atoms (`E`, `R`) whose denotation unfolds to the hypotheses as
stated, and the kernel checks one integer evaluation per certificate: the weighted sum of the
relations, evaluated at the point `xⱼ = B^(j+1)`, is a negative number small enough that every atom
coefficient must vanish (`refuteB`). -/
namespace ProximityPrize.SubmissionBinaryLower.FQC

inductive E where
  | v : Nat → E
  | k : Int → E
  | add : E → E → E
  | sub : E → E → E
  | mul : Int → E → E
  | mulr : E → Int → E
  | neg : E → E

inductive R where
  | le : E → E → R
  | lt : E → E → R
  | ge : E → E → R
  | gt : E → E → R
  | eq : E → E → R

noncomputable def get (l : List Int) : Nat → Int :=
  @List.rec Int (fun _ => Nat → Int) (fun _ => 0)
    (fun x _ ih i => @Nat.casesOn (fun _ => Int) i x (fun j => ih j)) l

noncomputable def den (env : List Int) (e : E) : Int :=
  @E.rec (fun _ => Int) (fun i => get env i) (fun c => c) (fun _ _ x y => x + y)
    (fun _ _ x y => x - y) (fun c _ x => c * x) (fun _ c x => x * c) (fun _ x => -x) e

noncomputable def rden (env : List Int) (r : R) : Prop :=
  @R.casesOn (fun _ => Prop) r (fun a b => den env a ≤ den env b) (fun a b => den env a < den env b)
    (fun a b => den env a ≥ den env b) (fun a b => den env a > den env b)
    (fun a b => den env a = den env b)

@[reducible] noncomputable def All (env : List Int) (rs : List R) : Prop :=
  @List.rec R (fun _ => Prop) True (fun r _ ih => rden env r ∧ ih) rs

noncomputable def nrm (e : E) : Nat :=
  @E.rec (fun _ => Nat) (fun _ => 1) (fun c => c.natAbs) (fun _ _ x y => Nat.add x y)
    (fun _ _ x y => Nat.add x y) (fun c _ x => Nat.mul c.natAbs x) (fun _ c x => Nat.mul c.natAbs x)
    (fun _ x => x) e

/-- evaluation with the bare `Int` operations (the kernel check) -/
noncomputable def ev (env : List Int) (e : E) : Int :=
  @E.rec (fun _ => Int) (fun i => get env i) (fun c => c) (fun _ _ x y => Int.add x y)
    (fun _ _ x y => Int.sub x y) (fun c _ x => Int.mul c x) (fun _ c x => Int.mul x c)
    (fun _ x => Int.neg x) e

/-- the value that the relation makes nonnegative (zero for an equality) -/
noncomputable def val (env : List Int) (r : R) : Int :=
  @R.casesOn (fun _ => Int) r (fun a b => Int.sub (ev env b) (ev env a))
    (fun a b => Int.sub (Int.sub (ev env b) (ev env a)) 1)
    (fun a b => Int.sub (ev env a) (ev env b))
    (fun a b => Int.sub (Int.sub (ev env a) (ev env b)) 1)
    (fun a b => Int.sub (ev env b) (ev env a))

noncomputable def rn (r : R) : Nat :=
  @R.casesOn (fun _ => Nat) r (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)
    (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)

noncomputable def isEq (r : R) : Bool :=
  @R.casesOn (fun _ => Bool) r (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => true)

/-- `(Σ wᵢ·valᵢ, Σ |wᵢ|·rnᵢ, every inequality weight is nonnegative)` -/
noncomputable def run (env : List Int) (rs : List R) : List Int → Int × Nat × Bool :=
  @List.rec R (fun _ => List Int → Int × Nat × Bool) (fun _ => (0, 0, true))
    (fun r _ ih ws => @List.casesOn Int (fun _ => Int × Nat × Bool) ws (0, 0, true)
      (fun w ws' => @Prod.casesOn Int (Nat × Bool) (fun _ => Int × Nat × Bool) (ih ws')
        (fun v mo => @Prod.casesOn Nat Bool (fun _ => Int × Nat × Bool) mo
          (fun m ok => (Int.add v (Int.mul w (val env r)), Nat.add m (Nat.mul w.natAbs (rn r)),
            (isEq r || decide (0 ≤ w)) && ok))))) rs

/-- `l = [p, p·B, p·B², …]` -/
noncomputable def isGeo (B : Int) : Int → List Int → Bool :=
  fun p l => @List.rec Int (fun _ => Int → Bool) (fun _ => true)
    (fun x _ ih p => decide (x = p) && ih (Int.mul p B)) l p

noncomputable def fin (B : Int) (t : Int × Nat × Bool) : Bool :=
  @Prod.casesOn Int (Nat × Bool) (fun _ => Bool) t (fun v mo =>
    @Prod.casesOn Nat Bool (fun _ => Bool) mo (fun m ok =>
      ok && decide (v < 0) && decide (Int.neg v ≤ (m : Int)) && decide (2 * (m : Int) < B)))

noncomputable def checkB (envB : List Int) (B : Int) (rs : List R) (ws : List Int) : Bool :=
  isGeo B B envB && fin B (run envB rs ws)

/-! ## Soundness of `checkB` -/
section Sound

/-! Unfolding equations of the recursor-defined functions (all by `rfl`). -/
theorem get_nil (i : Nat) : get [] i = 0 := rfl
theorem get_cons_zero (x : Int) (l : List Int) : get (x :: l) 0 = x := rfl
theorem get_cons_succ (x : Int) (l : List Int) (i : Nat) : get (x :: l) (i + 1) = get l i := rfl

variable (env : List Int)
theorem den_v (i : Nat) : den env (.v i) = get env i := rfl
theorem den_k (c : Int) : den env (.k c) = c := rfl
theorem den_add (a b : E) : den env (.add a b) = den env a + den env b := rfl
theorem den_sub (a b : E) : den env (.sub a b) = den env a - den env b := rfl
theorem den_mul (c : Int) (a : E) : den env (.mul c a) = c * den env a := rfl
theorem den_mulr (a : E) (c : Int) : den env (.mulr a c) = den env a * c := rfl
theorem den_neg (a : E) : den env (.neg a) = -den env a := rfl

theorem isub (a b : Int) : Int.sub a b = a - b := rfl
theorem iadd (a b : Int) : Int.add a b = a + b := rfl
theorem imul (a b : Int) : Int.mul a b = a * b := rfl
theorem ineg (a : Int) : Int.neg a = -a := rfl

theorem ev_eq_den : ∀ e : E, ev env e = den env e
  | .v i => rfl
  | .k c => rfl
  | .add a b => by
    show Int.add (ev env a) (ev env b) = den env a + den env b
    rw [ev_eq_den a, ev_eq_den b]; rfl
  | .sub a b => by
    show Int.sub (ev env a) (ev env b) = den env a - den env b
    rw [ev_eq_den a, ev_eq_den b]; rfl
  | .mul c a => by
    show Int.mul c (ev env a) = c * den env a
    rw [ev_eq_den a]; rfl
  | .mulr a c => by
    show Int.mul (ev env a) c = den env a * c
    rw [ev_eq_den a]; rfl
  | .neg a => by
    show Int.neg (ev env a) = -den env a
    rw [ev_eq_den a]; rfl

theorem nrm_v (i : Nat) : nrm (.v i) = 1 := rfl
theorem nrm_k (c : Int) : nrm (.k c) = c.natAbs := rfl
theorem nrm_add (a b : E) : nrm (.add a b) = nrm a + nrm b := rfl
theorem nrm_sub (a b : E) : nrm (.sub a b) = nrm a + nrm b := rfl
theorem nrm_mul (c : Int) (a : E) : nrm (.mul c a) = c.natAbs * nrm a := rfl
theorem nrm_mulr (a : E) (c : Int) : nrm (.mulr a c) = c.natAbs * nrm a := rfl
theorem nrm_neg (a : E) : nrm (.neg a) = nrm a := rfl

/-! Linear forms `c :: a₀ :: a₁ :: …` (used only in proofs). -/
def dot : List Int → List Int → Int
  | x :: xs, e :: es => x * e + dot xs es
  | _, _ => 0

def addL : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def scaleL (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => c * x :: scaleL c xs

def unitL : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: unitL n

theorem dot_addL : ∀ (xs ys env : List Int), dot (addL xs ys) env = dot xs env + dot ys env
  | [], ys, env => by simp [addL, dot]
  | x :: xs, [], env => by cases env <;> simp [addL, dot]
  | x :: xs, y :: ys, [] => by simp [addL, dot]
  | x :: xs, y :: ys, e :: es => by
    simp only [addL, dot, dot_addL xs ys es]; ring

theorem dot_scaleL (c : Int) : ∀ (xs env : List Int), dot (scaleL c xs) env = c * dot xs env
  | [], env => by simp [scaleL, dot]
  | x :: xs, [] => by simp [scaleL, dot]
  | x :: xs, e :: es => by simp only [scaleL, dot, dot_scaleL c xs es]; ring

theorem get_eq_dot_unitL : ∀ (i : Nat) (env : List Int), dot (unitL i) env = get env i
  | 0, [] => rfl
  | 0, e :: es => by simp [unitL, dot, get_cons_zero]
  | n + 1, [] => by simp [unitL, dot, get_nil]
  | n + 1, e :: es => by simp [unitL, dot, get_cons_succ, get_eq_dot_unitL n es]

def lin : E → List Int
  | .v i => unitL (i + 1)
  | .k c => [c]
  | .add a b => addL (lin a) (lin b)
  | .sub a b => addL (lin a) (scaleL (-1) (lin b))
  | .mul c a => scaleL c (lin a)
  | .mulr a c => scaleL c (lin a)
  | .neg a => scaleL (-1) (lin a)

theorem den_eq_lin : ∀ a : E, den env a = dot (lin a) (1 :: env)
  | .v i => by
    rw [den_v, lin, get_eq_dot_unitL]; rfl
  | .k c => by simp [den_k, lin, dot]
  | .add a b => by rw [den_add, lin, dot_addL, den_eq_lin a, den_eq_lin b]
  | .sub a b => by
    rw [den_sub, lin, dot_addL, dot_scaleL, den_eq_lin a, den_eq_lin b]; ring
  | .mul c a => by rw [den_mul, lin, dot_scaleL, den_eq_lin a]
  | .mulr a c => by rw [den_mulr, lin, dot_scaleL, den_eq_lin a]; ring
  | .neg a => by rw [den_neg, lin, dot_scaleL, den_eq_lin a]; ring

/-! Coefficient bounds. -/
def bnd (M : Nat) (xs : List Int) : Prop := ∀ x ∈ xs, x.natAbs ≤ M

theorem bnd_nil (M : Nat) : bnd M [] := by simp [bnd]

theorem bnd_cons {M : Nat} {x : Int} {xs : List Int} : bnd M (x :: xs) ↔ x.natAbs ≤ M ∧ bnd M xs := by
  simp [bnd]

theorem bnd_mono {M N : Nat} {xs : List Int} (h : M ≤ N) (hx : bnd M xs) : bnd N xs :=
  fun x hx' => le_trans (hx x hx') h

theorem bnd_addL {M N : Nat} : ∀ {xs ys : List Int}, bnd M xs → bnd N ys → bnd (M + N) (addL xs ys)
  | [], ys, _, hy => bnd_mono (by omega) hy
  | x :: xs, [], hx, _ => bnd_mono (by omega) hx
  | x :: xs, y :: ys, hx, hy => by
    rw [bnd_cons] at hx hy
    rw [addL, bnd_cons]
    exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1), bnd_addL hx.2 hy.2⟩

theorem bnd_scaleL {M : Nat} (c : Int) : ∀ {xs : List Int}, bnd M xs → bnd (c.natAbs * M) (scaleL c xs)
  | [], _ => bnd_nil _
  | x :: xs, hx => by
    rw [bnd_cons] at hx
    rw [scaleL, bnd_cons, Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul_left _ hx.1, bnd_scaleL c hx.2⟩

theorem bnd_unitL : ∀ i : Nat, bnd 1 (unitL i)
  | 0 => by simp [bnd, unitL]
  | n + 1 => by rw [unitL, bnd_cons]; exact ⟨by simp, bnd_unitL n⟩

theorem bnd_lin : ∀ a : E, bnd (nrm a) (lin a)
  | .v i => by rw [nrm_v, lin]; exact bnd_unitL _
  | .k c => by rw [nrm_k, lin, bnd_cons]; exact ⟨le_refl _, bnd_nil _⟩
  | .add a b => by rw [nrm_add, lin]; exact bnd_addL (bnd_lin a) (bnd_lin b)
  | .sub a b => by
    rw [nrm_sub, lin]
    have := bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b))
    simpa using this
  | .mul c a => by rw [nrm_mul, lin]; exact bnd_scaleL c (bnd_lin a)
  | .mulr a c => by rw [nrm_mulr, lin]; exact bnd_scaleL c (bnd_lin a)
  | .neg a => by
    rw [nrm_neg, lin]
    have := bnd_scaleL (-1) (bnd_lin a)
    simpa using this

/-! Rows. -/
def nfL : R → List Int
  | .le a b => addL (lin b) (scaleL (-1) (lin a))
  | .lt a b => addL (addL (lin b) (scaleL (-1) (lin a))) [-1]
  | .ge a b => addL (lin a) (scaleL (-1) (lin b))
  | .gt a b => addL (addL (lin a) (scaleL (-1) (lin b))) [-1]
  | .eq a b => addL (lin b) (scaleL (-1) (lin a))

theorem dot_m1 : dot [-1] (1 :: env) = -1 := by simp [dot]

theorem val_eq (r : R) : val env r = dot (nfL r) (1 :: env) := by
  cases r with
  | le a b =>
    show Int.sub (ev env b) (ev env a) = _
    rw [isub, nfL, dot_addL, dot_scaleL, ev_eq_den, ev_eq_den, den_eq_lin, den_eq_lin]; ring
  | lt a b =>
    show Int.sub (Int.sub (ev env b) (ev env a)) 1 = _
    rw [isub, isub, nfL, dot_addL, dot_addL, dot_scaleL, dot_m1, ev_eq_den, ev_eq_den, den_eq_lin,
      den_eq_lin]; ring
  | ge a b =>
    show Int.sub (ev env a) (ev env b) = _
    rw [isub, nfL, dot_addL, dot_scaleL, ev_eq_den, ev_eq_den, den_eq_lin, den_eq_lin]; ring
  | gt a b =>
    show Int.sub (Int.sub (ev env a) (ev env b)) 1 = _
    rw [isub, isub, nfL, dot_addL, dot_addL, dot_scaleL, dot_m1, ev_eq_den, ev_eq_den, den_eq_lin,
      den_eq_lin]; ring
  | eq a b =>
    show Int.sub (ev env b) (ev env a) = _
    rw [isub, nfL, dot_addL, dot_scaleL, ev_eq_den, ev_eq_den, den_eq_lin, den_eq_lin]; ring

theorem bnd_nfL (r : R) : bnd (rn r) (nfL r) := by
  have h1 : bnd 1 [-1] := by simp [bnd]
  cases r with
  | le a b =>
    have := bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.add (nrm a) (nrm b)) 1; (try simp) <;> omega) this
  | lt a b =>
    have := bnd_addL (bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a))) h1
    exact bnd_mono (by show _ ≤ Nat.add (Nat.add (nrm a) (nrm b)) 1; (try simp) <;> omega) this
  | ge a b =>
    have := bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.add (nrm a) (nrm b)) 1; (try simp) <;> omega) this
  | gt a b =>
    have := bnd_addL (bnd_addL (bnd_lin a) (bnd_scaleL (-1) (bnd_lin b))) h1
    exact bnd_mono (by show _ ≤ Nat.add (Nat.add (nrm a) (nrm b)) 1; (try simp) <;> omega) this
  | eq a b =>
    have := bnd_addL (bnd_lin b) (bnd_scaleL (-1) (bnd_lin a))
    exact bnd_mono (by show _ ≤ Nat.add (Nat.add (nrm a) (nrm b)) 1; (try simp) <;> omega) this

theorem val_nonneg (r : R) (h : rden env r) : 0 ≤ val env r ∧ (isEq r = true → val env r = 0) := by
  cases r with
  | le a b =>
    have h' : den env a ≤ den env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 ≤ Int.sub (ev env b) (ev env a)
    rw [isub, ev_eq_den, ev_eq_den]; omega
  | lt a b =>
    have h' : den env a < den env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 ≤ Int.sub (Int.sub (ev env b) (ev env a)) 1
    rw [isub, isub, ev_eq_den, ev_eq_den]; omega
  | ge a b =>
    have h' : den env a ≥ den env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 ≤ Int.sub (ev env a) (ev env b)
    rw [isub, ev_eq_den, ev_eq_den]; omega
  | gt a b =>
    have h' : den env a > den env b := h
    refine ⟨?_, fun he => absurd (show false = true from he) Bool.false_ne_true⟩
    show 0 ≤ Int.sub (Int.sub (ev env a) (ev env b)) 1
    rw [isub, isub, ev_eq_den, ev_eq_den]; omega
  | eq a b =>
    have h' : den env a = den env b := h
    have hv : val env (.eq a b) = 0 := by
      show Int.sub (ev env b) (ev env a) = 0
      rw [isub, ev_eq_den, ev_eq_den]; omega
    exact ⟨by rw [hv], fun _ => hv⟩

/-! The fold. -/
def combL : List R → List Int → List Int
  | r :: rs, w :: ws => addL (combL rs ws) (scaleL w (nfL r))
  | _, _ => []

theorem run_nil (ws : List Int) : run env [] ws = (0, 0, true) := rfl
theorem run_cons_nil (r : R) (rs : List R) : run env (r :: rs) [] = (0, 0, true) := rfl
theorem run_cons_cons (r : R) (rs : List R) (w : Int) (ws : List Int) :
    run env (r :: rs) (w :: ws) =
      (Int.add (run env rs ws).1 (Int.mul w (val env r)),
        Nat.add (run env rs ws).2.1 (Nat.mul w.natAbs (rn r)),
        (isEq r || decide (0 ≤ w)) && (run env rs ws).2.2) := rfl

theorem run_fst : ∀ (rs : List R) (ws : List Int), (run env rs ws).1 = dot (combL rs ws) (1 :: env)
  | [], ws => by rw [run_nil]; cases ws <;> simp [combL, dot]
  | r :: rs, [] => by rw [run_cons_nil]; simp [combL, dot]
  | r :: rs, w :: ws => by
    rw [run_cons_cons, combL, dot_addL, dot_scaleL, ← run_fst rs ws, ← val_eq]; rfl

theorem run_bnd : ∀ (rs : List R) (ws : List Int), bnd (run env rs ws).2.1 (combL rs ws)
  | [], ws => by cases ws <;> simp [combL, bnd]
  | r :: rs, [] => by simp [combL, bnd]
  | r :: rs, w :: ws => by
    rw [run_cons_cons, combL]
    exact bnd_addL (run_bnd rs ws) (bnd_scaleL w (bnd_nfL r))

theorem run_bnd_indep (env' : List Int) : ∀ (rs : List R) (ws : List Int),
    (run env rs ws).2 = (run env' rs ws).2
  | [], ws => rfl
  | r :: rs, [] => rfl
  | r :: rs, w :: ws => by
    rw [run_cons_cons, run_cons_cons]
    have := run_bnd_indep env' rs ws
    simp only [Prod.ext_iff] at this
    simp [this.1, this.2]

theorem All_cons (r : R) (rs : List R) : All env (r :: rs) = (rden env r ∧ All env rs) := rfl

theorem run_nonneg (envB : List Int) : ∀ (rs : List R) (ws : List Int), All env rs →
    (run envB rs ws).2.2 = true → 0 ≤ dot (combL rs ws) (1 :: env)
  | [], ws, _, _ => by cases ws <;> simp [combL, dot]
  | r :: rs, [], _, _ => by simp [combL, dot]
  | r :: rs, w :: ws, h, hok => by
    rw [All_cons] at h
    rw [run_cons_cons] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    have ih := run_nonneg envB rs ws h.2 hok.2
    have hv := val_nonneg env r h.1
    rw [combL, dot_addL, dot_scaleL, ← val_eq]
    rcases hok.1 with he | hw
    · rw [hv.2 he]; omega
    · have := Int.mul_nonneg hw hv.1; omega

/-! Geometric points and the Horner argument. -/
def geoL (B : Int) : Nat → Int → List Int
  | 0, _ => []
  | n + 1, p => p :: geoL B n (p * B)

theorem isGeo_nil (B p : Int) : isGeo B p [] = true := rfl
theorem isGeo_cons (B p x : Int) (l : List Int) :
    isGeo B p (x :: l) = (decide (x = p) && isGeo B (Int.mul p B) l) := rfl

theorem isGeo_eq (B : Int) : ∀ (l : List Int) (p : Int), isGeo B p l = true → l = geoL B l.length p
  | [], p, _ => rfl
  | x :: l, p, h => by
    rw [isGeo_cons] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isGeo_eq B l _ h.2
    rw [List.length_cons, geoL, h.1]
    exact congrArg (List.cons p) ih

theorem dot_geoL_mul (B : Int) : ∀ (n : Nat) (g : List Int) (p q : Int),
    dot g (geoL B n (p * q)) = p * dot g (geoL B n q)
  | 0, g, p, q => by cases g <;> simp [geoL, dot]
  | n + 1, [], p, q => by simp [geoL, dot]
  | n + 1, x :: g, p, q => by
    rw [geoL, geoL, dot, dot, mul_assoc, dot_geoL_mul B n g p (q * B)]; ring

theorem zero_of_small (B h a : Int) (M : Nat) (hB : 2 * (M : Int) < B) (ha : a.natAbs ≤ M)
    (hs : (a + B * h).natAbs ≤ M) : h = 0 := by
  rcases lt_trichotomy h 0 with hl | he | hg
  · have : B * h ≤ -B := by nlinarith
    omega
  · exact he
  · have : B ≤ B * h := by nlinarith
    omega

theorem dot_zero_of_horner (B : Int) (M : Nat) (hB : 2 * (M : Int) < B) :
    ∀ (n : Nat) (g : List Int), bnd M g → dot g (geoL B n 1) = 0 →
      ∀ e : List Int, e.length = n → dot g e = 0
  | 0, g, _, _, e, he => by
    rw [List.length_eq_zero_iff] at he; subst he; cases g <;> rfl
  | n + 1, [], _, _, e, _ => by cases e <;> rfl
  | n + 1, a :: g, hb, h0, e, he => by
    rw [bnd_cons] at hb
    rw [geoL, dot, mul_one, show (1 : Int) * B = B * 1 by ring, dot_geoL_mul] at h0
    have hz := zero_of_small B (dot g (geoL B n 1)) a M hB hb.1 (by rw [h0]; simp)
    rw [hz] at h0
    have ha : a = 0 := by simpa using h0
    cases e with
    | nil => simp at he
    | cons x e =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at he
      rw [dot, ha, dot_zero_of_horner B M hB n g hb.2 hz e he]; simp

theorem fin_eq (B V : Int) (m : Nat) (ok : Bool) :
    fin B (V, m, ok) = (ok && decide (V < 0) && decide (Int.neg V ≤ (m : Int)) && decide (2 * (m : Int) < B)) :=
  rfl

theorem checkB_eq (envB : List Int) (B : Int) (rs : List R) (ws : List Int) :
    checkB envB B rs ws = (isGeo B B envB && fin B (run envB rs ws)) := rfl

end Sound

theorem refuteB (env envB : List Int) (B : Int) (rs : List R) (ws : List Int) (h : All env rs)
    (hlen : env.length = envB.length) (hc : checkB envB B rs ws = true) : False := by
  rw [checkB_eq] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hgeo, hfin⟩ := hc
  have hV := run_fst envB rs ws
  have hM := run_bnd envB rs ws
  have hok := run_nonneg env envB rs ws h
  generalize hr : run envB rs ws = t at hfin hV hM hok
  obtain ⟨V, m, ok⟩ := t
  rw [fin_eq] at hfin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨hok', hneg⟩, hVm⟩, hB⟩ := hfin
  have h0 := hok hok'
  simp only at hV hM
  have hVm' : -V ≤ (m : Int) := hVm
  have hgeo' := isGeo_eq B envB B hgeo
  generalize hf : combL rs ws = f at hV hM h0
  cases f with
  | nil => simp only [dot] at hV; omega
  | cons c g =>
    rw [bnd_cons] at hM
    have hV' : V = c + dot g envB := by rw [hV, dot, mul_one]
    have hmul := dot_geoL_mul B envB.length g B 1
    rw [mul_one] at hmul
    have hgB : dot g envB = B * dot g (geoL B envB.length 1) := by
      rw [← hmul]; exact congrArg (dot g) hgeo'
    rw [hgB] at hV'
    have hz := zero_of_small B (dot g (geoL B envB.length 1)) c m hB hM.1 (by rw [← hV']; omega)
    have hzero := dot_zero_of_horner B m hB envB.length g hM.2 hz env hlen
    rw [dot, mul_one, hzero, add_zero] at h0
    rw [hz, mul_zero, add_zero] at hV'
    omega

theorem prove_le (env envB : List Int) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = envB.length)
    (hc : checkB envB B (.lt b a :: rs) ws = true) : den env a ≤ den env b := by
  by_contra hn
  exact refuteB env envB B (.lt b a :: rs) ws ⟨by simp only [rden]; omega, h⟩ hlen hc

theorem prove_lt (env envB : List Int) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = envB.length)
    (hc : checkB envB B (.le b a :: rs) ws = true) : den env a < den env b := by
  by_contra hn
  exact refuteB env envB B (.le b a :: rs) ws ⟨by simp only [rden]; omega, h⟩ hlen hc

theorem prove_ge (env envB : List Int) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = envB.length)
    (hc : checkB envB B (.lt a b :: rs) ws = true) : den env a ≥ den env b := by
  by_contra hn
  exact refuteB env envB B (.lt a b :: rs) ws ⟨by simp only [rden]; omega, h⟩ hlen hc

theorem prove_gt (env envB : List Int) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = envB.length)
    (hc : checkB envB B (.le a b :: rs) ws = true) : den env a > den env b := by
  by_contra hn
  exact refuteB env envB B (.le a b :: rs) ws ⟨by simp only [rden]; omega, h⟩ hlen hc

theorem prove_eq (env envB : List Int) (B : Int) (a b : E) (rs : List R) (ws ws' : List Int)
    (h : All env rs) (hlen : env.length = envB.length)
    (hc : checkB envB B (.lt b a :: rs) ws = true) (hc' : checkB envB B (.lt a b :: rs) ws' = true) :
    den env a = den env b :=
  le_antisymm (prove_le env envB B a b rs ws h hlen hc) (prove_le env envB B b a rs ws' h hlen hc')

theorem prove_false (env envB : List Int) (B : Int) (rs : List R) (ws : List Int) (h : All env rs)
    (hlen : env.length = envB.length) (hc : checkB envB B rs ws = true) : False :=
  refuteB env envB B rs ws h hlen hc

/-! ## Term-mode interface

A converted leaf is the plain term `proveG_* [atoms] N B … rs ws ⟨h…, trivial⟩ rfl (by decide +kernel)`.
The evaluation point is `geoList B N B = [B, B², …, Bᴺ]`, and the kernel check is closed. -/

/-- `[p, p·B, p·B², …]` of length `n` -/
noncomputable def geoList (B : Int) (n : Nat) (p : Int) : List Int :=
  @Nat.rec (fun _ => Int → List Int) (fun _ => []) (fun _ ih p => p :: ih (Int.mul p B)) n p

theorem geoList_length (B : Int) : ∀ (n : Nat) (p : Int), (geoList B n p).length = n
  | 0, _ => rfl
  | n + 1, p => by
    show (p :: geoList B n (Int.mul p B)).length = n + 1
    rw [List.length_cons, geoList_length B n]

theorem proveG_le (env : List Int) (N : Nat) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B (.lt b a :: rs) ws = true) : den env a ≤ den env b :=
  prove_le env (geoList B N B) B a b rs ws h (by rw [geoList_length]; exact hlen) hc

theorem proveG_lt (env : List Int) (N : Nat) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B (.le b a :: rs) ws = true) : den env a < den env b :=
  prove_lt env (geoList B N B) B a b rs ws h (by rw [geoList_length]; exact hlen) hc

theorem proveG_ge (env : List Int) (N : Nat) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B (.lt a b :: rs) ws = true) : den env a ≥ den env b :=
  prove_ge env (geoList B N B) B a b rs ws h (by rw [geoList_length]; exact hlen) hc

theorem proveG_gt (env : List Int) (N : Nat) (B : Int) (a b : E) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B (.le a b :: rs) ws = true) : den env a > den env b :=
  prove_gt env (geoList B N B) B a b rs ws h (by rw [geoList_length]; exact hlen) hc

theorem proveG_eq (env : List Int) (N : Nat) (B : Int) (a b : E) (rs : List R) (ws ws' : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B (.lt b a :: rs) ws = true)
    (hc' : checkB (geoList B N B) B (.lt a b :: rs) ws' = true) : den env a = den env b :=
  prove_eq env (geoList B N B) B a b rs ws ws' h (by rw [geoList_length]; exact hlen) hc hc'

theorem proveG_false (env : List Int) (N : Nat) (B : Int) (rs : List R) (ws : List Int)
    (h : All env rs) (hlen : env.length = N)
    (hc : checkB (geoList B N B) B rs ws = true) : False :=
  prove_false env (geoList B N B) B rs ws h (by rw [geoList_length]; exact hlen) hc


/-! ## Certificate chunks

A module lists its leaf certificates in chunks `cs : List C` of one atom count `n`, and checks each
chunk once with `allOk n cs = true` by `decide +kernel`, so rows shared by leaves of a chunk are
evaluated once. Leaf `i` of a chunk is then the plain term `fN hchunk i ⟨h…, trivial⟩`: the `N`
atoms are implicit and found by unification from the hypotheses. -/

/-- one leaf certificate: the rows and their weights -/
structure C where
  rs : List R
  ws : List Int

/-- the evaluation base `2^64` -/
def bb : Int := 18446744073709551616

noncomputable def okC (n : Nat) (c : C) : Bool :=
  @C.casesOn (fun _ => Bool) c (fun rs ws => checkB (geoList bb n bb) bb rs ws)

noncomputable def allOk (n : Nat) (cs : List C) : Bool :=
  @List.rec C (fun _ => Bool) true (fun c _ ih => okC n c && ih) cs

/-- the certificate refuting `1 ≤ 0`, returned past the end of a chunk -/
def dflt : C := ⟨[.le (.k 1) (.k 0)], [1]⟩

@[reducible] noncomputable def getC (cs : List C) (i : Nat) : C :=
  @List.rec C (fun _ => Nat → C) (fun _ => dflt)
    (fun c _ ih i => @Nat.casesOn (fun _ => C) i c (fun j => ih j)) cs i

theorem okC_dflt (n : Nat) : okC n dflt = true := by
  show checkB (geoList bb n bb) bb [.le (.k 1) (.k 0)] [1] = true
  rw [checkB_eq]
  have hg : ∀ (m : Nat) (p : Int), isGeo bb p (geoList bb m p) = true := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ih =>
      intro p
      show (decide (p = p) && isGeo bb (Int.mul p bb) (geoList bb m (Int.mul p bb))) = true
      rw [ih]; simp
  rw [hg]
  show fin bb (run (geoList bb n bb) [.le (.k 1) (.k 0)] [1]) = true
  generalize geoList bb n bb = l
  rfl

theorem okC_getC (n : Nat) : ∀ (cs : List C) (i : Nat), allOk n cs = true → okC n (getC cs i) = true
  | [], _, _ => okC_dflt n
  | c :: cs, i, h => by
    have h' : (okC n c && allOk n cs) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact okC_getC n cs j h'.2

theorem refuteC (env : List Int) (n : Nat) (cs : List C) (h : allOk n cs = true) (i : Nat)
    (hs : All env (getC cs i).rs) (hlen : env.length = n) : False := by
  have hc := okC_getC n cs i h
  revert hs hc
  cases getC cs i with
  | mk rs ws =>
    intro hs hc
    exact proveG_false env n bb rs ws hs hlen hc

theorem f1 {x0 : Int} {cs : List C} (h : allOk 1 cs = true) (i : Nat)
    (hs : All [x0] (getC cs i).rs) : False :=
  refuteC [x0] 1 cs h i hs rfl

theorem f2 {x0 x1 : Int} {cs : List C} (h : allOk 2 cs = true) (i : Nat)
    (hs : All [x0, x1] (getC cs i).rs) : False :=
  refuteC [x0, x1] 2 cs h i hs rfl

theorem f3 {x0 x1 x2 : Int} {cs : List C} (h : allOk 3 cs = true) (i : Nat)
    (hs : All [x0, x1, x2] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2] 3 cs h i hs rfl

theorem f4 {x0 x1 x2 x3 : Int} {cs : List C} (h : allOk 4 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3] 4 cs h i hs rfl

theorem f5 {x0 x1 x2 x3 x4 : Int} {cs : List C} (h : allOk 5 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4] 5 cs h i hs rfl

theorem f6 {x0 x1 x2 x3 x4 x5 : Int} {cs : List C} (h : allOk 6 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5] 6 cs h i hs rfl

theorem f7 {x0 x1 x2 x3 x4 x5 x6 : Int} {cs : List C} (h : allOk 7 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6] 7 cs h i hs rfl

theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7 : Int} {cs : List C} (h : allOk 8 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7] 8 cs h i hs rfl

theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int} {cs : List C} (h : allOk 9 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8] 9 cs h i hs rfl

theorem f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Int} {cs : List C} (h : allOk 10 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] 10 cs h i hs rfl

theorem f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Int} {cs : List C} (h : allOk 11 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] 11 cs h i hs rfl

theorem f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int} {cs : List C} (h : allOk 12 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] 12 cs h i hs rfl

theorem f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Int} {cs : List C} (h : allOk 13 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] 13 cs h i hs rfl

theorem f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Int} {cs : List C} (h : allOk 14 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] 14 cs h i hs rfl

theorem f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Int} {cs : List C} (h : allOk 15 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] 15 cs h i hs rfl

theorem f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Int} {cs : List C} (h : allOk 16 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 16 cs h i hs rfl

theorem f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Int} {cs : List C} (h : allOk 17 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] 17 cs h i hs rfl

theorem f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : Int} {cs : List C} (h : allOk 18 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] 18 cs h i hs rfl

theorem f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Int} {cs : List C} (h : allOk 19 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18] 19 cs h i hs rfl

theorem f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Int} {cs : List C} (h : allOk 20 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19] 20 cs h i hs rfl

theorem f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : Int} {cs : List C} (h : allOk 21 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20] 21 cs h i hs rfl

theorem f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 : Int} {cs : List C} (h : allOk 22 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21] 22 cs h i hs rfl

theorem f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 : Int} {cs : List C} (h : allOk 23 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22] 23 cs h i hs rfl

theorem f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Int} {cs : List C} (h : allOk 24 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23] 24 cs h i hs rfl

theorem f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : Int} {cs : List C} (h : allOk 25 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24] 25 cs h i hs rfl

theorem f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : Int} {cs : List C} (h : allOk 26 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25] 26 cs h i hs rfl

theorem f27 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Int} {cs : List C} (h : allOk 27 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] 27 cs h i hs rfl

theorem f28 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : Int} {cs : List C} (h : allOk 28 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27] 28 cs h i hs rfl

theorem f29 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 : Int} {cs : List C} (h : allOk 29 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28] 29 cs h i hs rfl

theorem f30 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 : Int} {cs : List C} (h : allOk 30 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29] 30 cs h i hs rfl

theorem f31 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : Int} {cs : List C} (h : allOk 31 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30] 31 cs h i hs rfl

theorem f32 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : Int} {cs : List C} (h : allOk 32 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31] 32 cs h i hs rfl

theorem f33 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 : Int} {cs : List C} (h : allOk 33 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32] 33 cs h i hs rfl

theorem f34 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 : Int} {cs : List C} (h : allOk 34 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33] 34 cs h i hs rfl

theorem f35 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 : Int} {cs : List C} (h : allOk 35 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34] 35 cs h i hs rfl

theorem f36 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 : Int} {cs : List C} (h : allOk 36 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35] 36 cs h i hs rfl

theorem f37 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 : Int} {cs : List C} (h : allOk 37 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36] 37 cs h i hs rfl

theorem f38 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 : Int} {cs : List C} (h : allOk 38 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37] 38 cs h i hs rfl

theorem f39 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 : Int} {cs : List C} (h : allOk 39 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38] 39 cs h i hs rfl

theorem f40 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 : Int} {cs : List C} (h : allOk 40 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39] 40 cs h i hs rfl

theorem f41 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 : Int} {cs : List C} (h : allOk 41 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40] 41 cs h i hs rfl

theorem f42 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 : Int} {cs : List C} (h : allOk 42 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41] 42 cs h i hs rfl

theorem f43 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 : Int} {cs : List C} (h : allOk 43 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42] 43 cs h i hs rfl

theorem f44 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 : Int} {cs : List C} (h : allOk 44 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43] 44 cs h i hs rfl

theorem f45 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 : Int} {cs : List C} (h : allOk 45 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44] 45 cs h i hs rfl

theorem f46 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 : Int} {cs : List C} (h : allOk 46 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45] 46 cs h i hs rfl

theorem f47 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 : Int} {cs : List C} (h : allOk 47 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46] 47 cs h i hs rfl

theorem f48 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 : Int} {cs : List C} (h : allOk 48 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47] 48 cs h i hs rfl

theorem f49 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 : Int} {cs : List C} (h : allOk 49 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48] 49 cs h i hs rfl

theorem f50 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 : Int} {cs : List C} (h : allOk 50 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49] 50 cs h i hs rfl

theorem f51 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 : Int} {cs : List C} (h : allOk 51 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50] 51 cs h i hs rfl

theorem f52 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 : Int} {cs : List C} (h : allOk 52 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51] 52 cs h i hs rfl

theorem f53 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 : Int} {cs : List C} (h : allOk 53 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52] 53 cs h i hs rfl

theorem f54 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 : Int} {cs : List C} (h : allOk 54 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53] 54 cs h i hs rfl

theorem f55 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 : Int} {cs : List C} (h : allOk 55 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54] 55 cs h i hs rfl

theorem f56 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 : Int} {cs : List C} (h : allOk 56 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55] 56 cs h i hs rfl

theorem f57 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 : Int} {cs : List C} (h : allOk 57 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56] 57 cs h i hs rfl

theorem f58 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 : Int} {cs : List C} (h : allOk 58 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57] 58 cs h i hs rfl

theorem f59 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 : Int} {cs : List C} (h : allOk 59 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58] 59 cs h i hs rfl

theorem f60 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : Int} {cs : List C} (h : allOk 60 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59] 60 cs h i hs rfl

theorem f61 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 : Int} {cs : List C} (h : allOk 61 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60] 61 cs h i hs rfl

theorem f62 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 : Int} {cs : List C} (h : allOk 62 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61] 62 cs h i hs rfl

theorem f63 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 : Int} {cs : List C} (h : allOk 63 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62] 63 cs h i hs rfl

theorem f64 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 : Int} {cs : List C} (h : allOk 64 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63] 64 cs h i hs rfl

theorem f65 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 : Int} {cs : List C} (h : allOk 65 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64] 65 cs h i hs rfl

theorem f66 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 : Int} {cs : List C} (h : allOk 66 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65] 66 cs h i hs rfl

theorem f67 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 : Int} {cs : List C} (h : allOk 67 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66] 67 cs h i hs rfl

theorem f68 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 : Int} {cs : List C} (h : allOk 68 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67] 68 cs h i hs rfl

theorem f69 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 : Int} {cs : List C} (h : allOk 69 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68] 69 cs h i hs rfl

theorem f70 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 : Int} {cs : List C} (h : allOk 70 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69] 70 cs h i hs rfl

theorem f71 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 : Int} {cs : List C} (h : allOk 71 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70] 71 cs h i hs rfl

theorem f72 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 : Int} {cs : List C} (h : allOk 72 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71] 72 cs h i hs rfl

theorem f73 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 : Int} {cs : List C} (h : allOk 73 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72] 73 cs h i hs rfl

theorem f74 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 : Int} {cs : List C} (h : allOk 74 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73] 74 cs h i hs rfl

theorem f75 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 : Int} {cs : List C} (h : allOk 75 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74] 75 cs h i hs rfl

theorem f76 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 : Int} {cs : List C} (h : allOk 76 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75] 76 cs h i hs rfl

theorem f77 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 : Int} {cs : List C} (h : allOk 77 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76] 77 cs h i hs rfl

theorem f78 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 : Int} {cs : List C} (h : allOk 78 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77] 78 cs h i hs rfl

theorem f79 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 : Int} {cs : List C} (h : allOk 79 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78] 79 cs h i hs rfl

theorem f80 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 : Int} {cs : List C} (h : allOk 80 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79] 80 cs h i hs rfl

theorem f81 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 : Int} {cs : List C} (h : allOk 81 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80] 81 cs h i hs rfl

theorem f82 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 : Int} {cs : List C} (h : allOk 82 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81] 82 cs h i hs rfl

theorem f83 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 : Int} {cs : List C} (h : allOk 83 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82] 83 cs h i hs rfl

theorem f84 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 : Int} {cs : List C} (h : allOk 84 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83] 84 cs h i hs rfl

theorem f85 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 : Int} {cs : List C} (h : allOk 85 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84] 85 cs h i hs rfl

theorem f86 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 : Int} {cs : List C} (h : allOk 86 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85] 86 cs h i hs rfl

theorem f87 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 : Int} {cs : List C} (h : allOk 87 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86] 87 cs h i hs rfl

theorem f88 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 : Int} {cs : List C} (h : allOk 88 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87] 88 cs h i hs rfl

theorem f89 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 : Int} {cs : List C} (h : allOk 89 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88] 89 cs h i hs rfl

theorem f90 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 : Int} {cs : List C} (h : allOk 90 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89] 90 cs h i hs rfl

theorem f91 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 : Int} {cs : List C} (h : allOk 91 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90] 91 cs h i hs rfl

theorem f92 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 : Int} {cs : List C} (h : allOk 92 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91] 92 cs h i hs rfl

theorem f93 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 : Int} {cs : List C} (h : allOk 93 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92] 93 cs h i hs rfl

theorem f94 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 : Int} {cs : List C} (h : allOk 94 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93] 94 cs h i hs rfl

theorem f95 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 : Int} {cs : List C} (h : allOk 95 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94] 95 cs h i hs rfl

theorem f96 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 : Int} {cs : List C} (h : allOk 96 cs = true) (i : Nat)
    (hs : All [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95] (getC cs i).rs) : False :=
  refuteC [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95] 96 cs h i hs rfl

end ProximityPrize.SubmissionBinaryLower.FQC
